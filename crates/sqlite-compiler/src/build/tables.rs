//! CREATE TABLE and VIEW reductions and their schema descriptors.

use std::{
    cell::RefCell,
    num::NonZeroU32,
    rc::Rc,
    sync::Arc,
};

use core::global::{is_space, SQLITE3_CONFIG};
use core::printf::{sqlite3_mprintf, FormattedString, PrintfArg, PrintfContext};
use core::sqliteint::{
    schema_table, Affinity, AuthorizerDecision, CollationLookup, Column, ColumnFlags, ColumnType,
    ConflictAction, ConnectionFlags, CreateIndexSpec, CursorId, DbError, DbId, DbResult, Expr,
    ExprFlags, ExprList, ExprLiteral, ExprNameKind, ExprOp, ImposterMode, Index, IndexKind,
    IndexedColumn, KeyCollation, NameFlags, OnOrUsing, ParseMode, Pc, Register,
    RenameTarget, ResolverScopes, ResultCode, Returning, SchemaFlags, SchemaId, SchemaLoadState,
    SchemaRoot, Select, SelectDestKind, SelectFlags, SortFlags, SourceBinding, Table, TableFlags,
    SrcList, TableId, TableKind, Token, Trigger, TriggerOp, TriggerStepKind, TriggerTiming, WalkControl, Walker,
    BMS, LEGACY_SCHEMA_TABLE, OMIT_TEMPDB, OPFLAG_APPEND, OPFLAG_P2ISREG, PREFERRED_SCHEMA_TABLE,
    PREFERRED_TEMP_SCHEMA_TABLE, SQLITE_MAX_FILE_FORMAT, VIEW_CAN_HAVE_ROWID,
};
use core::sqlitelimit::SQLITE_MAX_COLUMN;
use core::util::{dequote, dequote_token, get_int32, log_est, str_i_hash};
use storage::btree::{
    BTREE_BLOBKEY, BTREE_FILE_FORMAT, BTREE_INTKEY, BTREE_SCHEMA_VERSION, BTREE_TEXT_ENCODING,
};
use storage::pager::PAGER_JOURNALMODE_QUERY;
use syntax::keywordhash::sqlite3_keyword_code;
use syntax::parse::part_01::ParseError;
use syntax::parse::{
    TK_ALWAYS, TK_COLLATE, TK_COMMENT, TK_GENERATED, TK_ID, TK_NULL, TK_SPACE, TK_SPAN, TK_STRING,
    TK_UPLUS, TK_VARIABLE,
};
use syntax::tokenize::sqlite3_get_token;
use vm::Operand::{Address, Cursor, Database, Int, Label as Jump, Register as Reg};
use vm::{Opcode, P4};

use super::catalog::{
    authorize_default_functions, column_set_coll, column_set_expr, open_schema_table,
};
use super::indexes::{create_index, has_explicit_nulls, TableIndexes};
use super::sources_txn::{
    begin_write_operation, code_verify_schema, may_abort, src_list_assign_cursors,
};
use crate::auth::{auth_check, record_error};
use crate::delete::{
    copy_bytes, database_name, emit, error_parts, internal, label, op, parse_status, register_at,
};
use crate::dispatch::CompileActions;
use crate::expr::analysis_subqueries::expr_is_constant_or_function;
use crate::expr::ast_affinity::{expr, expr_attach_subtrees, expr_list_append, AstCopy};
use crate::expr::emit::ExprEmitServices;
use crate::expr::matching_aggregates::{get_temp_reg, release_temp_reg};
use crate::insert::sqlite3_table_affinity_str;
use crate::resolve::{Resolver, ResolverServices};
use crate::select::emit::{sqlite3_select, SelectEmission, SelectEmitServices};
use crate::select::output::{
    column_index, columns_from_expr_list, result_set_of_select, select_dest_init,
    subquery_column_types, SelectOutputTypes,
};
use crate::select::resolve_aggregate::{select_prep, SelectPrepServices};
use crate::spine::CompileContext;
use crate::trigger::TriggerCodeServices;
use crate::walker::{set_window_defn_exit, walk_expr, walk_expr_list, walk_select};
use crate::wherecode::WhereLowerer;

type Context<'a, 'sql, 'draft> = CompileContext<'a, 'sql, 'draft>;
const ZERO: vm::Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
const COLUMN_LIMIT: usize = 2;
const SQLITE_CREATE_TABLE: i32 = 2;
const SQLITE_CREATE_TEMP_TABLE: i32 = 4;
const SQLITE_CREATE_TEMP_VIEW: i32 = 6;
const SQLITE_CREATE_VIEW: i32 = 8;
const SQLITE_INSERT: i32 = 18;

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn error(pieces: &[&[u8]]) -> DbError {
    error_parts(ResultCode::ERROR, pieces)
}

fn name_from_token(token: Token<'_>) -> DbResult<Box<[u8]>> {
    let mut name = copy_bytes(token.bytes)?.into_vec();
    dequote(&mut name)?;
    Ok(name.into_boxed_slice())
}

fn db_id(n: usize) -> DbResult<DbId> {
    u8::try_from(n)
        .ok()
        .and_then(DbId::new)
        .ok_or_else(|| internal("invalid database slot"))
}

fn names_db(db: DbId, name: &[u8], actual: &[u8]) -> bool {
    actual.eq_ignore_ascii_case(name) || (db == DbId::MAIN && name.eq_ignore_ascii_case(b"main"))
}

fn span_trim(bytes: &[u8]) -> &[u8] {
    let first = bytes
        .iter()
        .position(|&b| !is_space(b))
        .unwrap_or(bytes.len());
    let end = bytes
        .iter()
        .rposition(|&b| !is_space(b))
        .map_or(first, |i| i + 1);
    &bytes[first..end]
}

fn text(bytes: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(bytes))
}

fn unsigned(number: u32) -> PrintfArg<'static> {
    PrintfArg::Unsigned(u64::from(number))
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
        .map_err(|e| e.error)
}

fn authorize(
    context: &mut Context<'_, '_, '_>,
    action: i32,
    detail1: Option<&[u8]>,
    detail2: Option<&[u8]>,
    db: Option<&[u8]>,
) -> DbResult<bool> {
    let decision = auth_check(context, action, detail1, detail2, db)?;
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CreateTableKind {
    Ordinary,
    View,
    Virtual,
}

impl CreateTableKind {
    fn schema_type(self) -> &'static [u8] {
        match self {
            Self::Ordinary | Self::Virtual => b"table",
            Self::View => b"view",
        }
    }
}

pub(crate) struct TableName<'sql> {
    pub first: Token<'sql>,
    pub second: Option<Token<'sql>>,
    pub temporary: bool,
    pub if_not_exists: bool,
    pub kind: CreateTableKind,
}

#[derive(Clone, Copy)]
struct CreateRegisters {
    rowid: Register,
    root: Register,
    create_btree: Option<Pc>,
}

/// One reduction scope's CREATE state; automatic indexes use the same arena ID
/// as resolver bindings and foreign-key children.
pub struct TableDraft<'sql> {
    pub(crate) db: DbId,
    pub(crate) indexes: TableIndexes,
    pub(crate) constraint_name: Option<Token<'sql>>,
    pub(crate) rowid_alias_terms: Option<ExprList>,
    name: Token<'sql>,
    create: Option<CreateRegisters>,
}

impl<'sql> TableDraft<'sql> {
    /// Reuse a table already in the compiler's transient arena without
    /// allocating schema-row registers or emitting CREATE bytecode.
    pub fn for_transient(db: DbId, table: TableId, name: Token<'sql>) -> Self {
        Self {
            db,
            indexes: TableIndexes::new(table),
            constraint_name: None,
            rowid_alias_terms: None,
            name,
            create: None,
        }
    }

    pub fn table_id(&self) -> TableId {
        self.indexes.table
    }
}

fn check_object_name(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: &[u8],
    kind: CreateTableKind,
) -> DbResult<()> {
    let connection = context.connection();
    let writable = connection.flags.contains(ConnectionFlags::WRITE_SCHEMA)
        && !connection.flags.contains(ConnectionFlags::DEFENSIVE);
    if writable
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
        if !row
            .object_type
            .is_some_and(|s| s.eq_ignore_ascii_case(kind.schema_type()))
            || !row.name.is_some_and(|s| s.eq_ignore_ascii_case(name))
            || !row.table_name.is_some_and(|s| s.eq_ignore_ascii_case(name))
        {
            return Err(sql_error(""));
        }
    } else if (!context.is_nested()
        && name
            .get(..7)
            .is_some_and(|s| s.eq_ignore_ascii_case(b"sqlite_")))
        || (connection.flags.contains(ConnectionFlags::DEFENSIVE)
            && context.read_only_shadow_tables()?
            && shadow_table_name(context, name, Some(db))?)
    {
        return Err(error(&[b"object name reserved for internal use: ", name]));
    }
    Ok(())
}

fn find_table_in_schema(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: &[u8],
) -> DbResult<Option<TableId>> {
    let tables = &context.catalog_schema(db)?.schema.tables;
    Ok(tables.find(name).copied().or_else(|| {
        let alias = name.eq_ignore_ascii_case(PREFERRED_SCHEMA_TABLE)
            || (db == DbId::TEMP
                && (name.eq_ignore_ascii_case(PREFERRED_TEMP_SCHEMA_TABLE)
                    || name.eq_ignore_ascii_case(LEGACY_SCHEMA_TABLE)));
        alias
            .then(|| tables.find(schema_table(db)))
            .flatten()
            .copied()
    }))
}

fn table_descriptor(name: Box<[u8]>, schema: SchemaId, kind: TableKind) -> Table {
    Table {
        name,
        columns: Vec::new(),
        indexes: Vec::new(),
        affinities: Vec::new(),
        checks_or_view_column_names: ExprList::default(),
        root: SchemaRoot::Unassigned,
        flags: TableFlags::default(),
        integer_primary_key_column: None,
        non_virtual_columns: 0,
        row_estimate: log_est(1_048_576),
        row_size_estimate: 0,
        key_conflict: ConflictAction::None,
        kind,
        triggers: Vec::new(),
        schema,
        column_hashes: [0; 16],
    }
}

pub(crate) fn start_table<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    spec: TableName<'sql>,
) -> Result<Option<TableDraft<'sql>>, ParseError> {
    let result = start_table_inner(context, spec);
    if !matches!(result, Ok(Some(_))) {
        context.with_parse(|parse| {
            parse.check_schema = true;
            Ok(())
        })?;
    }
    result
}

fn start_table_inner<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    spec: TableName<'sql>,
) -> Result<Option<TableDraft<'sql>>, ParseError> {
    let init = context.connection().schema_load;
    let loading = init.busy != SchemaLoadState::Idle;
    let imposter = init.imposter_table;
    let loading_db = init.db.unwrap_or(DbId::MAIN);
    let catalog_itself = loading && init.new_root_page == 1;
    let (mut db, token, name) = if catalog_itself {
        (
            loading_db,
            spec.first,
            copy_bytes(schema_table(loading_db))?,
        )
    } else {
        let (db, token) = if let Some(second) = spec.second.filter(|t| !t.bytes.is_empty()) {
            if loading {
                return Err(sql_error("corrupt database").into());
            }
            let qualifier = name_from_token(spec.first)?;
            let Some(db) = find_database(context, &qualifier)? else {
                return super::token_error(
                    context,
                    spec.first,
                    error(&[b"unknown database ", spec.first.bytes]),
                );
            };
            if spec.temporary && !OMIT_TEMPDB && db != DbId::TEMP {
                return Err(sql_error("temporary table name must be unqualified").into());
            }
            (db, second)
        } else {
            (loading_db, spec.first)
        };
        (db, token, name_from_token(token)?)
    };
    if !catalog_itself {
        if spec.temporary && !OMIT_TEMPDB {
            db = DbId::TEMP;
        }
        context.read_schema()?;
    }
    context.tail().name_token = Some(token);
    let schema = context.catalog_schema(db)?.id;
    check_object_name(context, db, &name, spec.kind)?;

    let db_name = database_name(context, db)?;
    let temp_auth = spec.temporary || loading_db == DbId::TEMP;
    let insert_into = schema_table(if temp_auth { DbId::TEMP } else { DbId::MAIN });
    let action = match (spec.kind, temp_auth) {
        (CreateTableKind::Ordinary, false) => SQLITE_CREATE_TABLE,
        (CreateTableKind::Ordinary, true) => SQLITE_CREATE_TEMP_TABLE,
        (CreateTableKind::View, false) => SQLITE_CREATE_VIEW,
        (CreateTableKind::View, true) => SQLITE_CREATE_TEMP_VIEW,
        (CreateTableKind::Virtual, _) => 0,
    };
    if !authorize(
        context,
        SQLITE_INSERT,
        Some(insert_into),
        None,
        Some(&db_name),
    )? || (spec.kind != CreateTableKind::Virtual
        && !authorize(context, action, Some(&name), None, Some(&db_name))?)
    {
        return Ok(None);
    }

    let mode = context.tail().mode;
    if !mode.is_special() {
        let existing = find_table_in_schema(context, db, &name)?;
        if let Some(existing) = existing {
            if !spec.if_not_exists {
                let kind = if context.catalog_table(db, existing)?.is_view() {
                    b"view".as_slice()
                } else {
                    b"table"
                };
                return super::token_error(
                    context,
                    token,
                    error(&[kind, b" ", token.bytes, b" already exists"]),
                );
            }
            if loading {
                return Err(sql_error("").into());
            }
            code_verify_schema(context, db)?;
            let register = context.alloc_registers(ONE)?;
            let shared = context.catalog_schema(DbId::MAIN)?.shared_cache;
            context.with_vdbe(|vdbe| {
                vdbe.code().uses_btree(DbId::MAIN, shared);
                Ok(())
            })?;
            op(
                context,
                Opcode::JournalMode,
                [
                    Database(DbId::MAIN),
                    Reg(register),
                    Int(i32::from(PAGER_JOURNALMODE_QUERY)),
                ],
            )?;
            return Ok(None);
        }
        if context
            .catalog_schema(db)?
            .schema
            .indexes
            .find(&name)
            .is_some()
        {
            return Err(error(&[b"there is already an index named ", &name]).into());
        }
    }

    let kind = match spec.kind {
        CreateTableKind::Ordinary => TableKind::Ordinary {
            add_column_offset: 0,
            foreign_keys: Vec::new(),
            defaults: ExprList::default(),
        },
        CreateTableKind::View => TableKind::View {
            select: Box::default(),
        },
        CreateTableKind::Virtual => TableKind::Virtual {
            arguments: Vec::new(),
        },
    };
    let mut table = table_descriptor(name, schema, kind);
    if loading {
        table.flags.insert(imposter.table_flags());
    }
    let id = context.store_transient_table(table)?;
    if mode.in_rename_object() {
        context
            .tail()
            .rename_tokens
            .map(RenameTarget::TableName(id), token)?;
    }
    let mut draft = TableDraft::for_transient(db, id, token);
    if !loading && !mode.is_special() {
        draft.create = Some(reserve_schema_row(context, db, spec.kind)?);
    }
    Ok(Some(draft))
}

fn find_database(context: &Context<'_, '_, '_>, name: &[u8]) -> DbResult<Option<DbId>> {
    find_database_in(context.connection().databases, name)
}

fn find_database_in(databases: &[core::sqliteint::Db], name: &[u8]) -> DbResult<Option<DbId>> {
    for (n, entry) in databases.iter().enumerate().rev() {
        let db = db_id(n)?;
        if names_db(db, name, &entry.schema_name) {
            return Ok(Some(db));
        }
    }
    Ok(None)
}

fn reserve_schema_row(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    kind: CreateTableKind,
) -> DbResult<CreateRegisters> {
    begin_write_operation(context, true, db)?;
    if kind == CreateTableKind::Virtual {
        op(context, Opcode::VBegin, [ZERO; 3])?;
    }
    let rowid = context.alloc_registers(NonZeroU32::new(3).expect("nonzero register count"))?;
    let root = register_at(rowid, 1)?;
    let scratch = register_at(rowid, 2)?;
    let shared = context.catalog_schema(db)?.shared_cache;
    let connection = context.connection();
    let encoding = connection.encoding as i32;
    let format = if connection
        .flags
        .contains(ConnectionFlags::LEGACY_FILE_FORMAT)
    {
        1
    } else {
        i32::from(SQLITE_MAX_FILE_FORMAT)
    };
    context.with_vdbe(|vdbe| {
        vdbe.code().uses_btree(db, shared);
        Ok(())
    })?;
    let initialize_done = label(context)?;
    op(
        context,
        Opcode::ReadCookie,
        [Database(db), Reg(scratch), Int(BTREE_FILE_FORMAT as i32)],
    )?;
    op(
        context,
        Opcode::If,
        [Reg(scratch), Jump(initialize_done), ZERO],
    )?;
    op(
        context,
        Opcode::SetCookie,
        [Database(db), Int(BTREE_FILE_FORMAT as i32), Int(format)],
    )?;
    op(
        context,
        Opcode::SetCookie,
        [Database(db), Int(BTREE_TEXT_ENCODING as i32), Int(encoding)],
    )?;
    context.resolve_label(initialize_done)?;

    let create_btree = if kind == CreateTableKind::Ordinary {
        Some(op(
            context,
            Opcode::CreateBtree,
            [Database(db), Reg(root), Int(i32::from(BTREE_INTKEY))],
        )?)
    } else {
        op(context, Opcode::Integer, [ZERO, Reg(root), ZERO])?;
        None
    };
    let schema_cursor = Cursor(CursorId(0));
    open_schema_table(context, db)?;
    op(context, Opcode::NewRowid, [schema_cursor, Reg(rowid), ZERO])?;
    emit(
        context,
        Opcode::Blob,
        [Int(6), Reg(scratch), ZERO],
        P4::Bytes(Arc::from([6, 0, 0, 0, 0, 0])),
        0,
    )?;
    emit(
        context,
        Opcode::Insert,
        [schema_cursor, Reg(scratch), Reg(rowid)],
        P4::None,
        u16::from(OPFLAG_APPEND),
    )?;
    op(context, Opcode::Close, [schema_cursor, ZERO, ZERO])?;
    Ok(CreateRegisters {
        rowid,
        root,
        create_btree,
    })
}

pub(crate) fn affinity_type(declared: &[u8]) -> (Affinity, u8) {
    let mut word = 0u32;
    let mut affinity = Affinity::Numeric;
    let mut length_from = None;
    let declared = declared.split(|&b| b == 0).next().unwrap_or_default();
    for (i, &b) in declared.iter().enumerate() {
        word = (word << 8) | u32::from(b.to_ascii_lowercase());
        match word.to_be_bytes() {
            [b'c', b'h', b'a', b'r'] => {
                affinity = Affinity::Text;
                length_from = Some(i + 1);
            }
            [b'c', b'l', b'o', b'b'] | [b't', b'e', b'x', b't'] => affinity = Affinity::Text,
            [b'b', b'l', b'o', b'b'] if matches!(affinity, Affinity::Numeric | Affinity::Real) => {
                affinity = Affinity::Blob;
                if declared.get(i + 1) == Some(&b'(') {
                    length_from = Some(i + 1);
                }
            }
            [b'r', b'e', b'a', b'l'] | [b'f', b'l', b'o', b'a'] | [b'd', b'o', b'u', b'b']
                if affinity == Affinity::Numeric =>
            {
                affinity = Affinity::Real
            }
            [_, b'i', b'n', b't'] => {
                affinity = Affinity::Integer;
                break;
            }
            _ => {}
        }
    }
    let width = if matches!(affinity, Affinity::Blob | Affinity::Text) {
        if let Some(offset) = length_from {
            let tail = &declared[offset..];
            tail.iter()
                .position(u8::is_ascii_digit)
                .and_then(|i| get_int32(&tail[i..]))
                .unwrap_or(0)
        } else {
            16
        }
    } else {
        0
    };
    (affinity, (width / 4 + 1).min(255) as u8)
}

fn strip_generated_always(ty: &mut Token<'_>) {
    if ty.bytes.len() < 16 || !ty.bytes[ty.bytes.len() - 6..].eq_ignore_ascii_case(b"always") {
        return;
    }
    let mut offset = 0;
    let (mut prev, mut last) = (0, 0);
    let (mut third_end, mut prev_end, mut last_end) = (0, 0, 0);
    while offset < ty.bytes.len() {
        let (token, len) = sqlite3_get_token(&ty.bytes[offset..]);
        if len == 0 {
            break;
        }
        offset += len;
        if !matches!(token.code(), TK_SPACE | TK_COMMENT) {
            (prev, last) = (last, token.code());
            (third_end, prev_end, last_end) = (prev_end, last_end, offset);
        }
    }
    if prev == TK_GENERATED && last == TK_ALWAYS {
        ty.bytes = &ty.bytes[..third_end];
    }
}

fn new_column(
    table: &Table,
    mut name: Token<'_>,
    mut ty: Token<'_>,
    mode: ParseMode,
    limit: i32,
) -> DbResult<Column> {
    if table.columns.len() >= limit.max(0) as usize {
        return Err(error(&[b"too many columns on ", &table.name]));
    }
    if !mode.in_rename_object() {
        dequote_token(&mut name);
    }
    let name = name_from_token(name)?;
    if column_index(table, &name).is_some() {
        return Err(error(&[b"duplicate column name: ", &name]));
    }
    strip_generated_always(&mut ty);
    if ty.bytes.len() >= 3 {
        dequote_token(&mut ty);
    }
    let standard_type = [
        ColumnType::Any,
        ColumnType::Blob,
        ColumnType::Int,
        ColumnType::Integer,
        ColumnType::Real,
        ColumnType::Text,
    ]
    .into_iter()
    .find(|kind| {
        kind.standard_name()
            .is_some_and(|name| name.eq_ignore_ascii_case(ty.bytes))
    })
    .unwrap_or(ColumnType::Custom);
    let mut flags = ColumnFlags::default();
    let (declared_type, affinity, size_estimate) =
        if let Some(aff) = standard_type.standard_affinity() {
            (
                None,
                aff,
                if matches!(aff, Affinity::Blob | Affinity::Text) {
                    5
                } else {
                    1
                },
            )
        } else if ty.bytes.is_empty() {
            (None, Affinity::Blob, 1)
        } else {
            let name = name_from_token(ty)?;
            let (aff, est) = affinity_type(&name);
            flags.insert(ColumnFlags::HAS_TYPE);
            (Some(name), aff, est)
        };
    Ok(Column {
        name_hash: str_i_hash(Some(&name)),
        name,
        declared_type,
        standard_type,
        collation: None,
        affinity,
        not_null: ConflictAction::None,
        size_estimate,
        default_index: None,
        flags,
    })
}

pub(crate) fn add_column<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    draft: Option<&mut TableDraft<'sql>>,
    name: Token<'sql>,
    ty: Token<'sql>,
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    let id = draft.table_id();
    let mode = context.tail().mode;
    let limit = context.connection().limits[COLUMN_LIMIT];
    let column = new_column(context.transient_table(id)?, name, ty, mode, limit)?;
    let table = context.transient_table_mut(id)?;
    let i =
        u16::try_from(table.columns.len()).map_err(|_| internal("table column index overflow"))?;
    let count = table
        .non_virtual_columns
        .checked_add(1)
        .ok_or_else(|| internal("table column count overflow"))?;
    table.columns.try_reserve(1)?;
    if let Ok(i) = u8::try_from(i) {
        let bucket = usize::from(column.name_hash) % table.column_hashes.len();
        table.column_hashes[bucket] = i;
    }
    table.columns.push(column);
    table.non_virtual_columns = count;
    if mode.in_rename_object() {
        context.tail().rename_tokens.map(
            RenameTarget::ColumnName {
                table: id,
                column: i,
            },
            name,
        )?;
    }
    draft.constraint_name = None;
    Ok(())
}

pub(crate) fn add_not_null(
    context: &mut Context<'_, '_, '_>,
    draft: Option<&mut TableDraft<'_>>,
    conflict: ConflictAction,
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    let table = context.transient_table_mut(draft.table_id())?;
    let Some(i) = table.columns.len().checked_sub(1) else {
        return Ok(());
    };
    let column = &mut table.columns[i];
    column.not_null = conflict;
    table.flags.insert(TableFlags::HAS_NOT_NULL);
    if column.flags.contains(ColumnFlags::UNIQUE) {
        let term = IndexedColumn::Column(i as u16);
        for index in &mut draft.indexes.indexes {
            if index.key_columns == 1 && index.columns.first() == Some(&term) {
                index.unique_not_null = true;
            }
        }
    }
    Ok(())
}

fn last_column(table: &Table) -> DbResult<&Column> {
    table
        .columns
        .last()
        .ok_or_else(|| internal("column constraint without a column"))
}

fn count_columns(n: usize) -> DbResult<u16> {
    u16::try_from(n).map_err(|_| DbError::new(ResultCode::TOOBIG, "too many columns"))
}

pub(crate) fn add_default_value(
    context: &mut Context<'_, '_, '_>,
    draft: Option<&TableDraft<'_>>,
    copy: &mut AstCopy<'_>,
    mut value: Expr,
    span: &[u8],
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    let load = context.connection().schema_load;
    let schema_mode = if load.db == Some(DbId::TEMP) {
        SchemaLoadState::Idle
    } else {
        load.busy
    };
    let id = draft.table_id();
    let table = context.transient_table(id)?;
    let column = last_column(table)?;
    if !expr_is_constant_or_function(&mut value, schema_mode)? {
        return Err(error(&[
            b"default value of column [",
            &column.name,
            b"] is not constant",
        ]));
    }
    if column.flags.intersects(ColumnFlags::GENERATED) {
        return Err(sql_error("cannot use DEFAULT on a generated column"));
    }
    let col = table.columns.len() - 1;
    let mut wrapper = expr(ExprOp::Token(TK_SPAN), Some(span_trim(span)))?;
    wrapper.flags.insert(ExprFlags::SKIP);
    expr_attach_subtrees(&mut wrapper, Some(value), None);
    let stored = copy.expr_dup(&wrapper, true)?;
    column_set_expr(context.transient_table_mut(id)?, col, stored)?;
    authorize_default_functions(context, &wrapper)
}

pub(crate) fn string_to_id(expression: &mut Expr) {
    let expression = if expression.op == ExprOp::Token(TK_COLLATE) {
        let Some(left) = expression.left.as_deref_mut() else {
            return;
        };
        left
    } else {
        expression
    };
    if expression.op == ExprOp::Token(TK_STRING) {
        expression.op = ExprOp::Token(TK_ID);
    }
}

fn make_column_part_of_primary_key(column: &mut Column) -> DbResult<()> {
    column.flags.insert(ColumnFlags::PRIMARY_KEY);
    if column.flags.intersects(ColumnFlags::GENERATED) {
        return Err(sql_error(
            "generated columns cannot be part of the PRIMARY KEY",
        ));
    }
    Ok(())
}

fn primary_key_spec(
    terms: ExprList,
    conflict: ConflictAction,
    sort: SortFlags,
) -> CreateIndexSpec<'static> {
    CreateIndexSpec {
        first: None,
        second: None,
        source: None,
        columns: terms,
        conflict,
        start: None,
        predicate: None,
        sort,
        if_not_exists: false,
        kind: IndexKind::PrimaryKey,
    }
}

pub(crate) fn add_primary_key(
    context: &mut Context<'_, '_, '_>,
    services: &mut (impl CompileActions + ResolverServices + ExprEmitServices),
    draft: Option<&mut TableDraft<'_>>,
    terms: Option<ExprList>,
    conflict: ConflictAction,
    autoincrement: bool,
    sort: SortFlags,
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    let id = draft.table_id();
    let table = context.transient_table_mut(id)?;
    if table.flags.contains(TableFlags::HAS_PRIMARY_KEY) {
        return Err(error(&[
            b"table \"",
            &table.name,
            b"\" has more than one primary key",
        ]));
    }
    table.flags.insert(TableFlags::HAS_PRIMARY_KEY);
    let (terms, single, primary_order) = if let Some(mut terms) = terms {
        let mut single = None;
        let count = terms.0.len();
        for item in &mut terms.0 {
            let mut bare = &mut item.expr;
            while bare.flags.contains(ExprFlags::SKIP) {
                bare = bare
                    .left
                    .as_deref_mut()
                    .ok_or_else(|| internal("missing PRIMARY KEY operand"))?;
            }
            string_to_id(bare);
            if let (ExprOp::Token(TK_ID), ExprLiteral::Token(name)) = (bare.op, &bare.literal) {
                if let Some(i) = column_index(table, name) {
                    make_column_part_of_primary_key(&mut table.columns[usize::from(i)])?;
                    if count == 1 {
                        single = Some(i);
                    }
                }
            }
        }
        let order = terms
            .0
            .first()
            .map_or_else(SortFlags::default, |item| item.sort_flags);
        (terms, single, order)
    } else {
        let i = table
            .columns
            .len()
            .checked_sub(1)
            .ok_or_else(|| internal("primary key has no column"))?;
        make_column_part_of_primary_key(&mut table.columns[i])?;
        (ExprList::default(), Some(i as u16), SortFlags::default())
    };
    if let Some(i) = single.filter(|&i| {
        table.columns[usize::from(i)].standard_type == ColumnType::Integer
            && !sort.contains(SortFlags::DESC)
    }) {
        table.integer_primary_key_column = Some(i);
        table.key_conflict = conflict;
        if autoincrement {
            table.flags.insert(TableFlags::AUTOINCREMENT);
        }
        context.tail().primary_key_order = primary_order;
        has_explicit_nulls(&terms)?;
        if context.tail().mode.in_rename_object() && !terms.0.is_empty() {
            draft.rowid_alias_terms = Some(terms);
        }
    } else if autoincrement {
        return Err(sql_error(
            "AUTOINCREMENT is only allowed on an INTEGER PRIMARY KEY",
        ));
    } else {
        create_index(
            context,
            services,
            primary_key_spec(terms, conflict, sort),
            Some(&mut draft.indexes),
        )
        .map_err(|error| error.error)?;
    }
    Ok(())
}

pub(crate) fn add_check_constraint(
    context: &mut Context<'_, '_, '_>,
    draft: Option<&TableDraft<'_>>,
    check: Expr,
    inner_span: &[u8],
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    if context.tail().mode.in_declare_vtab() {
        return Ok(());
    }
    let view = context.connection();
    let db = view.schema_load.db.unwrap_or(DbId::MAIN);
    if view
        .databases
        .get(db.index())
        .is_some_and(|entry| entry.btree.is_some())
        && context.edit_parse(|_, host| host.database_is_read_only(db))?
    {
        return Ok(());
    }
    let name = name_from_token(draft.constraint_name.unwrap_or(Token {
        bytes: span_trim(inner_span),
        offset: 0,
    }))?;
    let table = context.transient_table_mut(draft.table_id())?;
    let list = &mut table.checks_or_view_column_names;
    expr_list_append(list, check)?;
    let item = list.0.last_mut().expect("check just appended");
    item.name = Some(name);
    item.name_kind = ExprNameKind::Name;
    Ok(())
}

pub(crate) fn add_collate_type(
    context: &mut Context<'_, '_, '_>,
    draft: Option<&mut TableDraft<'_>>,
    token: Token<'_>,
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    if context.tail().mode.in_rename_object() {
        return Ok(());
    }
    let collation = name_from_token(token)?;
    let loading = context.connection().schema_load.busy;
    context.with_collations(|parse, host| {
        match host.locate_coll_seq(parse, &collation, loading)? {
            CollationLookup::Callable(_) => Ok(()),
            CollationLookup::Unresolved { .. } if loading != SchemaLoadState::Idle => Ok(()),
            _ => Err(error_parts(
                ResultCode::ERROR_MISSING_COLLSEQ,
                &[b"no such collation sequence: ", &collation],
            )),
        }
    })?;
    context.validate_planning_catalog()?;
    let table = context.transient_table_mut(draft.table_id())?;
    let i = table
        .columns
        .len()
        .checked_sub(1)
        .ok_or_else(|| internal("COLLATE without a column"))?;
    for index in &mut draft.indexes.indexes {
        if index.key_columns == 1 && index.columns.first() == Some(&IndexedColumn::Column(i as u16))
        {
            index.collations[0] = KeyCollation::Named(copy_bytes(&collation)?);
        }
    }
    column_set_coll(&mut table.columns[i], collation);
    Ok(())
}

pub(crate) fn add_generated(
    context: &mut Context<'_, '_, '_>,
    draft: Option<&TableDraft<'_>>,
    mut value: Expr,
    kind: Option<Token<'_>>,
) -> DbResult<()> {
    let Some(draft) = draft else { return Ok(()) };
    if context.tail().mode.in_declare_vtab() {
        return Err(sql_error("virtual tables cannot use computed columns"));
    }
    let table = context.transient_table_mut(draft.table_id())?;
    let column = last_column(table)?;
    let virtual_column = kind.is_none_or(|t| t.bytes.eq_ignore_ascii_case(b"virtual"));
    if column.default_index.is_some()
        || (!virtual_column && !kind.is_some_and(|t| t.bytes.eq_ignore_ascii_case(b"stored")))
    {
        return Err(error(&[
            b"error in generated column \"",
            &column.name,
            b"\"",
        ]));
    }
    let affinity = column.affinity;
    let i = table.columns.len() - 1;
    if virtual_column {
        table.non_virtual_columns = table
            .non_virtual_columns
            .checked_sub(1)
            .ok_or_else(|| internal("generated column storage count underflow"))?;
        table.columns[i].flags.insert(ColumnFlags::VIRTUAL);
        table.flags.insert(TableFlags::HAS_VIRTUAL);
    } else {
        table.columns[i].flags.insert(ColumnFlags::STORED);
        table.flags.insert(TableFlags::HAS_STORED);
    }
    if table.columns[i].flags.contains(ColumnFlags::PRIMARY_KEY) {
        make_column_part_of_primary_key(&mut table.columns[i])?;
    }
    if value.op == ExprOp::Token(TK_ID) {
        let max_height = context.connection().limits[3];
        value = context.with_diagnostics(|parse, host| {
            crate::expr::ast_affinity::p_expr(
                parse,
                ExprOp::Token(TK_UPLUS),
                Some(value),
                None,
                max_height,
                host,
            )
        })?;
    }
    if value.raise_action().is_none() {
        value.affinity = affinity;
    }
    column_set_expr(context.transient_table_mut(draft.table_id())?, i, value)
}

pub(crate) fn add_returning(
    context: &mut Context<'_, '_, '_>,
    expressions: ExprList,
) -> DbResult<()> {
    if context.tail().new_trigger.is_some() {
        return Err(sql_error("cannot use RETURNING in a trigger"));
    }
    let temp = context.catalog_schema(DbId::TEMP)?.id;
    context.with_parse(|parse| {
        if parse.returning.is_some() {
            return Err(internal("duplicate RETURNING state"));
        }
        parse.returning = Some(Returning {
            expressions,
            // Until trigger_list binds the DML target, zero timing denotes a
            // pending operation. The synthetic trigger never enters the catalog.
            trigger: Trigger {
                name: Box::from(&b"sqlite_returning"[..]),
                table: Box::default(),
                op: TriggerOp::Insert,
                timing: TriggerTiming::default(),
                returning: true,
                next_select_id: 0,
                when: None,
                columns: None,
                schema: temp,
                table_schema: temp,
                steps: Vec::new(),
            },
            cursor: None,
            first_register: None,
        });
        Ok(())
    })
}

pub(crate) fn change_cookie(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<()> {
    let cookie = context.catalog_schema(db)?.schema.cookie.wrapping_add(1);
    op(
        context,
        Opcode::SetCookie,
        [Database(db), Int(BTREE_SCHEMA_VERSION as i32), Int(cookie)],
    )?;
    Ok(())
}

fn ident_length(name: &[u8]) -> DbResult<usize> {
    name.len()
        .checked_add(name.iter().filter(|&&b| b == b'"').count())
        .and_then(|len| len.checked_add(2))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "identifier is too long"))
}

fn ident_put(out: &mut Vec<u8>, name: &[u8]) {
    let plain = name.first().is_some_and(|b| !b.is_ascii_digit())
        && name.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        && sqlite3_keyword_code(name).code() == TK_ID;
    if plain {
        out.extend_from_slice(name);
    } else {
        out.push(b'"');
        for &byte in name {
            out.push(byte);
            if byte == b'"' {
                out.push(byte);
            }
        }
        out.push(b'"');
    }
}

fn create_table_stmt(table: &Table) -> DbResult<Vec<u8>> {
    fn too_big() -> DbError {
        DbError::new(ResultCode::TOOBIG, "CREATE TABLE statement is too long")
    }
    let measured = table
        .columns
        .iter()
        .try_fold(ident_length(&table.name)?, |len, column| {
            len.checked_add(ident_length(&column.name)?)
                .and_then(|len| len.checked_add(5))
                .ok_or_else(too_big)
        })?;
    let mut sql = Vec::new();
    sql.try_reserve_exact(
        table
            .columns
            .len()
            .checked_mul(6)
            .and_then(|len| len.checked_add(35))
            .and_then(|len| len.checked_add(measured))
            .ok_or_else(too_big)?,
    )?;
    let multiline = measured >= 50;
    sql.extend_from_slice(b"CREATE TABLE ");
    ident_put(&mut sql, &table.name);
    sql.push(b'(');
    for (i, column) in table.columns.iter().enumerate() {
        if i != 0 {
            sql.push(b',');
        }
        if multiline {
            sql.extend_from_slice(b"\n  ");
        }
        ident_put(&mut sql, &column.name);
        sql.extend_from_slice(match column.affinity {
            Affinity::Blob => b"",
            Affinity::Text => b" TEXT",
            Affinity::Numeric | Affinity::FlexNum => b" NUM",
            Affinity::Integer => b" INT",
            Affinity::Real => b" REAL",
            _ => return Err(internal("invalid CREATE TABLE AS affinity")),
        });
    }
    if multiline {
        sql.push(b'\n');
    }
    sql.push(b')');
    Ok(sql)
}

fn truncate_index(index: &mut Index, width: usize) {
    index.columns.truncate(width);
    index.collations.truncate(width);
    index.sort_orders.truncate(width);
    index.affinities.truncate(width);
    index.row_estimates.truncate(width + 1);
}

fn resize_index_object(index: &mut Index, width: usize) -> DbResult<()> {
    let old = index.columns.len();
    if old >= width {
        return Ok(());
    }
    if width > SQLITE_MAX_COLUMN as usize * 2 {
        return Err(DbError::new(ResultCode::TOOBIG, "too many index columns"));
    }
    index.columns.try_reserve_exact(width - old)?;
    index
        .collations
        .try_reserve_exact(width.saturating_sub(index.collations.len()))?;
    index
        .sort_orders
        .try_reserve_exact(width.saturating_sub(index.sort_orders.len()))?;
    index
        .affinities
        .try_reserve_exact(width.saturating_sub(index.affinities.len()))?;
    index
        .row_estimates
        .try_reserve_exact((width + 1).saturating_sub(index.row_estimates.len()))?;
    index.columns.resize(width, IndexedColumn::Column(0));
    index
        .collations
        .resize_with(width, || KeyCollation::IntrinsicBinary);
    index.sort_orders.resize(width, SortFlags::default());
    index.affinities.resize(width, Affinity::None);
    index.row_estimates.resize(width + 1, 0);
    index.resized = true;
    Ok(())
}

fn collation_name(collation: &KeyCollation) -> &[u8] {
    match collation {
        KeyCollation::IntrinsicBinary => b"BINARY",
        KeyCollation::Named(name) => name,
    }
}

pub(crate) fn index_bloomable(index: &Index, count: usize) -> bool {
    index.collations.get(..count).is_some_and(|collations| {
        collations
            .iter()
            .all(|c| collation_name(c).eq_ignore_ascii_case(b"BINARY"))
    })
}

fn estimate_table_width(table: &mut Table) {
    let size = table
        .columns
        .iter()
        .map(|column| u64::from(column.size_estimate))
        .sum::<u64>()
        + u64::from(table.integer_primary_key_column.is_none());
    table.row_size_estimate = log_est(size * 4);
}

fn estimate_index_width(table: &Table, index: &mut Index) -> DbResult<()> {
    let size = index.columns.iter().try_fold(0u64, |size, &column| {
        let estimate = match column {
            IndexedColumn::Column(i) => {
                table
                    .columns
                    .get(usize::from(i))
                    .ok_or_else(|| internal("index column out of range"))?
                    .size_estimate
            }
            _ => 1,
        };
        Ok::<_, DbError>(size + u64::from(estimate))
    })?;
    index.row_size_estimate = log_est(size * 4);
    Ok(())
}

fn has_column(columns: &[IndexedColumn], column: u16) -> bool {
    columns.contains(&IndexedColumn::Column(column))
}

fn is_dup_column(index: &Index, key_count: usize, primary: &Index, term: usize) -> bool {
    let column = primary.columns[term];
    let collation = collation_name(&primary.collations[term]);
    index.columns[..key_count]
        .iter()
        .zip(&index.collations)
        .any(|(&c, coll)| c == column && collation_name(coll).eq_ignore_ascii_case(collation))
}

fn recompute_columns_not_indexed(table: &Table, index: &mut Index) {
    index.not_indexed_columns = !0;
    for &column in &index.columns {
        if let IndexedColumn::Column(i) = column {
            if u32::from(i) < BMS - 1
                && !table.columns[usize::from(i)]
                    .flags
                    .contains(ColumnFlags::VIRTUAL)
            {
                index.not_indexed_columns &= !(1 << i);
            }
        }
    }
}

fn index_affinity(affinity: Affinity) -> Affinity {
    match affinity {
        Affinity::None => Affinity::Blob,
        Affinity::Integer | Affinity::Real | Affinity::FlexNum | Affinity::Defer => {
            Affinity::Numeric
        }
        affinity => affinity,
    }
}

fn enforce_primary_key_not_null(table: &mut Table, except: Option<u16>) -> bool {
    let mut changed = false;
    for (i, column) in table.columns.iter_mut().enumerate() {
        if column.flags.contains(ColumnFlags::PRIMARY_KEY)
            && except != Some(i as u16)
            && column.not_null == ConflictAction::None
        {
            column.not_null = ConflictAction::Abort;
            changed = true;
        }
    }
    changed
}

fn strict_table(table: &mut Table) -> DbResult<()> {
    table.flags.insert(TableFlags::STRICT);
    for column in &mut table.columns {
        if column.standard_type == ColumnType::Custom {
            let err = match &column.declared_type {
                Some(ty) => error(&[
                    b"unknown datatype for ",
                    &table.name,
                    b".",
                    &column.name,
                    b": \"",
                    ty,
                    b"\"",
                ]),
                None => error(&[b"missing datatype for ", &table.name, b".", &column.name]),
            };
            return Err(err);
        }
        if column.standard_type == ColumnType::Any {
            column.affinity = Affinity::Blob;
        }
    }
    if enforce_primary_key_not_null(table, table.integer_primary_key_column) {
        table.flags.insert(TableFlags::HAS_NOT_NULL);
    }
    Ok(())
}

fn without_rowid_indexes(table: &Table, indexes: &mut [Index], imposter: bool) -> DbResult<()> {
    let primary_position = indexes
        .iter()
        .position(Index::is_primary_key)
        .ok_or_else(|| internal("WITHOUT ROWID table has no primary index"))?;
    let (before, tail) = indexes.split_at_mut(primary_position);
    let (primary, after) = tail.split_first_mut().expect("located primary index");
    let mut key_count = 0;
    for i in 0..usize::from(primary.key_columns) {
        if !is_dup_column(primary, key_count, primary, i) {
            primary.columns.swap(key_count, i);
            primary.collations.swap(key_count, i);
            primary.sort_orders.swap(key_count, i);
            primary.affinities.swap(key_count, i);
            key_count += 1;
        }
    }
    primary.key_columns = count_columns(key_count)?;
    truncate_index(primary, key_count);
    primary.covering = true;
    primary.unique_not_null |= !imposter;
    primary.root = table.root;

    for secondary in before.iter_mut().chain(after) {
        let keys = usize::from(secondary.key_columns);
        let extra = (0..key_count)
            .filter(|&i| !is_dup_column(secondary, keys, primary, i))
            .count();
        let width = keys + extra;
        resize_index_object(secondary, width)?;
        truncate_index(secondary, width);
        let mut slot = keys;
        for i in 0..key_count {
            if !is_dup_column(secondary, keys, primary, i) {
                secondary.columns[slot] = primary.columns[i];
                secondary.collations[slot] = match &primary.collations[i] {
                    KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
                    KeyCollation::Named(name) => KeyCollation::Named(copy_bytes(name)?),
                };
                secondary.affinities[slot] = primary.affinities[i];
                // Preserve the historical ascending secondary-index tail.
                secondary.sort_orders[slot] = SortFlags::default();
                secondary.ascending_key_bug |= primary.sort_orders[i].contains(SortFlags::DESC);
                slot += 1;
            }
        }
    }

    let surplus = table
        .columns
        .iter()
        .enumerate()
        .filter(|&(i, column)| {
            !column.flags.contains(ColumnFlags::VIRTUAL) && !has_column(&primary.columns, i as u16)
        })
        .count();
    resize_index_object(primary, key_count + surplus)?;
    let mut slot = key_count;
    for (i, column) in table.columns.iter().enumerate() {
        if !column.flags.contains(ColumnFlags::VIRTUAL)
            && !has_column(&primary.columns[..key_count], i as u16)
        {
            primary.columns[slot] = IndexedColumn::Column(i as u16);
            primary.affinities[slot] = index_affinity(column.affinity);
            primary.collations[slot] = match &column.collation {
                Some(name) => KeyCollation::Named(copy_bytes(name)?),
                None => KeyCollation::IntrinsicBinary,
            };
            slot += 1;
        }
    }
    recompute_columns_not_indexed(table, primary);
    Ok(())
}

fn convert_to_without_rowid_table(
    context: &mut Context<'_, '_, '_>,
    services: &mut (impl CompileActions + ResolverServices + ExprEmitServices),
    draft: &mut TableDraft<'_>,
) -> DbResult<()> {
    let imposter = context.connection().schema_load.imposter_table != ImposterMode::Off;
    let id = draft.table_id();
    let table = context.transient_table_mut(id)?;
    if !imposter {
        enforce_primary_key_not_null(table, None);
        table.flags.insert(TableFlags::HAS_NOT_NULL);
    }
    if table.is_virtual() {
        return Ok(());
    }
    if let Some(column) = table.integer_primary_key_column.take() {
        let conflict = table.key_conflict;
        let mut key = expr(
            ExprOp::Token(TK_ID),
            Some(&table.columns[usize::from(column)].name),
        )?;
        if let Some(alias) = draft.rowid_alias_terms.take() {
            let mut original = &alias.0[0].expr;
            while original.flags.contains(ExprFlags::SKIP) {
                original = original
                    .left
                    .as_deref()
                    .ok_or_else(|| internal("missing PRIMARY KEY operand"))?;
            }
            // Transfer the identifier's rename identity to the synthesized key.
            key.origin = original.origin;
        }
        let mut terms = ExprList::default();
        expr_list_append(&mut terms, key)?;
        terms.0[0].sort_flags = context.tail().primary_key_order;
        if let Err(error) = create_index(
            context,
            services,
            primary_key_spec(terms, conflict, SortFlags::default()),
            Some(&mut draft.indexes),
        ) {
            context
                .transient_table_mut(id)?
                .flags
                .remove(TableFlags::WITHOUT_ROWID);
            return Err(error.error);
        }
    }
    if let Some(create) = draft.create.and_then(|registers| registers.create_btree) {
        context.with_vdbe(|vdbe| vdbe.code().change_p3(create, Int(i32::from(BTREE_BLOBKEY))))?;
        if let Some(SchemaRoot::CreateInstruction(skip)) = draft
            .indexes
            .indexes
            .iter()
            .find(|index| index.is_primary_key())
            .map(|index| index.root)
        {
            context.with_vdbe(|vdbe| vdbe.code().change_opcode(skip, Opcode::Goto))?;
        }
    }
    without_rowid_indexes(
        context.transient_table(id)?,
        &mut draft.indexes.indexes,
        imposter,
    )
}

fn shadow_suffix<'a>(table: &Table, name: &'a [u8]) -> Option<&'a [u8]> {
    let n = table.name.len();
    if table.is_virtual()
        && name
            .get(..n)
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case(&table.name))
    {
        name.get(n..)?.strip_prefix(b"_")
    } else {
        None
    }
}

pub(crate) fn is_shadow_table_of(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    virtual_table: TableId,
    name: &[u8],
) -> DbResult<bool> {
    let Some(suffix) = shadow_suffix(context.catalog_table(db, virtual_table)?, name) else {
        return Ok(false);
    };
    context.validate_planning_catalog()?;
    let yes = context.edit_parse(|_, host| host.vtab_shadow_name(db, virtual_table, suffix))?;
    context.validate_planning_catalog()?;
    Ok(yes)
}

pub(crate) fn shadow_table_name(
    context: &mut Context<'_, '_, '_>,
    name: &[u8],
    in_db: Option<DbId>,
) -> DbResult<bool> {
    let Some(underscore) = name.iter().rposition(|&b| b == b'_') else {
        return Ok(false);
    };
    let base = &name[..underscore];
    let count = context.connection().databases.len();
    for i in 0..count {
        let db = db_id(i)?;
        if in_db.is_some_and(|scope| scope != db) {
            continue;
        }
        let table = find_table_in_schema(context, db, base)?;
        if let Some(table) = table {
            if is_shadow_table_of(context, db, table, name)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Run under the owning catalog's schema admission. `matches` is the module's
/// version-checked xShadowName port (or false when the module has no callback).
pub fn mark_all_shadow_tables_of<'a>(
    virtual_table: &Table,
    tables: impl IntoIterator<Item = &'a mut Table>,
    mut matches: impl FnMut(&[u8]) -> DbResult<bool>,
) -> DbResult<()> {
    for table in tables {
        if let Some(suffix) = unmarked_shadow_suffix(virtual_table, table) {
            if matches(suffix)? {
                table.flags.insert(TableFlags::SHADOW);
            }
        }
    }
    Ok(())
}

fn unmarked_shadow_suffix<'a>(virtual_table: &Table, table: &'a Table) -> Option<&'a [u8]> {
    if table.schema == virtual_table.schema
        && table.is_ordinary()
        && !table.flags.contains(TableFlags::SHADOW)
    {
        shadow_suffix(virtual_table, &table.name)
    } else {
        None
    }
}

fn publish_virtual_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: Table,
) -> DbResult<()> {
    let TableKind::Virtual { arguments } = &table.kind else {
        return Err(internal("virtual table draft has the wrong kind"));
    };
    let module = arguments
        .first()
        .ok_or_else(|| internal("virtual table draft has no module"))?;
    context.catalog_schema(db)?;
    // Keep only owned suffixes and stable IDs across xShadowName callbacks.
    let candidates = context.edit_parse(|_, host| {
        let mut candidates = Vec::new();
        for entry in host.schema(db)?.schema.tables.iter() {
            let candidate = entry.data;
            if let Some(suffix) = unmarked_shadow_suffix(&table, host.table(candidate)?) {
                candidates.try_reserve(1)?;
                candidates.push((candidate, copy_bytes(suffix)?));
            }
        }
        Ok(candidates)
    })?;
    let mut shadows = Vec::new();
    for (candidate, suffix) in candidates {
        let matches =
            context.edit_parse(|_, host| host.vtab_module_shadow_name(module, &suffix))?;
        context.validate_planning_catalog()?;
        if matches {
            shadows.try_reserve(1)?;
            shadows.push(candidate);
        }
    }
    context.install_schema_virtual_table(db, table, &shadows)
}

fn resolve_table_expressions(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ResolverServices,
    id: TableId,
    loading: bool,
) -> DbResult<bool> {
    let table = context.transient_table_mut(id)?;
    if !table.is_ordinary() {
        return Ok(false);
    }
    let mut sanitized = false;
    let mut checks = std::mem::take(&mut table.checks_or_view_column_names);
    let mut scopes = ResolverScopes::default();
    let mut resolver = Resolver::new(services, &mut scopes);
    if !checks.0.is_empty() {
        match resolver.resolve_self_reference(
            context,
            Some(id),
            NameFlags::IS_CHECK,
            None,
            Some(&mut checks),
        ) {
            Ok(()) => context.transient_table_mut(id)?.checks_or_view_column_names = checks,
            Err(error) if loading && error.code == ResultCode::ERROR => {
                record_error(context, error)?;
                sanitized = true;
            }
            Err(error) => return Err(error),
        }
    }
    let table = context.transient_table(id)?;
    if !table.flags.intersects(TableFlags::HAS_GENERATED) {
        return Ok(sanitized);
    }
    let mut ordinary = 0;
    for i in 0..table.columns.len() {
        let table = context.transient_table_mut(id)?;
        let column = &table.columns[i];
        if !column.flags.intersects(ColumnFlags::GENERATED) {
            ordinary += 1;
            continue;
        }
        let slot = column
            .default_index
            .ok_or_else(|| internal("generated column has no expression"))?;
        let TableKind::Ordinary { defaults, .. } = &mut table.kind else {
            return Err(internal("computed column on a non-ordinary table"));
        };
        let stored = &mut defaults
            .0
            .get_mut(usize::from(slot.get()) - 1)
            .ok_or_else(|| internal("generated column expression out of range"))?
            .expr;
        let mut expr = std::mem::replace(stored, Expr::new(ExprOp::Token(TK_NULL), stored.origin));
        match resolver.resolve_self_reference(
            context,
            Some(id),
            NameFlags::GEN_COL,
            Some(&mut expr),
            None,
        ) {
            Ok(()) => column_set_expr(context.transient_table_mut(id)?, i, expr)?,
            Err(error) if loading && error.code == ResultCode::ERROR => {
                record_error(context, error)?;
                sanitized = true;
            }
            Err(error) => return Err(error),
        }
    }
    if ordinary == 0 {
        return Err(sql_error("must have at least one non-generated column"));
    }
    Ok(sanitized)
}

pub(crate) enum TableEnd<'sql, 'select> {
    Definition {
        sql: &'sql [u8],
        constraint_start: Option<Token<'sql>>,
        close: Token<'sql>,
        last: Token<'sql>,
        options: TableFlags,
    },
    View {
        sql: &'sql [u8],
        end: usize,
    },
    AsSelect(&'select mut Select),
}

fn token_end(token: Token<'_>) -> DbResult<usize> {
    token
        .offset
        .checked_add(if token.bytes.starts_with(b";") {
            0
        } else {
            token.bytes.len()
        })
        .ok_or_else(|| internal("invalid CREATE statement token end"))
}

fn stored_table_sql(
    name: Token<'_>,
    sql: &[u8],
    end: usize,
    view: bool,
) -> DbResult<FormattedString> {
    let sql = sql
        .get(name.offset..end)
        .ok_or_else(|| internal("invalid CREATE statement span"))?;
    format_sql(
        if view {
            b"CREATE VIEW %s"
        } else {
            b"CREATE TABLE %s"
        },
        &[text(sql)],
    )
}

pub(crate) fn end_table<S>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    draft: &mut TableDraft<'_>,
    end: TableEnd<'_, '_>,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<Option<TableId>>
where
    S: CompileActions
        + ResolverServices
        + ExprEmitServices
        + SelectEmitServices
        + SelectOutputTypes,
{
    let id = draft.table_id();
    let db = draft.db;
    let (loading, page) = {
        let load = context.connection().schema_load;
        (load.busy != SchemaLoadState::Idle, load.new_root_page)
    };
    let as_select = matches!(&end, TableEnd::AsSelect(_));
    if as_select && context.tail().mode.in_declare_vtab() {
        return Err(sql_error("virtual-table declarations require explicit columns"));
    }
    if !as_select {
        let name = copy_bytes(&context.transient_table(id)?.name)?;
        if shadow_table_name(context, &name, Some(db))? {
            context
                .transient_table_mut(id)?
                .flags
                .insert(TableFlags::SHADOW);
        }
    }
    let table = context.transient_table_mut(id)?;
    if loading {
        if as_select || (!table.is_ordinary() && page != 0) {
            return Err(sql_error(""));
        }
        table.root = SchemaRoot::Page(page);
        if page == 1 {
            table.flags.insert(TableFlags::READONLY);
        }
    }
    if let TableEnd::Definition { options, .. } = &end {
        if options.contains(TableFlags::STRICT) {
            strict_table(table)?;
        }
        if options.contains(TableFlags::WITHOUT_ROWID) {
            if table.flags.contains(TableFlags::AUTOINCREMENT) {
                return Err(sql_error(
                    "AUTOINCREMENT not allowed on WITHOUT ROWID tables",
                ));
            }
            if !table.flags.contains(TableFlags::HAS_PRIMARY_KEY) {
                return Err(error(&[b"PRIMARY KEY missing on table ", &table.name]));
            }
            table
                .flags
                .insert(TableFlags::WITHOUT_ROWID.union(TableFlags::NO_VISIBLE_ROWID));
            convert_to_without_rowid_table(context, &mut lowerer.0, draft)?;
        }
    }
    let sanitized = resolve_table_expressions(context, &mut lowerer.0, id, loading)?;
    let table = context.transient_table_mut(id)?;
    estimate_table_width(table);
    for index in &mut draft.indexes.indexes {
        for (i, column) in index.columns.iter().enumerate() {
            if let IndexedColumn::Column(n) = column {
                index.affinities[i] = index_affinity(table.columns[usize::from(*n)].affinity);
            }
        }
        estimate_index_width(table, index)?;
    }
    if let TableEnd::Definition {
        constraint_start,
        close,
        ..
    } = &end
    {
        if let TableKind::Ordinary {
            add_column_offset, ..
        } = &mut table.kind
        {
            let boundary = constraint_start.unwrap_or(*close);
            *add_column_offset = boundary
                .offset
                .checked_sub(draft.name.offset)
                .and_then(|offset| offset.checked_add(b"CREATE TABLE ".len()))
                .ok_or_else(|| internal("invalid column-definition boundary"))?;
        }
    }

    if context.tail().mode.in_declare_vtab() {
        let primary_key = draft.indexes.indexes.pop();
        if !draft.indexes.indexes.is_empty()
            || primary_key
                .as_ref()
                .is_some_and(|index| !index.is_primary_key())
        {
            return Err(internal("unexpected indexes in virtual-table declaration"));
        }
        let table = context.take_transient_table(id)?;
        let tail = context.tail();
        tail.new_table = Some(table);
        tail.new_index = primary_key;
        return Ok(None);
    }
    if loading {
        let table = context.take_transient_table(id)?;
        let indexes = std::mem::take(&mut draft.indexes.indexes);
        return if sanitized {
            context.install_sanitized_schema_table(db, id, table, indexes)
        } else {
            context.install_schema_table_with_indexes(db, id, table, indexes)
        }
        .map(Some);
    }
    let Some(create) = draft.create else {
        if as_select {
            return Err(sql_error(""));
        }
        context.capture_rename_table(draft)?;
        return Ok(Some(id));
    };
    op(context, Opcode::Close, [ZERO; 3])?;
    let db_name = database_name(context, db)?;
    match end {
        TableEnd::AsSelect(select) => {
            populate_table_from_select(
                context,
                lowerer,
                db,
                id,
                create.root,
                select,
                random_suffix,
            )?;
            let sql = create_table_stmt(context.transient_table(id)?)?;
            write_table_schema(context, &mut lowerer.0, draft, create, &db_name, &sql)?;
        }
        TableEnd::Definition {
            sql,
            close,
            last,
            options,
            ..
        } => {
            let end = token_end(if options.0 == 0 { close } else { last })?;
            let sql = stored_table_sql(draft.name, sql, end, false)?;
            write_table_schema(
                context,
                &mut lowerer.0,
                draft,
                create,
                &db_name,
                sql.as_ref(),
            )?;
        }
        TableEnd::View { sql, end } => {
            let sql = stored_table_sql(draft.name, sql, end, true)?;
            write_table_schema(
                context,
                &mut lowerer.0,
                draft,
                create,
                &db_name,
                sql.as_ref(),
            )?;
        }
    }
    Ok(None)
}

fn select_table<S: SelectPrepServices + SelectOutputTypes>(
    context: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
    affinity: Affinity,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<Table> {
    let mut nesting = context.subquery_nesting_depth();
    context.with_subquery_nesting(|context| {
        result_set_of_select(
            context,
            services,
            select,
            affinity,
            &mut nesting,
            |context, services, select, _| {
                select_prep(
                    context,
                    services,
                    select,
                    &mut ResolverScopes::default(),
                    None,
                )
            },
            random_suffix,
        )
    })
}

fn populate_table_from_select<S: SelectEmitServices + SelectOutputTypes>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    db: DbId,
    id: TableId,
    root: Register,
    select: &mut Select,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<()> {
    let cursor = Cursor(context.alloc_cursors(ONE)?);
    let yield_reg = context.alloc_registers(NonZeroU32::new(3).expect("nonzero register count"))?;
    let record = register_at(yield_reg, 1)?;
    let rowid = register_at(yield_reg, 2)?;
    may_abort(context)?;
    emit(
        context,
        Opcode::OpenWrite,
        [cursor, Reg(root), Database(db)],
        P4::None,
        u16::from(OPFLAG_P2ISREG),
    )?;
    let after_coroutine = label(context)?;
    let init = op(
        context,
        Opcode::InitCoroutine,
        [Reg(yield_reg), Jump(after_coroutine), ZERO],
    )?;
    context.with_vdbe(|vdbe| {
        let entry = vdbe.code().next_pc();
        vdbe.code().change_p3(init, Address(entry))
    })?;

    let result = select_table(
        context,
        &mut lowerer.0,
        select,
        Affinity::Blob,
        random_suffix,
    )?;
    let table = context.transient_table_mut(id)?;
    table.non_virtual_columns = count_columns(result.columns.len())?;
    table.columns = result.columns;
    let affinities = sqlite3_table_affinity_str(&table.columns)?;
    let mut dest = select_dest_init(SelectDestKind::Coroutine, Reg(yield_reg).as_i32()?);
    let emission = sqlite3_select(context, lowerer, select, &mut dest)?;
    context.with_vdbe(|vdbe| vdbe.end_coroutine(yield_reg))?;
    context.resolve_label(after_coroutine)?;
    if emission != SelectEmission::Ignored {
        let first = dest
            .first_register
            .ok_or_else(|| internal("SELECT coroutine did not set its result registers"))?;
        let count =
            i32::try_from(dest.registers).map_err(|_| internal("invalid SELECT result width"))?;
        let finished = label(context)?;
        let next = op(
            context,
            Opcode::Yield,
            [Reg(yield_reg), Jump(finished), ZERO],
        )?;
        let affinity = if affinities.is_empty() {
            P4::None
        } else {
            P4::Affinities(Arc::from(affinities))
        };
        emit(
            context,
            Opcode::MakeRecord,
            [Reg(first), Int(count), Reg(record)],
            affinity,
            0,
        )?;
        op(context, Opcode::NewRowid, [cursor, Reg(rowid), ZERO])?;
        op(context, Opcode::Insert, [cursor, Reg(record), Reg(rowid)])?;
        op(context, Opcode::Goto, [ZERO, Address(next), ZERO])?;
        context.resolve_label(finished)?;
    }
    op(context, Opcode::Close, [cursor, ZERO, ZERO])?;
    Ok(())
}

fn write_table_schema(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    draft: &TableDraft<'_>,
    create: CreateRegisters,
    db_name: &[u8],
    sql: &[u8],
) -> DbResult<()> {
    let db = draft.db;
    let table = context.transient_table(draft.table_id())?;
    let name = copy_bytes(&table.name)?;
    let typ = if table.is_view() {
        b"view".as_slice()
    } else {
        b"table"
    };
    let flags = table.flags;
    nested(context, actions,
        b"UPDATE %Q.sqlite_master SET type='%s', name=%Q, tbl_name=%Q, rootpage=#%u, sql=%Q WHERE rowid=#%u",
        &[text(db_name), text(typ), text(&name), text(&name), unsigned(create.root.0), text(sql), unsigned(create.rowid.0)],
    )?;
    change_cookie(context, db)?;
    if flags.contains(TableFlags::AUTOINCREMENT)
        && context.catalog_schema(db)?.schema.sequence_table.is_none()
    {
        nested(
            context,
            actions,
            b"CREATE TABLE %Q.sqlite_sequence(name,seq)",
            &[text(db_name)],
        )?;
    }
    let filter = format_sql(b"tbl_name='%q' AND type!='trigger'", &[text(&name)])?;
    let count = context.connection().databases.len();
    let mut attached = Vec::new();
    attached.try_reserve_exact(count)?;
    for n in 0..count {
        let db = db_id(n)?;
        attached.push((db, context.catalog_schema(db)?.shared_cache));
    }
    context.with_vdbe(|vdbe| {
        vdbe.add_parse_schema(db, Some(Arc::from(filter.as_ref())), 0, attached)
    })?;
    if flags.intersects(TableFlags::HAS_GENERATED) {
        let query = format_sql(b"SELECT*FROM\"%w\".\"%w\"", &[text(db_name), text(&name)])?;
        emit(
            context,
            Opcode::SqlExec,
            [Int(1), ZERO, ZERO],
            P4::Bytes(Arc::from(query.as_ref())),
            0,
        )?;
    }
    Ok(())
}

pub(crate) fn begin_virtual_table<'sql>(
    ctx: &mut Context<'_, 'sql, '_>,
    name: TableName<'sql>,
    module: Token<'sql>,
) -> Result<Option<TableDraft<'sql>>, ParseError> {
    let Some(draft) = start_table(ctx, name)? else { return Ok(None) };
    let module = name_from_token(module)?;
    let id = draft.table_id();
    let table = ctx.transient_table(id)?;
    let name = copy_bytes(&table.name)?;
    let database = database_name(ctx, draft.db)?;
    for argument in [copy_bytes(&module)?, copy_bytes(&database)?, copy_bytes(&name)?] {
        append_virtual_table_argument(ctx, id, argument)?;
    }
    const SQLITE_CREATE_VTABLE: i32 = 29;
    authorize(ctx, SQLITE_CREATE_VTABLE, Some(&name), Some(&module), Some(&database))?;
    parse_status(ctx)?;
    Ok(Some(draft))
}

pub(crate) fn append_virtual_table_argument(
    ctx: &mut Context<'_, '_, '_>,
    id: TableId,
    argument: Box<[u8]>,
) -> DbResult<()> {
    let limit = ctx.connection().limits[COLUMN_LIMIT].max(0) as usize;
    let table = ctx.transient_table_mut(id)?;
    let TableKind::Virtual { arguments } = &mut table.kind else {
        return Err(internal("virtual table draft has the wrong kind"));
    };
    let limit_error = (arguments.len().saturating_add(3) >= limit)
        .then(|| error(&[b"too many columns on ", &table.name]));
    arguments.try_reserve(1)?;
    arguments.push(argument);
    if let Some(error) = limit_error {
        record_error(ctx, error)?;
    }
    Ok(())
}

pub(crate) fn finish_virtual_table(
    ctx: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    draft: TableDraft<'_>,
    sql: &[u8],
    last: Token<'_>,
) -> DbResult<()> {
    let db = draft.db;
    let id = draft.table_id();
    parse_status(ctx)?;
    if ctx.tail().mode.in_rename_object() {
        let mut draft = draft;
        return ctx.capture_rename_table(&mut draft);
    }
    if ctx.connection().schema_load.busy != SchemaLoadState::Idle {
        let table = ctx.take_transient_table(id)?;
        return publish_virtual_table(ctx, db, table);
    }
    let create = draft.create.ok_or_else(|| internal("missing virtual table schema row"))?;
    let name = copy_bytes(&ctx.transient_table(id)?.name)?;
    let database = database_name(ctx, db)?;
    let body = sql.get(draft.name.offset..token_end(last)?)
        .ok_or_else(|| internal("invalid CREATE VIRTUAL TABLE span"))?;
    let stored = format_sql(b"CREATE VIRTUAL TABLE %s", &[text(body)])?;
    may_abort(ctx)?;
    nested(ctx, actions,
        b"UPDATE %Q.sqlite_master SET type='table', name=%Q, tbl_name=%Q, rootpage=0, sql=%Q WHERE rowid=#%u",
        &[text(&database), text(&name), text(&name), text(stored.as_ref()), unsigned(create.rowid.0)],
    )?;
    change_cookie(ctx, db)?;
    op(ctx, Opcode::Expire, [ZERO; 3])?;
    let filter = format_sql(b"name=%Q AND sql=%Q", &[text(&name), text(stored.as_ref())])?;
    let count = ctx.connection().databases.len();
    let mut attached = Vec::new();
    attached.try_reserve_exact(count)?;
    for slot in 0..count {
        let db = db_id(slot)?;
        attached.push((db, ctx.catalog_schema(db)?.shared_cache));
    }
    let register = ctx.alloc_registers(ONE)?;
    ctx.with_vdbe(|vdbe| {
        vdbe.add_parse_schema(db, Some(Arc::from(filter.as_ref())), 0, attached)?;
        vdbe.code().emit_op4(Opcode::String8, 0, Reg(register).as_i32()?, 0, P4::Bytes(Arc::from(name)))?;
        vdbe.code().emit(vm::Instruction {
            p1: Database(db), p2: Reg(register), ..vm::Instruction::new(Opcode::VCreate, 0, 0, 0)
        })?;
        Ok(())
    })
}

struct SchemaFixer<'a> {
    db: DbId,
    schema: SchemaId,
    databases: &'a [core::sqliteint::Db],
    kind: &'static [u8],
    name: Token<'a>,
    loading: bool,
    error: Option<SchemaFixError>,
}

enum SchemaFixError {
    CrossDatabase(DbError),
    Other(DbError),
}

impl SchemaFixError {
    fn into_error(self) -> DbError {
        match self {
            Self::CrossDatabase(error) | Self::Other(error) => error,
        }
    }
}

fn fix_schema_expr(walker: &mut Walker<'_, '_, SchemaFixer<'_>>, expr: &mut Expr) -> WalkControl {
    if walker.context.db != DbId::TEMP {
        expr.flags.insert(ExprFlags::FROM_DDL);
    }
    if expr.op == ExprOp::Token(TK_VARIABLE) {
        if !walker.context.loading {
            walker.context.error = Some(SchemaFixError::Other(error(&[
                walker.context.kind,
                b" cannot use variables",
            ])));
            return WalkControl::Abort;
        }
        expr.op = ExprOp::Token(TK_NULL);
    }
    WalkControl::Continue
}

fn fix_schema_select(walker: &mut Walker<'_, '_, SchemaFixer<'_>>, select: &mut Select) -> WalkControl {
    for source in &mut select.source.0 {
        let fix = &mut walker.context;
        if fix.db != DbId::TEMP && !matches!(source.binding, SourceBinding::Subquery(_)) {
            if let SourceBinding::Database(name) = &source.binding {
                match find_database_in(fix.databases, name) {
                    Ok(Some(db)) if db == fix.db => {}
                    result => {
                        fix.error = Some(match result {
                            Err(error) => SchemaFixError::Other(error),
                            Ok(_) => SchemaFixError::CrossDatabase(error(&[
                                fix.kind,
                                b" ",
                                fix.name.bytes,
                                b" cannot reference objects in database ",
                                name,
                            ])),
                        });
                        return WalkControl::Abort;
                    }
                }
                source.not_cte = true;
                source.had_schema = true;
            }
            source.binding = SourceBinding::FixedSchema(fix.schema);
            source.from_ddl = true;
        }
        if let OnOrUsing::On(expr) = &mut source.on_or_using {
            if walk_expr(walker, Some(expr)) == WalkControl::Abort {
                return WalkControl::Abort;
            }
        }
    }
    if let Some(with) = &mut select.with {
        for cte in &mut with.ctes {
            if walk_select(walker, Some(&mut cte.query)) == WalkControl::Abort {
                return WalkControl::Abort;
            }
        }
    }
    WalkControl::Continue
}

fn with_schema_fixer(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    schema: SchemaId,
    kind: &'static [u8],
    name: Token<'_>,
    fix: impl FnOnce(&mut Walker<'_, '_, SchemaFixer<'_>>) -> WalkControl,
) -> Result<(), SchemaFixError> {
    let failure = context
        .edit_parse(|parse, host| {
            let connection = host.connection();
            let mut walker = Walker {
                parse,
                expr_callback: Some(fix_schema_expr),
                select_callback: Some(fix_schema_select),
                select_exit: None,
                depth: 0,
                code: 0,
                flags: 0,
                context: SchemaFixer {
                    db,
                    schema,
                    kind,
                    databases: connection.databases,
                    name,
                    loading: connection.schema_load.busy != SchemaLoadState::Idle,
                    error: None,
                },
            };
            set_window_defn_exit(&mut walker, None);
            match (fix(&mut walker), walker.context.error) {
                (WalkControl::Abort, None) => {
                    Err(internal("schema fixation aborted without an error"))
                }
                (_, failure) => Ok(failure),
            }
        })
        .map_err(SchemaFixError::Other)?;
    failure.map_or(Ok(()), Err)
}

pub(crate) fn fix_trigger_sources(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: Token<'_>,
    sources: &mut SrcList,
) -> DbResult<()> {
    let schema = context.catalog_schema(db)?.id;
    let mut query = Select { source: std::mem::take(sources), ..Select::default() };
    let result = with_schema_fixer(context, db, schema, b"trigger", name, |walker| {
        walk_select(walker, Some(&mut query))
    });
    *sources = query.source;
    result.map_err(SchemaFixError::into_error)
}

pub(crate) fn fix_trigger_body(context: &mut Context<'_, '_, '_>, db: DbId, trigger: &mut Trigger) -> DbResult<()> {
    use WalkControl::Abort;
    let name = Token { bytes: &trigger.name, offset: 0 };
    with_schema_fixer(context, db, trigger.schema, b"trigger", name, |walker| {
        for step in &mut trigger.steps {
            match &mut step.kind {
                TriggerStepKind::Select(query) => {
                    if walk_select(walker, Some(query)) == Abort { return Abort; }
                }
                TriggerStepKind::Insert { values, .. } => {
                    if walk_select(walker, Some(values)) == Abort { return Abort; }
                }
                TriggerStepKind::Update { set, predicate } => {
                    if walk_expr(walker, predicate.as_mut()) == Abort || walk_expr_list(walker, set) == Abort {
                        return Abort;
                    }
                }
                TriggerStepKind::Delete { predicate } => {
                    if walk_expr(walker, predicate.as_mut()) == Abort { return Abort; }
                }
                TriggerStepKind::Returning(list) => {
                    if walk_expr_list(walker, list) == Abort { return Abort; }
                }
            }
            let mut query = Select { source: std::mem::take(&mut step.source), ..Select::default() };
            let fixed = walk_select(walker, Some(&mut query));
            step.source = query.source;
            if fixed == Abort {
                return Abort;
            }
            if let TriggerStepKind::Insert { upsert, .. } = &mut step.kind {
                for clause in upsert {
                    if clause.target.as_mut().is_some_and(|target| walk_expr_list(walker, target) == Abort)
                        || walk_expr(walker, clause.target_where.as_mut()) == Abort
                        || clause.set.as_mut().is_some_and(|set| walk_expr_list(walker, set) == Abort)
                        || walk_expr(walker, clause.predicate.as_mut()) == Abort
                    {
                        return Abort;
                    }
                }
            }
        }
        walk_expr(walker, trigger.when.as_mut())
    })
    .map_err(SchemaFixError::into_error)
}

pub(crate) struct ViewDefinition<'sql> {
    pub name: TableName<'sql>,
    pub sql: &'sql [u8],
    pub last: Token<'sql>,
    pub column_names: ExprList,
    pub select: Select,
}

pub(crate) fn create_view<'sql, S>(
    context: &mut Context<'_, 'sql, '_>,
    lowerer: &mut WhereLowerer<S>,
    definition: ViewDefinition<'sql>,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> Result<Option<TableId>, ParseError>
where
    S: CompileActions
        + TriggerCodeServices
        + ExprEmitServices
        + SelectEmitServices
        + SelectOutputTypes,
{
    if context.tail().variables > 0 {
        return Err(sql_error("parameters are not allowed in views").into());
    }
    let ViewDefinition {
        mut name,
        sql,
        last,
        column_names,
        mut select,
    } = definition;
    name.kind = CreateTableKind::View;
    let Some(mut draft) = start_table(context, name)? else {
        return Ok(None);
    };
    let id = draft.table_id();
    let schema = context.transient_table(id)?.schema;
    let token = draft.name;
    match with_schema_fixer(context, draft.db, schema, b"view", token, |walker| {
        walk_select(walker, Some(&mut select))
    }) {
        Err(SchemaFixError::CrossDatabase(error)) => return super::token_error(context, token, error),
        Err(SchemaFixError::Other(error)) => return Err(error.into()),
        Ok(()) => {}
    }
    select.flags.insert(SelectFlags::VIEW);
    let rename = context.tail().mode.in_rename_object();
    let (select, column_names) = if rename {
        let columns = lowerer
            .0
            .with_ast_copy(|copy| copy.expr_list_dup(&column_names, true))?;
        (select, columns)
    } else {
        lowerer.0.with_ast_copy(|copy| {
            Ok((
                copy.select_dup(&select, true)?,
                copy.expr_list_dup(&column_names, true)?,
            ))
        })?
    };
    let table = context.transient_table_mut(id)?;
    table.kind = TableKind::View {
        select: Box::new(select),
    };
    table.checks_or_view_column_names = column_names;
    if !VIEW_CAN_HAVE_ROWID {
        table.flags.insert(TableFlags::NO_VISIBLE_ROWID);
    }
    let end = sql
        .get(..token_end(last)?)
        .ok_or_else(|| internal("invalid CREATE VIEW span"))?;
    let end = end
        .iter()
        .rposition(|&byte| !is_space(byte))
        .map_or(0, |i| i + 1);
    end_table(
        context,
        lowerer,
        &mut draft,
        TableEnd::View { sql, end },
        random_suffix,
    )
    .map_err(ParseError::from)
}

/// Shared by the SELECT backend's recursive view-column derivations.
#[derive(Clone, Default)]
pub(crate) struct ViewColumns(Rc<RefCell<Vec<(DbId, TableId)>>>);

pub(crate) fn view_get_column_names<S>(
    context: &mut Context<'_, '_, '_>,
    services: &mut S,
    db: DbId,
    table: TableId,
    active: &ViewColumns,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<()>
where
    S: TriggerCodeServices + SelectOutputTypes,
{
    let descriptor = context.catalog_table(db, table)?;
    if descriptor.is_virtual() {
        context.connect_vtab(db, table)?;
        return context.validate_planning_catalog();
    }
    if !descriptor.columns.is_empty() {
        return Ok(());
    }
    let TableKind::View { select } = &descriptor.kind else {
        return Err(internal("column derivation requires a view"));
    };
    if active.0.borrow().contains(&(db, table)) {
        return Err(error(&[
            b"view ",
            &descriptor.name,
            b" is circularly defined",
        ]));
    }
    let (select, names) = services.with_ast_copy(|copy| {
        Ok((
            copy.select_dup(select, false)?,
            copy.expr_list_dup(&descriptor.checks_or_view_column_names, false)?,
        ))
    })?;
    {
        let mut stack = active.0.borrow_mut();
        stack.try_reserve(1)?;
        stack.push((db, table));
    }
    let result = derive_view_columns(context, services, select, &names, random_suffix);
    let popped = active.0.borrow_mut().pop();
    debug_assert_eq!(popped, Some((db, table)));
    let (columns, flags) = result?;
    context.cache_view_columns(db, table, columns, flags)
}

fn derive_view_columns<S: SelectPrepServices + SelectOutputTypes>(
    context: &mut Context<'_, '_, '_>,
    services: &mut S,
    mut select: Select,
    names: &ExprList,
    mut random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<(Vec<Column>, TableFlags)> {
    let mode = std::mem::replace(&mut context.tail().mode, ParseMode::Normal);
    let saved = context.with_parse(|parse| {
        let saved = (parse.cursors, parse.next_select_id, parse.disable_lookaside);
        parse.disable_lookaside = parse
            .disable_lookaside
            .checked_add(1)
            .ok_or_else(|| internal("lookaside disable depth overflow"))?;
        Ok(saved)
    });
    let result = saved.and_then(|(cursors, select_id, lookaside)| {
        let result = (|| {
            src_list_assign_cursors(context, &mut select.source)?;
            let mut table = context.with_authorizer_suspended(|context| {
                select_table(
                    context,
                    services,
                    &mut select,
                    Affinity::None,
                    &mut random_suffix,
                )
            })?;
            if !names.0.is_empty() {
                let result_count = table.columns.len();
                table.flags = TableFlags::default();
                table.columns = columns_from_expr_list(context, services, names, random_suffix)?;
                if table.columns.len() == result_count {
                    subquery_column_types(context, services, &mut table, &select, Affinity::None)?;
                }
            }
            let propagated = TableFlags(table.flags.0 & u32::from(ColumnFlags::NO_INSERT.0));
            Ok((table.columns, propagated))
        })();
        context.with_parse(|parse| {
            parse.cursors = cursors;
            parse.next_select_id = select_id;
            parse.disable_lookaside = lookaside;
            Ok(())
        })?;
        result
    });
    context.tail().mode = mode;
    result
}

/// Invalidate cached view columns when the catalog owner changes a schema.
pub fn view_reset_all<'a>(
    flags: &mut SchemaFlags,
    tables: impl IntoIterator<Item = &'a mut Table>,
) {
    if !flags.contains(SchemaFlags::UNRESET_VIEWS) {
        return;
    }
    for table in tables {
        if table.is_view() {
            table.columns = Vec::new();
            table.non_virtual_columns = 0;
            table.column_hashes.fill(0);
        }
    }
    flags.remove(SchemaFlags::UNRESET_VIEWS);
}

/// The VM's owning catalog supplies every table and index in the affected schema.
pub fn root_page_moved<'a>(
    tables: impl IntoIterator<Item = &'a mut Table>,
    indexes: impl IntoIterator<Item = &'a mut Index>,
    from: u32,
    to: u32,
) {
    for root in tables
        .into_iter()
        .map(|table| &mut table.root)
        .chain(indexes.into_iter().map(|index| &mut index.root))
    {
        if *root == SchemaRoot::Page(from) {
            *root = SchemaRoot::Page(to);
        }
    }
}

pub(crate) fn destroy_root_page(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    page: u32,
) -> DbResult<()> {
    if page < 2 {
        return Err(sql_error("corrupt schema"));
    }
    let name = database_name(context, db)?;
    let register = context.with_parse(get_temp_reg)?;
    let result = (|| {
        op(
            context,
            Opcode::Destroy,
            [Int(page as i32), Reg(register), Database(db)],
        )?;
        may_abort(context)?;
        nested(
            context,
            actions,
            b"UPDATE %Q.sqlite_master SET rootpage=%u WHERE #%u AND rootpage=#%u",
            &[
                text(&name),
                unsigned(page),
                unsigned(register.0),
                unsigned(register.0),
            ],
        )
    })();
    context.with_parse(|parse| {
        release_temp_reg(parse, register);
        Ok(())
    })?;
    result
}

pub(crate) fn destroy_table(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    table: &crate::whereint::PlanningTable,
) -> DbResult<()> {
    let mut pages = Vec::new();
    pages.try_reserve_exact(table.indexes.len().saturating_add(1))?;
    push_page(&mut pages, table.root)?;
    for &index in &table.indexes {
        push_page(&mut pages, context.catalog_index(db, index)?.root)?;
    }
    // Auto-vacuum may relocate the last root into the one being destroyed.
    pages.sort_unstable_by(|a, b| b.cmp(a));
    pages.dedup();
    for page in pages {
        destroy_root_page(context, actions, db, page)?;
    }
    Ok(())
}

fn push_page(pages: &mut Vec<u32>, root: SchemaRoot) -> DbResult<()> {
    match root {
        SchemaRoot::Page(0) => Ok(()),
        SchemaRoot::Page(page) => {
            pages.push(page);
            Ok(())
        }
        _ => Err(sql_error("corrupt schema")),
    }
}

pub(crate) fn clear_stat_tables(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    index: bool,
    name: &[u8],
) -> DbResult<()> {
    let database = database_name(context, db)?;
    let field: &[u8] = if index { b"idx" } else { b"tbl" };
    for stat in [
        b"sqlite_stat1",
        b"sqlite_stat2",
        b"sqlite_stat3",
        b"sqlite_stat4",
    ] {
        if context
            .catalog_schema(db)?
            .schema
            .tables
            .find(stat)
            .is_some()
        {
            nested(
                context,
                actions,
                b"DELETE FROM %Q.%s WHERE %s=%Q",
                &[text(&database), text(stat), text(field), text(name)],
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{ExprOrigin, Parse};
    use syntax::parse::part_01::{Minor, ParseError, Reduction, StackEntry};

    use crate::build::indexes::allocate_index_object;
    use crate::delete::tests::{compile, Host, CHILD, INDEX};
    use crate::expr::ast_affinity::expr_int32;

    fn token(bytes: &[u8]) -> Token<'_> {
        Token { bytes, offset: 0 }
    }

    fn ordinary(name: &[u8]) -> Table {
        table_descriptor(
            name.into(),
            SchemaId(0),
            TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: Vec::new(),
                defaults: ExprList::default(),
            },
        )
    }

    fn add(table: &mut Table, name: &[u8], ty: &[u8]) -> DbResult<()> {
        let column = new_column(table, token(name), token(ty), ParseMode::Normal, 128)?;
        table.columns.push(column);
        table.non_virtual_columns += 1;
        Ok(())
    }

    #[test]
    fn affinity_prioritizes_integer_and_retains_width_scan_quirks() {
        for (ty, expected) in [
            (b"BLOBINT CHAR(64)".as_slice(), (Affinity::Integer, 1)),
            (b"FLOATING POINT", (Affinity::Integer, 1)),
            (b"CLOB BLOB(88)", (Affinity::Text, 5)),
            (b"REALBLOB(4000)", (Affinity::Blob, 255)),
            (b"BLOB (44)", (Affinity::Blob, 5)),
            (b"CHAR comment 21 TEXT", (Affinity::Text, 6)),
            (b"VARCHAR", (Affinity::Text, 1)),
            (b"CHAR(2147483648)", (Affinity::Text, 1)),
            (b"DECIMAL(10,2)", (Affinity::Numeric, 1)),
            (b"DOUB", (Affinity::Real, 1)),
        ] {
            assert_eq!(affinity_type(ty), expected, "{ty:?}");
        }
    }

    #[test]
    fn column_tokens_preserve_type_spelling_and_enforce_namespace_and_limit() {
        let mut table = ordinary(b"t");
        add(&mut table, b"\"A\"\"b\"", b"\"INTEGER\"").unwrap();
        add(
            &mut table,
            b"b",
            b"VaRcHaR(19) generated /* comment */ always",
        )
        .unwrap();
        add(&mut table, b"c", b"generated always").unwrap();
        assert_eq!(&*table.columns[0].name, b"A\"b");
        assert_eq!(table.columns[0].standard_type, ColumnType::Integer);
        assert_eq!(
            table.columns[1].declared_type.as_deref(),
            Some(&b"VaRcHaR(19)"[..])
        );
        assert_eq!(table.columns[1].size_estimate, 5);
        assert_eq!(table.columns[2].affinity, Affinity::Blob);
        let duplicate = add(&mut table, b"[a\"B]", b"INT").unwrap_err();
        assert_eq!(duplicate.message_bytes(), b"duplicate column name: a\"B");
        let limit =
            new_column(&table, token(b"d"), token(b"INT"), ParseMode::Normal, 3).unwrap_err();
        assert_eq!(limit.message_bytes(), b"too many columns on t");
    }

    #[test]
    fn strict_types_and_rowid_alias_have_distinct_nullability_rules() {
        let mut table = ordinary(b"t");
        add(&mut table, b"id", b"INTEGER").unwrap();
        add(&mut table, b"k", b"ANY").unwrap();
        table.integer_primary_key_column = Some(0);
        for column in &mut table.columns {
            column.flags.insert(ColumnFlags::PRIMARY_KEY);
        }
        strict_table(&mut table).unwrap();
        assert_eq!(table.columns[0].not_null, ConflictAction::None);
        assert_eq!(table.columns[1].not_null, ConflictAction::Abort);
        assert_eq!(table.columns[1].affinity, Affinity::Blob);
        assert!(table
            .flags
            .contains(TableFlags::STRICT.union(TableFlags::HAS_NOT_NULL)));
        add(&mut table, b"v", b"VARCHAR(20)").unwrap();
        assert_eq!(
            strict_table(&mut table).unwrap_err().message_bytes(),
            b"unknown datatype for t.v: \"VARCHAR(20)\""
        );
    }

    #[test]
    fn generated_and_default_expressions_have_owned_schema_metadata() {
        compile(&mut Host::new(), |context, _| {
            let mut table = ordinary(b"t");
            add(&mut table, b"a", b"INT")?;
            let id = context.store_transient_table(table)?;
            let draft = TableDraft::for_transient(DbId::MAIN, id, token(b"t"));
            let mut retain_cte = |_| unreachable!();
            let mut alloc_window = || unreachable!();
            let mut copy = AstCopy::new(&mut retain_cte, &mut alloc_window);
            let column = expr(ExprOp::Token(TK_ID), Some(b"a"))?;
            let err =
                add_default_value(context, Some(&draft), &mut copy, column, b"a").unwrap_err();
            assert_eq!(
                err.message_bytes(),
                b"default value of column [a] is not constant"
            );
            add_default_value(context, Some(&draft), &mut copy, expr_int32(1)?, b" \t1 \n")?;
            add_default_value(context, Some(&draft), &mut copy, expr_int32(2)?, b"2")?;
            let table = context.transient_table_mut(id)?;
            add(table, b"g", b"TEXT")?;
            let value = expr(ExprOp::Token(TK_ID), Some(b"a"))?;
            add_generated(context, Some(&draft), value, None)?;
            assert_eq!(
                add_default_value(context, Some(&draft), &mut copy, expr_int32(9)?, b"9")
                    .unwrap_err()
                    .message_bytes(),
                b"cannot use DEFAULT on a generated column"
            );
            let table = context.transient_table(id)?;
            assert_eq!(table.non_virtual_columns, 1);
            assert!(table.flags.contains(TableFlags::HAS_VIRTUAL));
            let TableKind::Ordinary { defaults, .. } = &table.kind else {
                panic!("ordinary table")
            };
            assert_eq!(defaults.0.len(), 2);
            let default = &defaults.0[0].expr;
            assert_eq!(default.op, ExprOp::Token(TK_SPAN));
            assert!(matches!(&default.literal, ExprLiteral::Token(sql) if sql.as_ref() == b"2"));
            assert_eq!(defaults.0[1].expr.op, ExprOp::Token(TK_UPLUS));
            assert_eq!(defaults.0[1].expr.affinity, Affinity::Text);
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn without_rowid_rewrites_only_matching_keys_and_skips_virtual_payload() {
        use IndexedColumn::Column as Col;
        let mut table = ordinary(b"t");
        for name in [b"a", b"b", b"c", b"d"] {
            add(&mut table, name, b"TEXT").unwrap();
        }
        table.flags.insert(TableFlags::WITHOUT_ROWID);
        table.columns[3].flags.insert(ColumnFlags::VIRTUAL);
        table.root = SchemaRoot::Page(11);
        let mut primary = allocate_index_object(4).unwrap();
        primary.kind = IndexKind::PrimaryKey;
        primary.key_columns = 3;
        primary.columns = vec![Col(0), Col(0), Col(1), IndexedColumn::Rowid];
        primary.collations[1] = KeyCollation::Named(Box::from(&b"binary"[..]));
        primary.collations[2] = KeyCollation::Named(Box::from(&b"nocase"[..]));
        primary.sort_orders[2] = SortFlags::DESC;
        let mut unique = allocate_index_object(2).unwrap();
        unique.kind = IndexKind::Unique;
        unique.key_columns = 1;
        unique.columns = vec![Col(1), IndexedColumn::Rowid];
        let mut indexes = [unique, primary];
        without_rowid_indexes(&table, &mut indexes, false).unwrap();
        let [unique, primary] = &indexes;
        assert_eq!(primary.columns, [Col(0), Col(1), Col(2)]);
        assert_eq!(primary.key_columns, 2);
        assert_eq!(primary.root, SchemaRoot::Page(11));
        assert_eq!(primary.not_indexed_columns, !7);
        assert!(primary.covering && primary.unique_not_null);
        assert!(index_bloomable(primary, 1));
        assert!(!index_bloomable(primary, 2));
        assert_eq!(unique.columns, [Col(1), Col(0), Col(1)]);
        assert!(unique
            .sort_orders
            .iter()
            .all(|order| *order == SortFlags::default()));
        assert!(unique.ascending_key_bug);
    }

    #[test]
    fn normalized_ctas_sql_uses_byte_quoting_and_conservative_line_breaks() {
        let mut table = ordinary(b"select");
        add(&mut table, b"a_2", b"INT").unwrap();
        add(&mut table, b"\"b\"\"x\"", b"TEXT").unwrap();
        add(&mut table, b"1st", b"").unwrap();
        assert_eq!(
            create_table_stmt(&table).unwrap(),
            b"CREATE TABLE \"select\"(a_2 INT,\"b\"\"x\" TEXT,\"1st\")"
        );
        add(&mut table, b"abcdefghijklmnopqrstuvwxyz", b"REAL").unwrap();
        assert_eq!(create_table_stmt(&table).unwrap(), b"CREATE TABLE \"select\"(\n  a_2 INT,\n  \"b\"\"x\" TEXT,\n  \"1st\",\n  abcdefghijklmnopqrstuvwxyz REAL\n)");
    }

    #[test]
    fn reserves_the_schema_row_and_wraps_the_signed_cookie_before_reparse() {
        let mut host = Host::new();
        host.schema.cookie = i32::MAX;
        let program = compile(&mut host, |context, _| {
            reserve_schema_row(context, DbId::MAIN, CreateTableKind::Ordinary)?;
            change_cookie(context, DbId::MAIN)
        })
        .unwrap();
        let instructions = program.instructions();
        let create = instructions
            .iter()
            .position(|op| op.opcode == Opcode::CreateBtree)
            .unwrap();
        assert_eq!(instructions[create].p3, Int(i32::from(BTREE_INTKEY)));
        assert_eq!(instructions[create + 1].opcode, Opcode::OpenWrite);
        assert_eq!(instructions[create + 2].opcode, Opcode::NewRowid);
        assert!(
            matches!(&instructions[create + 3].p4, P4::Bytes(row) if row.as_ref() == [6, 0, 0, 0, 0, 0])
        );
        assert_eq!(instructions[create + 4].opcode, Opcode::Insert);
        assert_eq!(instructions[create + 6].p3, Int(i32::MIN));
    }

    struct ObserveNested(Vec<Box<[u8]>>);

    impl CompileActions for ObserveNested {
        type Value<'sql> = ();

        fn reduce<'sql>(
            &mut self,
            context: &mut Context<'_, 'sql, '_>,
            _: Reduction<'sql>,
            _: &mut [StackEntry<'sql, ()>],
        ) -> Result<Minor<'sql, ()>, ParseError> {
            assert!(context.is_nested());
            let sql = context.tail().sql_tail;
            if self.0.last().map(Box::as_ref) != Some(sql) {
                self.0.push(copy_bytes(sql)?);
            }
            Ok(Minor::Empty)
        }
    }

    #[test]
    fn root_moves_update_all_aliases_and_destruction_descends_without_duplicates() {
        let mut table = ordinary(b"t");
        let mut ordinary_alias = ordinary(b"alias");
        let mut primary = allocate_index_object(1).unwrap();
        let mut other = allocate_index_object(1).unwrap();
        table.root = SchemaRoot::Page(8);
        ordinary_alias.root = SchemaRoot::Page(8);
        primary.root = SchemaRoot::Page(8);
        other.root = SchemaRoot::Page(9);
        root_page_moved(
            [&mut table, &mut ordinary_alias],
            [&mut primary, &mut other],
            8,
            4,
        );
        assert_eq!(
            [table.root, ordinary_alias.root, primary.root],
            [SchemaRoot::Page(4); 3]
        );
        assert_eq!(other.root, SchemaRoot::Page(9));

        for (secondary_root, expected) in [(12, vec![12, 4]), (4, vec![4])] {
            let mut host = Host::new();
            host.child.indexes = vec![INDEX];
            let mut index = allocate_index_object(1).unwrap();
            index.root = SchemaRoot::Page(secondary_root);
            host.index = Some(index);
            let mut actions = ObserveNested(Vec::new());
            let code = compile(&mut host, |context, _| {
                let table = context.catalog_table_owned(DbId::MAIN, CHILD)?;
                destroy_table(context, &mut actions, DbId::MAIN, &table)
            })
            .unwrap();
            let actual: Vec<_> = code
                .instructions()
                .iter()
                .filter(|op| op.opcode == Opcode::Destroy)
                .map(|op| op.p1.as_i32().unwrap())
                .collect();
            assert_eq!(actual, expected);
            assert_eq!(actions.0.len(), expected.len());
            for (sql, page) in actions.0.iter().zip(expected) {
                let expected = format!(
                    "UPDATE 'main'.sqlite_master SET rootpage={page} WHERE #1 AND rootpage=#1"
                );
                assert_eq!(sql.as_ref(), expected.as_bytes());
            }
        }
    }

    #[test]
    fn view_reset_and_shadow_marking_only_change_eligible_objects() {
        let mut view = table_descriptor(
            b"v".as_slice().into(),
            SchemaId(0),
            TableKind::View {
                select: Box::default(),
            },
        );
        add(&mut view, b"a", b"INT").unwrap();
        let mut data = ordinary(b"Fts_data");
        add(&mut data, b"b", b"INT").unwrap();
        let mut lookalike = ordinary(b"fts_stat");
        lookalike.schema = SchemaId(1);
        let vtab = table_descriptor(
            b"fts".as_slice().into(),
            SchemaId(0),
            TableKind::Virtual {
                arguments: Vec::new(),
            },
        );
        let mut calls = Vec::new();
        mark_all_shadow_tables_of(&vtab, [&mut view, &mut data, &mut lookalike], |suffix| {
            calls.push(suffix.to_vec());
            Ok(suffix == b"data")
        })
        .unwrap();
        assert_eq!(calls, [b"data"]);
        assert!(data.flags.contains(TableFlags::SHADOW));
        assert!(!lookalike.flags.contains(TableFlags::SHADOW));
        let mut flags = SchemaFlags::LOADED;
        view_reset_all(&mut flags, [&mut view, &mut data]);
        assert_eq!(view.columns.len(), 1);
        flags.insert(SchemaFlags::UNRESET_VIEWS);
        view_reset_all(&mut flags, [&mut view, &mut data]);
        assert!(view.columns.is_empty());
        assert_eq!(view.non_virtual_columns, 0);
        assert_eq!(data.columns.len(), 1);
        assert_eq!(flags, SchemaFlags::LOADED);
    }

    #[test]
    fn db_fixer_rejects_foreign_schema_and_binds_an_owned_view_tree() {
        use core::sqliteint::{Db, SrcItem, SrcList};
        let main = Db {
            schema_name: b"renamed".as_slice().into(),
            btree: None,
            safety_level: 0,
            explicit_synchronous: false,
            schema: SchemaId(7),
        };
        let mut parse = Parse::default();
        let mut walker = Walker {
            parse: &mut parse,
            expr_callback: Some(fix_schema_expr),
            select_callback: Some(fix_schema_select),
            select_exit: None,
            depth: 0,
            code: 0,
            flags: 0,
            context: SchemaFixer {
                db: DbId::MAIN,
                schema: main.schema,
                databases: &[main],
                kind: b"view",
                name: token(b"v"),
                loading: false,
                error: None,
            },
        };
        let mut select = Select {
            source: SrcList(vec![SrcItem {
                binding: SourceBinding::Database(b"other".as_slice().into()),
                ..SrcItem::default()
            }]),
            ..Select::default()
        };
        assert_eq!(
            walk_select(&mut walker, Some(&mut select)),
            WalkControl::Abort
        );
        assert_eq!(
            walker
                .context
                .error
                .take()
                .unwrap()
                .into_error()
                .message_bytes(),
            b"view v cannot reference objects in database other"
        );
        select.source.0[0].binding = SourceBinding::Database(b"MAIN".as_slice().into());
        select.predicate = Some(Expr::new(ExprOp::Token(TK_VARIABLE), ExprOrigin::Offset(9)));
        walker.context.loading = true;
        assert_eq!(
            walk_select(&mut walker, Some(&mut select)),
            WalkControl::Continue
        );
        assert!(matches!(
            select.source.0[0].binding,
            SourceBinding::FixedSchema(SchemaId(7))
        ));
        assert!(select.source.0[0].from_ddl && select.source.0[0].not_cte);
        let expr = select.predicate.unwrap();
        assert_eq!(expr.op, ExprOp::Token(TK_NULL));
        assert!(expr.flags.contains(ExprFlags::FROM_DDL));
    }
}
