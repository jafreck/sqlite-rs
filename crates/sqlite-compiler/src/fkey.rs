//! Compile foreign-key checks and referential actions against the live catalog.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    Affinity, AuthorizerDecision, CollationLookup, CollationLookupMode, Column, ColumnFlags,
    ConflictAction, ConnectionFlags, CursorId, DbError, DbId, DbResult, Expr, ExprArguments,
    ExprDetail, ExprList, ExprOp, FKey, FkRequirement, ForeignKeyColumn, ForeignKeyId, Index,
    IndexId, IndexedColumn, KeyCollation, NameContext, RaiseAction, Register, ResolverScopes,
    ResultCode, Schema, SelectFlags, SelectSpec, SourceBinding, SrcItem, SrcList, Table,
    TableFlags, TableKind, Token, Trigger, TriggerId, TriggerOp, TriggerStep, TriggerStepKind,
    WhereAuxiliary, WhereFlags, WherePlanOptions, LEGACY_SCHEMA_TABLE, PREFERRED_SCHEMA_TABLE,
    PREFERRED_TEMP_SCHEMA_TABLE, SQLITE_JUMPIFNULL, SQLITE_NOTNULL,
};
use syntax::parse::{
    TK_CAST, TK_COLUMN, TK_DOT, TK_EQ, TK_ID, TK_IN, TK_IS, TK_NE, TK_NOT, TK_NULL, TK_REGISTER,
    TK_STRING, TK_UPLUS,
};
use vm::vdbeaux::part_01::CONSTRAINT_FOREIGNKEY;
use vm::vdbeint::HaltConstraint;
use vm::Operand::{Cursor, Int, Register as Reg};
use vm::{Opcode, Operand, P4};

use crate::auth::{auth_read_col, record_error};
use crate::build::catalog::authorize_default_functions;
use crate::build::sources_txn::{halt_constraint, may_abort};
use crate::delete::{
    column_affinity_prefix, copy_bytes, database_name, delete_from, emit, error_parts, internal,
    label, op, open_index, open_rowid_table, parse_status, register_at, singleton_source,
    storage_offset, table_lock, DmlServices,
};
use crate::expr::ast_affinity::{
    expr, expr_add_collate_string, expr_alloc, expr_and, expr_attach_subtrees, expr_list_append,
    expr_set_height_and_flags, p_expr,
};
use crate::expr::emit::ExprEmitServices;
use crate::expr::matching_aggregates::{get_temp_range, release_temp_range};
use crate::resolve::Resolver;
use crate::select::output::select_new;
use crate::spine::CompileContext;
use crate::trigger::{
    code_row_trigger_direct, triggers_exist, ReturningScope, RowTriggerCall, TriggerDefinition,
    TriggerTable,
};
use crate::where_plan::emit::{where_begin, where_end, WhereBegin, WhereEmitServices};
use crate::wherecode::WhereLowerer;
use crate::whereint::PlanningTable;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
const BINARY: &[u8] = b"BINARY";
const EXPR_DEPTH_LIMIT: usize = 3;
const FK_MESSAGE: &[u8] = b"FOREIGN KEY constraint failed";

fn column_mask(column: u16) -> u32 {
    1u32.checked_shl(u32::from(column)).unwrap_or(u32::MAX)
}

fn enforce_keys(context: &Context<'_, '_, '_>) -> bool {
    context
        .connection()
        .flags
        .contains(ConnectionFlags::FOREIGN_KEYS)
}

pub(crate) fn fk_references(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
) -> DbResult<Vec<ForeignKeyId>> {
    let name = copy_bytes(&context.catalog_table(table.db, table.id)?.name)?;
    let schema = context.catalog_schema(table.db)?.schema;
    let references = schema
        .foreign_keys
        .find(&name)
        .map_or(&[][..], Vec::as_slice);
    let mut ids = Vec::new();
    ids.try_reserve_exact(references.len())?;
    ids.extend_from_slice(references);
    Ok(ids)
}

fn outgoing_count(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
) -> DbResult<Option<usize>> {
    Ok(match &context.catalog_table(table.db, table.id)?.kind {
        TableKind::Ordinary { foreign_keys, .. } => Some(foreign_keys.len()),
        _ => None,
    })
}

fn outgoing_id(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
    index: usize,
) -> DbResult<ForeignKeyId> {
    context.catalog_foreign_key_id(table.db, table.id, index)
}

fn key_snapshot(context: &mut Context<'_, '_, '_>, db: DbId, id: ForeignKeyId) -> DbResult<FKey> {
    let source = context.catalog_foreign_key(db, id)?;
    let mut columns = Vec::new();
    columns.try_reserve_exact(source.columns.len())?;
    for column in &source.columns {
        columns.push(ForeignKeyColumn {
            child_index: column.child_index,
            parent_name: column.parent_name.as_deref().map(copy_bytes).transpose()?,
        });
    }
    Ok(FKey {
        child: source.child,
        parent_name: copy_bytes(&source.parent_name)?,
        columns,
        deferred: source.deferred,
        on_delete: source.on_delete,
        on_update: source.on_update,
        action_triggers: source.action_triggers,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct KeyColumn {
    parent: u16,
    child: u16,
}

#[derive(Debug)]
pub(crate) struct ParentKey {
    pub index: Option<IndexId>,
    columns: Vec<KeyColumn>,
}

impl ParentKey {
    /// Ordered by the parent index, not by the REFERENCES clause.
    pub(crate) fn child_columns(&self) -> impl ExactSizeIterator<Item = u16> + '_ {
        self.columns.iter().map(|column| column.child)
    }
}

fn key_collation_name(collation: &KeyCollation) -> &[u8] {
    match collation {
        KeyCollation::IntrinsicBinary => BINARY,
        KeyCollation::Named(name) => name,
    }
}

fn matching_index(
    parent_columns: &[Column],
    key: &FKey,
    index: &Index,
    mapping: &mut Vec<KeyColumn>,
) -> DbResult<bool> {
    let count = key.columns.len();
    if usize::from(index.key_columns) != count || !index.is_unique() || index.predicate.is_some() {
        return Ok(false);
    }
    let implicit = key.columns[0].parent_name.is_none();
    if implicit && !index.is_primary_key() {
        return Ok(false);
    }
    let indexed = index
        .columns
        .get(..count)
        .ok_or_else(|| internal("truncated foreign key index"))?;
    mapping.clear();
    for (position, &column) in indexed.iter().enumerate() {
        let IndexedColumn::Column(parent) = column else {
            return Ok(false);
        };
        let parent_column = parent_columns
            .get(usize::from(parent))
            .ok_or_else(|| internal("foreign key parent column out of range"))?;
        let child = if implicit {
            key.columns[position].child_index
        } else {
            let collation = index
                .collations
                .get(position)
                .ok_or_else(|| internal("missing index collation"))?;
            if !key_collation_name(collation)
                .eq_ignore_ascii_case(parent_column.collation.as_deref().unwrap_or(BINARY))
            {
                return Ok(false);
            }
            let Some(column) = key.columns.iter().find(|column| {
                column
                    .parent_name
                    .as_deref()
                    .is_some_and(|name| name.eq_ignore_ascii_case(&parent_column.name))
            }) else {
                return Ok(false);
            };
            column.child_index
        };
        mapping.push(KeyColumn { parent, child });
    }
    Ok(true)
}

fn find_parent_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    parent: &PlanningTable,
    key: &FKey,
) -> DbResult<Option<ParentKey>> {
    let first = key
        .columns
        .first()
        .ok_or_else(|| internal("empty foreign key"))?;
    let mut columns = Vec::new();
    columns.try_reserve_exact(key.columns.len())?;
    if key.columns.len() == 1 {
        if let Some(ipk) = parent.integer_primary_key_column {
            let ipk_column = table_column(parent, ipk)?;
            if first
                .parent_name
                .as_deref()
                .is_none_or(|name| name.eq_ignore_ascii_case(&ipk_column.name))
            {
                columns.push(KeyColumn {
                    parent: ipk,
                    child: first.child_index,
                });
                return Ok(Some(ParentKey {
                    index: None,
                    columns,
                }));
            }
        }
    }
    for &id in &parent.indexes {
        if matching_index(
            &parent.columns,
            key,
            context.catalog_index(db, id)?,
            &mut columns,
        )? {
            return Ok(Some(ParentKey {
                index: Some(id),
                columns,
            }));
        }
    }
    Ok(None)
}

fn mismatch(context: &mut Context<'_, '_, '_>, db: DbId, key: &FKey) -> DbResult<DbError> {
    let child = &context.catalog_table(db, key.child)?.name;
    let quoted = |name: &[u8]| -> DbResult<Vec<u8>> {
        let extra = name.iter().filter(|&&b| b == b'"').count();
        let size = name
            .len()
            .checked_add(extra)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "foreign key name is too large"))?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(size)?;
        for &b in name {
            if b == b'"' {
                bytes.push(b);
            }
            bytes.push(b);
        }
        Ok(bytes)
    };
    Ok(error_parts(
        ResultCode::ERROR,
        &[
            b"foreign key mismatch - \"",
            &quoted(child)?,
            b"\" referencing \"",
            &quoted(&key.parent_name)?,
            b"\"",
        ],
    ))
}

pub(crate) fn fk_locate_index(
    context: &mut Context<'_, '_, '_>,
    parent: TriggerTable,
    key: &FKey,
) -> DbResult<ParentKey> {
    let table = context.catalog_table_owned(parent.db, parent.id)?;
    match find_parent_index(context, parent.db, &table, key)? {
        Some(index) => Ok(index),
        None => Err(mismatch(context, parent.db, key)?),
    }
}

fn record_mismatch(context: &mut Context<'_, '_, '_>, db: DbId, key: &FKey) -> DbResult<()> {
    let error = mismatch(context, db, key)?;
    if error.code != ResultCode::ERROR {
        return Err(error);
    }
    record_error(context, error)
}

fn column_changed(changes: &[Option<usize>], primary: Option<u16>, col: u16, rowid: bool) -> bool {
    changes.get(usize::from(col)).is_some_and(Option::is_some) || (rowid && primary == Some(col))
}

fn fk_child_is_modified(
    table: &PlanningTable,
    key: &FKey,
    changes: &[Option<usize>],
    rowid: bool,
) -> bool {
    key.columns.iter().any(|column| {
        column_changed(
            changes,
            table.integer_primary_key_column,
            column.child_index,
            rowid,
        )
    })
}

fn fk_parent_is_modified(
    table: &PlanningTable,
    key: &FKey,
    changes: &[Option<usize>],
    rowid: bool,
) -> bool {
    table.columns.iter().enumerate().any(|(i, column)| {
        u16::try_from(i)
            .is_ok_and(|i| column_changed(changes, table.integer_primary_key_column, i, rowid))
            && key
                .columns
                .iter()
                .any(|key| match key.parent_name.as_deref() {
                    Some(name) => column.name.eq_ignore_ascii_case(name),
                    None => column.flags.contains(ColumnFlags::PRIMARY_KEY),
                })
    })
}

pub(crate) fn fk_required(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    changes: Option<&[Option<usize>]>,
    rowid: bool,
) -> DbResult<FkRequirement> {
    if !enforce_keys(context) {
        return Ok(FkRequirement::None);
    }
    let Some(outgoing) = outgoing_count(context, target)? else {
        return Ok(FkRequirement::None);
    };
    let Some(changes) = changes else {
        return Ok(
            if outgoing != 0 || !fk_references(context, target)?.is_empty() {
                FkRequirement::Check
            } else {
                FkRequirement::None
            },
        );
    };
    let table = context.catalog_table_owned(target.db, target.id)?;
    let mut required = FkRequirement::None;
    for ordinal in 0..outgoing {
        let id = outgoing_id(context, target, ordinal)?;
        let fk = context.catalog_foreign_key(target.db, id)?;
        if fk_child_is_modified(&table, fk, changes, rowid) {
            required = required.max(FkRequirement::for_child_update(
                table.name.eq_ignore_ascii_case(&fk.parent_name),
            ));
        }
    }
    let no_action = context
        .connection()
        .flags
        .contains(ConnectionFlags::FK_NO_ACTION);
    for id in fk_references(context, target)? {
        let fk = context.catalog_foreign_key(target.db, id)?;
        if fk_parent_is_modified(&table, fk, changes, rowid) {
            required = required.max(FkRequirement::for_parent_update(
                fk.child == target.id,
                fk.on_update,
                no_action,
            ));
        }
    }
    Ok(required)
}

pub(crate) fn fk_oldmask(context: &mut Context<'_, '_, '_>, target: TriggerTable) -> DbResult<u32> {
    if !enforce_keys(context) {
        return Ok(0);
    }
    let Some(outgoing) = outgoing_count(context, target)? else {
        return Ok(0);
    };
    let mut mask = 0;
    for ordinal in 0..outgoing {
        let id = outgoing_id(context, target, ordinal)?;
        for column in &context.catalog_foreign_key(target.db, id)?.columns {
            mask |= column_mask(column.child_index);
        }
    }
    let ignore = context.with_parse(|parse| Ok(parse.disable_triggers))?;
    let table = context.catalog_table_owned(target.db, target.id)?;
    for id in fk_references(context, target)? {
        let key = key_snapshot(context, target.db, id)?;
        match find_parent_index(context, target.db, &table, &key)? {
            Some(parent) if parent.index.is_some() => {
                for column in parent.columns {
                    mask |= column_mask(column.parent);
                }
            }
            Some(_) => {}
            None if ignore => {}
            None => record_mismatch(context, target.db, &key)?,
        }
    }
    Ok(mask)
}

#[derive(Clone, Copy)]
pub(crate) enum FkRow {
    Old(Register),
    New(Register),
}

impl FkRow {
    fn base(self) -> Register {
        match self {
            Self::Old(base) | Self::New(base) => base,
        }
    }
}

fn table_column(table: &PlanningTable, column: u16) -> DbResult<&Column> {
    table
        .columns
        .get(usize::from(column))
        .ok_or_else(|| internal("foreign key column out of range"))
}

fn column_register(
    table: &PlanningTable,
    base: Register,
    column: Option<u16>,
) -> DbResult<Register> {
    match column {
        None => Ok(base),
        Some(n) if table.integer_primary_key_column == Some(n) => Ok(base),
        Some(n) => register_at(
            base,
            storage_offset(&table.columns, table.non_virtual_columns, n)?,
        ),
    }
}

fn halt_foreign_key(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    halt_constraint(
        context,
        CONSTRAINT_FOREIGNKEY,
        ConflictAction::Abort,
        None,
        HaltConstraint::ForeignKey as u16,
    )
}

fn must_halt_immediately(context: &mut Context<'_, '_, '_>, deferred: bool) -> DbResult<bool> {
    Ok(!deferred
        && !context
            .connection()
            .flags
            .contains(ConnectionFlags::DEFER_FOREIGN_KEYS)
        && context.active_trigger_id().is_none()
        && context.with_parse(|parse| Ok(!parse.multi_write))?)
}

struct ParentLookup<'a> {
    db: DbId,
    parent: &'a PlanningTable,
    child: &'a PlanningTable,
    parent_key: &'a ParentKey,
    deferred: bool,
    row: FkRow,
    self_reference: bool,
    ignore: bool,
    cursor: CursorId,
}

fn fk_lookup_parent(
    context: &mut Context<'_, '_, '_>,
    ParentLookup {
        db,
        parent,
        child,
        parent_key,
        deferred,
        row,
        self_reference,
        ignore,
        cursor,
    }: ParentLookup<'_>,
) -> DbResult<()> {
    let success = label(context)?;
    let ok = Operand::Label(success);
    let inserting = matches!(row, FkRow::New(_));
    if !inserting {
        op(
            context,
            Opcode::FkIfZero,
            [Int(i32::from(deferred)), ok, ZERO],
        )?;
    }
    for column in &parent_key.columns {
        op(
            context,
            Opcode::IsNull,
            [
                Reg(column_register(child, row.base(), Some(column.child))?),
                ok,
                ZERO,
            ],
        )?;
    }
    if !ignore {
        let missing = label(context)?;
        let absent = Operand::Label(missing);
        let width = u32::try_from(parent_key.columns.len())
            .map_err(|_| internal("foreign key width out of range"))?;
        let temp = context.with_parse(|parse| get_temp_range(parse, width))?;
        let probe = (|| {
            if let Some(index_id) = parent_key.index {
                open_index(context, db, index_id, cursor, Opcode::OpenRead, 0)?;
                let width =
                    i32::try_from(width).map_err(|_| internal("foreign key width out of range"))?;
                for (i, column) in parent_key.columns.iter().enumerate() {
                    let source = column_register(child, row.base(), Some(column.child))?;
                    op(
                        context,
                        Opcode::Copy,
                        [Reg(source), Reg(register_at(temp, i)?), ZERO],
                    )?;
                }
                let index = context.catalog_index_owned(db, index_id)?;
                let columns = index
                    .columns
                    .get(..parent_key.columns.len())
                    .ok_or_else(|| internal("truncated foreign key index"))?;
                emit(
                    context,
                    Opcode::Affinity,
                    [Reg(temp), Int(width), ZERO],
                    column_affinity_prefix(parent, columns)?,
                    0,
                )?;
                if self_reference && inserting {
                    let seek = label(context)?;
                    for (i, column) in parent_key.columns.iter().enumerate() {
                        let collation = index
                            .collations
                            .get(i)
                            .ok_or_else(|| internal("missing foreign key collation"))?;
                        let p4 = locate_collation(context, key_collation_name(collation))?;
                        emit(
                            context,
                            Opcode::Ne,
                            [
                                Reg(register_at(temp, i)?),
                                Operand::Label(seek),
                                Reg(column_register(parent, row.base(), Some(column.parent))?),
                            ],
                            p4,
                            u16::from(SQLITE_JUMPIFNULL),
                        )?;
                    }
                    op(context, Opcode::Goto, [ZERO, ok, ZERO])?;
                    context.resolve_label(seek)?;
                }
                emit(
                    context,
                    Opcode::Found,
                    [Cursor(cursor), ok, Reg(temp)],
                    P4::Int32(width),
                    0,
                )?;
            } else {
                let source = column_register(child, row.base(), Some(parent_key.columns[0].child))?;
                op(context, Opcode::SCopy, [Reg(source), Reg(temp), ZERO])?;
                op(context, Opcode::MustBeInt, [Reg(temp), absent, ZERO])?;
                if self_reference && inserting {
                    emit(
                        context,
                        Opcode::Eq,
                        [Reg(row.base()), ok, Reg(temp)],
                        P4::None,
                        u16::from(SQLITE_NOTNULL),
                    )?;
                }
                open_rowid_table(context, db, parent, cursor, Opcode::OpenRead)?;
                op(
                    context,
                    Opcode::NotExists,
                    [Cursor(cursor), absent, Reg(temp)],
                )?;
                op(context, Opcode::Goto, [ZERO, ok, ZERO])?;
            }
            context.resolve_label(missing)
        })();
        context.with_parse(|parse| {
            release_temp_range(parse, temp, width);
            Ok(())
        })?;
        probe?;
    }
    if inserting && must_halt_immediately(context, deferred)? {
        halt_foreign_key(context)?;
    } else {
        if inserting && !deferred {
            may_abort(context)?;
        }
        op(
            context,
            Opcode::FkCounter,
            [
                Int(i32::from(deferred)),
                Int(if inserting { 1 } else { -1 }),
                ZERO,
            ],
        )?;
    }
    context.resolve_label(success)?;
    op(context, Opcode::Close, [Cursor(cursor), ZERO, ZERO])?;
    Ok(())
}

fn locate_collation(context: &mut Context<'_, '_, '_>, name: &[u8]) -> DbResult<P4> {
    let loading = context.connection().schema_load.busy;
    context.with_collations(
        |parse, host| match host.locate_coll_seq(parse, name, loading)? {
            CollationLookup::Callable(collation) => Ok(P4::Collation {
                name: Arc::from(collation.name),
                encoding: collation.encoding,
            }),
            CollationLookup::Unresolved { name, encoding } => Ok(P4::Collation {
                name: Arc::from(name),
                encoding,
            }),
            CollationLookup::Absent => Err(error_parts(
                ResultCode::ERROR_MISSING_COLLSEQ,
                &[b"no such collation sequence: ", name],
            )),
        },
    )
}

fn token(bytes: &[u8]) -> Token<'_> {
    Token { bytes, offset: 0 }
}

fn node(
    context: &mut Context<'_, '_, '_>,
    opcode: ExprOp,
    left: Expr,
    right: Option<Expr>,
) -> DbResult<Expr> {
    let depth = context.connection().limits[EXPR_DEPTH_LIMIT];
    context.edit_parse(|parse, host| {
        p_expr(parse, opcode, Some(left), right, depth, host.diagnostics())
    })
}

fn and(
    context: &mut Context<'_, '_, '_>,
    left: Option<Expr>,
    right: Expr,
) -> DbResult<Option<Expr>> {
    let depth = context.connection().limits[EXPR_DEPTH_LIMIT];
    context.edit_parse(|parse, host| expr_and(parse, left, Some(right), depth, host.diagnostics()))
}

fn collate(context: &mut Context<'_, '_, '_>, child: Expr, name: &[u8]) -> DbResult<Expr> {
    let depth = context.connection().limits[EXPR_DEPTH_LIMIT];
    context.edit_parse(|parse, host| {
        expr_add_collate_string(parse, child, name, depth, host.diagnostics())
    })
}

fn expr_table_register(
    context: &mut Context<'_, '_, '_>,
    table: &PlanningTable,
    base: Register,
    column: Option<u16>,
) -> DbResult<Expr> {
    let mut expression = expr_alloc(ExprOp::Token(TK_REGISTER), None, false)?;
    expression.table_or_register = Reg(column_register(table, base, column)?).as_i32()?;
    expression.affinity = Affinity::Integer;
    if let Some(n) = column.filter(|&n| table.integer_primary_key_column != Some(n)) {
        let column = table_column(table, n)?;
        expression.affinity = column.affinity;
        if let Some(name) = column.collation.as_deref() {
            return collate(context, expression, name);
        }
        let encoding = context.connection().encoding;
        let name = context.with_collations(|_, host| {
            match host.find_coll_seq(encoding, None, CollationLookupMode::Existing)? {
                CollationLookup::Callable(collation) => copy_bytes(collation.name),
                _ => Err(internal("foreign key comparison has no default collation")),
            }
        })?;
        return collate(context, expression, &name);
    }
    Ok(expression)
}

fn expr_table_column(table: TriggerTable, cursor: CursorId, column: Option<u16>) -> DbResult<Expr> {
    let mut expression = expr_alloc(ExprOp::Token(TK_COLUMN), None, false)?;
    expression.detail = ExprDetail::Table(Some(table.id));
    expression.table_or_register = Cursor(cursor).as_i32()?;
    expression.column_or_variable = column
        .map(i16::try_from)
        .transpose()
        .map_err(|_| internal("foreign key column out of range"))?
        .unwrap_or(-1);
    Ok(expression)
}

fn fk_uses_lhs_affinity(lhs: Affinity, rhs: Affinity) -> bool {
    lhs.is_numeric() || (!rhs.is_numeric() && (lhs == rhs || lhs == Affinity::Blob))
}

fn fk_child_key_is_indexed(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    child: &PlanningTable,
    column: u16,
) -> DbResult<bool> {
    if child.integer_primary_key_column == Some(column) {
        return Ok(true);
    }
    for &id in &child.indexes {
        let index = context.catalog_index(db, id)?;
        if index.columns.first() == Some(&IndexedColumn::Column(column))
            && index.predicate.is_none()
            && index
                .collations
                .first()
                .is_some_and(|collation| key_collation_name(collation).eq_ignore_ascii_case(BINARY))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn fk_parent_child_eq(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    db: DbId,
    (left, right): (Expr, Expr),
    parent: Option<&Column>,
    (child, child_column): (&PlanningTable, u16),
    composite: bool,
) -> DbResult<Expr> {
    let child_affinity = table_column(child, child_column)?.affinity;
    if fk_uses_lhs_affinity(
        parent.map_or(Affinity::Numeric, |col| col.affinity),
        child_affinity,
    ) {
        return node(context, ExprOp::Token(TK_EQ), left, Some(right));
    }
    let binary = parent
        .and_then(|col| col.collation.as_deref())
        .is_none_or(|name| name.eq_ignore_ascii_case(BINARY));
    let indexed =
        binary && (composite || fk_child_key_is_indexed(context, db, child, child_column)?);
    let substitute = if indexed {
        // The extra IN can constrain a child index but cannot replace the exact FK comparison.
        let mut cast = expr_alloc(ExprOp::Token(TK_CAST), Some(token(b"NUMERIC")), false)?;
        expr_attach_subtrees(&mut cast, Some(services.duplicate_expr(&left)?), None);
        let mut list = ExprList::default();
        expr_list_append(
            &mut list,
            node(
                context,
                ExprOp::Token(TK_UPLUS),
                services.duplicate_expr(&left)?,
                None,
            )?,
        )?;
        expr_list_append(
            &mut list,
            node(context, ExprOp::Token(TK_UPLUS), cast, None)?,
        )?;
        let rhs = collate(context, services.duplicate_expr(&right)?, BINARY)?;
        let mut expression = node(context, ExprOp::Token(TK_IN), rhs, None)?;
        expression.arguments = ExprArguments::List(list);
        let depth = context.connection().limits[EXPR_DEPTH_LIMIT];
        context.edit_parse(|parse, host| {
            expr_set_height_and_flags(parse, &mut expression, depth, host.diagnostics())
        })?;
        Some(expression)
    } else {
        None
    };
    let rhs = node(context, ExprOp::Token(TK_UPLUS), right, None)?;
    let exact = node(context, ExprOp::Token(TK_EQ), left, Some(rhs))?;
    if let Some(superset) = substitute {
        return and(context, Some(exact), superset)?
            .ok_or_else(|| internal("missing foreign key comparison"));
    }
    Ok(exact)
}

fn fk_scan_children<S: WhereEmitServices + crate::resolve::ResolverServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    target: TriggerTable,
    (parent, child): (&PlanningTable, &PlanningTable),
    key: &FKey,
    parent_key: &ParentKey,
    row: FkRow,
) -> DbResult<()> {
    let inserting = matches!(row, FkRow::New(_));
    let cursor = context.alloc_cursors(ONE)?;
    let mut source = singleton_source(SrcItem {
        name: Some(copy_bytes(&child.name)?),
        table: Some(key.child),
        cursor: Some(cursor),
        not_cte: true,
        ..SrcItem::default()
    })?;
    let mut predicate = None;
    for column in &parent_key.columns {
        let parent_indexed = parent_key.index.map(|_| column.parent);
        let left = expr_table_register(context, parent, row.base(), parent_indexed)?;
        let parent_column = parent_indexed
            .map(|n| table_column(parent, n))
            .transpose()?;
        let right = expr(
            ExprOp::Token(TK_ID),
            Some(&table_column(child, column.child)?.name),
        )?;
        let comparison = fk_parent_child_eq(
            context,
            &mut lowerer.0,
            target.db,
            (left, right),
            parent_column,
            (child, column.child),
            parent_key.columns.len() > 1,
        )?;
        predicate = and(context, predicate, comparison)?;
    }
    if target.id == key.child && !inserting {
        let exclude = if parent.has_rowid() {
            let value = expr_table_register(context, parent, row.base(), None)?;
            node(
                context,
                ExprOp::Token(TK_NE),
                value,
                Some(expr_table_column(target, cursor, None)?),
            )?
        } else {
            let mut same_key = None;
            for column in &parent_key.columns {
                let left = expr_table_register(context, parent, row.base(), Some(column.parent))?;
                let right = expr(
                    ExprOp::Token(TK_ID),
                    Some(&table_column(parent, column.parent)?.name),
                )?;
                let equal = node(context, ExprOp::Token(TK_IS), left, Some(right))?;
                same_key = and(context, same_key, equal)?;
            }
            node(
                context,
                ExprOp::Token(TK_NOT),
                same_key.ok_or_else(|| internal("empty self-referencing foreign key"))?,
                None,
            )?
        };
        predicate = and(context, predicate, exclude)?;
    }
    if let Some(predicate) = &mut predicate {
        let mut scopes = ResolverScopes::default();
        let sources = scopes.add_sources(&mut source)?;
        let scope = scopes.push(NameContext::new(Some(sources), None))?;
        Resolver::new(&mut lowerer.0, &mut scopes).bind_fk_predicate(context, scope, predicate)?;
    }
    if context.with_parse(|parse| Ok(parse.errors != 0 || parse.error.is_some()))? {
        return Ok(());
    }
    let skip = if inserting {
        let skip = label(context)?;
        op(
            context,
            Opcode::FkIfZero,
            [Int(i32::from(key.deferred)), Operand::Label(skip), ZERO],
        )?;
        Some(skip)
    } else {
        None
    };
    let scan = where_begin(
        context,
        lowerer,
        WhereBegin {
            source: &mut source,
            predicate: predicate.as_ref(),
            order_by: None,
            result: None,
            select: None,
            options: WherePlanOptions {
                select: None,
                flags: WhereFlags::default(),
                auxiliary: WhereAuxiliary::None,
            },
        },
    )?;
    op(
        context,
        Opcode::FkCounter,
        [
            Int(i32::from(key.deferred)),
            Int(if inserting { -1 } else { 1 }),
            ZERO,
        ],
    )?;
    where_end(context, lowerer, &source, scan)?;
    if let Some(skip) = skip {
        context.resolve_label(skip)?;
    }
    Ok(())
}

fn effective_action(flags: ConnectionFlags, key: &FKey, update: bool) -> ConflictAction {
    if flags.contains(ConnectionFlags::FK_NO_ACTION) {
        ConflictAction::None
    } else if update {
        key.on_update
    } else {
        key.on_delete
    }
}

fn is_set_null_action(context: &Context<'_, '_, '_>, key: &FKey) -> bool {
    context.active_trigger_id().is_some_and(|active| {
        [key.on_delete, key.on_update]
            .into_iter()
            .zip(key.action_triggers)
            .any(|(action, trigger)| action == ConflictAction::SetNull && trigger == Some(active))
    })
}

fn fk_triggers_exist(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    key: &FKey,
    update: bool,
) -> DbResult<bool> {
    let event = if !update && key.on_delete == ConflictAction::Cascade {
        TriggerOp::Delete
    } else {
        TriggerOp::Update
    };
    let (triggers, _) = triggers_exist(
        context,
        TriggerTable { db, id: key.child },
        event,
        None,
        None,
    )?;
    Ok(!triggers.is_empty())
}

fn missing_parent(
    context: &mut Context<'_, '_, '_>,
    child: &PlanningTable,
    key: &FKey,
    base: Register,
) -> DbResult<()> {
    let skip = label(context)?;
    for column in &key.columns {
        let register = register_at(
            base,
            storage_offset(
                &child.columns,
                child.non_virtual_columns,
                column.child_index,
            )?,
        )?;
        op(
            context,
            Opcode::IsNull,
            [Reg(register), Operand::Label(skip), ZERO],
        )?;
    }
    op(
        context,
        Opcode::FkCounter,
        [Int(i32::from(key.deferred)), Int(-1), ZERO],
    )?;
    context.resolve_label(skip)
}

fn find_loaded_parent(schema: &Schema, db: DbId, name: &[u8]) -> Option<core::sqliteint::TableId> {
    schema.tables.find(name).copied().or_else(|| {
        let preferred = name.eq_ignore_ascii_case(PREFERRED_SCHEMA_TABLE);
        let temp_alias = name.eq_ignore_ascii_case(PREFERRED_TEMP_SCHEMA_TABLE)
            || name.eq_ignore_ascii_case(LEGACY_SCHEMA_TABLE);
        if preferred || (db == DbId::TEMP && temp_alias) {
            schema
                .tables
                .find(core::sqliteint::schema_table(db))
                .copied()
        } else {
            None
        }
    })
}

pub(crate) fn fk_check<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    target: TriggerTable,
    row: FkRow,
    changes: Option<&[Option<usize>]>,
    rowid: bool,
) -> DbResult<()> {
    if !enforce_keys(context) {
        return Ok(());
    }
    let Some(outgoing) = outgoing_count(context, target)? else {
        return Ok(());
    };
    let table = context.catalog_table_owned(target.db, target.id)?;
    let ignore_errors = context.with_parse(|parse| Ok(parse.disable_triggers))?;
    for deferred in [false, true] {
        for ordinal in 0..outgoing {
            let id = outgoing_id(context, target, ordinal)?;
            let key = key_snapshot(context, target.db, id)?;
            let self_reference = table.name.eq_ignore_ascii_case(&key.parent_name);
            if key.deferred != deferred
                || changes.is_some_and(|changes| {
                    !self_reference && !fk_child_is_modified(&table, &key, changes, rowid)
                })
            {
                continue;
            }
            let parent_table = if ignore_errors {
                let schema = context.catalog_schema(target.db)?.schema;
                find_loaded_parent(schema, target.db, &key.parent_name).map(|id| (target.db, id))
            } else {
                let source = SrcItem {
                    name: Some(copy_bytes(&key.parent_name)?),
                    binding: SourceBinding::Database(database_name(context, target.db)?),
                    not_cte: true,
                    ..SrcItem::default()
                };
                Some(lowerer.0.lookup_table(context, &source)?)
            };
            let Some((parent_db, parent_id)) = parent_table else {
                if let FkRow::Old(base) = row {
                    missing_parent(context, &table, &key, base)?;
                    continue;
                }
                return Err(internal("missing foreign key parent while adding a row"));
            };
            let parent = context.catalog_table_owned(parent_db, parent_id)?;
            if parent_db != target.db
                && !(parent.is_virtual && parent.flags.contains(TableFlags::EPONYMOUS))
            {
                return Err(internal("foreign key parent resolved outside its schema"));
            }
            let Some(parent_key) = find_parent_index(context, parent_db, &parent, &key)? else {
                if ignore_errors {
                    continue;
                }
                record_mismatch(context, target.db, &key)?;
                return parse_status(context);
            };
            if parent_db != target.db {
                record_mismatch(context, target.db, &key)?;
                return parse_status(context);
            }
            let mut ignore = false;
            for column in &parent_key.columns {
                let name = &table_column(&parent, column.parent)?.name;
                ignore = auth_read_col(context, &parent.name, name, target.db)?
                    == AuthorizerDecision::Ignore;
            }
            // Opening an index needs KeyInfo, which cannot be prepared on a
            // failed parse. Keep authorizing later keys without lowering them.
            if context.with_parse(|parse| Ok(parse.errors != 0 || parse.error.is_some()))? {
                continue;
            }
            table_lock(context, target.db, &parent, false)?;
            let cursor = context.alloc_cursors(ONE)?;
            if !matches!(row, FkRow::New(_)) || !is_set_null_action(context, &key) {
                fk_lookup_parent(
                    context,
                    ParentLookup {
                        db: target.db,
                        parent: &parent,
                        child: &table,
                        parent_key: &parent_key,
                        deferred,
                        row,
                        self_reference: parent_id == target.id,
                        ignore,
                        cursor,
                    },
                )?;
            }
        }
    }
    for id in fk_references(context, target)? {
        let key = key_snapshot(context, target.db, id)?;
        if changes.is_some_and(|changes| !fk_parent_is_modified(&table, &key, changes, rowid)) {
            continue;
        }
        if matches!(row, FkRow::New(_)) && must_halt_immediately(context, key.deferred)? {
            continue;
        }
        let Some(parent_key) = find_parent_index(context, target.db, &table, &key)? else {
            if ignore_errors {
                continue;
            }
            record_mismatch(context, target.db, &key)?;
            return parse_status(context);
        };
        let child = context.catalog_table_owned(target.db, key.child)?;
        fk_scan_children(
            context,
            lowerer,
            target,
            (&table, &child),
            &key,
            &parent_key,
            row,
        )?;
        if matches!(row, FkRow::Old(_)) && !key.deferred {
            let action = effective_action(context.connection().flags, &key, changes.is_some());
            if !matches!(action, ConflictAction::Cascade | ConflictAction::SetNull)
                || fk_triggers_exist(context, target.db, &key, changes.is_some())?
            {
                may_abort(context)?;
            }
        }
    }
    parse_status(context)
}

fn trigger_column(
    context: &mut Context<'_, '_, '_>,
    record: &[u8],
    column: &[u8],
) -> DbResult<Expr> {
    node(
        context,
        ExprOp::Token(TK_DOT),
        expr(ExprOp::Token(TK_ID), Some(record))?,
        Some(expr(ExprOp::Token(TK_ID), Some(column))?),
    )
}

fn action_default(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    child: TriggerTable,
    column: &Column,
) -> DbResult<Expr> {
    if let Some(index) = column
        .default_index
        .filter(|_| !column.flags.intersects(ColumnFlags::GENERATED))
    {
        let TableKind::Ordinary { defaults, .. } = &context.catalog_table(child.db, child.id)?.kind
        else {
            return Err(internal("foreign key child is not an ordinary table"));
        };
        let default = defaults
            .0
            .get(usize::from(index.get() - 1))
            .ok_or_else(|| internal("foreign key column default out of range"))?;
        let expression = services.duplicate_expr(&default.expr)?;
        authorize_default_functions(context, &expression)?;
        return Ok(expression);
    }
    expr_alloc(ExprOp::Token(TK_NULL), None, false)
}

fn fk_action_trigger<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    services: &mut S,
    target: TriggerTable,
    key_id: ForeignKeyId,
    key: &FKey,
    update: bool,
) -> DbResult<Option<(TriggerId, Arc<Trigger>)>> {
    let flags = context.connection().flags;
    let action = effective_action(flags, key, update);
    if action == ConflictAction::Restrict && flags.contains(ConnectionFlags::DEFER_FOREIGN_KEYS) {
        return Ok(None);
    }
    let event = if update {
        TriggerOp::Update
    } else {
        TriggerOp::Delete
    };
    if let Some(cached) = context.foreign_key_action(target.db, key_id, event)? {
        return Ok(Some(cached));
    }
    if action == ConflictAction::None {
        return Ok(None);
    }
    let parent = context.catalog_table_owned(target.db, target.id)?;
    let Some(parent_key) = find_parent_index(context, target.db, &parent, key)? else {
        if !context.with_parse(|parse| Ok(parse.disable_triggers))? {
            record_mismatch(context, target.db, key)?;
        }
        return Ok(None);
    };
    let child_id = TriggerTable {
        db: target.db,
        id: key.child,
    };
    let child = context.catalog_table_owned(child_id.db, child_id.id)?;
    let mut predicate = None;
    let mut unchanged = None;
    let mut set = ExprList::default();
    for column in &parent_key.columns {
        let parent_column = table_column(&parent, column.parent)?;
        let child_column = table_column(&child, column.child)?;
        let mut left = trigger_column(context, b"old", &parent_column.name)?;
        left.affinity = parent_column.affinity;
        let right = expr(ExprOp::Token(TK_ID), Some(&child_column.name))?;
        let comparison = fk_parent_child_eq(
            context,
            services,
            target.db,
            (left, right),
            Some(parent_column),
            (&child, column.child),
            parent_key.columns.len() > 1,
        )?;
        predicate = and(context, predicate, comparison)?;
        if update {
            let old = trigger_column(context, b"old", &parent_column.name)?;
            let new = trigger_column(context, b"new", &parent_column.name)?;
            let same = node(context, ExprOp::Token(TK_IS), old, Some(new))?;
            unchanged = and(context, unchanged, same)?;
        }
        if action != ConflictAction::Restrict && (action != ConflictAction::Cascade || update) {
            let value = match action {
                ConflictAction::Cascade => trigger_column(context, b"new", &parent_column.name)?,
                ConflictAction::SetDefault => {
                    action_default(context, services, child_id, child_column)?
                }
                ConflictAction::SetNull => expr_alloc(ExprOp::Token(TK_NULL), None, false)?,
                _ => return Err(internal("invalid referential action")),
            };
            expr_list_append(&mut set, value)?;
            let assignment = set
                .0
                .last_mut()
                .ok_or_else(|| internal("missing foreign key action assignment"))?;
            assignment.name = Some(copy_bytes(&child_column.name)?);
            assignment.name_kind = core::sqliteint::ExprNameKind::Name;
        }
    }
    let when = unchanged
        .map(|same| node(context, ExprOp::Token(TK_NOT), same, None))
        .transpose()?;
    let source = || {
        singleton_source(SrcItem {
            name: Some(copy_bytes(&child.name)?),
            binding: SourceBinding::FixedSchema(parent.schema),
            ..SrcItem::default()
        })
    };
    let kind = match action {
        ConflictAction::Restrict => {
            let mut result = ExprList::default();
            let message = expr(ExprOp::Token(TK_STRING), Some(FK_MESSAGE))?;
            expr_list_append(
                &mut result,
                node(context, ExprOp::Raise(RaiseAction::Abort), message, None)?,
            )?;
            let sources = source()?;
            let select = context.with_parse(|parse| {
                // This SELECT belongs to the cached trigger's own id namespace.
                let saved = mem::take(&mut parse.next_select_id);
                let select = select_new(
                    parse,
                    SelectSpec {
                        result: Some(result),
                        sources,
                        predicate,
                        group_by: ExprList::default(),
                        having: None,
                        order_by: ExprList::default(),
                        flags: SelectFlags::default(),
                        limit: None,
                    },
                );
                parse.next_select_id = saved;
                select
            })?;
            TriggerStepKind::Select(select)
        }
        ConflictAction::Cascade if !update => TriggerStepKind::Delete { predicate },
        ConflictAction::Cascade | ConflictAction::SetNull | ConflictAction::SetDefault => {
            TriggerStepKind::Update { set, predicate }
        }
        _ => return Err(internal("invalid referential action")),
    };
    let next_select_id = u32::from(matches!(&kind, TriggerStepKind::Select(_)));
    let mut steps = Vec::new();
    steps.try_reserve_exact(1)?;
    steps.push(TriggerStep {
        kind,
        target: Some(copy_bytes(&child.name)?),
        source: source()?,
        conflict: ConflictAction::None,
        span: Box::default(),
    });
    let trigger = Trigger {
        name: Box::default(),
        table: copy_bytes(&parent.name)?,
        op: event,
        timing: Default::default(),
        returning: false,
        next_select_id,
        when,
        columns: None,
        schema: parent.schema,
        table_schema: parent.schema,
        steps,
    };
    context
        .cache_foreign_key_action(target.db, key_id, event, trigger)
        .map(Some)
}

pub(crate) fn fk_actions<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    target: TriggerTable,
    changes: Option<&ExprList>,
    old: Register,
    (columns, rowid): (Option<&[Option<usize>]>, bool),
    inherited: Option<&ReturningScope>,
) -> DbResult<()> {
    if !enforce_keys(context) {
        return Ok(());
    }
    let parent = context.catalog_table_owned(target.db, target.id)?;
    for id in fk_references(context, target)? {
        let key = key_snapshot(context, target.db, id)?;
        if columns.is_some_and(|columns| !fk_parent_is_modified(&parent, &key, columns, rowid)) {
            continue;
        }
        if let Some((id, trigger)) =
            fk_action_trigger(context, &mut lowerer.0, target, id, &key, changes.is_some())?
        {
            code_row_trigger_direct(
                context,
                lowerer,
                TriggerDefinition::ForeignKey(id, &trigger),
                target,
                RowTriggerCall {
                    row: old,
                    conflict: ConflictAction::Abort,
                    ignore: ZERO,
                },
                inherited,
            )?;
        }
    }
    parse_status(context)
}

pub(crate) fn fk_drop_table<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &SrcList,
    target: TriggerTable,
) -> DbResult<()> {
    if !enforce_keys(context) {
        return Ok(());
    }
    let Some(outgoing) = outgoing_count(context, target)? else {
        return Ok(());
    };
    let defer_all = context
        .connection()
        .flags
        .contains(ConnectionFlags::DEFER_FOREIGN_KEYS);
    let skip = if fk_references(context, target)?.is_empty() {
        let mut deferred = false;
        for ordinal in 0..outgoing {
            let id = outgoing_id(context, target, ordinal)?;
            if defer_all || context.catalog_foreign_key(target.db, id)?.deferred {
                deferred = true;
                break;
            }
        }
        if !deferred {
            return Ok(());
        }
        let skip = label(context)?;
        op(
            context,
            Opcode::FkIfZero,
            [Int(1), Operand::Label(skip), ZERO],
        )?;
        Some(skip)
    } else {
        None
    };
    let item = source
        .0
        .first()
        .filter(|_| source.0.len() == 1)
        .ok_or_else(|| internal("missing DROP TABLE target"))?;
    let source = singleton_source(lowerer.0.duplicate_source(item)?)?;
    let saved = context.with_parse(|parse| Ok(mem::replace(&mut parse.disable_triggers, true)))?;
    let result = delete_from(
        context,
        lowerer,
        source,
        None,
        ExprList::default(),
        None,
        None,
    );
    context.with_parse(|parse| {
        parse.disable_triggers = saved;
        Ok(())
    })?;
    result?;
    if !defer_all {
        let clean = label(context)?;
        op(
            context,
            Opcode::FkIfZero,
            [ZERO, Operand::Label(clean), ZERO],
        )?;
        halt_foreign_key(context)?;
        context.resolve_label(clean)?;
    }
    if let Some(skip) = skip {
        context.resolve_label(skip)?;
    }
    Ok(())
}

fn fk_trigger_delete(key: &mut FKey, release_trigger: &mut impl FnMut(TriggerId)) {
    for id in mem::take(&mut key.action_triggers).into_iter().flatten() {
        release_trigger(id);
    }
}

/// Invalidate one database's synthetic trigger identities before exposing its new schema generation.
pub fn fk_clear_trigger_cache<'a>(
    tables: impl IntoIterator<Item = &'a mut Table>,
    mut release_trigger: impl FnMut(TriggerId),
) {
    for table in tables {
        if let TableKind::Ordinary { foreign_keys, .. } = &mut table.kind {
            for key in foreign_keys {
                fk_trigger_delete(key, &mut release_trigger);
            }
        }
    }
}

/// The schema owner supplies the live outgoing ids in table order and removes
/// their arena entries after the reverse catalog links have been unlinked.
pub fn fk_delete(
    schema: &mut Schema,
    table: &mut Table,
    outgoing: &[ForeignKeyId],
    mut release_trigger: impl FnMut(TriggerId),
) -> DbResult<()> {
    let TableKind::Ordinary { foreign_keys, .. } = &mut table.kind else {
        return Err(internal(
            "foreign keys can only belong to an ordinary table",
        ));
    };
    if outgoing.len() != foreign_keys.len() {
        return Err(internal(
            "foreign key identity count does not match the table",
        ));
    }
    let mut updates: Vec<(Box<[u8]>, Vec<ForeignKeyId>)> = Vec::new();
    updates.try_reserve_exact(outgoing.len())?;
    for (key, &id) in foreign_keys.iter().zip(outgoing) {
        let bucket = if let Some(pos) = updates
            .iter()
            .position(|(name, _)| name.eq_ignore_ascii_case(&key.parent_name))
        {
            &mut updates[pos].1
        } else {
            let existing = schema
                .foreign_keys
                .find(&key.parent_name)
                .ok_or_else(|| internal("foreign key has no reverse catalog link"))?;
            let mut remaining = Vec::new();
            remaining.try_reserve_exact(existing.len())?;
            remaining.extend_from_slice(existing);
            updates.push((copy_bytes(&key.parent_name)?, remaining));
            &mut updates
                .last_mut()
                .ok_or_else(|| internal("missing foreign key catalog update"))?
                .1
        };
        let slot = bucket
            .iter()
            .position(|&entry| entry == id)
            .ok_or_else(|| internal("foreign key identity not linked to its parent"))?;
        bucket.remove(slot);
    }
    for (name, keys) in updates {
        let new = if keys.is_empty() { None } else { Some(keys) };
        schema
            .foreign_keys
            .insert(name, new)
            .map_err(|(error, _)| error)?;
    }
    for mut key in mem::take(foreign_keys) {
        fk_trigger_delete(&mut key, &mut release_trigger);
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::auth::SQLITE_READ;
    use crate::delete::tests::{self as dml, Host, CHILD, INDEX, PARENT, SECOND_CHILD};
    use crate::delete::SQLITE_DELETE;
    use core::sqliteint::{ColumnType, IndexKind, Pc, SchemaId, SchemaRoot, TableFlags, TableId};

    fn column(name: &[u8]) -> Column {
        Column {
            name: name.into(),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Text,
            not_null: ConflictAction::None,
            size_estimate: 1,
            name_hash: 0,
            default_index: None,
            flags: ColumnFlags::default(),
        }
    }

    fn key(parent: &[u8], columns: &[(u16, Option<&[u8]>)]) -> FKey {
        FKey {
            child: TableId(8),
            parent_name: parent.into(),
            columns: columns
                .iter()
                .map(|(child_index, parent)| ForeignKeyColumn {
                    child_index: *child_index,
                    parent_name: parent.map(Box::from),
                })
                .collect(),
            deferred: false,
            on_delete: ConflictAction::Cascade,
            on_update: ConflictAction::None,
            action_triggers: [None; 2],
        }
    }

    pub(crate) fn unique_index() -> Index {
        Index {
            name: b"u".as_slice().into(),
            columns: vec![
                IndexedColumn::Column(0),
                IndexedColumn::Column(1),
                IndexedColumn::Rowid,
            ],
            row_estimates: vec![20, 10, 0],
            table: TableId(7),
            affinities: vec![Affinity::Text, Affinity::Text, Affinity::Integer],
            schema: SchemaId(0),
            sort_orders: vec![Default::default(); 3],
            collations: (0..3).map(|_| KeyCollation::IntrinsicBinary).collect(),
            predicate: None,
            expressions: ExprList::default(),
            root: SchemaRoot::Page(3),
            row_size_estimate: 0,
            key_columns: 2,
            on_error: ConflictAction::Abort,
            kind: IndexKind::Unique,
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

    fn child_table(keys: Vec<FKey>) -> Table {
        Table {
            name: b"child".as_slice().into(),
            columns: Vec::new(),
            indexes: Vec::new(),
            affinities: Vec::new(),
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Page(4),
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 0,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: ConflictAction::None,
            kind: TableKind::Ordinary {
                add_column_offset: 0,
                defaults: ExprList::default(),
                foreign_keys: keys,
            },
            triggers: Vec::new(),
            schema: SchemaId(0),
            column_hashes: [0; 16],
        }
    }

    fn composite_key(deferred: bool) -> Host {
        let mut host = Host::new();
        host.flags = ConnectionFlags::FOREIGN_KEYS;
        host.parent.columns = vec![
            dml::column(b"a", Affinity::Text),
            dml::column(b"b", Affinity::Text),
        ];
        host.parent.non_virtual_columns = 2;
        host.parent.indexes = vec![INDEX];
        host.index = Some(unique_index());
        host.child.columns = vec![
            dml::column(b"x", Affinity::Text),
            dml::column(b"y", Affinity::Text),
        ];
        host.child.non_virtual_columns = 2;
        let mut fk = key(b"p", &[(0, Some(b"b")), (1, Some(b"a"))]);
        fk.deferred = deferred;
        fk.on_delete = ConflictAction::None;
        host.add_key(fk);
        host
    }

    fn insert_fk_probe(host: &mut Host, multi_write: bool) -> DbResult<Arc<vm::Program>> {
        dml::compile(host, |ctx, lowerer| {
            ctx.begin_write_operation(DbId::MAIN, multi_write)?;
            let row = ctx.alloc_registers(NonZeroU32::new(3).unwrap())?;
            fk_check(
                ctx,
                lowerer,
                TriggerTable {
                    db: DbId::MAIN,
                    id: CHILD,
                },
                FkRow::New(row),
                None,
                false,
            )
        })
    }

    #[test]
    fn composite_parent_authorization_finishes_in_index_order_after_a_denial() {
        let mut host = composite_key(false);
        host.deny_parent_read = Some(b"a");
        let err = insert_fk_probe(&mut host, false).err().unwrap();
        assert_eq!(
            err,
            DbError::new(ResultCode::AUTH, "access to p.a is prohibited")
        );
        assert_eq!(
            host.parent_reads
                .iter()
                .map(Box::as_ref)
                .collect::<Vec<_>>(),
            [b"a", b"b"]
        );
    }

    #[test]
    fn parent_key_callbacks_continue_after_invalid_results_but_not_host_errors() {
        for fatal in [false, true] {
            let mut host = composite_key(false);
            host.parent.columns.push(dml::column(b"c", Affinity::Text));
            host.parent.non_virtual_columns = 3;
            host.child.columns.push(dml::column(b"z", Affinity::Text));
            host.child.non_virtual_columns = 3;
            let index = host.index.as_mut().unwrap();
            index.columns.insert(2, IndexedColumn::Column(2));
            index.collations.insert(2, KeyCollation::IntrinsicBinary);
            index.affinities.insert(2, Affinity::Text);
            index.sort_orders.insert(2, Default::default());
            index.row_estimates.insert(2, 5);
            index.key_columns = 3;
            let TableKind::Ordinary { foreign_keys, .. } = &mut host.child.kind else {
                unreachable!()
            };
            foreign_keys[0].columns.push(ForeignKeyColumn {
                child_index: 2,
                parent_name: Some(Box::from(b"c".as_slice())),
            });
            host.fk_authorizer = Some(if fatal {
                |req| match req.detail2 {
                    Some(b"b") => Err(DbError::new(ResultCode::ERROR, "authorizer host failed")),
                    _ => Ok(AuthorizerDecision::Deny),
                }
            } else {
                |req| match req.detail2 {
                    Some(b"b") => AuthorizerDecision::try_from(9),
                    _ => Ok(AuthorizerDecision::Deny),
                }
            });
            let err = insert_fk_probe(&mut host, false).err().unwrap();
            let calls: Vec<_> = host
                .fk_auth_calls
                .iter()
                .map(|(action, table, column)| (*action, table.as_ref(), column.as_deref()))
                .collect();
            let expected = [
                (SQLITE_READ, b"p".as_slice(), Some(b"a".as_slice())),
                (SQLITE_READ, b"p".as_slice(), Some(b"b".as_slice())),
                (SQLITE_READ, b"p".as_slice(), Some(b"c".as_slice())),
            ];
            if fatal {
                assert_eq!(calls, expected[..2]);
                assert_eq!(
                    err,
                    DbError::new(ResultCode::ERROR, "authorizer host failed")
                );
            } else {
                assert_eq!(calls, expected);
                assert_eq!(
                    err,
                    DbError::new(ResultCode::AUTH, "access to p.c is prohibited")
                );
            }
        }
    }

    #[test]
    fn parent_key_denial_does_not_skip_the_next_eligible_foreign_key() {
        let mut host = composite_key(false);
        let mut deferred = key(b"p", &[(0, Some(b"a")), (1, Some(b"b"))]);
        deferred.deferred = true;
        host.add_key(deferred);
        host.deny_parent_read = Some(b"a");
        let err = insert_fk_probe(&mut host, false).err().unwrap();
        assert_eq!(
            err,
            DbError::new(ResultCode::AUTH, "access to p.a is prohibited")
        );
        let columns: Vec<_> = host.parent_reads.iter().map(Box::as_ref).collect();
        assert_eq!(columns, [b"a", b"b", b"a", b"b"]);
    }

    fn two_children(action: ConflictAction) -> Host {
        let mut host = Host::new();
        host.flags = ConnectionFlags::FOREIGN_KEYS;
        host.parent.columns = vec![dml::column(b"id", Affinity::Integer)];
        host.parent.non_virtual_columns = 1;
        host.parent.integer_primary_key_column = Some(0);
        host.child.columns = vec![dml::column(b"x", Affinity::Integer)];
        host.child.non_virtual_columns = 1;
        let mut second = child_table(Vec::new());
        second.name = b"other".as_slice().into();
        second.root = SchemaRoot::Page(5);
        second.columns = vec![dml::column(b"y", Affinity::Integer)];
        second.non_virtual_columns = 1;
        host.schema
            .tables
            .insert(second.name.clone(), Some(SECOND_CHILD))
            .unwrap();
        host.second_child = Some(second);
        for child in [CHILD, SECOND_CHILD] {
            let mut fk = key(b"p", &[(0, None)]);
            fk.child = child;
            fk.on_delete = action;
            host.add_key(fk);
        }
        host
    }

    #[test]
    fn child_scans_prune_later_reads_and_preserve_the_first_error() {
        for fatal in [false, true] {
            let mut host = two_children(ConflictAction::None);
            host.fk_authorizer = Some(if fatal {
                |req| {
                    if req.action == SQLITE_READ && req.detail1 == Some(b"other") {
                        Err(DbError::new(ResultCode::ERROR, "authorizer host failed"))
                    } else {
                        Ok(AuthorizerDecision::Allow)
                    }
                }
            } else {
                |req| match (req.action, req.detail1) {
                    (SQLITE_READ, Some(b"other")) => Ok(AuthorizerDecision::Deny),
                    (SQLITE_READ, Some(b"child")) => AuthorizerDecision::try_from(9),
                    _ => Ok(AuthorizerDecision::Allow),
                }
            });
            let err = dml::delete(&mut host, b"p", None).err().unwrap();
            let reads: Vec<_> = host
                .fk_auth_calls
                .iter()
                .filter(|(action, _, _)| *action == SQLITE_READ)
                .map(|(_, table, column)| (table.as_ref(), column.as_deref().unwrap()))
                .collect();
            if fatal {
                assert_eq!(
                    err,
                    DbError::new(ResultCode::ERROR, "authorizer host failed")
                );
            } else {
                assert_eq!(
                    err,
                    DbError::new(ResultCode::AUTH, "access to other.y is prohibited")
                );
            }
            assert_eq!(reads, [(b"other".as_slice(), b"y".as_slice())]);
        }
    }

    #[test]
    fn cascade_prepare_continues_authorizing_actions_and_retains_the_first_error() {
        for second_denied in [false, true] {
            let mut host = two_children(ConflictAction::Cascade);
            host.fk_authorizer = Some(if second_denied {
                |req| match (req.action, req.detail1) {
                    (SQLITE_DELETE, Some(b"other")) => Ok(AuthorizerDecision::Deny),
                    (SQLITE_DELETE, Some(b"child")) => AuthorizerDecision::try_from(9),
                    _ => Ok(AuthorizerDecision::Allow),
                }
            } else {
                |req| match (req.action, req.detail1) {
                    (SQLITE_DELETE, Some(b"other")) => Ok(AuthorizerDecision::Deny),
                    _ => Ok(AuthorizerDecision::Allow),
                }
            });
            let err = dml::compile(&mut host, |ctx, lowerer| {
                let result = delete_from(
                    ctx,
                    lowerer,
                    dml::target(b"p"),
                    None,
                    ExprList::default(),
                    None,
                    None,
                );
                ctx.with_vdbe(|vdbe| {
                    assert!(vdbe.code().metadata.subprograms.is_empty());
                    Ok(())
                })?;
                result
            })
            .err()
            .unwrap();
            assert_eq!(err, DbError::new(ResultCode::AUTH, "not authorized"));
            let deletes: Vec<_> = host
                .fk_auth_calls
                .iter()
                .filter(|(action, _, _)| *action == SQLITE_DELETE)
                .map(|(_, table, _)| table.as_ref())
                .collect();
            assert_eq!(deletes, [b"p".as_slice(), b"other", b"child"]);
        }
    }

    #[test]
    fn oldmask_mismatch_does_not_skip_outgoing_parent_reads() {
        let mut host = Host::new();
        host.flags = ConnectionFlags::FOREIGN_KEYS;
        host.fk_authorizer = Some(|_| Ok(AuthorizerDecision::Allow));
        host.parent.columns = vec![dml::column(b"a", Affinity::Integer)];
        host.parent.non_virtual_columns = 1;
        host.child.columns = vec![dml::column(b"x", Affinity::Integer)];
        host.child.non_virtual_columns = 1;
        host.child.integer_primary_key_column = Some(0);
        let mut outgoing = key(b"child", &[(0, None)]);
        outgoing.child = PARENT;
        outgoing.on_delete = ConflictAction::None;
        host.add_key(outgoing);
        host.add_key(key(b"p", &[(0, Some(b"a"))]));

        let err = dml::delete(&mut host, b"p", None).err().unwrap();
        assert_eq!(
            err,
            DbError::new(
                ResultCode::ERROR,
                "foreign key mismatch - \"child\" referencing \"p\""
            )
        );
        assert!(host.fk_auth_calls.iter().any(|(action, table, column)| {
            *action == SQLITE_READ && table.as_ref() == b"child" && column.as_deref() == Some(b"x")
        }));
    }

    #[test]
    fn composite_null_bypasses_the_lookup_and_both_violation_paths() {
        for (deferred, multi_write) in [(false, false), (false, true), (true, false)] {
            let program = insert_fk_probe(&mut composite_key(deferred), multi_write).unwrap();
            let ops = program.instructions();
            let nulls: Vec<_> = ops.iter().filter(|i| i.opcode == Opcode::IsNull).collect();
            assert_eq!(
                nulls.iter().map(|i| i.p1).collect::<Vec<_>>(),
                [Reg(Register(3)), Reg(Register(2))]
            );
            let (found_at, found) = ops
                .iter()
                .enumerate()
                .find(|(_, i)| i.opcode == Opcode::Found)
                .unwrap();
            assert!(matches!(found.p4, P4::Int32(2)));
            let close = found.p2.as_address().unwrap();
            assert!(nulls.iter().all(|i| i.p2 == found.p2));
            assert_eq!(close, Pc((found_at + 2) as u32));
            assert_eq!(program.instruction(close).unwrap().opcode, Opcode::Close);
            let violation = &ops[found_at + 1];
            if deferred || multi_write {
                assert_eq!(
                    (violation.opcode, violation.p1, violation.p2),
                    (Opcode::FkCounter, Int(i32::from(deferred)), Int(1))
                );
            } else {
                assert_eq!(
                    (violation.opcode, violation.p1),
                    (Opcode::Halt, Int(CONSTRAINT_FOREIGNKEY.0))
                );
            }
        }
    }

    #[test]
    fn drop_checks_immediate_violations_before_unlinking_the_table() {
        let mut host = composite_key(false);
        let program = dml::compile(&mut host, |ctx, lowerer| {
            fk_drop_table(
                ctx,
                lowerer,
                &dml::target(b"p"),
                TriggerTable {
                    db: DbId::MAIN,
                    id: PARENT,
                },
            )?;
            emit(
                ctx,
                Opcode::DropTable,
                [Operand::Database(DbId::MAIN), ZERO, ZERO],
                P4::Bytes(Arc::from(&b"p"[..])),
                0,
            )?;
            Ok(())
        })
        .unwrap();
        let ops = program.instructions();
        let drop = ops
            .iter()
            .position(|i| i.opcode == Opcode::DropTable)
            .unwrap();
        let [check, halt] = &ops[drop - 2..drop] else {
            unreachable!()
        };
        assert_eq!(
            (check.opcode, check.p1, check.p2),
            (Opcode::FkIfZero, ZERO, Operand::Address(Pc(drop as u32)))
        );
        assert_eq!(
            (halt.opcode, halt.p1),
            (Opcode::Halt, Int(CONSTRAINT_FOREIGNKEY.0))
        );
        assert!(ops[..drop - 2]
            .iter()
            .any(|i| i.opcode == Opcode::FkCounter && i.p1 == ZERO && i.p2 == Int(1)));
    }

    #[test]
    fn cascade_uses_parent_affinity_at_the_expression_depth_limit() {
        let mut host = Host::new();
        host.flags = ConnectionFlags::FOREIGN_KEYS.union(ConnectionFlags::COUNT_ROWS);
        // OLD.a = +x has depth three; wrapping OLD.a would exceed the limit.
        host.limits[EXPR_DEPTH_LIMIT] = 3;
        host.parent.columns = vec![dml::column(b"a", Affinity::Text)];
        host.parent.non_virtual_columns = 1;
        host.parent.indexes = vec![INDEX];
        let mut index = unique_index();
        index.columns.remove(1);
        index.collations.remove(1);
        index.sort_orders.remove(1);
        index.affinities.remove(1);
        index.row_estimates.remove(1);
        index.key_columns = 1;
        host.index = Some(index);
        host.child.columns = vec![dml::column(b"x", Affinity::Integer)];
        host.child.non_virtual_columns = 1;
        host.add_key(key(b"p", &[(0, Some(b"a"))]));

        let program = dml::delete(&mut host, b"p", None).unwrap();
        let id = program
            .instructions()
            .iter()
            .find_map(|op| match op.p4 {
                P4::SubProgram(id) if op.opcode == Opcode::Program => Some(id),
                _ => None,
            })
            .expect("ON DELETE CASCADE program");
        let body = &program.subprogram(id).unwrap().program;
        let ops = body.instructions();
        let old = ops.iter().find(|i| i.opcode == Opcode::Param).unwrap();
        assert_eq!(old.p1, Int(1));
        let compare = ops
            .iter()
            .find(|i| i.opcode == Opcode::Ne && (i.p1 == old.p2 || i.p3 == old.p2))
            .unwrap();
        assert_eq!(
            compare.p5 & u16::from(core::sqliteint::SQLITE_AFF_MASK),
            Affinity::Text as u16
        );
        assert!(ops
            .iter()
            .any(|i| i.opcode == Opcode::Delete && matches!(i.p4, P4::Table(CHILD))));
        dml::execution::cascade_rows(&mut host, program);
    }

    #[test]
    fn explicit_fk_mapping_follows_index_order_and_rejects_nonmatching_collations() {
        let fk = key(b"p", &[(4, Some(b"B")), (5, Some(b"a"))]);
        let mut columns = [column(b"A"), column(b"b")];
        let mut index = unique_index();
        let mut mapping = Vec::with_capacity(2);
        assert!(matching_index(&columns, &fk, &index, &mut mapping).unwrap());
        assert_eq!(
            mapping,
            [
                KeyColumn {
                    parent: 0,
                    child: 5
                },
                KeyColumn {
                    parent: 1,
                    child: 4
                }
            ]
        );

        columns[1].collation = Some(b"NoCase".as_slice().into());
        assert!(!matching_index(&columns, &fk, &index, &mut mapping).unwrap());
        index.collations[1] = KeyCollation::Named(b"NOCASE".as_slice().into());
        assert!(matching_index(&columns, &fk, &index, &mut mapping).unwrap());
        index.predicate = Some(expr_alloc(ExprOp::Token(TK_NULL), None, false).unwrap());
        assert!(!matching_index(&columns, &fk, &index, &mut mapping).unwrap());
        index.predicate = None;
        index.columns[0] = IndexedColumn::Expression;
        assert!(!matching_index(&columns, &fk, &index, &mut mapping).unwrap());
    }

    #[test]
    fn implicit_fk_requires_the_primary_index_and_preserves_child_order() {
        let fk = key(b"p", &[(4, None), (5, None)]);
        let mut columns = [column(b"a"), column(b"b")];
        columns[0].collation = Some(b"NOCASE".as_slice().into());
        let mut index = unique_index();
        let mut mapping = Vec::with_capacity(2);
        assert!(!matching_index(&columns, &fk, &index, &mut mapping).unwrap());
        index.kind = IndexKind::PrimaryKey;
        assert!(matching_index(&columns, &fk, &index, &mut mapping).unwrap());
        assert_eq!(
            mapping,
            [
                KeyColumn {
                    parent: 0,
                    child: 4
                },
                KeyColumn {
                    parent: 1,
                    child: 5
                }
            ]
        );
        index.key_columns = 1;
        assert!(!matching_index(&columns, &fk, &index, &mut mapping).unwrap());
    }

    #[test]
    fn cache_invalidation_and_child_removal_keep_other_reverse_links_in_order() {
        let mut first = key(b"Parent", &[(0, None)]);
        first.action_triggers = [Some(TriggerId(4)), Some(TriggerId(5))];
        let mut second = key(b"pARENT", &[(1, None)]);
        second.action_triggers = [None, Some(TriggerId(6))];
        let mut child = child_table(vec![first, second]);
        let mut schema = Schema::default();
        let ids = [
            ForeignKeyId(9),
            ForeignKeyId(8),
            ForeignKeyId(7),
            ForeignKeyId(6),
        ];
        schema
            .foreign_keys
            .insert(b"parent".as_slice().into(), Some(ids.to_vec()))
            .unwrap();
        let mut released = Vec::new();

        fk_clear_trigger_cache([&mut child], |id| released.push(id));
        fk_clear_trigger_cache([&mut child], |id| released.push(id));
        assert_eq!(released, [TriggerId(4), TriggerId(5), TriggerId(6)]);
        assert_eq!(schema.foreign_keys.find(b"PARENT").unwrap(), &ids);

        assert!(fk_delete(&mut schema, &mut child, &[ids[1], ForeignKeyId(99)], |_| {}).is_err());
        assert_eq!(schema.foreign_keys.find(b"parent").unwrap(), &ids);
        fk_delete(&mut schema, &mut child, &[ids[1], ids[3]], |_| {
            panic!("already invalidated")
        })
        .unwrap();
        assert_eq!(
            schema.foreign_keys.find(b"parent").unwrap(),
            &[ids[0], ids[2]]
        );
        assert!(
            matches!(child.kind, TableKind::Ordinary { foreign_keys, .. } if foreign_keys.is_empty())
        );
    }

    #[test]
    fn drop_lookup_uses_schema_aliases_without_crossing_database_boundaries() {
        let mut schema = Schema::default();
        schema
            .tables
            .insert(b"sqlite_temp_master".as_slice().into(), Some(TableId(1)))
            .unwrap();
        assert_eq!(
            find_loaded_parent(&schema, DbId::TEMP, b"SQLite_Schema"),
            Some(TableId(1))
        );
        assert_eq!(
            find_loaded_parent(&schema, DbId::MAIN, b"sqlite_schema"),
            None
        );
        assert_eq!(find_loaded_parent(&schema, DbId::TEMP, b"missing"), None);
    }

    #[test]
    fn old_column_mask_saturates_past_bit_31_and_affinity_uses_parent_rules() {
        assert_eq!(column_mask(31), 0x8000_0000);
        assert_eq!(column_mask(32), u32::MAX);
        assert_eq!(column_mask(u16::MAX), u32::MAX);
        assert!(!fk_uses_lhs_affinity(Affinity::Text, Affinity::Integer));
        assert!(!fk_uses_lhs_affinity(Affinity::Text, Affinity::Blob));
        assert!(fk_uses_lhs_affinity(Affinity::Blob, Affinity::Text));
        assert!(fk_uses_lhs_affinity(Affinity::Integer, Affinity::Text));
    }
}
