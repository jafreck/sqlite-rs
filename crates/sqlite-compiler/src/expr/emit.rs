//! Lower resolved expressions into the current VDBE draft.

use std::{mem, num::NonZeroU32, rc::Rc, sync::Arc};

use core::sqliteint::{
    Affinity, AggInfo, AggInfoId, CollationLookup, CollationLookupMode, Column, ColumnFlags,
    ConflictAction, ConnectionFlags, CursorId, DbError, DbFlags, DbId, DbResult, Encoding, Expr,
    ExprArguments, ExprCodeListFlags, ExprDetail, ExprFlags, ExprList, ExprListItem, ExprListRef,
    ExprLiteral, ExprNameKind, ExprOp, FuncDef, FunctionImplementation, Index, IndexedColumn,
    InlineFunction, NameFlags, Pc, PrepareFlags, RaiseAction, Register, ResultCode, Select, Table,
    TableFlags, TableId, TableKind, Value, OPFLAG_BYTELENARG, OPFLAG_NOCHNG, SQLITE_FUNC_DIRECT,
    SQLITE_FUNC_INTERNAL, SQLITE_FUNC_NEEDCOLL, SQLITE_FUNC_UNSAFE, SQLITE_JUMPIFNULL,
    SQLITE_NULLEQ, SQLITE_RESULT_SUBTYPE, XN_ROWID,
};
use core::vdbemem::{value_from_expr, ValueEnvironment, ValueSettings};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_BETWEEN, TK_BITAND, TK_BITNOT, TK_BITOR, TK_BLOB,
    TK_CASE, TK_CAST, TK_COLLATE, TK_COLUMN, TK_CONCAT, TK_EQ, TK_EXISTS, TK_FLOAT, TK_FUNCTION,
    TK_GE, TK_GT, TK_ID, TK_IF_NULL_ROW, TK_IN, TK_INTEGER, TK_IS, TK_ISNOT, TK_ISNULL, TK_LE,
    TK_LSHIFT, TK_LT, TK_MINUS, TK_NE, TK_NOT, TK_NOTNULL, TK_NULL, TK_NULLS, TK_OR, TK_PLUS,
    TK_REGISTER, TK_REM, TK_RSHIFT, TK_SELECT, TK_SELECT_COLUMN, TK_SLASH, TK_SPAN, TK_STAR,
    TK_STRING, TK_TRIGGER, TK_TRUEFALSE, TK_TRUTH, TK_UMINUS, TK_UPLUS, TK_VARIABLE, TK_VECTOR,
};
use vm::{Instruction, Label, Opcode, Operand, P4};

use super::analysis_subqueries::{self, expr_eval_rhs_first, expr_simplified_and_or};
use super::ast_affinity::{
    binary_compare_p5, expr_skip_collate_and_likely as skip_collate_and_likely,
    expr_vector_register, with_binary_comparison_collation, with_expr_collation,
};
use super::matching_aggregates::{
    expr_compare, expr_implies_expr, expr_implies_non_null_row, get_temp_range, get_temp_reg,
    release_temp_range, release_temp_reg, ExprComparison,
};
use crate::build::catalog::authorize_column_default;
use crate::spine::{select_row, CompileContext};

const LENGTH_LIMIT: usize = 0;
const EXPR_DEPTH_LIMIT: usize = 3;

/// Operations owned by AST, resolver and SELECT/IN lowering. Both IN exits
/// are jump operands (an address or a forward label); a match falls through.
pub(crate) trait ExprEmitServices {
    fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr>;
    fn database_for_table(
        &self,
        context: &CompileContext<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<DbId> {
        context.table_database(table)
    }
    fn aggregate(&self, id: AggInfoId) -> DbResult<&AggInfo>;
    fn code_subselect(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<Register>;
    fn code_in(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        expr: &Expr,
        if_false: Operand,
        if_null: Operand,
        state: &mut ExprCodeState,
    ) -> DbResult<()>;
}

#[derive(Clone, Copy)]
pub(crate) enum SelfTable {
    Cursor(CursorId),
    Registers(Register),
}

#[derive(Default)]
pub(crate) struct ExprCodeState {
    self_table: Option<SelfTable>,
    computing_generated: Vec<(TableId, usize)>,
    available_generated: Vec<(TableId, usize)>,
}

impl ExprCodeState {
    pub(crate) fn has_self_table(&self) -> bool {
        self.self_table.is_some()
    }
}

/// Lowers expressions into one VDBE draft.
pub(crate) struct ExprEmitter<'a, 'scope, 'sql, 'draft> {
    context: &'a mut CompileContext<'scope, 'sql, 'draft>,
    services: &'a mut dyn ExprEmitServices,
    state: ExprCodeState,
}

type Temp = (Register, Option<Register>);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: impl Into<std::borrow::Cow<'static, str>>) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

pub(crate) fn expr_collation(
    context: &mut CompileContext<'_, '_, '_>,
    expr: &Expr,
) -> DbResult<Option<P4>> {
    with_expr_collation(context, expr, |seq| {
        Ok(seq.map(|seq| P4::Collation {
            name: Arc::from(seq.name),
            encoding: seq.encoding,
        }))
    })
}

fn named_error(prefix: &[u8], name: &[u8], suffix: &[u8]) -> DbError {
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(
        prefix
            .len()
            .saturating_add(name.len())
            .saturating_add(suffix.len()),
    ) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(name);
    message.extend_from_slice(suffix);
    DbError::from_bytes(ResultCode::ERROR, message)
}

fn offset(reg: Register, offset: usize) -> DbResult<Register> {
    u32::try_from(offset)
        .ok()
        .and_then(|offset| reg.0.checked_add(offset))
        .filter(|&reg| i32::try_from(reg).is_ok())
        .map(Register)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "VDBE register range is too large"))
}

fn number(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Raise(_) => syntax::parse::TK_RAISE,
    }
}

fn original_op(expr: &Expr) -> u8 {
    if number(expr) == TK_REGISTER {
        expr.op2
    } else {
        number(expr)
    }
}

fn children(expr: &Expr) -> DbResult<(&Expr, &Expr)> {
    Ok((
        left(expr)?,
        expr.right
            .as_deref()
            .ok_or_else(|| internal("missing right operand"))?,
    ))
}

fn left(expr: &Expr) -> DbResult<&Expr> {
    expr.left
        .as_deref()
        .ok_or_else(|| internal("missing left operand"))
}

fn literal(expr: &Expr) -> DbResult<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Ok(bytes),
        _ => Err(internal("missing expression token")),
    }
}

fn args(expr: &Expr) -> &[ExprListItem] {
    match &expr.arguments {
        ExprArguments::List(list) => &list.0,
        _ => &[],
    }
}

fn select(expr: &Expr) -> DbResult<&Select> {
    match &expr.arguments {
        ExprArguments::Select(select) => Ok(select),
        _ => Err(internal("missing SELECT expression body")),
    }
}

fn column(table: &Table, index: usize) -> DbResult<&Column> {
    table
        .columns
        .get(index)
        .ok_or_else(|| internal("column index out of range"))
}

fn table_id(expr: &Expr) -> Option<TableId> {
    match expr.detail {
        ExprDetail::Table(id) => id,
        _ => None,
    }
}

fn storage_column(table: &Table, index: i32) -> DbResult<i32> {
    if index == i32::from(XN_ROWID) {
        return Ok(index);
    }
    let index = usize::try_from(index).map_err(|_| internal("invalid table column"))?;
    let col = column(table, index)?;
    let virtual_before = table.columns[..index]
        .iter()
        .filter(|col| col.flags.contains(ColumnFlags::VIRTUAL))
        .count();
    let storage = if col.flags.contains(ColumnFlags::VIRTUAL) {
        usize::from(table.non_virtual_columns) + virtual_before
    } else {
        index - virtual_before
    };
    i32::try_from(storage).map_err(|_| internal("storage column out of range"))
}

fn column_expr<'a>(table: &'a Table, col: &Column) -> DbResult<Option<&'a Expr>> {
    match (&table.kind, col.default_index) {
        (TableKind::Ordinary { defaults, .. }, Some(index)) => defaults
            .0
            .get(usize::from(index.get() - 1))
            .map(|entry| Some(&entry.expr))
            .ok_or_else(|| internal("column expression index out of range")),
        _ => Ok(None),
    }
}

pub(crate) fn expr_to_register(mut expr: &mut Expr, register: Register) -> DbResult<()> {
    loop {
        if expr.flags.contains(ExprFlags::UNLIKELY) {
            let ExprArguments::List(list) = &mut expr.arguments else {
                return Err(internal("missing likelihood arguments"));
            };
            expr = &mut list
                .0
                .first_mut()
                .ok_or_else(|| internal("missing likelihood argument"))?
                .expr;
        } else if expr.flags.contains(ExprFlags::SKIP) && number(expr) == TK_COLLATE {
            expr = expr
                .left
                .as_deref_mut()
                .ok_or_else(|| internal("missing COLLATE operand"))?;
        } else {
            break;
        }
    }
    let id = Operand::Register(register).as_i32()?;
    if id == 0 || (number(expr) == TK_REGISTER && expr.table_or_register != id) {
        return Err(internal("invalid expression register replacement"));
    }
    if number(expr) != TK_REGISTER {
        expr.op2 = number(expr);
        expr.op = ExprOp::Register;
        expr.table_or_register = id;
        expr.flags.remove(ExprFlags::SKIP);
    }
    Ok(())
}

struct Compare {
    opcode: Opcode,
    null_equal: bool,
    commuted: bool,
}

impl Compare {
    fn new(expr: &Expr) -> Option<Self> {
        Some(Self {
            opcode: match number(expr) {
                TK_EQ | TK_IS => Opcode::Eq,
                TK_NE | TK_ISNOT => Opcode::Ne,
                TK_LT => Opcode::Lt,
                TK_LE => Opcode::Le,
                TK_GT => Opcode::Gt,
                TK_GE => Opcode::Ge,
                _ => return None,
            },
            null_equal: matches!(number(expr), TK_IS | TK_ISNOT),
            commuted: expr.flags.contains(ExprFlags::COMMUTED),
        })
    }

    fn plain(opcode: Opcode) -> Self {
        Self {
            opcode,
            null_equal: false,
            commuted: false,
        }
    }
}

#[derive(Clone, Copy)]
enum BooleanDest {
    Value(Register),
    Jump {
        dest: Operand,
        on_true: bool,
        on_null: bool,
    },
}

#[derive(Clone, Copy)]
struct Input<'a> {
    expr: &'a Expr,
    register: Option<Register>,
}

impl<'a> From<&'a Expr> for Input<'a> {
    fn from(expr: &'a Expr) -> Self {
        Self {
            expr,
            register: None,
        }
    }
}

impl<'a, 'scope, 'sql, 'draft> ExprEmitter<'a, 'scope, 'sql, 'draft> {
    pub(crate) fn new(
        context: &'a mut CompileContext<'scope, 'sql, 'draft>,
        services: &'a mut dyn ExprEmitServices,
    ) -> Self {
        Self {
            context,
            services,
            state: ExprCodeState::default(),
        }
    }

    pub(crate) fn with_code_state<T>(
        &mut self,
        state: &mut ExprCodeState,
        emit: impl FnOnce(&mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        mem::swap(&mut self.state, state);
        let result = emit(self);
        mem::swap(&mut self.state, state);
        result
    }

    pub(crate) fn with_self_table<T>(
        &mut self,
        source: SelfTable,
        emit: impl FnOnce(&mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let saved = self.state.self_table.replace(source);
        let available = mem::take(&mut self.state.available_generated);
        let result = emit(self);
        self.state.available_generated = available;
        self.state.self_table = saved;
        result
    }

    fn emit(&mut self, op: Opcode, p1: Operand, p2: Operand, p3: Operand) -> DbResult<Pc> {
        self.emit_full(op, [p1, p2, p3], P4::None, 0)
    }

    fn emit_full(
        &mut self,
        opcode: Opcode,
        [p1, p2, p3]: [Operand; 3],
        p4: P4,
        p5: u16,
    ) -> DbResult<Pc> {
        self.context.with_vdbe(|v| {
            v.code().emit(Instruction {
                opcode,
                p1,
                p2,
                p3,
                p4,
                p5,
            })
        })
    }

    fn label(&mut self) -> DbResult<Label> {
        self.context.with_vdbe(|v| v.new_label())
    }

    fn goto(&mut self, dest: Operand) -> DbResult<()> {
        self.context
            .with_vdbe(|v| v.code().emit_goto(dest))
            .map(|_| ())
    }

    fn integer(&mut self, n: i32, target: Register) -> DbResult<()> {
        self.emit(Opcode::Integer, Int(n), Reg(target), Int(0))
            .map(|_| ())
    }

    fn null(&mut self, target: Register) -> DbResult<()> {
        self.emit(Opcode::Null, Int(0), Reg(target), Int(0))
            .map(|_| ())
    }

    fn temp_release(&mut self, reg: Option<Register>) -> DbResult<()> {
        if let Some(reg) = reg {
            self.context.with_parse(|p| {
                release_temp_reg(p, reg);
                Ok(())
            })?;
        }
        Ok(())
    }

    fn factoring<T>(
        &mut self,
        enabled: bool,
        emit: impl FnOnce(&mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let saved = self
            .context
            .with_parse(|p| Ok(mem::replace(&mut p.ok_const_factor, enabled)))?;
        let result = emit(self);
        self.context.with_parse(|p| {
            p.ok_const_factor = saved;
            Ok(())
        })?;
        result
    }

    fn alloc(&mut self, count: usize) -> DbResult<Register> {
        let count = u32::try_from(count)
            .ok()
            .and_then(NonZeroU32::new)
            .ok_or_else(|| internal("invalid register count"))?;
        self.context.alloc_registers(count)
    }

    fn table(&mut self, table: TableId) -> DbResult<&Table> {
        if CompileContext::is_transient_table_id(table) {
            return self.context.transient_table(table);
        }
        let db = self.services.database_for_table(self.context, table)?;
        self.context.catalog_table(db, table)
    }

    fn values(&self) -> DbResult<ValueSettings> {
        Ok(ValueSettings {
            length_limit: usize::try_from(self.context.connection().limits[LENGTH_LIMIT])
                .map_err(|_| internal("invalid connection length limit"))?,
            ..ValueSettings::default()
        })
    }

    fn emit_affinity(&mut self, target: Register, affinity: Affinity) -> DbResult<()> {
        self.emit_full(
            Opcode::Affinity,
            [Reg(target), Int(1), Int(0)],
            P4::Affinities(Arc::new([affinity])),
            0,
        )?;
        Ok(())
    }

    pub(crate) fn expr_code_move(
        &mut self,
        from: Register,
        to: Register,
        count: u32,
    ) -> DbResult<()> {
        let count = i32::try_from(count).map_err(|_| internal("invalid MOVE register count"))?;
        self.emit(Opcode::Move, Reg(from), Reg(to), Int(count))?;
        Ok(())
    }

    pub(crate) fn expr_code_load_index_column(
        &mut self,
        index: &Index,
        cursor: CursorId,
        position: usize,
        target: Register,
    ) -> DbResult<()> {
        match index
            .columns
            .get(position)
            .ok_or_else(|| internal("index column out of range"))?
        {
            IndexedColumn::Expression => {
                let expr = &index
                    .expressions
                    .0
                    .get(position)
                    .ok_or_else(|| internal("missing indexed expression"))?
                    .expr;
                self.with_self_table(SelfTable::Cursor(cursor), |this| {
                    this.expr_code_copy(expr, target)
                })
            }
            IndexedColumn::Column(col) => {
                self.expr_code_get_column_of_table(index.table, cursor, i32::from(*col), target)
            }
            IndexedColumn::Rowid => {
                self.expr_code_get_column_of_table(index.table, cursor, i32::from(XN_ROWID), target)
            }
        }
    }

    pub(crate) fn expr_code_get_column_of_table(
        &mut self,
        table: TableId,
        cursor: CursorId,
        index: i32,
        target: Register,
    ) -> DbResult<()> {
        self.expr_code_get_column(table, index, cursor, target, 0)?;
        Ok(())
    }

    pub(crate) fn expr_code_get_column(
        &mut self,
        table: TableId,
        index: i32,
        cursor: CursorId,
        target: Register,
        flags: u8,
    ) -> DbResult<Register> {
        if CompileContext::is_transient_table_id(table) {
            let descriptor = self.context.transient_table(table)?;
            if flags & !OPFLAG_BYTELENARG != 0 {
                return Err(internal("invalid transient column opcode flags"));
            }
            if index == i32::from(XN_ROWID) {
                self.emit(Opcode::Rowid, Cur(cursor), Reg(target), Int(0))?;
                return Ok(target);
            }
            let pos = usize::try_from(index).map_err(|_| internal("invalid transient column"))?;
            let real = column(descriptor, pos)?.affinity == Affinity::Real;
            self.emit_full(
                Opcode::Column,
                [Cur(cursor), Int(index), Reg(target)],
                P4::None,
                if real { 0 } else { flags.into() },
            )?;
            if real {
                self.emit(Opcode::RealAffinity, Reg(target), Int(0), Int(0))?;
            }
            return Ok(target);
        }
        let db = self.services.database_for_table(self.context, table)?;
        let schema_table = self.context.catalog_table(db, table)?;
        if flags & !(OPFLAG_BYTELENARG | OPFLAG_NOCHNG) != 0
            || (!schema_table.is_virtual() && flags & OPFLAG_NOCHNG != 0)
        {
            return Err(internal("invalid column opcode flags"));
        }
        if index < 0
            || schema_table
                .integer_primary_key_column
                .is_some_and(|col| i32::from(col) == index)
        {
            if index < i32::from(XN_ROWID) {
                return Err(internal("invalid rowid column"));
            }
            self.emit(Opcode::Rowid, Cur(cursor), Reg(target), Int(0))?;
            return Ok(target);
        }
        let pos = index as usize;
        let col = column(schema_table, pos)?;
        if schema_table.is_virtual() {
            self.emit_full(
                Opcode::VColumn,
                [Cur(cursor), Int(index), Reg(target)],
                P4::None,
                u16::from(flags & OPFLAG_NOCHNG),
            )?;
            return Ok(target);
        }
        if col.flags.contains(ColumnFlags::VIRTUAL) {
            self.with_self_table(SelfTable::Cursor(cursor), |this| {
                this.expr_code_generated_column(table, pos, target)
            })?;
            if flags != 0 {
                self.context.with_vdbe(|vdbe| {
                    let op = vdbe.code().last_instruction()?;
                    match op.opcode {
                        Opcode::Column => op.p5 = u16::from(flags),
                        Opcode::VColumn => op.p5 = u16::from(flags & OPFLAG_NOCHNG),
                        _ => {}
                    }
                    Ok(())
                })?;
            }
            return Ok(target);
        }
        let real = col.affinity == Affinity::Real;
        let affinity = col.affinity;
        let default = column_expr(schema_table, col)?
            .map(|expr| self.services.duplicate_expr(expr))
            .transpose()?;
        let stored = if schema_table.has_rowid() {
            storage_column(schema_table, index)?
        } else {
            self.primary_key_position(db, table, index)?
        };
        let value = if let Some(expr) = default.as_ref() {
            authorize_column_default(self.context, expr)?;
            value_from_expr(
                &self.values()?,
                Some(expr),
                self.context.connection().encoding,
                affinity,
            )?
        } else {
            None
        };
        self.emit_full(
            Opcode::Column,
            [Cur(cursor), Int(stored), Reg(target)],
            value.map_or(P4::None, |value| P4::Value(Arc::new(value))),
            if real { 0 } else { flags.into() },
        )?;
        if real {
            self.emit(Opcode::RealAffinity, Reg(target), Int(0), Int(0))?;
        }
        Ok(target)
    }

    fn primary_key_position(&mut self, db: DbId, table: TableId, column: i32) -> DbResult<i32> {
        let count = self.context.catalog_table(db, table)?.indexes.len();
        for i in 0..count {
            let id = self.context.catalog_table(db, table)?.indexes[i];
            let index = self.context.catalog_index(db, id)?;
            if index.is_primary_key() {
                let pos = index.columns.iter().position(|entry| {
                    matches!(entry, IndexedColumn::Column(col) if i32::from(*col) == column)
                });
                return pos
                    .and_then(|pos| i32::try_from(pos).ok())
                    .ok_or_else(|| internal("column missing from WITHOUT ROWID record"));
            }
        }
        Err(internal(
            "missing primary key index for WITHOUT ROWID table",
        ))
    }

    pub(crate) fn expr_code_generated_column(
        &mut self,
        table: TableId,
        index: usize,
        target: Register,
    ) -> DbResult<()> {
        let limit = self.context.connection().limits[EXPR_DEPTH_LIMIT];
        let db = self.services.database_for_table(self.context, table)?;
        let def = self.context.catalog_table(db, table)?;
        let col = column(def, index)?;
        if self.state.computing_generated.contains(&(table, index))
            || col.flags.contains(ColumnFlags::BUSY)
        {
            let error = named_error(b"generated column loop on \"", &col.name, b"\"");
            self.clear_generated_error_offset()?;
            return Err(error);
        }
        if i32::try_from(self.state.computing_generated.len()).unwrap_or(i32::MAX) >= limit {
            self.clear_generated_error_offset()?;
            return Err(sql_error("generated columns nested too deep"));
        }
        let strict =
            def.flags.contains(TableFlags::STRICT) && col.flags.contains(ColumnFlags::VIRTUAL);
        let affinity = col.affinity;
        let expr = self.services.duplicate_expr(
            column_expr(def, col)?
                .ok_or_else(|| internal("generated column has no generation expression"))?,
        )?;
        let bypass = match self
            .state
            .self_table
            .ok_or_else(|| internal("missing generated-column row context"))?
        {
            SelfTable::Cursor(cursor) => {
                let label = self.label()?;
                self.emit(Opcode::IfNullRow, Cur(cursor), Lab(label), Reg(target))?;
                Some(label)
            }
            SelfTable::Registers(_) => None,
        };
        self.state.computing_generated.try_reserve(1)?;
        self.state.computing_generated.push((table, index));
        let result = self.expr_code(Some(&expr), target);
        self.state.computing_generated.pop();
        if result.is_err() {
            self.clear_generated_error_offset()?;
        }
        result?;
        if strict {
            let mode = i32::try_from(index)
                .ok()
                .and_then(|index| index.checked_add(2))
                .ok_or_else(|| internal("strict generated column index out of range"))?;
            self.context.with_parse(|p| {
                p.may_abort = true;
                Ok(())
            })?;
            self.emit_full(
                Opcode::TypeCheck,
                [Reg(target), Int(1), Int(mode)],
                P4::Table(table),
                0,
            )?;
        } else if affinity as u8 >= Affinity::Text as u8 {
            self.emit_affinity(target, affinity)?;
        }
        if let Some(label) = bypass {
            self.context.resolve_label(label)?;
        }
        Ok(())
    }

    fn clear_generated_error_offset(&mut self) -> DbResult<()> {
        self.context.with_diagnostics(|_, diagnostic| {
            diagnostic.record_error_byte_offset(None);
            Ok(())
        })
    }

    fn code_column(&mut self, expr: &Expr, target: Register, flags: u8) -> DbResult<Register> {
        let table =
            table_id(expr).ok_or_else(|| internal("resolved column is missing its table"))?;
        let index = i32::from(expr.column_or_variable);
        if expr.flags.contains(ExprFlags::FIXED_COL) {
            let reg = self.expr_code_target(expr.left.as_deref(), target)?;
            let affinity = self.affinity(expr)?;
            if affinity as u8 > Affinity::Blob as u8 {
                self.emit_affinity(reg, affinity)?;
            }
            return Ok(reg);
        }
        if let Ok(cursor) = u32::try_from(expr.table_or_register) {
            if let Some(reg) = self.expr_partidx_expr_lookup(expr, target)? {
                return Ok(reg);
            }
            return self.expr_code_get_column(table, index, CursorId(cursor), target, flags);
        }
        match self
            .state
            .self_table
            .ok_or_else(|| internal("missing table-local expression context"))?
        {
            SelfTable::Cursor(cursor) => {
                self.expr_code_get_column(table, index, cursor, target, flags)
            }
            SelfTable::Registers(first) => {
                if index == i32::from(XN_ROWID) {
                    return first
                        .0
                        .checked_sub(1)
                        .filter(|&n| n > 0)
                        .map(Register)
                        .ok_or_else(|| internal("table row does not have a rowid register"));
                }
                let pos =
                    usize::try_from(index).map_err(|_| internal("invalid table-local column"))?;
                let def = self.table(table)?;
                let col = column(def, pos)?;
                let bits = col.flags;
                let real = col.affinity == Affinity::Real;
                let reg = offset(first, storage_column(def, index)? as usize)?;
                if bits.intersects(ColumnFlags::GENERATED) {
                    let key = (table, pos);
                    if self.state.computing_generated.contains(&key)
                        || bits.contains(ColumnFlags::BUSY)
                    {
                        let col = column(self.table(table)?, pos)?;
                        let error = named_error(b"generated column loop on \"", &col.name, b"\"");
                        self.clear_generated_error_offset()?;
                        return Err(error);
                    }
                    if bits.contains(ColumnFlags::NOT_AVAILABLE)
                        && !self.state.available_generated.contains(&key)
                    {
                        self.expr_code_generated_column(table, pos, reg)?;
                        self.state.available_generated.try_reserve(1)?;
                        self.state.available_generated.push(key);
                    }
                    Ok(reg)
                } else if real {
                    if reg != target {
                        self.copy(Opcode::SCopy, reg, target)?;
                    }
                    self.emit(Opcode::RealAffinity, Reg(target), Int(0), Int(0))?;
                    Ok(target)
                } else {
                    Ok(reg)
                }
            }
        }
    }
}

impl ExprEmitter<'_, '_, '_, '_> {
    fn affinity(&mut self, expr: &Expr) -> DbResult<Affinity> {
        match original_op(expr) {
            TK_COLUMN | TK_AGG_COLUMN if table_id(expr).is_some() => {
                if expr.column_or_variable < 0 {
                    Ok(Affinity::Integer)
                } else {
                    Ok(column(
                        self.table(table_id(expr).unwrap())?,
                        expr.column_or_variable as usize,
                    )?
                    .affinity)
                }
            }
            TK_SELECT => match select(expr)?.result.0.first() {
                Some(item) => self.affinity(&item.expr),
                None => Err(internal("empty SELECT result")),
            },
            TK_SELECT_COLUMN => self.affinity(left(expr)?),
            TK_CAST => Ok(ValueSettings::default().cast_affinity(literal(expr)?)),
            TK_VECTOR | TK_FUNCTION
                if original_op(expr) == TK_VECTOR || expr.affinity == Affinity::Defer =>
            {
                let first = args(expr)
                    .first()
                    .ok_or_else(|| internal("missing expression list"))?;
                let affinity = self.affinity(&first.expr)?;
                Ok(
                    if original_op(expr) == TK_FUNCTION && affinity == Affinity::Real {
                        Affinity::Numeric
                    } else {
                        affinity
                    },
                )
            }
            _ if expr
                .flags
                .intersects(ExprFlags::SKIP.union(ExprFlags::IF_NULL_ROW)) =>
            {
                self.affinity(left(expr)?)
            }
            _ => Ok(expr.affinity),
        }
    }

    fn find_function(&self, expr: &Expr) -> DbResult<Option<&FuncDef>> {
        let arity = i16::try_from(args(expr).len())
            .map_err(|_| sql_error("too many function arguments"))?;
        Ok(self
            .context
            .find_function(literal(expr)?, arity, self.context.connection().encoding)
            .callable())
    }

    fn constant(&self, expr: &Expr, not_join: bool) -> DbResult<bool> {
        if not_join {
            analysis_subqueries::expr_is_constant_not_join(Some(self.context), expr)
        } else {
            analysis_subqueries::expr_is_constant(Some(self.context), expr)
        }
    }

    fn expr_node_can_return_subtype(&self, expr: &Expr) -> DbResult<bool> {
        match number(expr) {
            TK_FUNCTION | TK_AGG_FUNCTION => {
                if self
                    .find_function(expr)?
                    .is_none_or(|f| f.flags & SQLITE_RESULT_SUBTYPE != 0)
                {
                    return Ok(true);
                }
            }
            TK_CASE | TK_UPLUS | TK_COLLATE | TK_CAST => {}
            _ => return Ok(false),
        }
        if expr
            .flags
            .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
        {
            return Ok(false);
        }
        for child in [expr.left.as_deref(), expr.right.as_deref()]
            .into_iter()
            .flatten()
        {
            if self.expr_node_can_return_subtype(child)? {
                return Ok(true);
            }
        }
        for item in args(expr) {
            if self.expr_node_can_return_subtype(&item.expr)? {
                return Ok(true);
            }
        }
        if let ExprDetail::Window(window) = &expr.detail {
            for item in window.order_by.0.iter().chain(&window.partition.0) {
                if self.expr_node_can_return_subtype(&item.expr)? {
                    return Ok(true);
                }
            }
            for child in [
                window.filter.as_deref(),
                match &window.start {
                    core::sqliteint::FrameBound::Preceding(e)
                    | core::sqliteint::FrameBound::Following(e) => Some(e.as_ref()),
                    _ => None,
                },
                match &window.end {
                    core::sqliteint::FrameBound::Preceding(e)
                    | core::sqliteint::FrameBound::Following(e) => Some(e.as_ref()),
                    _ => None,
                },
            ]
            .into_iter()
            .flatten()
            {
                if self.expr_node_can_return_subtype(child)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn expr_can_return_subtype(&self, expr: &Expr) -> DbResult<bool> {
        self.expr_node_can_return_subtype(expr)
    }

    fn indexed_expr_compare(
        &mut self,
        expr: &Expr,
        indexed: &core::sqliteint::IndexedExpr,
        cursor: Option<CursorId>,
    ) -> DbResult<bool> {
        if expr_compare(None, Some(expr), Some(&indexed.expr), cursor)? != ExprComparison::Equal {
            return Ok(false);
        }
        let category = match self.affinity(expr)? {
            Affinity::None | Affinity::Blob => Affinity::Blob,
            Affinity::Text => Affinity::Text,
            _ => Affinity::Numeric,
        };
        Ok(indexed.affinity == category)
    }

    pub(crate) fn indexed_expr_lookup(
        &mut self,
        expr: &Expr,
        target: Register,
    ) -> DbResult<Option<Register>> {
        let list = self
            .context
            .with_parse(|p| Ok(mem::take(&mut p.indexed_exprs)))?;
        let result = (|| {
            for item in &list {
                let cursor = match self.state.self_table {
                    None => Some(item.table_cursor),
                    Some(SelfTable::Cursor(cursor)) if item.table_cursor == cursor => None,
                    Some(_) => continue,
                };
                if !self.indexed_expr_compare(expr, item, cursor)?
                    || (expr.flags.contains(ExprFlags::SUBTYPE_ARG)
                        && self.expr_can_return_subtype(expr)?)
                {
                    continue;
                }
                if self.constant(expr, false)? {
                    return Ok(None);
                }
                if item.maybe_null_row {
                    let fallback = self.label()?;
                    let done = self.label()?;
                    self.emit(
                        Opcode::IfNullRow,
                        Cur(item.index_cursor),
                        Lab(fallback),
                        Reg(target),
                    )?;
                    self.emit(
                        Opcode::Column,
                        Cur(item.index_cursor),
                        Int(item.index_column),
                        Reg(target),
                    )?;
                    self.goto(Lab(done))?;
                    self.context.resolve_label(fallback)?;
                    self.expr_code(Some(expr), target)?;
                    self.context.resolve_label(done)?;
                } else {
                    self.emit(
                        Opcode::Column,
                        Cur(item.index_cursor),
                        Int(item.index_column),
                        Reg(target),
                    )?;
                }
                return Ok(Some(target));
            }
            Ok(None)
        })();
        self.context.with_parse(|p| {
            p.indexed_exprs = list;
            Ok(())
        })?;
        result
    }

    fn expr_partidx_expr_lookup(
        &mut self,
        expr: &Expr,
        target: Register,
    ) -> DbResult<Option<Register>> {
        let list = self
            .context
            .with_parse(|p| Ok(mem::take(&mut p.partial_index_exprs)))?;
        let result = (|| {
            let Some(item) = list.iter().find(|item| {
                i32::from(expr.column_or_variable) == item.index_column
                    && u32::try_from(expr.table_or_register) == Ok(item.table_cursor.0)
            }) else {
                return Ok(None);
            };
            let end = if item.maybe_null_row {
                let end = self.label()?;
                self.emit(
                    Opcode::IfNullRow,
                    Cur(item.index_cursor),
                    Lab(end),
                    Reg(target),
                )?;
                Some(end)
            } else {
                None
            };
            let reg = if end.is_some() {
                self.factoring(false, |this| this.expr_code(Some(&item.expr), target))?;
                target
            } else {
                self.expr_code_target(Some(&item.expr), target)?
            };
            self.emit_affinity(reg, item.affinity)?;
            if self.expr_can_return_subtype(&item.expr)? {
                self.emit(Opcode::ClrSubtype, Reg(reg), Int(0), Int(0))?;
            }
            if let Some(end) = end {
                self.context.resolve_label(end)?;
            }
            Ok(Some(reg))
        })();
        self.context.with_parse(|p| {
            p.partial_index_exprs = list;
            Ok(())
        })?;
        result
    }

    fn copy(&mut self, op: Opcode, from: Register, to: Register) -> DbResult<()> {
        self.emit(op, Reg(from), Reg(to), Int(0))?;
        Ok(())
    }

    fn set_do_not_merge_flag_on_copy(&mut self) -> DbResult<()> {
        self.context.with_vdbe(|v| {
            let op = v.code().last_instruction()?;
            if op.opcode == Opcode::Copy {
                op.p5 = 1;
            }
            Ok(())
        })
    }

    pub(crate) fn expr_code(&mut self, expr: Option<&Expr>, target: Register) -> DbResult<()> {
        let from = self.expr_code_target(expr, target)?;
        if from != target {
            let deep = expr
                .map(skip_collate_and_likely)
                .is_some_and(|e| e.flags.contains(ExprFlags::SUBQUERY) || number(e) == TK_REGISTER);
            self.copy(
                if deep { Opcode::Copy } else { Opcode::SCopy },
                from,
                target,
            )?;
        }
        Ok(())
    }

    pub(crate) fn expr_code_copy(&mut self, expr: &Expr, target: Register) -> DbResult<()> {
        let clone = self.services.duplicate_expr(expr)?;
        self.expr_code(Some(&clone), target)
    }

    pub(crate) fn expr_code_factorable(&mut self, expr: &Expr, target: Register) -> DbResult<()> {
        if self.context.with_parse(|p| Ok(p.ok_const_factor))? && self.constant(expr, true)? {
            self.expr_code_run_just_once(expr, Some(target))?;
            Ok(())
        } else {
            self.expr_code_copy(expr, target)
        }
    }

    pub(crate) fn expr_code_temp(&mut self, expr: &Expr) -> DbResult<Temp> {
        let expr = skip_collate_and_likely(expr);
        if number(expr) != TK_REGISTER
            && self.context.with_parse(|p| Ok(p.ok_const_factor))?
            && self.constant(expr, true)?
        {
            return Ok((self.expr_code_run_just_once(expr, None)?, None));
        }
        let temp = self.context.with_parse(get_temp_reg)?;
        let result = self.expr_code_target(Some(expr), temp);
        if matches!(result, Ok(reg) if reg == temp) {
            Ok((temp, Some(temp)))
        } else {
            self.temp_release(Some(temp))?;
            result.map(|reg| (reg, None))
        }
    }

    pub(crate) fn expr_code_run_just_once(
        &mut self,
        expr: &Expr,
        target: Option<Register>,
    ) -> DbResult<Register> {
        if target.is_none() {
            if let Some(reg) = self.context.with_parse(|p| {
                for item in &p.constants.0 {
                    if let ExprListRef::CachedConstant(reg) = item.reference {
                        if item.reusable
                            && expr_compare(None, Some(&item.expr), Some(expr), None)?
                                == ExprComparison::Equal
                        {
                            return Ok(Some(reg));
                        }
                    }
                }
                Ok(None)
            })? {
                return Ok(reg);
            }
        }
        let dest = if let Some(reg) = target {
            reg
        } else {
            self.alloc(1)?
        };
        let expr = self.services.duplicate_expr(expr)?;
        if expr.flags.contains(ExprFlags::HAS_FUNC) || number(&expr) == TK_FUNCTION {
            let end = self.label()?;
            self.emit(Opcode::Once, Int(0), Lab(end), Int(0))?;
            self.factoring(false, |this| this.expr_code(Some(&expr), dest))?;
            self.context.resolve_label(end)?;
        } else {
            self.queue_constant(expr, dest, target.is_none())?;
        }
        Ok(dest)
    }

    fn queue_constant(&mut self, expr: Expr, dest: Register, reusable: bool) -> DbResult<()> {
        self.context.with_parse(|p| {
            p.constants.0.try_reserve(1)?;
            p.constants.0.push(ExprListItem {
                expr,
                name: None,
                name_kind: ExprNameKind::Name,
                sort_flags: Default::default(),
                done: false,
                reusable,
                sorter_ref: false,
                explicit_nulls_order: false,
                used: false,
                using_term: false,
                star_name: false,
                no_expand: false,
                reference: ExprListRef::CachedConstant(dest),
            });
            Ok(())
        })
    }

    /// Outer finish-coding calls this at the initialization entry, after the
    /// body HALT and before the jump back to the body.
    pub(crate) fn emit_initializers(&mut self) -> DbResult<()> {
        let constants = self
            .context
            .with_parse(|p| Ok(mem::take(&mut p.constants)))?;
        self.factoring(false, |this| {
            for item in &constants.0 {
                let ExprListRef::CachedConstant(reg) = item.reference else {
                    return Err(internal("invalid constant initializer"));
                };
                this.expr_code(Some(&item.expr), reg)?;
            }
            Ok(())
        })
    }

    pub(crate) fn expr_code_expr_list(
        &mut self,
        list: &ExprList,
        target: Register,
        source: Option<Register>,
        flags: ExprCodeListFlags,
    ) -> DbResult<usize> {
        let deep = flags.contains(ExprCodeListFlags::DUP);
        let copy = if deep { Opcode::Copy } else { Opcode::SCopy };
        let factor = flags.contains(ExprCodeListFlags::FACTOR)
            && self.context.with_parse(|p| Ok(p.ok_const_factor))?;
        let mut count = 0;
        for item in &list.0 {
            let dest = offset(target, count)?;
            if let ExprListRef::OrderBy { result_column, .. } = item.reference {
                if flags.contains(ExprCodeListFlags::REF) && result_column != 0 {
                    if flags.contains(ExprCodeListFlags::OMIT_REF) {
                        continue;
                    }
                    let source =
                        source.ok_or_else(|| internal("missing ORDER BY result registers"))?;
                    self.copy(copy, offset(source, usize::from(result_column - 1))?, dest)?;
                    count += 1;
                    continue;
                }
            }
            if factor && self.constant(&item.expr, true)? {
                self.expr_code_run_just_once(&item.expr, Some(dest))?;
            } else {
                let from = self.expr_code_target(Some(&item.expr), dest)?;
                if from != dest {
                    let merged = deep
                        && self.context.with_vdbe(|v| {
                            let op = v.code().last_instruction()?;
                            if op.opcode != Opcode::Copy || op.p5 != 0 {
                                return Ok(false);
                            }
                            let width = op
                                .p3
                                .as_i32()?
                                .checked_add(1)
                                .ok_or_else(|| internal("COPY width overflow"))?;
                            let width = usize::try_from(width)
                                .map_err(|_| internal("invalid COPY width"))?;
                            if offset(op.p1.as_register()?, width)? == from
                                && offset(op.p2.as_register()?, width)? == dest
                            {
                                op.p3 = Int(width as i32);
                                Ok(true)
                            } else {
                                Ok(false)
                            }
                        })?;
                    if !merged {
                        self.copy(copy, from, dest)?;
                    }
                }
            }
            count += 1;
        }
        Ok(count)
    }

    fn validate_target(&mut self, target: Register) -> DbResult<()> {
        if target.0 == 0 || target.0 > self.context.with_parse(|p| Ok(p.registers))? {
            return Err(internal(
                "expression destination is not an allocated register",
            ));
        }
        Ok(())
    }

    fn expr_error<T>(&mut self, expr: &Expr, error: DbError) -> DbResult<T> {
        self.context.with_diagnostics(|_, diagnostic| {
            diagnostic.record_error_byte_offset(None);
            diagnostic.record_error_offset_of_expr(expr);
            Err(error)
        })
    }

    fn code_integer(&mut self, expr: &Expr, negate: bool, dest: Register) -> DbResult<()> {
        analysis_subqueries::code_integer(self.context, expr, negate, dest).map(|_| ())
    }

    fn code_real(&mut self, token: &[u8], negate: bool, dest: Register) -> DbResult<()> {
        self.context
            .with_vdbe(|vdbe| analysis_subqueries::code_real(vdbe.code(), token, negate, dest))
            .map(|_| ())
    }

    pub(crate) fn expr_code_target(
        &mut self,
        mut expr: Option<&Expr>,
        target: Register,
    ) -> DbResult<Register> {
        self.validate_target(target)?;
        loop {
            let Some(node) = expr else {
                self.null(target)?;
                return Ok(target);
            };
            if !node.flags.contains(ExprFlags::LEAF) {
                if let Some(reg) = self.indexed_expr_lookup(node, target)? {
                    return Ok(reg);
                }
            }
            match number(node) {
                TK_SPAN | TK_UPLUS => expr = Some(left(node)?),
                TK_COLLATE if node.flags.contains(ExprFlags::COLLATE) => expr = Some(left(node)?),
                _ => return self.code_node(node, target),
            }
        }
    }

    fn code_node(&mut self, expr: &Expr, target: Register) -> DbResult<Register> {
        let op = number(expr);
        if let Some(compare) = Compare::new(expr) {
            let (l, r) = children(expr)?;
            self.comparison(
                compare,
                l.into(),
                r.into(),
                expr.flags.contains(ExprFlags::SUBQUERY),
                BooleanDest::Value(target),
            )?;
            return Ok(target);
        }
        match op {
            TK_AGG_COLUMN | TK_IF_NULL_ROW if expr.aggregate.is_some() => {
                if let Some(reg) = self.aggregate_column(expr, target)? {
                    return Ok(reg);
                }
                if op == TK_AGG_COLUMN && table_id(expr).is_none() {
                    let cursor = u32::try_from(expr.table_or_register)
                        .map_err(|_| internal("invalid aggregate column cursor"))?;
                    self.emit(
                        Opcode::Column,
                        Cur(CursorId(cursor)),
                        Int(i32::from(expr.column_or_variable)),
                        Reg(target),
                    )?;
                    return Ok(target);
                }
            }
            _ => {}
        }
        match op {
            TK_COLUMN | TK_AGG_COLUMN => return self.code_column(expr, target, expr.op2),
            TK_AGG_FUNCTION => {
                let reg = match (expr.aggregate, usize::try_from(expr.aggregate_index)) {
                    (Some(id), Ok(i)) => self.services.aggregate(id)?.function_register(i),
                    _ => None,
                };
                if let Some(reg) = reg {
                    return Ok(reg);
                }
                return self.expr_error(
                    expr,
                    named_error(b"misuse of aggregate: ", literal(expr)?, b"()"),
                );
            }
            TK_FUNCTION => return self.code_function(expr, target),
            TK_INTEGER => self.code_integer(expr, false, target)?,
            TK_FLOAT => self.code_real(literal(expr)?, false, target)?,
            TK_TRUEFALSE | TK_ID => self.integer(i32::from(truth(expr)?), target)?,
            TK_STRING => {
                self.context
                    .with_vdbe(|v| v.code().emit_load_string(target, literal(expr)?))?;
            }
            TK_BLOB => {
                let Some(Value::Blob(blob)) = value_from_expr(
                    &ValueSettings::default(),
                    Some(expr),
                    Encoding::Utf8,
                    Affinity::Blob,
                )?
                else {
                    return Err(internal("invalid BLOB literal"));
                };
                let len = i32::try_from(blob.len())
                    .map_err(|_| DbError::new(ResultCode::TOOBIG, "BLOB literal is too large"))?;
                self.emit_full(
                    Opcode::Blob,
                    [Int(len), Reg(target), Int(0)],
                    P4::Bytes(Arc::from(blob)),
                    0,
                )?;
            }
            TK_NULL => self.null(target)?,
            TK_NULLS => {
                let ExprDetail::RegisterCount(count) = expr.detail else {
                    return Err(internal("missing NULL register count"));
                };
                let count = count
                    .checked_sub(1)
                    .ok_or_else(|| internal("empty NULL register range"))?;
                let end = offset(target, count as usize)?;
                self.validate_target(end)?;
                self.emit(Opcode::Null, Int(0), Reg(target), Reg(end))?;
            }
            TK_VARIABLE => {
                let index = i32::from(expr.column_or_variable);
                if index <= 0 {
                    return Err(internal("invalid SQL parameter index"));
                }
                self.emit(Opcode::Variable, Int(index), Reg(target), Int(0))?;
            }
            TK_REGISTER => return Int(expr.table_or_register).as_register(),
            TK_CAST => {
                let affinity = self.affinity(expr)?;
                self.expr_code(Some(left(expr)?), target)?;
                self.emit(Opcode::Cast, Reg(target), Int(affinity as i32), Int(0))?;
            }
            TK_AND | TK_OR => self.expr_code_target_and_or(expr, target)?,
            TK_BETWEEN => self.expr_code_between(expr, BooleanDest::Value(target))?,
            TK_CASE => self.code_case(expr.left.as_deref(), args(expr), target)?,
            TK_COLLATE => {
                self.expr_code(Some(left(expr)?), target)?;
                self.emit(Opcode::ClrSubtype, Reg(target), Int(0), Int(0))?;
            }
            TK_IF_NULL_ROW => {
                let cursor = Int(expr.table_or_register).as_cursor()?;
                let end = self.label()?;
                self.emit(Opcode::IfNullRow, Cur(cursor), Lab(end), Reg(target))?;
                self.factoring(false, |this| this.expr_code(Some(left(expr)?), target))?;
                self.context.resolve_label(end)?;
            }
            TK_SELECT | TK_EXISTS => {
                if op == TK_SELECT {
                    let width = vector_size(expr)?;
                    if width != 1 {
                        return Err(sql_error(format!(
                            "sub-select returns {width} columns - expected 1"
                        )));
                    }
                }
                return self.services.code_subselect(self.context, expr);
            }
            TK_SELECT_COLUMN => return self.code_select_column(expr),
            TK_IN => self.code_in_value(expr, target)?,
            TK_VECTOR => return Err(sql_error("row value misused")),
            TK_TRIGGER => self.code_trigger_column(expr, target)?,
            syntax::parse::TK_RAISE => self.code_raise(expr)?,
            TK_UMINUS => {
                let operand = left(expr)?;
                match number(operand) {
                    TK_INTEGER => self.code_integer(operand, true, target)?,
                    TK_FLOAT => self.code_real(literal(operand)?, true, target)?,
                    _ => {
                        let mut zero = Expr::new(ExprOp::Token(TK_INTEGER), expr.origin);
                        zero.literal = ExprLiteral::Integer(0);
                        zero.flags
                            .insert(ExprFlags::INT_VALUE.union(ExprFlags::TOKEN_ONLY));
                        self.binary(Opcode::Subtract, &zero, operand, false, target)?;
                    }
                }
            }
            TK_NOT | TK_BITNOT | TK_TRUTH | TK_ISNULL | TK_NOTNULL => {
                self.code_unary(expr, target)?
            }
            _ => {
                let opcode = match op {
                    TK_PLUS => Opcode::Add,
                    TK_STAR => Opcode::Multiply,
                    TK_MINUS => Opcode::Subtract,
                    TK_REM => Opcode::Remainder,
                    TK_BITAND => Opcode::BitAnd,
                    TK_BITOR => Opcode::BitOr,
                    TK_SLASH => Opcode::Divide,
                    TK_LSHIFT => Opcode::ShiftLeft,
                    TK_RSHIFT => Opcode::ShiftRight,
                    TK_CONCAT => Opcode::Concat,
                    _ => return Err(internal("unexpected resolved expression opcode")),
                };
                let (l, r) = children(expr)?;
                self.binary(
                    opcode,
                    l,
                    r,
                    expr.flags.contains(ExprFlags::SUBQUERY),
                    target,
                )?;
            }
        }
        Ok(target)
    }
}

fn truth(expr: &Expr) -> DbResult<bool> {
    let token = literal(skip_collate_and_likely(expr))?;
    if token.eq_ignore_ascii_case(b"true") {
        Ok(true)
    } else if token.eq_ignore_ascii_case(b"false") {
        Ok(false)
    } else {
        Err(internal("invalid truth literal"))
    }
}

fn vector_size(expr: &Expr) -> DbResult<usize> {
    match original_op(expr) {
        TK_SELECT => Ok(select(expr)?.result.0.len()),
        TK_VECTOR => Ok(args(expr).len()),
        _ => Ok(1),
    }
}

fn reverse(op: Opcode) -> Opcode {
    match op {
        Opcode::Eq => Opcode::Ne,
        Opcode::Ne => Opcode::Eq,
        Opcode::Lt => Opcode::Ge,
        Opcode::Ge => Opcode::Lt,
        Opcode::Le => Opcode::Gt,
        Opcode::Gt => Opcode::Le,
        Opcode::IsNull => Opcode::NotNull,
        Opcode::NotNull => Opcode::IsNull,
        _ => unreachable!("not a comparison opcode"),
    }
}

struct CompareCell<'a> {
    expr: &'a Expr,
    temp: Temp,
    ignore_collation: bool,
}

impl ExprEmitter<'_, '_, '_, '_> {
    fn aggregate_column(&mut self, expr: &Expr, dest: Register) -> DbResult<Option<Register>> {
        let agg = self.services.aggregate(
            expr.aggregate
                .ok_or_else(|| internal("missing aggregate"))?,
        )?;
        let index = usize::try_from(expr.aggregate_index)
            .map_err(|_| internal("invalid aggregate column index"))?;
        let Some(col) = agg.columns.get(index) else {
            if number(expr) != TK_AGG_COLUMN {
                return Err(internal("invalid aggregate NULL-row column index"));
            }
            self.null(dest)?;
            return Ok(Some(dest));
        };
        if !agg.direct_mode {
            return agg
                .column_register(index)
                .map(Some)
                .ok_or_else(|| internal("aggregate column is missing its accumulator"));
        }
        if !agg.use_sorting_index {
            return Ok(None);
        }
        let cursor = agg
            .sorting_pseudo_table
            .ok_or_else(|| internal("missing aggregate sorter cursor"))?;
        let sorter_column = col.sorter_column;
        let schema_column = col.column;
        let table = table_id(expr);
        self.emit(Opcode::Column, Cur(cursor), Int(sorter_column), Reg(dest))?;
        if number(expr) == TK_AGG_COLUMN && schema_column >= 0 {
            if let Some(table) = table {
                if column(self.table(table)?, schema_column as usize)?.affinity == Affinity::Real {
                    self.emit(Opcode::RealAffinity, Reg(dest), Int(0), Int(0))?;
                }
            }
        }
        Ok(Some(dest))
    }

    fn code_trigger_column(&mut self, expr: &Expr, dest: Register) -> DbResult<()> {
        let id = table_id(expr).ok_or_else(|| internal("missing trigger table"))?;
        let table = self.table(id)?;
        let col = i32::from(expr.column_or_variable);
        let storage = storage_column(table, col)?;
        let n =
            i32::try_from(table.columns.len()).map_err(|_| internal("too many trigger columns"))?;
        let group = expr.table_or_register;
        if !matches!(group, 0 | 1) {
            return Err(internal("invalid trigger pseudo-table"));
        }
        let param = group
            .checked_mul(n + 1)
            .and_then(|base| base.checked_add(1 + storage))
            .ok_or_else(|| internal("trigger parameter out of range"))?;
        let real = col >= 0 && column(table, col as usize)?.affinity == Affinity::Real;
        self.emit(Opcode::Param, Int(param), Reg(dest), Int(0))?;
        if real {
            self.emit(Opcode::RealAffinity, Reg(dest), Int(0), Int(0))?;
        }
        Ok(())
    }

    fn code_raise(&mut self, expr: &Expr) -> DbResult<()> {
        if !self
            .context
            .with_parse(|parse| Ok(parse.trigger_op.is_some()))?
        {
            return Err(sql_error(
                "RAISE() may only be used within a trigger-program",
            ));
        }
        let action = expr
            .raise_action()
            .ok_or_else(|| internal("missing RAISE action"))?;
        if action == RaiseAction::Abort {
            self.context.with_parse(|p| {
                p.may_abort = true;
                Ok(())
            })?;
        }
        let (p3, temp) = if action == RaiseAction::Ignore {
            (Int(0), None)
        } else {
            let (reg, temp) = self.expr_code_temp(left(expr)?)?;
            (Reg(reg), temp)
        };
        self.emit(
            Opcode::Halt,
            Int(action.result_code().0),
            Int(action as i32),
            p3,
        )?;
        self.temp_release(temp)
    }

    fn code_select_column(&mut self, expr: &Expr) -> DbResult<Register> {
        let ExprDetail::RegisterCount(assignment_width) = expr.detail else {
            return Err(internal("missing split SELECT assignment width"));
        };
        let slot = usize::try_from(expr.table_or_register)
            .map_err(|_| internal("invalid split SELECT materialization slot"))?;
        let depth = self
            .context
            .with_parse(|p| Ok(p.within_right_join_subroutine))?;
        let (subquery, registers) = self
            .context
            .select_materializations()
            .get(slot)
            .ok_or_else(|| internal("unknown split SELECT materialization slot"))?;
        let width = select(subquery)?.result.0.len();
        let reg = match *registers {
            Some((previous_depth, reg)) if depth <= previous_depth => reg,
            _ => {
                // Lowering may register more subqueries in the same draft.
                let subquery = Rc::clone(subquery);
                let reg = self.services.code_subselect(self.context, &subquery)?;
                self.context.select_materializations()[slot].1 = Some((depth, reg));
                reg
            }
        };
        if usize::try_from(assignment_width) != Ok(width) {
            return Err(select_row::width_error(assignment_width, width));
        }
        let i = usize::try_from(expr.column_or_variable)
            .ok()
            .filter(|i| *i < width)
            .ok_or_else(|| internal("SELECT result column out of range"))?;
        offset(reg, i)
    }

    fn code_in(&mut self, expr: &Expr, if_false: Operand, if_null: Operand) -> DbResult<()> {
        let available = self.state.available_generated.len();
        let result = self
            .services
            .code_in(self.context, expr, if_false, if_null, &mut self.state);
        // A short-circuiting RHS may not have computed every generated column.
        self.state.available_generated.truncate(available);
        result
    }

    fn code_in_value(&mut self, expr: &Expr, target: Register) -> DbResult<()> {
        let if_false = self.label()?;
        let if_null = self.label()?;
        self.null(target)?;
        self.code_in(expr, Lab(if_false), Lab(if_null))?;
        self.integer(1, target)?;
        self.context.resolve_label(if_false)?;
        self.emit(Opcode::AddImm, Reg(target), Int(0), Int(0))?;
        self.context.resolve_label(if_null)
    }

    fn code_unary(&mut self, expr: &Expr, target: Register) -> DbResult<()> {
        let op = number(expr);
        if matches!(op, TK_ISNULL | TK_NOTNULL) {
            self.integer(1, target)?;
        }
        let (reg, temp) = self.expr_code_temp(left(expr)?)?;
        match op {
            TK_NOT | TK_BITNOT => {
                self.emit(
                    if op == TK_NOT {
                        Opcode::Not
                    } else {
                        Opcode::BitNot
                    },
                    Reg(reg),
                    Reg(target),
                    Int(0),
                )?;
            }
            TK_TRUTH => {
                let expected = truth(children(expr)?.1)?;
                let normal = expr.op2 == TK_IS;
                self.emit_full(
                    Opcode::IsTrue,
                    [Reg(reg), Reg(target), Int(i32::from(!expected))],
                    P4::Int32(i32::from(expected ^ normal)),
                    0,
                )?;
            }
            _ => {
                let end = self.label()?;
                self.emit(
                    if op == TK_ISNULL {
                        Opcode::IsNull
                    } else {
                        Opcode::NotNull
                    },
                    Reg(reg),
                    Lab(end),
                    Int(0),
                )?;
                self.integer(0, target)?;
                self.context.resolve_label(end)?;
            }
        }
        self.temp_release(temp)
    }

    fn nullable(&mut self, mut expr: &Expr) -> DbResult<bool> {
        while matches!(number(expr), TK_UPLUS | TK_UMINUS) {
            expr = left(expr)?;
        }
        match original_op(expr) {
            TK_INTEGER | TK_STRING | TK_FLOAT | TK_BLOB => Ok(false),
            TK_COLUMN if !expr.flags.contains(ExprFlags::CAN_BE_NULL) => {
                let Some(table) = table_id(expr) else {
                    return Ok(true);
                };
                let col = expr.column_or_variable;
                Ok(col >= 0
                    && column(self.table(table)?, col as usize)?.not_null == ConflictAction::None)
            }
            _ => Ok(true),
        }
    }

    fn input_temp(&mut self, input: Input<'_>) -> DbResult<Temp> {
        match input.register {
            Some(reg) => Ok((reg, None)),
            None => self.expr_code_temp(input.expr),
        }
    }

    fn null_shortcut(&mut self, l: &Expr, r: &Expr, subquery: bool) -> DbResult<Option<bool>> {
        if !subquery {
            Ok(None)
        } else if expr_eval_rhs_first(l, r) && self.nullable(r)? {
            Ok(Some(true))
        } else if r.flags.contains(ExprFlags::SUBQUERY) && self.nullable(l)? {
            Ok(Some(false))
        } else {
            Ok(None)
        }
    }

    fn binary_operands(
        &mut self,
        l: Input<'_>,
        r: Input<'_>,
        shortcut: Option<(bool, Operand)>,
    ) -> DbResult<(Temp, Temp)> {
        if let Some((true, null_dest)) = shortcut {
            let r = self.input_temp(r)?;
            self.emit(Opcode::IsNull, Reg(r.0), null_dest, Int(0))?;
            return Ok((self.input_temp(l)?, r));
        }
        let lhs = self.input_temp(l)?;
        if let Some((false, null_dest)) = shortcut {
            self.emit(Opcode::IsNull, Reg(lhs.0), null_dest, Int(0))?;
        }
        Ok((lhs, self.input_temp(r)?))
    }

    fn binary(
        &mut self,
        op: Opcode,
        l: &Expr,
        r: &Expr,
        subquery: bool,
        dest: Register,
    ) -> DbResult<()> {
        let shortcut = self.null_shortcut(l, r, subquery)?;
        let null = shortcut.map(|_| self.label()).transpose()?;
        let ((l, lt), (r, rt)) =
            self.binary_operands(l.into(), r.into(), shortcut.zip(null.map(Lab)))?;
        self.emit(op, Reg(r), Reg(l), Reg(dest))?;
        if let Some(null) = null {
            let end = self.label()?;
            self.goto(Lab(end))?;
            self.context.resolve_label(null)?;
            self.null(dest)?;
            self.context.resolve_label(end)?;
        }
        self.temp_release(lt)?;
        self.temp_release(rt)
    }

    fn comparison(
        &mut self,
        cmp: Compare,
        l: Input<'_>,
        r: Input<'_>,
        subquery: bool,
        dest: BooleanDest,
    ) -> DbResult<()> {
        let width = vector_size(l.expr)?;
        if width == 0 {
            return Err(sql_error("row value misused"));
        }
        // A scalar left operand uses scalar lowering, which diagnoses a
        // multi-column SELECT on the right differently from a row mismatch.
        if width > 1 {
            if width != vector_size(r.expr)? {
                return self.context.with_diagnostics(|parse, diagnostics| {
                    let error = sql_error("row value misused");
                    diagnostics.error_msg(parse, error.clone());
                    Err(error)
                });
            }
            if let BooleanDest::Value(target) = dest {
                return self.vector_compare(cmp, l, r, width, target);
            }
            let target = self.context.with_parse(get_temp_reg)?;
            self.vector_compare(cmp, l, r, width, target)?;
            let BooleanDest::Jump {
                dest,
                on_true,
                on_null,
            } = dest
            else {
                unreachable!()
            };
            self.emit(
                if on_true { Opcode::If } else { Opcode::IfNot },
                Reg(target),
                dest,
                Int(on_null.into()),
            )?;
            return self.temp_release(Some(target));
        }
        let shortcut = self.null_shortcut(l.expr, r.expr, subquery && !cmp.null_equal)?;
        let reg_cell = |expr, temp| CompareCell {
            expr,
            temp,
            ignore_collation: false,
        };
        match dest {
            BooleanDest::Jump {
                dest,
                on_true,
                on_null,
            } => {
                let fallthrough = if shortcut.is_some() && !on_null {
                    Some(self.label()?)
                } else {
                    None
                };
                let skip_dest = fallthrough.map_or(dest, Lab);
                let (lreg, rreg) =
                    self.binary_operands(l, r, shortcut.map(|rhs| (rhs, skip_dest)))?;
                let op = if on_true {
                    cmp.opcode
                } else {
                    reverse(cmp.opcode)
                };
                self.compare_jump(
                    &cmp,
                    op,
                    reg_cell(l.expr, lreg),
                    reg_cell(r.expr, rreg),
                    dest,
                    on_null,
                )?;
                if let Some(label) = fallthrough {
                    self.context.resolve_label(label)?;
                }
                self.temp_release(lreg.1)?;
                self.temp_release(rreg.1)?;
            }
            BooleanDest::Value(target) => {
                let end = self.label()?;
                let null = shortcut.map(|_| self.label()).transpose()?;
                let (lreg, rreg) = self.binary_operands(l, r, shortcut.zip(null.map(Lab)))?;
                self.integer(1, target)?;
                self.compare_jump(
                    &cmp,
                    cmp.opcode,
                    reg_cell(l.expr, lreg),
                    reg_cell(r.expr, rreg),
                    Lab(end),
                    false,
                )?;
                self.zero_or_null(&cmp, lreg.0, rreg.0, target)?;
                if let Some(null) = null {
                    self.goto(Lab(end))?;
                    self.context.resolve_label(null)?;
                    self.null(target)?;
                }
                self.context.resolve_label(end)?;
                self.temp_release(lreg.1)?;
                self.temp_release(rreg.1)?;
            }
        }
        Ok(())
    }

    fn zero_or_null(
        &mut self,
        cmp: &Compare,
        l: Register,
        r: Register,
        dest: Register,
    ) -> DbResult<()> {
        if cmp.null_equal {
            self.integer(0, dest)
        } else {
            self.emit(Opcode::ZeroOrNull, Reg(l), Reg(dest), Reg(r))?;
            Ok(())
        }
    }

    fn compare_jump(
        &mut self,
        cmp: &Compare,
        op: Opcode,
        l: CompareCell<'_>,
        r: CompareCell<'_>,
        dest: Operand,
        on_null: bool,
    ) -> DbResult<()> {
        let left_aff = self.affinity(l.expr)?;
        let right_aff = self.affinity(r.expr)?;
        let (first, second) = if cmp.commuted { (&r, &l) } else { (&l, &r) };
        let lcoll = (!first.ignore_collation).then_some(first.expr);
        let rcoll = (!second.ignore_collation).then_some(second.expr);
        let collation = with_binary_comparison_collation(self.context, lcoll, rcoll, |seq| {
            Ok(P4::Collation {
                name: Arc::from(seq.name),
                encoding: seq.encoding,
            })
        })?
        .unwrap_or(P4::None);
        let flags = if cmp.null_equal {
            SQLITE_NULLEQ
        } else if on_null {
            SQLITE_JUMPIFNULL
        } else {
            0
        };
        self.emit_full(
            op,
            [Reg(r.temp.0), dest, Reg(l.temp.0)],
            collation,
            binary_compare_p5(left_aff, right_aff, flags),
        )?;
        Ok(())
    }

    fn expr_code_vector(&mut self, expr: &Expr) -> DbResult<Temp> {
        let width = vector_size(expr)?;
        if width == 0 {
            return Err(sql_error("row value misused"));
        }
        if width == 1 {
            return self.expr_code_temp(expr);
        }
        let reg = match number(expr) {
            TK_SELECT => self.services.code_subselect(self.context, expr)?,
            TK_REGISTER => Int(expr.table_or_register).as_register()?,
            TK_VECTOR => {
                let reg = self.alloc(width)?;
                for (i, item) in args(expr).iter().enumerate() {
                    self.expr_code_factorable(&item.expr, offset(reg, i)?)?;
                }
                reg
            }
            _ => return Err(internal("invalid row value")),
        };
        Ok((reg, None))
    }

    fn vector_input<'a>(&mut self, mut input: Input<'a>) -> DbResult<Input<'a>> {
        if input.register.is_none() {
            input.register = match number(input.expr) {
                TK_SELECT => Some(self.services.code_subselect(self.context, input.expr)?),
                TK_REGISTER => Some(Int(input.expr.table_or_register).as_register()?),
                _ => None,
            };
        }
        Ok(input)
    }

    fn vector_field<'a>(&mut self, input: Input<'a>, field: usize) -> DbResult<CompareCell<'a>> {
        let cell = expr_vector_register(input.expr, field, input.register, |expr| {
            self.expr_code_temp(expr)
        })?;
        Ok(CompareCell {
            expr: cell.expr,
            temp: (cell.register, cell.temporary),
            ignore_collation: cell.ignore_collation,
        })
    }

    fn vector_compare(
        &mut self,
        cmp: Compare,
        l: Input<'_>,
        r: Input<'_>,
        width: usize,
        target: Register,
    ) -> DbResult<()> {
        let l = self.vector_input(l)?;
        let r = self.vector_input(r)?;
        let end = self.label()?;
        let strict_op = match cmp.opcode {
            Opcode::Le => Opcode::Lt,
            Opcode::Ge => Opcode::Gt,
            Opcode::Ne => Opcode::Eq,
            opcode => opcode,
        };
        self.integer(1, target)?;
        for field in 0..width {
            let last = field + 1 == width;
            let l = self.vector_field(l, field)?;
            let r = self.vector_field(r, field)?;
            let (lr, lt) = l.temp;
            let (rr, rt) = r.temp;
            let next = if last { end } else { self.label()? };
            let eq = strict_op == Opcode::Eq;
            let op = if last && !eq { cmp.opcode } else { strict_op };
            self.compare_jump(&cmp, op, l, r, Lab(if eq { next } else { end }), false)?;
            if !last && !eq {
                self.emit(Opcode::ElseEq, Int(0), Lab(next), Int(0))?;
            }
            self.zero_or_null(&cmp, lr, rr, target)?;
            if !last {
                if eq {
                    self.emit(Opcode::NotNull, Reg(target), Lab(end), Int(0))?;
                } else {
                    self.goto(Lab(end))?;
                }
                self.context.resolve_label(next)?;
            }
            self.temp_release(lt)?;
            self.temp_release(rt)?;
        }
        self.context.resolve_label(end)?;
        if cmp.opcode == Opcode::Ne {
            self.emit(Opcode::Not, Reg(target), Reg(target), Int(0))?;
        }
        Ok(())
    }

    fn expr_code_between(&mut self, expr: &Expr, dest: BooleanDest) -> DbResult<()> {
        let value = left(expr)?;
        let [lo, hi] = args(expr) else {
            return Err(internal("BETWEEN must have two bounds"));
        };
        let (reg, temporary) = self.expr_code_vector(value)?;
        let value = Input {
            expr: value,
            register: Some(reg),
        };
        let comparisons = [(Opcode::Ge, &lo.expr), (Opcode::Le, &hi.expr)];
        match dest {
            BooleanDest::Value(target) => {
                let other = self.context.with_parse(get_temp_reg)?;
                for ((op, bound), register) in comparisons.into_iter().zip([target, other]) {
                    self.comparison(
                        Compare::plain(op),
                        value,
                        bound.into(),
                        false,
                        BooleanDest::Value(register),
                    )?;
                }
                self.emit(Opcode::And, Reg(other), Reg(target), Reg(target))?;
                self.temp_release(Some(other))?;
            }
            BooleanDest::Jump {
                dest,
                on_true: false,
                on_null,
            } => {
                for (op, bound) in comparisons {
                    self.comparison(
                        Compare::plain(op),
                        value,
                        bound.into(),
                        false,
                        BooleanDest::Jump {
                            dest,
                            on_true: false,
                            on_null,
                        },
                    )?;
                }
            }
            BooleanDest::Jump {
                dest,
                on_true: true,
                on_null,
            } => {
                let skip = self.label()?;
                self.comparison(
                    Compare::plain(Opcode::Ge),
                    value,
                    (&lo.expr).into(),
                    false,
                    BooleanDest::Jump {
                        dest: Lab(skip),
                        on_true: false,
                        on_null: !on_null,
                    },
                )?;
                self.comparison(
                    Compare::plain(Opcode::Le),
                    value,
                    (&hi.expr).into(),
                    false,
                    BooleanDest::Jump {
                        dest,
                        on_true: true,
                        on_null,
                    },
                )?;
                self.context.resolve_label(skip)?;
            }
        }
        self.temp_release(temporary)
    }

    fn code_case(
        &mut self,
        base: Option<&Expr>,
        arms: &[ExprListItem],
        target: Register,
    ) -> DbResult<()> {
        if arms.is_empty() {
            return Err(internal("empty CASE expression"));
        }
        let end = self.label()?;
        let value = if let Some(base) = base {
            // A CASE arm can shallow-copy this value into the result.
            Some(Input {
                expr: base,
                register: Some(self.expr_code_vector(base)?.0),
            })
        } else {
            None
        };
        let (pairs, remainder) = arms.as_chunks::<2>();
        let default = remainder.first().map(|x| &x.expr);
        for [condition, then] in pairs {
            let next = self.label()?;
            if let Some(base) = value {
                self.comparison(
                    Compare::plain(Opcode::Eq),
                    base,
                    (&condition.expr).into(),
                    false,
                    BooleanDest::Jump {
                        dest: Lab(next),
                        on_true: false,
                        on_null: true,
                    },
                )?;
            } else {
                self.expr_if_false(&condition.expr, Lab(next), true)?;
            }
            self.expr_code(Some(&then.expr), target)?;
            self.goto(Lab(end))?;
            self.context.resolve_label(next)?;
        }
        self.expr_code(default, target)?;
        self.set_do_not_merge_flag_on_copy()?;
        self.context.resolve_label(end)
    }

    fn expr_code_target_and_or(&mut self, expr: &Expr, target: Register) -> DbResult<()> {
        if let Some(alt) = expr_simplified_and_or(expr)? {
            let reg = self.expr_code_target(Some(alt), target)?;
            self.emit(Opcode::And, Reg(reg), Reg(reg), Reg(target))?;
            return Ok(());
        }
        let and = number(expr) == TK_AND;
        let (l, r) = children(expr)?;
        let (first, second) = if expr_eval_rhs_first(l, r) { (r, l) } else { (l, r) };
        let reg = self.expr_code_target(Some(first), target)?;
        let skip = if second.flags.contains(ExprFlags::SUBQUERY) {
            let skip = self.label()?;
            self.emit(
                if and { Opcode::IfNot } else { Opcode::If },
                Reg(reg),
                Lab(skip),
                Int(0),
            )?;
            Some(skip)
        } else {
            None
        };
        let (other, temporary) = self.expr_code_temp(second)?;
        self.emit(
            if and { Opcode::And } else { Opcode::Or },
            Reg(other),
            Reg(reg),
            Reg(target),
        )?;
        if let Some(skip) = skip {
            let end = self.label()?;
            self.goto(Lab(end))?;
            self.context.resolve_label(skip)?;
            self.emit(Opcode::Or, Reg(reg), Reg(reg), Reg(target))?;
            self.context.resolve_label(end)?;
        }
        self.temp_release(temporary)
    }

    pub(crate) fn expr_if_true(
        &mut self,
        expr: &Expr,
        dest: Operand,
        on_null: bool,
    ) -> DbResult<()> {
        self.branch(expr, dest, true, on_null)
    }

    pub(crate) fn expr_if_false(
        &mut self,
        expr: &Expr,
        dest: Operand,
        on_null: bool,
    ) -> DbResult<()> {
        self.branch(expr, dest, false, on_null)
    }

    pub(crate) fn expr_if_false_dup(
        &mut self,
        expr: &Expr,
        dest: Operand,
        on_null: bool,
    ) -> DbResult<()> {
        let copy = self.services.duplicate_expr(expr)?;
        self.expr_if_false(&copy, dest, on_null)
    }

    fn branch(&mut self, expr: &Expr, dest: Operand, on_true: bool, on_null: bool) -> DbResult<()> {
        if let Some(cmp) = Compare::new(expr) {
            let (l, r) = children(expr)?;
            return self.comparison(
                cmp,
                l.into(),
                r.into(),
                expr.flags.contains(ExprFlags::SUBQUERY),
                BooleanDest::Jump {
                    dest,
                    on_true,
                    on_null,
                },
            );
        }
        match number(expr) {
            TK_AND | TK_OR => {
                if let Some(alt) = expr_simplified_and_or(expr)? {
                    return self.branch(alt, dest, on_true, on_null);
                }
                let (l, r) = children(expr)?;
                let (first, second) = if expr_eval_rhs_first(l, r) { (r, l) } else { (l, r) };
                if on_true == (number(expr) == TK_OR) {
                    self.branch(first, dest, on_true, on_null)?;
                    self.branch(second, dest, on_true, on_null)?;
                } else {
                    let skip = self.label()?;
                    self.branch(first, Lab(skip), !on_true, !on_null)?;
                    self.branch(second, dest, on_true, on_null)?;
                    self.context.resolve_label(skip)?;
                }
            }
            TK_NOT => self.branch(left(expr)?, dest, !on_true, on_null)?,
            TK_TRUTH => {
                let (l, r) = children(expr)?;
                let is_not = expr.op2 == TK_ISNOT;
                let test = truth(r)? ^ is_not;
                self.branch(l, dest, test == on_true, is_not == on_true)?;
            }
            TK_ISNULL | TK_NOTNULL => {
                let (reg, temporary) = self.expr_code_temp(left(expr)?)?;
                if temporary.is_some() {
                    self.context.with_vdbe(|v| v.code().typeof_column(reg))?;
                }
                let op = if number(expr) == TK_ISNULL {
                    Opcode::IsNull
                } else {
                    Opcode::NotNull
                };
                self.emit(
                    if on_true { op } else { reverse(op) },
                    Reg(reg),
                    dest,
                    Int(0),
                )?;
                self.temp_release(temporary)?;
            }
            TK_BETWEEN => self.expr_code_between(
                expr,
                BooleanDest::Jump {
                    dest,
                    on_true,
                    on_null,
                },
            )?,
            TK_IN if on_true => {
                let end = self.label()?;
                self.code_in(expr, Lab(end), if on_null { dest } else { Lab(end) })?;
                self.goto(dest)?;
                self.context.resolve_label(end)?;
            }
            TK_IN if on_null => self.code_in(expr, dest, dest)?,
            TK_IN => {
                let end = self.label()?;
                self.code_in(expr, dest, Lab(end))?;
                self.context.resolve_label(end)?;
            }
            _ if expr.always_true() || expr.always_false() => {
                if expr.always_true() == on_true {
                    self.goto(dest)?;
                }
            }
            _ => {
                let (reg, temporary) = self.expr_code_temp(expr)?;
                self.emit(
                    if on_true { Opcode::If } else { Opcode::IfNot },
                    Reg(reg),
                    dest,
                    Int(on_null.into()),
                )?;
                self.temp_release(temporary)?;
            }
        }
        Ok(())
    }
}

impl ExprEmitter<'_, '_, '_, '_> {
    fn code_function(&mut self, expr: &Expr, target: Register) -> DbResult<Register> {
        if expr.flags.contains(ExprFlags::WIN_FUNC) {
            return match &expr.detail {
                ExprDetail::Window(window) => window
                    .result
                    .ok_or_else(|| internal("missing window function result")),
                _ => Err(internal("missing window function descriptor")),
            };
        }
        if self.context.with_parse(|p| Ok(p.ok_const_factor))? && self.constant(expr, true)? {
            return self.expr_code_run_just_once(expr, None);
        }
        let name = literal(expr)?;
        let args = args(expr);
        let arity =
            i16::try_from(args.len()).map_err(|_| sql_error("too many function arguments"))?;
        let internal_enabled = self.context.is_nested()
            || self
                .context
                .connection()
                .db_flags
                .contains(DbFlags::INTERNAL_FUNC);
        let Some(mut function) = self
            .find_function(expr)?
            .filter(|def| {
                !matches!(def.implementation, FunctionImplementation::Aggregate { .. })
                    && (internal_enabled || def.flags & SQLITE_FUNC_INTERNAL == 0)
            })
            .map(|def| FuncDef {
                name: Arc::clone(&def.name),
                arity: def.arity,
                encoding: def.encoding,
                flags: def.flags,
                implementation: def.implementation.clone(),
                destructor: def.destructor.clone(),
            })
        else {
            return self.expr_error(expr, named_error(b"unknown function: ", name, b"()"));
        };
        if let FunctionImplementation::Inline(inline) = function.implementation {
            return self.expr_code_inline_function(inline, args, target);
        }
        let from_ddl = expr.flags.contains(ExprFlags::FROM_DDL)
            || self
                .context
                .with_parse(|p| Ok(u32::from(p.prep_flags) & PrepareFlags::FROM_DDL.0 != 0))?;
        let trusted = self
            .context
            .connection()
            .flags
            .contains(ConnectionFlags::TRUSTED_SCHEMA);
        if from_ddl
            && (function.flags & SQLITE_FUNC_DIRECT != 0
                || (!trusted && function.flags & SQLITE_FUNC_UNSAFE != 0))
        {
            return self.expr_error(expr, named_error(b"unsafe use of ", name, b"()"));
        }

        let needs_collation = function.flags & SQLITE_FUNC_NEEDCOLL != 0;
        let mut mask = 0u32;
        let mut coll = None;
        for (i, arg) in args.iter().enumerate() {
            if i < u32::BITS as usize && self.constant(&arg.expr, false)? {
                mask |= 1 << i;
            }
            if needs_collation && coll.is_none() {
                coll = expr_collation(self.context, &arg.expr)?;
            }
        }
        let argc = arity as u32;
        let first = if argc == 0 {
            None
        } else {
            Some(if mask == 0 {
                self.context.with_parse(|p| get_temp_range(p, argc))?
            } else {
                self.alloc(args.len())?
            })
        };
        if let Some(first) = first {
            let column_hint = (function.flags & u32::from(OPFLAG_BYTELENARG)) as u8;
            if let [arg] = args {
                if column_hint != 0 && matches!(number(&arg.expr), TK_COLUMN | TK_AGG_COLUMN) {
                    let mut arg = self.services.duplicate_expr(&arg.expr)?;
                    arg.op2 = column_hint;
                    self.expr_code(Some(&arg), first)?;
                } else {
                    let ExprArguments::List(list) = &expr.arguments else {
                        unreachable!()
                    };
                    self.expr_code_expr_list(list, first, None, ExprCodeListFlags::FACTOR)?;
                }
            } else {
                let ExprArguments::List(list) = &expr.arguments else {
                    unreachable!()
                };
                self.expr_code_expr_list(list, first, None, ExprCodeListFlags::FACTOR)?;
            }
        }
        let overload_index = usize::from(argc >= 2 && expr.flags.contains(ExprFlags::INFIX_FUNC));
        if let Some(arg) = args.get(overload_index) {
            let arg = &arg.expr;
            if number(arg) == TK_COLUMN {
                if let Some(id) = table_id(arg) {
                    if self.table(id)?.is_virtual() {
                        if let Some(overload) = self
                            .context
                            .overload_virtual_scalar(&function, arity, arg)?
                        {
                            function = overload;
                        }
                    }
                }
            }
        }
        if function.flags & SQLITE_FUNC_NEEDCOLL != 0 {
            let p4 = if let Some(p4) = coll {
                p4
            } else {
                let enc = self.context.connection().encoding;
                self.context.with_collations(|_, host| {
                    let CollationLookup::Callable(col) =
                        host.find_coll_seq(enc, None, CollationLookupMode::Existing)?
                    else {
                        return Err(DbError::new(
                            ResultCode::ERROR_MISSING_COLLSEQ,
                            "default collation is unavailable",
                        ));
                    };
                    Ok(P4::Collation {
                        name: Arc::from(col.name),
                        encoding: col.encoding,
                    })
                })?
            };
            self.emit_full(Opcode::CollSeq, [Int(0); 3], p4, 0)?;
        }
        self.context.with_vdbe(|v| {
            v.add_function_call(
                Arc::new(function),
                argc,
                mask,
                first,
                target,
                NameFlags(u32::from(expr.op2)),
            )
        })?;
        if let Some(first) = first {
            if mask == 0 {
                self.context.with_parse(|p| {
                    release_temp_range(p, first, argc);
                    Ok(())
                })?;
            }
        }
        Ok(target)
    }

    fn expr_code_inline_function(
        &mut self,
        function: InlineFunction,
        args: &[ExprListItem],
        target: Register,
    ) -> DbResult<Register> {
        let arg = |i: usize| {
            args.get(i)
                .map(|arg| &arg.expr)
                .ok_or_else(|| internal("missing inline function argument"))
        };
        match function {
            InlineFunction::Coalesce => {
                if args.len() < 2 {
                    return Err(internal("COALESCE needs at least two arguments"));
                }
                let end = self.label()?;
                self.expr_code(Some(arg(0)?), target)?;
                for arg in &args[1..] {
                    self.emit(Opcode::NotNull, Reg(target), Lab(end), Int(0))?;
                    self.expr_code(Some(&arg.expr), target)?;
                }
                self.set_do_not_merge_flag_on_copy()?;
                self.context.resolve_label(end)?;
            }
            InlineFunction::Iif => self.code_case(None, args, target)?,
            InlineFunction::Unlikely => return self.expr_code_target(Some(arg(0)?), target),
            InlineFunction::SqliteOffset => {
                return Err(sql_error("unknown function: sqlite_offset()"))
            }
            InlineFunction::ExprCompare => {
                let value = expr_compare(None, Some(arg(0)?), Some(arg(1)?), None)? as i32;
                self.integer(value, target)?;
            }
            InlineFunction::ExprImpliesExpr => {
                let value = expr_implies_expr(Some(self.context), arg(0)?, arg(1)?, None)?;
                self.integer(i32::from(value), target)?;
            }
            InlineFunction::ImpliesNonnullRow => {
                let anchor = arg(1)?;
                if number(anchor) == TK_COLUMN {
                    let cursor = Int(anchor.table_or_register).as_cursor()?;
                    let predicate = arg(0)?;
                    let mut virtual_tables = Vec::new();
                    self.predicate_virtual_tables(predicate, &mut virtual_tables)?;
                    let value = expr_implies_non_null_row(Some(predicate), cursor, true, |id| {
                        virtual_tables.contains(&id)
                    });
                    self.integer(i32::from(value), target)?;
                } else {
                    self.null(target)?;
                }
            }
            InlineFunction::Affinity => {
                let name: &[u8] = match self.affinity(arg(0)?)? {
                    Affinity::None => b"none",
                    Affinity::Blob => b"blob",
                    Affinity::Text => b"text",
                    Affinity::Numeric => b"numeric",
                    Affinity::Integer => b"integer",
                    Affinity::Real => b"real",
                    Affinity::FlexNum => b"flexnum",
                    Affinity::Defer => return Err(internal("unresolved affinity in affinity()")),
                };
                self.context
                    .with_vdbe(|v| v.code().emit_load_string(target, name))?;
            }
        }
        Ok(target)
    }
    fn predicate_virtual_tables(
        &mut self,
        expr: &Expr,
        virtual_tables: &mut Vec<TableId>,
    ) -> DbResult<()> {
        if number(expr) == TK_COLUMN {
            if let Some(id) = table_id(expr) {
                if !virtual_tables.contains(&id) && self.table(id)?.is_virtual() {
                    virtual_tables.try_reserve(1)?;
                    virtual_tables.push(id);
                }
            }
        }
        for child in [expr.left.as_deref(), expr.right.as_deref()]
            .into_iter()
            .flatten()
            .chain(args(expr).iter().map(|arg| &arg.expr))
        {
            self.predicate_virtual_tables(child, virtual_tables)?;
        }
        Ok(())
    }
}

use Operand::{Cursor as Cur, Int, Label as Lab, Register as Reg};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;
    use core::printf::{sqlite3_record_error_offset_of_expr, ErrorOffset};
    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, CollationHost, ConnectionId, ConnectionView,
        DiagnosticHost, ExprOrigin, FunctionResolution, IndexId, IndexSample, InterruptFlag,
        OpenState, Parse, ParseTail, ResolvedCollation, Schema, SchemaId, SchemaInitInfo,
        SchemaRoot, SelectId, SqlHost, StatementId, Token, Trigger, TriggerId, VirtualTableId,
        SQLITE_FUNC_EPHEM,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::Mem;
    use std::num::NonZeroU16;
    use vm::vdbe::{HaltContext, HaltOutcome, TriggerCounters};
    use vm::vdbeaux::part_01::PreparedCode;
    use vm::{Step, VmHost, VmState};

    fn split_select_columns(
        emit: &mut ExprEmitter<'_, '_, '_, '_>,
        subquery: Expr,
        width: NonZeroU16,
    ) -> DbResult<Vec<Expr>> {
        emit.context
            .project_owned_select_row(subquery, width, |expr| emit.services.duplicate_expr(expr))
    }

    #[derive(Default)]
    struct Host {
        init: SchemaInitInfo,
        interrupt: InterruptFlag,
        schema: Schema,
        table: Option<Table>,
        function: Option<FuncDef>,
        overload: Option<DbResult<Option<FuncDef>>>,
        error_offset: ErrorOffset,
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: ConnectionFlags::default(),
                db_flags: DbFlags::default(),
                disabled_optimizations: 0,
                limits: &HARD_LIMITS,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }
        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            assert_eq!(db, DbId::MAIN);
            Ok(CatalogSchema {
                id: SchemaId(1),
                schema: &self.schema,
                shared_cache: false,
            })
        }
        fn table(&self, id: TableId) -> DbResult<&Table> {
            assert_eq!(id, TableId(7));
            Ok(self.table.as_ref().expect("table fixture"))
        }
        fn index(&self, _: IndexId) -> DbResult<&Index> {
            unreachable!()
        }
        fn trigger(&self, _: TriggerId) -> DbResult<&Trigger> {
            unreachable!()
        }
        fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
            unreachable!()
        }
        fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()> {
            unreachable!()
        }
        fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>> {
            unreachable!()
        }
        fn find_function(
            &self,
            name: &[u8],
            arity: i16,
            _: Encoding,
            _: bool,
        ) -> FunctionResolution<'_> {
            self.function
                .as_ref()
                .filter(|f| f.name.as_ref() == name && (f.arity == arity || f.arity == -1))
                .map_or(FunctionResolution::Missing, FunctionResolution::Callable)
        }
        fn function_id(&self, function: &FuncDef) -> DbResult<core::sqliteint::FunctionId> {
            assert!(Arc::ptr_eq(
                &function.name,
                &self.function.as_ref().unwrap().name
            ));
            Ok(core::sqliteint::FunctionId(1))
        }
        fn vtab_overload_function(
            &mut self,
            original: &FuncDef,
            arity: i16,
            argument: &Expr,
        ) -> DbResult<Option<FuncDef>> {
            let function = self.function.as_ref().unwrap();
            assert_eq!(original.name, function.name);
            assert_eq!(original.arity, function.arity);
            let expected_arity = if original.arity == -1 { 2 } else { original.arity };
            assert_eq!(arity, expected_arity);
            assert_eq!(table_id(argument), Some(TableId(7)));
            self.overload
                .take()
                .expect("unexpected virtual scalar overload lookup")
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }
        fn has_authorizer(&self) -> bool {
            false
        }
        fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            unreachable!()
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId> {
            unreachable!()
        }
        fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
            unreachable!()
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unreachable!()
        }
        fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
            unreachable!()
        }
        fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()> {
            unreachable!()
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            unreachable!()
        }
    }

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            _: Encoding,
            _: Option<&[u8]>,
            _: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            unreachable!()
        }
        fn locate_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &[u8],
            _: core::sqliteint::SchemaLoadState,
        ) -> DbResult<CollationLookup<'_>> {
            unreachable!()
        }
        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            Ok(None)
        }
        fn expr_nn_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool> {
            unreachable!()
        }
        fn expr_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn binary_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn binary_compare(&self, l: &[u8], r: &[u8]) -> std::cmp::Ordering {
            l.cmp(r)
        }
        fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool {
            unreachable!()
        }
        fn expr_add_collate_token(
            &mut self,
            _: &mut Parse<'_>,
            _: Expr,
            _: Token<'_>,
            _: bool,
        ) -> DbResult<Expr> {
            unreachable!()
        }
        fn expr_add_collate_string(
            &mut self,
            _: &mut Parse<'_>,
            _: Expr,
            _: &[u8],
        ) -> DbResult<Expr> {
            unreachable!()
        }
        fn expr_skip_collate<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
        fn expr_skip_collate_and_likely<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
    }

    impl DiagnosticHost for Host {
        fn report_error(&mut self, code: ResultCode, _: u32, _: &str) -> ResultCode {
            code
        }
        fn corrupt_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn misuse_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn cantopen_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
            parse.errors += 1;
            parse.error = Some(error);
        }
        fn error_to_parser(&mut self, _: &mut Parse<'_>, _: ResultCode) -> ResultCode {
            unreachable!()
        }
        fn err_str(&self, _: ResultCode) -> &'static str {
            unreachable!()
        }
        fn error(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn error_clear(&mut self) {
            unreachable!()
        }
        fn error_with_msg(&mut self, _: DbError) {
            unreachable!()
        }
        fn system_error(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn record_error_byte_offset(&mut self, offset: Option<usize>) {
            self.error_offset = offset.map_or(ErrorOffset::Unknown, ErrorOffset::Located);
        }
        fn record_error_offset_of_expr(&mut self, expr: &Expr) {
            sqlite3_record_error_offset_of_expr(&mut self.error_offset, expr);
        }
        fn api_exit(&mut self, _: ResultCode) -> ResultCode {
            unreachable!()
        }
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }
        fn publish_trigger_changes(&mut self, _: i64) {
            unreachable!()
        }
        fn restore_trigger_counters(&mut self, _: TriggerCounters) {
            unreachable!()
        }
        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
    }

    #[derive(Clone, Copy, Debug)]
    enum InOutcome {
        Match,
        Miss,
        Null,
    }

    #[derive(Default)]
    struct Services {
        selects: usize,
        in_outcome: Option<InOutcome>,
    }

    impl ExprEmitServices for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            assert!(expr.right.is_none());
            let mut out = Expr::new(expr.op, expr.origin);
            out.affinity = expr.affinity;
            out.op2 = expr.op2;
            out.flags = expr.flags;
            out.table_or_register = expr.table_or_register;
            out.column_or_variable = expr.column_or_variable;
            out.detail = match expr.detail {
                ExprDetail::None => ExprDetail::None,
                ExprDetail::Table(table) => ExprDetail::Table(table),
                ExprDetail::RegisterCount(count) => ExprDetail::RegisterCount(count),
                _ => panic!("unexpected expression detail in test copy"),
            };
            out.literal = match &expr.literal {
                ExprLiteral::None => ExprLiteral::None,
                ExprLiteral::Integer(n) => ExprLiteral::Integer(*n),
                ExprLiteral::Token(t) => ExprLiteral::Token(t.clone()),
            };
            if let Some(left) = &expr.left {
                out.left = Some(Box::new(self.duplicate_expr(left)?));
            }
            assert!(matches!(expr.arguments, ExprArguments::None));
            Ok(out)
        }
        fn database_for_table(&self, _: &CompileContext<'_, '_, '_>, table: TableId) -> DbResult<DbId> {
            assert_eq!(table, TableId(7));
            Ok(DbId::MAIN)
        }
        fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo> {
            unreachable!()
        }
        fn code_subselect(
            &mut self,
            cx: &mut CompileContext<'_, '_, '_>,
            expr: &Expr,
        ) -> DbResult<Register> {
            self.selects += 1;
            let items = &select(expr)?.result.0;
            let width = NonZeroU32::new(items.len().try_into().unwrap()).unwrap();
            let r = cx.alloc_registers(width)?;
            let bias = (i32::try_from(self.selects).unwrap() - 1) * 10;
            cx.with_vdbe(|v| {
                for (i, item) in items.iter().enumerate() {
                    if number(&item.expr) == TK_NULL {
                        v.code().emit_op1(Opcode::Halt, ResultCode::ERROR.0)?;
                        break;
                    }
                    let ExprLiteral::Integer(value) = item.expr.literal else {
                        panic!("expected an integer mock SELECT result");
                    };
                    v.code().emit_op2(
                        Opcode::Integer,
                        i32::try_from(value).unwrap() + bias,
                        offset(r, i)?.0 as i32,
                    )?;
                }
                Ok(r)
            })
        }
        fn code_in(
            &mut self,
            cx: &mut CompileContext<'_, '_, '_>,
            _: &Expr,
            if_false: Operand,
            if_null: Operand,
            _: &mut ExprCodeState,
        ) -> DbResult<()> {
            let dest = match self.in_outcome.expect("unexpected IN lowering") {
                InOutcome::Match => return Ok(()),
                InOutcome::Miss => if_false,
                InOutcome::Null => if_null,
            };
            cx.with_vdbe(|v| v.code().emit_goto(dest))?;
            Ok(())
        }
    }

    fn term(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn token_at(op: u8, token: &[u8], byte_offset: usize) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(op), ExprOrigin::Offset(byte_offset));
        expr.literal = ExprLiteral::Token(Box::from(token));
        expr
    }

    fn int(n: u32) -> Expr {
        let mut expr = term(TK_INTEGER);
        expr.literal = ExprLiteral::Integer(n);
        expr.flags
            .insert(ExprFlags::INT_VALUE.union(ExprFlags::LEAF));
        expr
    }

    fn binary(op: u8, lhs: Expr, rhs: Expr) -> Expr {
        let mut expr = term(op);
        expr.flags.insert(ExprFlags(
            lhs.flags.union(rhs.flags).0 & ExprFlags::PROPAGATE.0,
        ));
        expr.left = Some(Box::new(lhs));
        expr.right = Some(Box::new(rhs));
        expr
    }

    fn list<const N: usize>(exprs: [Expr; N]) -> ExprList {
        ExprList(
            exprs
                .into_iter()
                .map(|expr| ExprListItem {
                    expr,
                    name: None,
                    name_kind: Default::default(),
                    sort_flags: Default::default(),
                    done: false,
                    reusable: false,
                    sorter_ref: false,
                    explicit_nulls_order: false,
                    used: false,
                    using_term: false,
                    star_name: false,
                    no_expand: false,
                    reference: ExprListRef::OrderBy {
                        result_column: 0,
                        alias: 0,
                    },
                })
                .collect(),
        )
    }

    fn vector(lhs: Expr, rhs: Expr) -> Expr {
        let mut expr = term(TK_VECTOR);
        expr.arguments = ExprArguments::List(list([lhs, rhs]));
        expr
    }

    fn subselect<const N: usize>(id: Option<SelectId>, result: [Expr; N]) -> Expr {
        let mut query = term(TK_SELECT);
        query.flags.insert(ExprFlags::SUBQUERY);
        query.arguments = ExprArguments::Select(Box::new(Select {
            id,
            result: list(result),
            ..Select::default()
        }));
        query
    }

    fn scalar_select(expr: Expr) -> Expr {
        subselect(None, [expr])
    }

    fn program(
        host: &mut Host,
        services: &mut Services,
        lower: impl FnOnce(&mut ExprEmitter<'_, '_, '_, '_>, Register) -> DbResult<()>,
    ) -> DbResult<PreparedCode> {
        program_with_columns(host, services, 1, lower)
    }

    fn program_with_columns(
        host: &mut Host,
        services: &mut Services,
        columns: u16,
        lower: impl FnOnce(&mut ExprEmitter<'_, '_, '_, '_>, Register) -> DbResult<()>,
    ) -> DbResult<PreparedCode> {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 1000);
        let mut cx = CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let out = cx.alloc_registers(NonZeroU32::new(columns.into()).unwrap())?;
        let mut emit = ExprEmitter::new(&mut cx, services);
        lower(&mut emit, out)?;
        let tail = emit.context.with_vdbe(|v| {
            v.set_num_columns(columns)?;
            v.code()
                .emit_op2(Opcode::ResultRow, out.0 as i32, i32::from(columns))?;
            v.code().emit_op0(Opcode::Halt)?;
            Ok(v.code().next_pc())
        })?;
        if emit.context.with_parse(|p| Ok(!p.constants.0.is_empty()))? {
            emit.context
                .with_vdbe(|v| v.code().change_p2(Pc(0), Operand::Address(tail)))?;
            emit.emit_initializers()?;
            emit.goto(Operand::Address(Pc(1)))?;
        }
        let tail = cx.into_tail();
        state
            .finish(b"", tail, false, false, false)?
            .ok_or_else(|| internal("missing test program"))
    }

    fn eval(expr: &Expr) -> DbResult<Value> {
        let mut host = Host::default();
        let built = program(&mut host, &mut Services::default(), |emit, r| {
            emit.expr_code(Some(expr), r)
        })?;
        run(built, &mut host)
    }

    fn run(code: PreparedCode, host: &mut Host) -> DbResult<Value> {
        let mut vm = VmState::new(code.program, host)?;
        let Step::Row(row) = vm.step(host)? else {
            panic!("no result row")
        };
        mem::take(&mut row[0]).into_value()
    }

    #[test]
    fn row_value_comparisons_follow_three_valued_lexicographic_rules() {
        for (expr, result) in [
            (
                binary(TK_EQ, vector(term(TK_NULL), int(2)), vector(int(9), int(2))),
                Value::Null,
            ),
            (
                binary(TK_EQ, vector(term(TK_NULL), int(1)), vector(int(9), int(2))),
                Value::Integer(0),
            ),
            (
                binary(TK_LT, vector(int(1), term(TK_NULL)), vector(int(2), int(0))),
                Value::Integer(1),
            ),
            (
                binary(TK_LE, vector(int(1), int(3)), vector(int(1), int(3))),
                Value::Integer(1),
            ),
            (
                binary(
                    TK_IS,
                    vector(term(TK_NULL), int(3)),
                    vector(term(TK_NULL), int(3)),
                ),
                Value::Integer(1),
            ),
        ] {
            assert_eq!(eval(&expr), Ok(result));
        }
        let err = eval(&binary(TK_EQ, vector(int(1), int(2)), int(1))).unwrap_err();
        assert_eq!(err.message_bytes(), b"row value misused");
    }

    #[test]
    fn simple_case_preserves_scalar_subselect_and_row_mismatch_diagnostics() {
        let execute = |base, when| {
            let mut expr = term(TK_CASE);
            expr.left = Some(Box::new(base));
            expr.arguments = ExprArguments::List(list([when, int(3)]));
            eval(&expr).unwrap_err()
        };
        let scalar = execute(int(1), subselect(None, [int(1), int(2)]));
        assert_eq!(scalar.code, ResultCode::ERROR);
        assert_eq!(
            scalar.message_bytes(),
            b"sub-select returns 2 columns - expected 1"
        );
        let row = execute(vector(int(1), int(2)), int(1));
        assert_eq!(row.code, ResultCode::ERROR);
        assert_eq!(row.message_bytes(), b"row value misused");
    }

    #[test]
    fn split_select_columns_share_evaluation_until_right_join_depth_increases() {
        let mut host = Host::default();
        let mut services = Services::default();
        let code = program_with_columns(&mut host, &mut services, 4, |emit, r| {
            let columns = split_select_columns(
                emit,
                subselect(None, [int(3), int(4)]),
                NonZeroU16::new(2).unwrap(),
            )?;
            for depth in [0, 1] {
                emit.context.with_parse(|p| {
                    p.within_right_join_subroutine = depth;
                    Ok(())
                })?;
                let i = usize::from(depth) * 2;
                emit.expr_code(Some(&columns[0]), offset(r, i)?)?;
                emit.expr_code_copy(&columns[1], offset(r, i + 1)?)?;
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(services.selects, 2);
        let mut vm = VmState::new(code.program, &host).unwrap();
        let Step::Row(row) = vm.step(&mut host).unwrap() else {
            panic!("no result row");
        };
        let values = row
            .iter_mut()
            .map(|cell| mem::take(cell).into_value().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(values, [3, 4, 13, 14].map(Value::Integer));
    }

    #[test]
    fn projected_select_row_survives_its_source_and_reuses_registers_across_emitters() {
        let mut host = Host::default();
        let mut services = Services::default();
        let code = program_with_columns(&mut host, &mut services, 2, |emit, r| {
            let columns = {
                let query = subselect(None, [int(3), int(4)]);
                emit.context
                    .project_select_row(&query, NonZeroU16::new(2).unwrap())?
            };
            emit.expr_code(Some(&columns[1]), r)?;
            let mut next = ExprEmitter::new(emit.context, emit.services);
            next.expr_code_copy(&columns[0], offset(r, 1)?)
        })
        .unwrap();
        assert_eq!(services.selects, 1);
        let mut vm = VmState::new(code.program, &host).unwrap();
        let Step::Row(row) = vm.step(&mut host).unwrap() else {
            panic!("no result row");
        };
        assert_eq!(mem::take(&mut row[0]).into_value(), Ok(Value::Integer(4)));
        assert_eq!(mem::take(&mut row[1]).into_value(), Ok(Value::Integer(3)));
    }

    #[test]
    fn projected_select_row_rejects_a_width_mismatch_before_emission() {
        let mut host = Host::default();
        let mut services = Services::default();
        let Err(error) = program(&mut host, &mut services, |emit, _| {
            emit.context
                .project_select_row(&scalar_select(int(3)), NonZeroU16::new(2).unwrap())?;
            Ok(())
        }) else {
            panic!("mismatched SELECT projection compiled successfully");
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"2 columns assigned 1 values");
        assert_eq!(services.selects, 0);
    }

    #[test]
    fn separate_assignments_do_not_share_a_materialization_even_with_the_same_select_id() {
        let mut host = Host::default();
        let mut services = Services::default();
        let code = program(&mut host, &mut services, |emit, r| {
            let width = NonZeroU16::new(2).unwrap();
            let query = || subselect(Some(SelectId(1)), [int(3), int(4)]);
            let first = split_select_columns(emit, query(), width)?;
            let second = split_select_columns(emit, query(), width)?;
            emit.expr_code(Some(&first[0]), r)?;
            emit.expr_code_copy(&second[1], r)
        })
        .unwrap();
        assert_eq!(services.selects, 2);
        assert_eq!(run(code, &mut host), Ok(Value::Integer(14)));
    }

    #[test]
    fn split_select_reports_an_assignment_width_mismatch() {
        let Err(err) = program(&mut Host::default(), &mut Services::default(), |emit, r| {
            let columns =
                split_select_columns(emit, scalar_select(int(3)), NonZeroU16::new(2).unwrap())?;
            emit.expr_code(Some(&columns[0]), r)
        }) else {
            panic!("mismatched assignment compiled successfully");
        };
        assert_eq!(err.code, ResultCode::ERROR);
        assert_eq!(err.message_bytes(), b"2 columns assigned 1 values");
    }

    #[test]
    fn split_select_column_retains_field_affinity_after_register_rewrite() {
        let mut second = int(4);
        second.affinity = Affinity::Real;
        let code = program(&mut Host::default(), &mut Services::default(), |emit, r| {
            let mut columns = split_select_columns(
                emit,
                subselect(None, [int(3), second]),
                NonZeroU16::new(2).unwrap(),
            )?;
            emit.expr_code(Some(&columns[1]), r)?;
            expr_to_register(&mut columns[1], r)?;
            assert_eq!(emit.affinity(&columns[1])?, Affinity::Real);
            Ok(())
        })
        .unwrap();
        assert_eq!(run(code, &mut Host::default()), Ok(Value::Integer(4)));
    }

    #[test]
    fn in_predicates_route_match_miss_and_null_for_both_null_policies() {
        let expr = term(TK_IN);
        for (outcome, truth) in [
            (InOutcome::Match, Some(true)),
            (InOutcome::Miss, Some(false)),
            (InOutcome::Null, None),
        ] {
            for on_true in [false, true] {
                for on_null in [false, true] {
                    let mut host = Host::default();
                    let mut services = Services {
                        in_outcome: Some(outcome),
                        ..Services::default()
                    };
                    let code = program(&mut host, &mut services, |emit, r| {
                        let taken = emit.label()?;
                        let end = emit.label()?;
                        if on_true {
                            emit.expr_if_true(&expr, Lab(taken), on_null)?;
                        } else {
                            emit.expr_if_false(&expr, Lab(taken), on_null)?;
                        }
                        emit.integer(0, r)?;
                        emit.goto(Lab(end))?;
                        emit.context.resolve_label(taken)?;
                        emit.integer(1, r)?;
                        emit.context.resolve_label(end)
                    })
                    .unwrap();
                    let expected = truth.map_or(on_null, |truth| truth == on_true);
                    assert_eq!(
                        run(code, &mut host),
                        Ok(Value::Integer(i64::from(expected))),
                        "{outcome:?}, on_true={on_true}, on_null={on_null}"
                    );
                }
            }
        }
    }

    #[test]
    fn between_reads_the_base_once_and_boolean_skips_a_faulting_subquery() {
        let mut expr = term(TK_BETWEEN);
        expr.left = Some(Box::new(scalar_select(int(3))));
        expr.arguments = ExprArguments::List(list([int(2), int(4)]));
        let mut host = Host::default();
        let mut services = Services::default();
        let built = program(&mut host, &mut services, |emit, r| {
            emit.expr_code(Some(&expr), r)
        })
        .unwrap();
        assert_eq!(services.selects, 1);
        assert_eq!(run(built, &mut host), Ok(Value::Integer(1)));
        assert_eq!(
            eval(&binary(TK_AND, scalar_select(term(TK_NULL)), int(0))),
            Ok(Value::Integer(0))
        );
        assert_eq!(
            eval(&binary(TK_OR, int(1), scalar_select(term(TK_NULL)))),
            Ok(Value::Integer(1))
        );
        assert_eq!(
            eval(&binary(TK_AND, term(TK_NULL), scalar_select(term(TK_NULL))))
                .unwrap_err()
                .code,
            ResultCode::ERROR
        );
    }

    #[test]
    fn initialization_reuses_constants_and_integer_emission_keeps_signed_boundaries() {
        let mut host = Host::default();
        let mut services = Services::default();
        let built = program(&mut host, &mut services, |emit, r| {
            emit.context.with_parse(|p| {
                p.ok_const_factor = true;
                Ok(())
            })?;
            let (a, free_a) = emit.expr_code_temp(&int(12))?;
            let (b, free_b) = emit.expr_code_temp(&int(12))?;
            assert_eq!((a, free_a), (b, None));
            assert_eq!(free_b, None);
            let mut nulls = term(TK_NULLS);
            nulls.detail = ExprDetail::RegisterCount(1);
            emit.queue_constant(nulls, r, false)?;
            emit.emit(Opcode::Add, Reg(a), Reg(b), Reg(r))?;
            Ok(())
        })
        .unwrap();
        assert_eq!(run(built, &mut host), Ok(Value::Integer(24)));
        let mut limit = term(TK_INTEGER);
        limit.literal = ExprLiteral::Token(Box::from(&b"9223372036854775808"[..]));
        assert_eq!(eval(&limit), Ok(Value::Real(9223372036854775808.0)));
        let mut negative = term(TK_UMINUS);
        negative.left = Some(Box::new(limit));
        assert_eq!(eval(&negative), Ok(Value::Integer(i64::MIN)));
    }

    #[test]
    fn oversized_hexadecimal_reports_the_literal_byte_offset() {
        let expr = token_at(TK_INTEGER, b"0x10000000000000000", 7);
        let mut host = Host::default();
        let error = program(&mut host, &mut Services::default(), |emit, r| {
            emit.expr_code(Some(&expr), r)
        })
        .err()
        .expect("oversized hexadecimal was accepted");
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"hex literal too big: 0x10000000000000000"
        );
        assert_eq!(host.error_offset, ErrorOffset::Located(7));
    }

    #[test]
    fn function_diagnostics_track_sql_offsets_but_not_schema_expression_offsets() {
        for (op, name, message, prepare_from_ddl) in [
            (
                TK_FUNCTION,
                &b"missing"[..],
                &b"unknown function: missing()"[..],
                false,
            ),
            (
                TK_AGG_FUNCTION,
                &b"sum"[..],
                &b"misuse of aggregate: sum()"[..],
                false,
            ),
            (
                TK_FUNCTION,
                &b"restricted"[..],
                &b"unsafe use of restricted()"[..],
                true,
            ),
        ] {
            for from_ddl in [false, true] {
                let mut expr = token_at(op, name, 7);
                if from_ddl {
                    expr.flags.insert(ExprFlags::FROM_DDL);
                }
                let mut host = Host {
                    function: Some(FuncDef {
                        name: Arc::from(&b"restricted"[..]),
                        arity: 0,
                        encoding: Encoding::Utf8,
                        flags: SQLITE_FUNC_DIRECT,
                        implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {})),
                        destructor: None,
                    }),
                    error_offset: ErrorOffset::Located(99),
                    ..Host::default()
                };
                let error = program(&mut host, &mut Services::default(), |emit, r| {
                    if prepare_from_ddl {
                        emit.context.with_parse(|p| {
                            p.prep_flags |= PrepareFlags::FROM_DDL.0 as u8;
                            Ok(())
                        })?;
                    }
                    emit.expr_code(Some(&expr), r)
                })
                .err()
                .expect("invalid function call was accepted");
                assert_eq!(error.code, ResultCode::ERROR);
                assert_eq!(error.message_bytes(), message);
                assert_eq!(
                    host.error_offset,
                    if from_ddl {
                        ErrorOffset::Unknown
                    } else {
                        ErrorOffset::Located(7)
                    }
                );
            }
        }
    }

    fn virtual_table() -> Table {
        Table {
            name: Box::from(&b"v"[..]),
            columns: vec![Column {
                name: Box::from(&b"value"[..]),
                declared_type: None,
                standard_type: core::sqliteint::ColumnType::Custom,
                collation: None,
                affinity: Affinity::Blob,
                not_null: ConflictAction::None,
                size_estimate: 1,
                name_hash: 0,
                default_index: None,
                flags: ColumnFlags::default(),
            }],
            indexes: vec![],
            affinities: vec![],
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Unassigned,
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 1,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: ConflictAction::None,
            kind: TableKind::Virtual { arguments: vec![] },
            triggers: vec![],
            schema: SchemaId(1),
            column_hashes: [0; 16],
        }
    }

    #[test]
    fn infix_virtual_function_propagates_overload_and_preserves_call_site_arity() {
        let function = |flags| FuncDef {
            name: Arc::from(&b"match"[..]),
            arity: -1,
            encoding: Encoding::Utf8,
            flags,
            implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {})),
            destructor: None,
        };
        let original_flags = Encoding::Utf8 as u32;
        let replacement_flags = original_flags | SQLITE_FUNC_EPHEM;
        let injected = DbError::new(ResultCode::IOERR_NOMEM, "virtual overload error");
        for reply in [
            Ok(None),
            Ok(Some(function(replacement_flags))),
            Err(injected.clone()),
        ] {
            let expected = reply
                .as_ref()
                .map(|def| def.as_ref().map_or(original_flags, |f| f.flags));
            let expected = expected.map_err(Clone::clone);
            let mut host = Host {
                table: Some(virtual_table()),
                function: Some(function(original_flags)),
                overload: Some(reply),
                ..Host::default()
            };
            let built = program(&mut host, &mut Services::default(), |emit, r| {
                let cursor = emit.context.alloc_cursors(NonZeroU32::MIN)?;
                let mut column = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
                column.detail = ExprDetail::Table(Some(TableId(7)));
                column.table_or_register = cursor.0 as i32;
                let mut call = term(TK_FUNCTION);
                call.literal = ExprLiteral::Token(Box::from(&b"match"[..]));
                call.arguments = ExprArguments::List(list([int(4), column]));
                call.flags.insert(ExprFlags::INFIX_FUNC);
                emit.expr_code(Some(&call), r)
            });
            assert!(host.overload.is_none());
            match expected {
                Ok(flags) => {
                    let built = built.unwrap();
                    let instructions = built.program.instructions();
                    assert!(instructions.iter().any(|op| op.opcode == Opcode::VColumn));
                    let call = instructions
                        .iter()
                        .find(|op| op.opcode == Opcode::Function)
                        .unwrap();
                    assert!(
                        matches!(&call.p4, P4::FunctionCall { argc: 2, function } if function.flags == flags)
                    );
                    assert_eq!(call.p1, Int(1));
                }
                Err(error) => assert!(matches!(built, Err(actual) if actual == error)),
            }
        }
    }

    #[test]
    fn constant_boolean_reductions_do_not_hide_missing_functions() {
        for sql in [
            &b"SELECT 0 AND missing_function();"[..],
            &b"SELECT missing_function() IN ();"[..],
            &b"SELECT missing_function() NOT IN ();"[..],
            &b"SELECT (missing_function() IN (SELECT 1)) IN ();"[..],
        ] {
            let output = crate::prepare_first(sql, &mut Host::default(), Default::default());
            let Err(error) = output.result else {
                panic!("an unresolved function was discarded before name resolution");
            };
            assert_eq!(
                error.error.message_bytes(),
                b"no such function: missing_function"
            );
        }
    }

    #[test]
    fn empty_in_preserves_aggregate_query_cardinality() {
        let mut host = Host {
            function: Some(FuncDef {
                name: Arc::from(&b"sum"[..]),
                arity: 1,
                encoding: Encoding::Utf8,
                flags: Encoding::Utf8 as u32,
                implementation: FunctionImplementation::Aggregate {
                    step: Arc::new(|_, _| {}),
                    finalize: Arc::new(|_| {}),
                    window: None,
                },
                destructor: None,
            }),
            ..Host::default()
        };
        let output = crate::prepare_first(
            b"SELECT sum(x) IN (), sum(x) NOT IN () FROM (SELECT 2 AS x UNION ALL SELECT 5);",
            &mut host,
            Default::default(),
        );
        let crate::CompileStatement::Program(code) = output.result.unwrap() else {
            panic!("expected a prepared program");
        };
        let mut ready = code.into_ready(&host).unwrap();
        let Step::Row(row) = ready.vm.step(&mut host).unwrap() else {
            panic!("expected an aggregate row");
        };
        assert_eq!(row[0].as_integer(), Some(0));
        assert_eq!(row[1].as_integer(), Some(1));
        assert!(matches!(ready.vm.step(&mut host).unwrap(), Step::Done));
    }

    #[test]
    fn parsed_operators_select_the_reference_virtual_overload_operand() {
        for (sql, name, argc, overloaded) in [
            (&b"SELECT value like 'x';"[..], &b"like"[..], 2, true),
            (&b"SELECT 'x' like value;"[..], &b"like"[..], 2, false),
            (
                &b"SELECT value not like 'x' ESCAPE '!';"[..],
                &b"like"[..],
                3,
                false,
            ),
            (
                &b"SELECT 'x' not like value ESCAPE '!';"[..],
                &b"like"[..],
                3,
                true,
            ),
            (&b"SELECT value not match 'x';"[..], &b"match"[..], 2, false),
            (&b"SELECT 'x' not match value;"[..], &b"match"[..], 2, true),
            (&b"SELECT value -> 'x';"[..], &b"->"[..], 2, true),
            (&b"SELECT 'x' ->> value;"[..], &b"->>"[..], 2, false),
        ] {
            let function = |flags| FuncDef {
                name: Arc::from(name),
                arity: argc,
                encoding: Encoding::Utf8,
                flags,
                implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {})),
                destructor: None,
            };
            let function_flags = Encoding::Utf8 as u32;
            let replacement = function(function_flags | SQLITE_FUNC_EPHEM);
            let function = function(function_flags);
            let expected_flags = if overloaded {
                replacement.flags
            } else {
                function.flags
            };
            let mut host = Host {
                table: Some(virtual_table()),
                function: Some(function),
                overload: overloaded.then_some(Ok(Some(replacement))),
                ..Host::default()
            };
            let mut expr = crate::actions::expression_tests::parse_result_expr(sql);
            let built = program(&mut host, &mut Services::default(), |emit, r| {
                let cursor = emit.context.alloc_cursors(NonZeroU32::MIN)?;
                let call = match expr.op {
                    ExprOp::Token(TK_NOT) => expr.left.as_deref_mut().unwrap(),
                    _ => &mut expr,
                };
                let ExprArguments::List(args) = &mut call.arguments else {
                    panic!("expected a function");
                };
                let argument = args
                    .0
                    .iter_mut()
                    .find(|item| item.expr.op == ExprOp::Token(TK_ID))
                    .expect("expected the virtual table column");
                let mut column = Expr::new(ExprOp::Column, argument.expr.origin);
                column.detail = ExprDetail::Table(Some(TableId(7)));
                column.table_or_register = cursor.0 as i32;
                argument.expr = column;
                emit.expr_code(Some(&expr), r)
            })
            .unwrap();
            assert!(host.overload.is_none());
            assert!(built.program.instructions().iter().any(|op| {
                matches!(
                    &op.p4,
                    P4::FunctionCall { argc: actual, function }
                    if *actual == argc as u32 && function.flags == expected_flags
                )
            }));
        }
    }

    #[test]
    fn generated_blob_passthrough_hints_only_the_final_column_read() {
        use core::sqliteint::{OPFLAG_LENGTHARG, OPFLAG_TYPEOFARG};

        for (affinity, strict, trailing) in [
            (Affinity::Blob, false, Opcode::Column),
            (Affinity::Text, false, Opcode::Affinity),
            (Affinity::Blob, true, Opcode::TypeCheck),
        ] {
            for hint in [OPFLAG_LENGTHARG, OPFLAG_TYPEOFARG, OPFLAG_BYTELENARG] {
                let mut table = virtual_table();
                table.flags = TableFlags::HAS_VIRTUAL;
                if strict {
                    table.flags.insert(TableFlags::STRICT);
                }
                let mut generated = crate::delete::tests::column(b"g", affinity);
                generated.flags = ColumnFlags::VIRTUAL;
                generated.default_index = std::num::NonZeroU16::new(1);
                table.columns.push(generated);
                let mut payload = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
                payload.detail = ExprDetail::Table(Some(TableId(7)));
                payload.table_or_register = -1;
                table.kind = TableKind::Ordinary {
                    add_column_offset: 0,
                    foreign_keys: vec![],
                    defaults: list([payload]),
                };
                let mut host = Host {
                    table: Some(table),
                    ..Host::default()
                };
                let built = program(&mut host, &mut Services::default(), |emit, r| {
                    let cursor = emit.context.alloc_cursors(NonZeroU32::MIN)?;
                    emit.expr_code_get_column(TableId(7), 1, cursor, r, hint)?;
                    Ok(())
                })
                .unwrap();
                let ops = built.program.instructions();
                let at = ops
                    .iter()
                    .position(|op| op.opcode == Opcode::Column)
                    .unwrap();
                assert_eq!(ops[at].p2, Int(0));
                if trailing == Opcode::Column {
                    assert_eq!(ops[at].p5, u16::from(hint));
                } else {
                    assert_eq!(ops[at].p5, 0);
                    assert_eq!(ops[at + 1].opcode, trailing);
                }
            }
        }
    }

    #[test]
    fn generated_column_checks_the_logical_column_and_rejects_cycles() {
        for cycle in [false, true] {
            let mut table = virtual_table();
            table.flags = TableFlags::STRICT.union(TableFlags::HAS_VIRTUAL);
            table.columns[0].flags = ColumnFlags::VIRTUAL;
            table.columns[0].default_index = std::num::NonZeroU16::new(1);
            table.non_virtual_columns = 0;
            let expression = if cycle {
                let mut column = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
                column.detail = ExprDetail::Table(Some(TableId(7)));
                column.table_or_register = -1;
                column
            } else {
                int(16)
            };
            table.kind = TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: vec![],
                defaults: list([expression]),
            };
            let mut host = Host {
                table: Some(table),
                ..Host::default()
            };
            let result = program(&mut host, &mut Services::default(), |emit, r| {
                let cursor = emit.context.alloc_cursors(NonZeroU32::MIN)?;
                emit.expr_code_get_column_of_table(TableId(7), cursor, 0, r)
            });
            if cycle {
                assert!(
                    matches!(result, Err(error) if error.message_bytes() == b"generated column loop on \"value\"")
                );
            } else {
                let code = result.unwrap();
                let guard = code
                    .program
                    .instructions()
                    .iter()
                    .find(|op| op.opcode == Opcode::IfNullRow)
                    .unwrap();
                let check = code
                    .program
                    .instructions()
                    .iter()
                    .find(|op| op.opcode == Opcode::TypeCheck)
                    .unwrap();
                assert_eq!(guard.p3, check.p1);
                assert_eq!(check.p3, Int(2));
                assert!(matches!(check.p4, P4::Table(TableId(7))));
                assert_eq!(
                    code.program
                        .instruction(guard.p2.as_address().unwrap())
                        .unwrap()
                        .opcode,
                    Opcode::ResultRow
                );
            }
        }
    }
}
