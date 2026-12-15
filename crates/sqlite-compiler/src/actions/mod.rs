//! Compiler-owned semantic values and actions for the Lemon parser.

use std::collections::HashMap;
use std::ops::Range;
use std::sync::Arc;

use core::sqliteint::*;
use syntax::parse::part_01::{
    attach_with_to_select, parser_double_link_select, Minor, ParseError, Reduction,
    ReductionDiagnostic, Rule,
    StackEntry,
};
use syntax::parse::*;

use crate::build::{catalog, indexes, sources_txn as source, tables};
use crate::dispatch::CompileActions;
use crate::expr::analysis_subqueries::SubqueryServices;
use crate::expr::ast_affinity as ast;
use crate::select::output;
use crate::trigger::TriggerCodeServices;
use crate::CompileContext;

type Context<'scope, 'sql, 'draft> = CompileContext<'scope, 'sql, 'draft>;
type Entry<'sql> = StackEntry<'sql, Value<'sql>>;
type Output<'sql> = Result<Minor<'sql, Value<'sql>>, ParseError>;

const COLUMN_LIMIT: usize = 2;
const EXPR_DEPTH_LIMIT: usize = 3;
const COMPOUND_LIMIT: usize = 4;
const VARIABLE_LIMIT: usize = 9;

#[derive(Default)]
pub(super) struct CompilerActions {
    next_expr: u32,
    rename_sources: HashMap<CursorId, RenameTarget>,
    rename_using: HashMap<CursorId, IdListId>,
    rename_trigger_columns: Option<IdListId>,
    rename_insert_columns: HashMap<CursorId, IdListId>,
    rename_names: Vec<RenameTarget>,
    views: tables::ViewColumns,
    external_selects: Vec<Select>,
    indexes: Vec<Index>,
    aggregates: Vec<AggInfo>,
    window_functions: HashMap<FunctionId, Arc<FuncDef>>,
    virtual_arguments: Option<VirtualArguments>,
}

struct VirtualArguments {
    table: TableId,
    pending: Option<Range<usize>>,
}

pub(super) enum Value<'sql> {
    Bool(bool),
    U8(u8),
    Expr(Box<Expr>),
    List(ExprList),
    Ids((IdList, IdListId)),
    ExprIds((ExprList, ExprListId)),
    Select(Box<Select>),
    Sources(SrcList),
    FullName((SrcList, Token<'sql>)),
    Join(JoinType),
    On((OnOrUsing, Option<IdListId>)),
    Indexed(Option<Token<'sql>>),
    Compound(CompoundOp),
    Conflict(ConflictAction),
    Cte(Box<Cte>),
    With(With),
    Materialization(Materialization),
    WhereReturning(Option<Expr>, ExprList),
    Upsert(Vec<Upsert>, ExprList),
    TableOptions(TableFlags, Token<'sql>),
    ForeignActions(ConflictAction, ConflictAction),
    ForeignAction(u8, ConflictAction),
    VirtualDraft(Option<Box<tables::TableDraft<'sql>>>, Token<'sql>),
    TriggerEvent(TriggerOp, Option<(IdList, IdListId)>),
    TriggerStep(Box<TriggerStep>),
    TriggerSteps(Vec<TriggerStep>),
    Window(Box<Window>),
    Windows(Vec<Window>),
    FrameBound(FrameBound),
    FrameMode(WindowFrame),
    FrameExclude(FrameExclude),
}

macro_rules! take {
    ($rhs:expr, $index:expr, $variant:ident) => {
        match $rhs[$index].take_minor() {
            Minor::Nonterminal(Value::$variant(value)) => value,
            _ => {
                return Err(internal(concat!("expected parser value ", stringify!($variant))).into())
            }
        }
    };
}

macro_rules! optional {
    ($rhs:expr, $index:expr, $variant:ident) => {
        match $rhs[$index].take_minor() {
            Minor::Empty => None,
            Minor::Nonterminal(Value::$variant(value)) => Some(value),
            _ => {
                return Err(internal(concat!("expected parser value ", stringify!($variant))).into())
            }
        }
    };
}

mod expressions;
#[cfg(test)]
pub(crate) mod expression_tests;
mod schema;
mod services;

pub(super) fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn report_sql_reduction_result<'sql>(
    ctx: &mut Context<'_, 'sql, '_>,
    result: DbResult<()>,
) -> Result<(), ParseError> {
    if let Err(error) = result {
        if !ctx.is_latched_sql_error(&error) {
            return Err(error.into());
        }
        // Lemon can still report a syntax error on this lookahead.
        ctx.report_reduction_diagnostic(ReductionDiagnostic::Recorded(error.into()));
    }
    Ok(())
}

fn nt<'sql>(value: Value<'sql>) -> Minor<'sql, Value<'sql>> {
    Minor::Nonterminal(value)
}

fn tok<'sql>(entry: &Entry<'sql>) -> DbResult<Token<'sql>> {
    maybe_tok(entry)?.ok_or_else(|| internal("missing parser token"))
}

fn maybe_tok<'sql>(entry: &Entry<'sql>) -> DbResult<Option<Token<'sql>>> {
    match entry.minor() {
        Minor::Token(token) => Ok(Some(*token)),
        Minor::Empty => Ok(None),
        Minor::Nonterminal(_) => Err(internal("expected parser token")),
    }
}

fn code(entry: &Entry<'_>) -> DbResult<u8> {
    entry
        .symbol()
        .terminal()
        .map(|kind| kind.code())
        .ok_or_else(|| internal("expected parser terminal"))
}

fn end(token: Token<'_>) -> DbResult<usize> {
    token
        .offset
        .checked_add(token.bytes.len())
        .ok_or_else(|| internal("invalid SQL token span"))
}

fn span<'sql>(ctx: &mut Context<'_, 'sql, '_>, first: usize, last: usize) -> DbResult<Token<'sql>> {
    let bytes = ctx
        .tail()
        .sql_tail
        .get(first..last)
        .ok_or_else(|| internal("invalid SQL span in reduction"))?;
    Ok(Token {
        bytes,
        offset: first,
    })
}

fn push<T>(values: &mut Vec<T>, value: T) -> DbResult<()> {
    values.try_reserve(1)?;
    values.push(value);
    Ok(())
}

fn expression<'sql>(expr: Expr) -> Minor<'sql, Value<'sql>> {
    nt(Value::Expr(Box::new(expr)))
}

fn new_select(
    ctx: &mut Context<'_, '_, '_>,
    result: Option<ExprList>,
    sources: SrcList,
    flags: SelectFlags,
) -> DbResult<Select> {
    ctx.with_parse(|parse| {
        output::select_new(
            parse,
            SelectSpec {
                result,
                sources,
                flags,
                predicate: None,
                group_by: ExprList::default(),
                having: None,
                order_by: ExprList::default(),
                limit: None,
            },
        )
    })
}

fn source_term<'sql>(
    actions: &mut CompilerActions,
    ctx: &mut Context<'_, 'sql, '_>,
    prefix: Option<SrcList>,
    (first, second): (Option<Token<'sql>>, Option<Token<'sql>>),
    alias: Option<Token<'sql>>,
    select: Option<Select>,
    constraint: OnOrUsing,
) -> DbResult<SrcList> {
    let (name, database) = if second.is_some() {
        (second, first)
    } else {
        (first, None)
    };
    let rename = ctx.tail().mode.in_rename_object();
    let identity = name
        .filter(|_| rename)
        .map(|token| u32::try_from(token.offset).map(SourceListId))
        .transpose()
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "source offset out of range"))?;
    let mut list = ctx.with_parse(|parse| {
        source::src_list_append_from_term(
            parse,
            prefix,
            FromTermSpec {
                name,
                database,
                alias,
                select,
                constraint,
            },
            identity,
        )
    })?;
    if let Some(list_id) = identity {
        let index = list.0.len() - 1;
        let item = u16::try_from(index).map_err(|_| internal("rename source index out of range"))?;
        // Cursor identity follows the FROM occurrence through append and rotation.
        let cursor = ctx.alloc_cursors(std::num::NonZeroU32::MIN)?;
        actions.rename_sources.try_reserve(1)?;
        actions.rename_sources.insert(
            cursor,
            RenameTarget::SourceName { list: list_id, item },
        );
        list.0[index].cursor = Some(cursor);
    }
    Ok(list)
}

fn indexed(list: &mut SrcList, index: Option<Option<Token<'_>>>) -> DbResult<()> {
    if let Some(index) = index {
        source::src_list_indexed_by(Some(list), index)?;
    }
    Ok(())
}

fn conflict(op: u8) -> DbResult<ConflictAction> {
    Ok(match op {
        TK_ROLLBACK => ConflictAction::Rollback,
        TK_ABORT => ConflictAction::Abort,
        TK_FAIL => ConflictAction::Fail,
        TK_IGNORE => ConflictAction::Ignore,
        TK_REPLACE => ConflictAction::Replace,
        _ => return Err(internal("invalid conflict action")),
    })
}

impl CompileActions for CompilerActions {
    type Value<'sql> = Value<'sql>;

    fn reduce<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        let rule = reduction.rule.number();
        let look = reduction.lookahead.token;
        if reduction.rule == Rule::FINISH_STATEMENT {
            if !ctx.tail().mode.is_special() {
                let result = catalog::finish_coding(ctx, self);
                report_sql_reduction_result(ctx, result)?;
            }
            return Ok(Minor::Empty);
        }
        Ok(match rule {
            0 | 1 => {
                ctx.sql_explain(if rule == 0 { 1 } else { 2 });
                Minor::Empty
            }
            3 => {
                let mode = match take!(rhs, 1, U8) {
                    TK_DEFERRED => TransactionMode::Deferred,
                    TK_IMMEDIATE => TransactionMode::Immediate,
                    TK_EXCLUSIVE => TransactionMode::Exclusive,
                    _ => return Err(internal("invalid BEGIN mode").into()),
                };
                source::begin_transaction(ctx, mode)?;
                Minor::Empty
            }
            4 => nt(Value::U8(TK_DEFERRED)),
            5..=7 => nt(Value::U8(code(&rhs[0])?)),
            8 | 9 => {
                source::end_transaction(
                    ctx,
                    if rule == 8 {
                        TransactionEnd::Commit
                    } else {
                        TransactionEnd::Rollback
                    },
                )?;
                Minor::Empty
            }
            10..=12 => {
                let (op, i) = match rule {
                    10 => (SavepointOp::Begin, 1),
                    11 => (SavepointOp::Release, 2),
                    _ => (SavepointOp::Rollback, 4),
                };
                source::savepoint(ctx, op, tok(&rhs[i])?)?;
                Minor::Empty
            }
            30 | 31 => Minor::Token(look),
            73 | 75 => nt(Value::Conflict(ConflictAction::Default)),
            74 => rhs[2].take_minor(),
            76 => rhs[1].take_minor(),
            77 | 78 | 280..=282 => nt(Value::Conflict(conflict(code(&rhs[0])?)?)),
            84 => {
                let mut select = take!(rhs, 0, Select);
                let kind = if ctx.is_nested() {
                    SelectDestKind::Discard
                } else {
                    SelectDestKind::Output
                };
                let mut dest = output::select_dest_init(kind, 0);
                let result = (|| {
                    if !ctx.connection().db_flags.contains(DbFlags::ENCODING_FIXED) {
                        ctx.read_schema()?;
                    }
                    SubqueryServices::select(self, ctx, &mut select, &mut dest)
                })();
                output::select_delete(*select);
                report_sql_reduction_result(ctx, result)?;
                Minor::Empty
            }
            85..=87 => {
                let mut select = take!(rhs, rhs.len() - 1, Select);
                let with = if rule == 87 {
                    None
                } else {
                    Some(take!(rhs, rhs.len() - 2, With))
                };
                attach_with_to_select(
                    Some(&mut select),
                    with,
                    ctx.connection().limits[COMPOUND_LIMIT],
                )?;
                nt(Value::Select(select))
            }
            88 => {
                let mut prior = take!(rhs, 0, Select);
                let op = take!(rhs, 1, Compound);
                let mut select = take!(rhs, 2, Select);
                if select.prior.is_some() {
                    parser_double_link_select(
                        &mut select,
                        ctx.connection().limits[COMPOUND_LIMIT],
                    )?;
                    let sources = source_term(
                        self,
                        ctx, None, (None, None), None, Some(*select), OnOrUsing::None,
                    )?;
                    select = Box::new(new_select(ctx, None, sources, SelectFlags::default())?);
                }
                select.compound_op = Some(op);
                prior.flags.remove(SelectFlags::MULTI_VALUE);
                select.flags.remove(SelectFlags::MULTI_VALUE);
                select.prior = Some(prior);
                if op != CompoundOp::UnionAll {
                    ctx.with_parse(|parse| {
                        parse.has_compound = true;
                        Ok(())
                    })?;
                }
                nt(Value::Select(select))
            }
            89..=91 => nt(Value::Compound(match rule {
                89 => CompoundOp::Union,
                90 => CompoundOp::UnionAll,
                _ if code(&rhs[0])? == TK_EXCEPT => CompoundOp::Except,
                _ => CompoundOp::Intersect,
            })),
            92 | 93 => {
                let flags = match take!(rhs, 1, U8) {
                    TK_DISTINCT => SelectFlags::DISTINCT,
                    TK_ALL => SelectFlags::ALL,
                    _ => SelectFlags::default(),
                };
                let result = take!(rhs, 2, List);
                let sources = take!(rhs, 3, Sources);
                let mut select = new_select(ctx, Some(result), sources, flags)?;
                select.predicate = optional!(rhs, 4, Expr).map(|expr| *expr);
                select.group_by = optional!(rhs, 5, List).unwrap_or_default();
                select.having = optional!(rhs, 6, Expr).map(|expr| *expr);
                if rule == 93 {
                    select.window_defs = take!(rhs, 7, Windows);
                }
                select.order_by = optional!(rhs, rhs.len() - 2, List).unwrap_or_default();
                select.limit = optional!(rhs, rhs.len() - 1, Expr).map(|expr| *expr);
                nt(Value::Select(Box::new(select)))
            }
            94 => {
                let list = take!(rhs, 2, List);
                nt(Value::Select(Box::new(new_select(
                    ctx,
                    Some(list),
                    SrcList::default(),
                    SelectFlags::VALUES,
                )?)))
            }
            95 => {
                let select = take!(rhs, 0, Select);
                crate::insert::sqlite3_multi_values_end(ctx, &select)?;
                nt(Value::Select(select))
            }
            96 | 97 => {
                let prior = take!(rhs, 0, Select);
                let row = take!(rhs, 3, List);
                let select = self.with_lowerer(|lowerer| {
                    crate::insert::sqlite3_multi_values(ctx, lowerer, *prior, row)
                })?;
                nt(Value::Select(Box::new(select)))
            }
            98 | 99 => nt(Value::U8(code(&rhs[0])?)),
            100 => nt(Value::U8(0)),
            101
            | 106
            | 110
            | 116
            | 130
            | 131
            | 134
            | 143
            | 144
            | 146
            | 148
            | 153
            | 155
            | 166
            | 175
            | 232..=234
            | 237
            | 242
            | 246
            | 252
            | 268
            | 286
            | 385
            | 398
            | 409 => Minor::Empty,
            102..=104 => {
                let mut list = optional!(rhs, 0, List).unwrap_or_default();
                let first = tok(&rhs[1])?;
                let expr = match rule {
                    102 => *take!(rhs, 2, Expr),
                    103 => self.leaf(ctx, TK_ASTERISK, tok(&rhs[2])?)?,
                    _ => {
                        let left = self.leaf(ctx, TK_ID, tok(&rhs[2])?)?;
                        let right = self.leaf(ctx, TK_ASTERISK, tok(&rhs[4])?)?;
                        self.binary(ctx, TK_DOT, left, right)?
                    }
                };
                ast::expr_list_append(&mut list, expr)?;
                if rule == 102 {
                    if let Some(alias) = maybe_tok(&rhs[4])? {
                        self.name_expression(
                            ctx,
                            &mut list,
                            alias,
                            ExprListId(alias.offset as u32),
                        )?;
                    } else {
                        ast::expr_list_set_span(
                            &mut list,
                            span(ctx, first.offset, tok(&rhs[3])?.offset)?.bytes,
                        )?;
                    }
                }
                nt(Value::List(list))
            }
            105 | 117 | 135 | 145 | 147 | 154 | 251 | 269 | 287 | 336 => {
                rhs[if matches!(rule, 135 | 145) { 2 } else { 1 }].take_minor()
            }
            107 => nt(Value::Sources(SrcList::default())),
            108 => {
                let mut list = take!(rhs, 1, Sources);
                source::src_list_shift_join_type(&mut list);
                nt(Value::Sources(list))
            }
            109 => {
                let mut list = take!(rhs, 0, Sources);
                let join = take!(rhs, 1, Join);
                list.0
                    .last_mut()
                    .ok_or_else(|| internal("JOIN has no left source"))?
                    .join = join;
                nt(Value::Sources(list))
            }
            111..=115 => {
                let prefix = optional!(rhs, 0, Sources);
                let last = rhs.len() - 1;
                let (on, using) = optional!(rhs, last, On).unwrap_or_default();
                let mut list = match rule {
                    114 => source_term(
                        self,
                        ctx,
                        prefix,
                        (None, None),
                        maybe_tok(&rhs[4])?,
                        Some(*take!(rhs, 2, Select)),
                        on,
                    )?,
                    115 => {
                        let mut inner = take!(rhs, 2, Sources);
                        let alias = maybe_tok(&rhs[4])?;
                        if prefix.is_none() && alias.is_none() && matches!(on, OnOrUsing::None) {
                            inner
                        } else if let [old] = inner.0.as_mut_slice() {
                            let mut list =
                                source_term(self, ctx, prefix, (None, None), alias, None, on)?;
                            let new = list.0.last_mut().expect("appended FROM term");
                            new.name = old.name.take();
                            new.cursor = old.cursor;
                            new.binding = std::mem::take(&mut old.binding);
                            new.arguments = std::mem::take(&mut old.arguments);
                            new.not_indexed = old.not_indexed;
                            list
                        } else {
                            source::src_list_shift_join_type(&mut inner);
                            let select = new_select(ctx, None, inner, SelectFlags::NESTED_FROM)?;
                            source_term(self, ctx, prefix, (None, None), alias, Some(select), on)?
                        }
                    }
                    _ => {
                        let alias = maybe_tok(&rhs[if rule == 113 { 6 } else { 3 }])?;
                        let mut list = source_term(
                            self,
                            ctx,
                            prefix,
                            (Some(tok(&rhs[1])?), maybe_tok(&rhs[2])?),
                            alias,
                            None,
                            on,
                        )?;
                        if rule == 112 {
                            indexed(&mut list, Some(take!(rhs, 4, Indexed)))?;
                        } else if rule == 113 {
                            let arguments = optional!(rhs, 4, List).unwrap_or_default();
                            source::src_list_func_args(Some(&mut list), arguments)?;
                        }
                        list
                    }
                };
                if let Some(id) = using.filter(|_| ctx.tail().mode.in_rename_object()) {
                    let item = list.0.last_mut()
                        .ok_or_else(|| internal("missing USING source"))?;
                    let cursor = match item.cursor {
                        Some(cursor) => cursor,
                        None => ctx.alloc_cursors(std::num::NonZeroU32::MIN)?,
                    };
                    item.cursor = Some(cursor);
                    self.rename_using.try_reserve(1).map_err(DbError::from)?;
                    self.rename_using.insert(cursor, id);
                }
                nt(Value::Sources(list))
            }
            118..=123 => {
                let first = tok(&rhs[0])?;
                let second = if matches!(rule, 119 | 121 | 123) {
                    Some(tok(&rhs[2])?)
                } else {
                    None
                };
                let alias = if matches!(rule, 122 | 123) {
                    Some(tok(&rhs[rhs.len() - 1])?)
                } else {
                    None
                };
                let list = source_term(
                    self,
                    ctx,
                    None,
                    (Some(first), second),
                    alias,
                    None,
                    OnOrUsing::None,
                )?;
                nt(if matches!(rule, 118 | 119) {
                    Value::FullName((list, second.unwrap_or(first)))
                } else {
                    Value::Sources(list)
                })
            }
            124 => nt(Value::Join(JoinType::INNER)),
            125..=127 => nt(Value::Join(output::join_type(
                tok(&rhs[0])?,
                if rule >= 126 {
                    Some(tok(&rhs[1])?)
                } else {
                    None
                },
                if rule == 127 {
                    Some(tok(&rhs[2])?)
                } else {
                    None
                },
            )?)),
            128 => nt(Value::On((OnOrUsing::On(take!(rhs, 1, Expr)), None))),
            129 => {
                let (ids, identity) = take!(rhs, 2, Ids);
                nt(Value::On((OnOrUsing::Using(ids), Some(identity))))
            }
            132 => nt(Value::Indexed(Some(tok(&rhs[2])?))),
            133 => nt(Value::Indexed(None)),
            136 | 137 => {
                let i = if rule == 136 { 2 } else { 0 };
                let mut list = if rule == 136 {
                    take!(rhs, 0, List)
                } else {
                    ExprList::default()
                };
                ast::expr_list_append(&mut list, *take!(rhs, i, Expr))?;
                let desc = optional!(rhs, i + 1, Bool).unwrap_or(false);
                let nulls = optional!(rhs, i + 2, Bool);
                ast::expr_list_set_sort_order(&mut list, desc, nulls);
                nt(Value::List(list))
            }
            138 | 139 => nt(Value::Bool(rule == 139)),
            140 => Minor::Empty,
            141 | 142 => nt(Value::Bool(rule == 142)),
            149..=151 => {
                let mut limit = take!(rhs, 1, Expr);
                let mut offset = if rule == 149 {
                    None
                } else {
                    Some(take!(rhs, 3, Expr))
                };
                if rule == 151 {
                    std::mem::swap(&mut limit, offset.as_mut().expect("comma offset"));
                }
                expression(self.node(ctx, TK_LIMIT, Some(*limit), offset.map(|expr| *expr))?)
            }
            152 | 159 | 164 | 165 => {
                ctx.tail().with = optional!(rhs, 0, With);
                self.dml(ctx, rule, rhs)?;
                Minor::Empty
            }
            156..=158 => nt(Value::WhereReturning(
                if rule != 157 {
                    Some(*take!(rhs, 1, Expr))
                } else {
                    None
                },
                if rule != 156 {
                    take!(rhs, rhs.len() - 1, List)
                } else {
                    ExprList::default()
                },
            )),
            160 | 162 => {
                let mut list = if rule == 160 {
                    take!(rhs, 0, List)
                } else {
                    ExprList::default()
                };
                let token = tok(&rhs[rhs.len() - 3])?;
                ast::expr_list_append(&mut list, *take!(rhs, rhs.len() - 1, Expr))?;
                self.name_expression(ctx, &mut list, token, ExprListId(token.offset as u32))?;
                nt(Value::List(list))
            }
            161 | 163 => {
                let mut list = if rule == 161 {
                    take!(rhs, 0, List)
                } else {
                    ExprList::default()
                };
                let (names, identity) = take!(rhs, rhs.len() - 4, Ids);
                let vector = *take!(rhs, rhs.len() - 1, Expr);
                let first = list.0.len();
                let destination = ExprListId(identity.0);
                self.with_ast_copy(|copy| {
                    ast::expr_list_append_vector(
                        ctx,
                        &mut list,
                        names,
                        vector,
                        copy,
                        Some((identity, destination)),
                        |_, _| {},
                    )
                })?;
                if ctx.tail().mode.in_rename_object() {
                    for (index, item) in list.0.iter_mut().enumerate().skip(first) {
                        self.remember_expression_name(item, destination, index)?;
                    }
                }
                nt(Value::List(list))
            }
            167..=171 => self.upsert(rule, rhs)?,
            172 => rhs[1].take_minor(),
            173 => rhs[1].take_minor(),
            174 => nt(Value::Conflict(ConflictAction::Replace)),
            176 | 243 | 238 => rhs[1].take_minor(),
            177 | 178 => {
                let token = tok(&rhs[rhs.len() - 1])?;
                let (list, identity) = if rule == 177 {
                    let (list, identity) = take!(rhs, 0, Ids);
                    (Some(list), identity)
                } else {
                    let offset = u32::try_from(token.offset).map_err(|_| {
                        DbError::new(ResultCode::TOOBIG, "identifier offset out of range")
                    })?;
                    (None, IdListId(offset))
                };
                let list = ctx.with_parse(|parse| {
                    indexes::id_list_append(parse, list, token, Some(identity))
                })?;
                nt(Value::Ids((list, identity)))
            }
            179..=238 | 278..=279 | 318..=347 | 410..=411 => {
                return self.expression_action(ctx, reduction, rhs)
            }
            253..=257 => {
                crate::pragma::lower::sqlite3_pragma(
                    ctx,
                    self,
                    tok(&rhs[1])?,
                    maybe_tok(&rhs[2])?,
                    if rule == 253 {
                        None
                    } else {
                        Some(tok(&rhs[4])?)
                    },
                    rule >= 256,
                    services::random_suffix,
                )?;
                Minor::Empty
            }
            258 | 259 => rhs[1].take_minor(),
            309 | 310 => rhs[rhs.len() - 1].take_minor(),
            311..=313 => nt(Value::Materialization(match rule {
                311 => Materialization::Any,
                312 => Materialization::Yes,
                _ => Materialization::No,
            })),
            314 => {
                let name = tok(&rhs[0])?;
                let columns = optional!(rhs, 1, ExprIds)
                    .map(|(list, _)| list)
                    .unwrap_or_default();
                let mode = take!(rhs, 2, Materialization);
                let query = *take!(rhs, 4, Select);
                nt(Value::Cte(Box::new(source::cte_new(
                    name, columns, query, mode,
                )?)))
            }
            316 | 317 => {
                let mut with = if rule == 316 {
                    With::default()
                } else {
                    take!(rhs, 0, With)
                };
                let cte = *take!(rhs, rhs.len() - 1, Cte);
                ctx.with_parse(|parse| source::with_add(parse, &mut with, cte))?;
                nt(Value::With(with))
            }
            315 => {
                ctx.with_parse(|parse| {
                    parse.has_with = true;
                    Ok(())
                })?;
                rhs[0].take_minor()
            }
            363..=368 | 379..=384 | 386..=395 => rhs[0].take_minor(),
            348..=358 | 396..=397 | 399..=402 => Minor::Empty,
            _ => return self.schema_action(ctx, reduction, rhs),
        })
    }
}

impl CompilerActions {
    fn dml<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        rule: u16,
        rhs: &mut [Entry<'sql>],
    ) -> Result<(), ParseError> {
        match rule {
            152 | 159 => {
                let update = rule == 159;
                let mut target = take!(rhs, 3, Sources);
                indexed(&mut target, optional!(rhs, 4, Indexed))?;
                let (predicate, returning) = match rhs[rhs.len() - 1].take_minor() {
                    Minor::Empty => (None, ExprList::default()),
                    Minor::Nonterminal(Value::WhereReturning(predicate, returning)) => {
                        (predicate, returning)
                    }
                    _ => return Err(internal("expected DML WHERE or RETURNING clause").into()),
                };
                if !returning.0.is_empty() {
                    tables::add_returning(ctx, returning)?;
                }
                if update {
                    let changes = take!(rhs, 6, List);
                    let limit = ctx.connection().limits[COLUMN_LIMIT];
                    ctx.with_diagnostics(|parse, diagnostics| {
                        ast::expr_list_check_length(parse, &changes, limit, "set list", diagnostics)
                    })?;
                    let from = take!(rhs, 7, Sources);
                    if from.0.len() > 1 {
                        // Resolve the FROM joins without the UPDATE target as a join operand.
                        let select = new_select(ctx, None, from, SelectFlags::NESTED_FROM)?;
                        target = source_term(
                            self,
                            ctx,
                            Some(target),
                            (None, None),
                            None,
                            Some(select),
                            OnOrUsing::None,
                        )?;
                    } else {
                        ctx.with_parse(|parse| {
                            source::src_list_append_list(parse, &mut target, from)
                        })?;
                    }
                    let conflict = take!(rhs, 2, Conflict);
                    self.with_lowerer(|lowerer| {
                        crate::update::sqlite3_update(
                            ctx,
                            lowerer,
                            crate::update::UpdateInput {
                                source: target,
                                changes,
                                predicate,
                                order: ExprList::default(),
                                limit: None,
                            },
                            conflict,
                            None,
                            None,
                        )
                    })?;
                } else {
                    self.with_lowerer(|lowerer| {
                        crate::delete::delete_from(
                            ctx,
                            lowerer,
                            target,
                            predicate,
                            ExprList::default(),
                            None,
                            None,
                        )
                    })?;
                }
            }
            _ => {
                let target = take!(rhs, 3, Sources);
                let columns = optional!(rhs, 4, Ids).map(|(list, _)| list);
                let conflict = take!(rhs, 1, Conflict);
                let (select, upsert, returning) = if rule == 164 {
                    let (upsert, returning) = take_upsert(&mut rhs[6])?;
                    (Some(*take!(rhs, 5, Select)), upsert, returning)
                } else {
                    (
                        None,
                        Vec::new(),
                        optional!(rhs, 7, List).unwrap_or_default(),
                    )
                };
                if !returning.0.is_empty() {
                    tables::add_returning(ctx, returning)?;
                }
                self.with_lowerer(|lowerer| {
                    crate::insert::sqlite3_insert(
                        ctx, lowerer, (target, columns), select, conflict, upsert, None,
                    )
                })?;
            }
        }
        Ok(())
    }

    fn upsert<'sql>(&mut self, rule: u16, rhs: &mut [Entry<'sql>]) -> Output<'sql> {
        if rule == 167 {
            return Ok(nt(Value::Upsert(Vec::new(), take!(rhs, 1, List))));
        }
        let keyed = matches!(rule, 168 | 169);
        let update = matches!(rule, 168 | 171);
        let (mut following, returning) = if keyed {
            let last = rhs.len() - 1;
            take_upsert(&mut rhs[last])?
        } else {
            (
                Vec::new(),
                optional!(rhs, rhs.len() - 1, List).unwrap_or_default(),
            )
        };
        let clause = Upsert {
            target: if keyed {
                Some(take!(rhs, 3, List))
            } else {
                None
            },
            target_where: if keyed {
                optional!(rhs, 5, Expr).map(|expr| *expr)
            } else {
                None
            },
            set: if update {
                Some(take!(rhs, rhs.len() - 3, List))
            } else {
                None
            },
            predicate: if update {
                optional!(rhs, rhs.len() - 2, Expr).map(|expr| *expr)
            } else {
                None
            },
            duplicate: false,
            index: None,
            source: None,
            data_register: None,
            data_cursor: None,
            index_cursor: None,
        };
        following.try_reserve(1).map_err(DbError::from)?;
        following.insert(0, clause);
        Ok(nt(Value::Upsert(following, returning)))
    }
}

fn take_upsert(entry: &mut Entry<'_>) -> DbResult<(Vec<Upsert>, ExprList)> {
    match entry.take_minor() {
        Minor::Empty => Ok((Vec::new(), ExprList::default())),
        Minor::Nonterminal(Value::Upsert(upsert, returning)) => Ok((upsert, returning)),
        _ => Err(internal("expected UPSERT or RETURNING clause")),
    }
}
