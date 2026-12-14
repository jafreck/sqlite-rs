use crate::alter::{self, ConstraintTarget};
use crate::build::indexes::{ForeignKeyRename, ForeignKeySpec};
use crate::build::tables::{CreateTableKind, TableDraft, TableEnd, TableName, ViewDefinition};
use crate::delete::copy_bytes;
use crate::expr::analysis_subqueries::expr_id_to_true_false;
use crate::expr::emit::ExprEmitter;
use crate::resolve::Resolver;
use crate::spine::TableReduction;
use crate::trigger;
use std::num::NonZeroU32;
use vm::{Instruction, Opcode, Operand};

use super::*;
use services::random_suffix;

enum Constraint<'sql> {
    Name(Token<'sql>),
    Default(Expr, Token<'sql>),
    NotNull(ConflictAction),
    Primary(Option<ExprList>, ConflictAction, bool, SortFlags),
    Unique(ExprList, ConflictAction),
    Check(Expr, Token<'sql>),
    Foreign(ForeignKeySpec<'sql>, Option<bool>),
    Defer(bool),
    Collate(Token<'sql>),
    Generated(Expr, Option<Token<'sql>>),
}

fn sort(desc: bool) -> SortFlags {
    if desc {
        SortFlags::DESC
    } else {
        SortFlags::default()
    }
}

fn foreign<'sql>(
    child: Option<(ExprList, ExprListId)>,
    parent: Token<'sql>,
    referenced: Option<(ExprList, ExprListId)>,
    (on_delete, on_update): (ConflictAction, ConflictAction),
    renaming: bool,
) -> ForeignKeySpec<'sql> {
    let (child_columns, child_id) = child.unzip();
    let (parent_columns, parent_id) = referenced.unzip();
    ForeignKeySpec {
        child_columns,
        parent,
        parent_columns,
        on_delete,
        on_update,
        rename: renaming.then_some(ForeignKeyRename {
            key: ForeignKeyId(parent.offset as u32),
            child_columns: child_id,
            parent_columns: parent_id,
        }),
    }
}

fn actions(entry: &mut Entry<'_>) -> DbResult<(ConflictAction, ConflictAction)> {
    match entry.take_minor() {
        Minor::Nonterminal(Value::ForeignActions(delete, update)) => Ok((delete, update)),
        _ => Err(internal("missing foreign key actions")),
    }
}

fn type_token<'sql>(name: Token<'sql>, ty: Option<Token<'sql>>) -> Token<'sql> {
    ty.unwrap_or(Token {
        bytes: b"",
        offset: name.offset + name.bytes.len(),
    })
}

fn single_source_target(token: Token<'_>) -> RenameTarget {
    RenameTarget::SourceName {
        list: SourceListId(token.offset as u32),
        item: 0,
    }
}

impl CompilerActions {
    pub(super) fn name_expression<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        list: &mut ExprList,
        token: Token<'sql>,
        identity: ExprListId,
    ) -> DbResult<()> {
        ctx.with_parse(|parse| ast::expr_list_set_name(parse, list, token, true, Some(identity)))?;
        if ctx.tail().mode.in_rename_object() {
            let index = list.0.len() - 1;
            self.remember_expression_name(&mut list.0[index], identity, index)?;
        }
        Ok(())
    }

    fn add_constraint<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        draft: &mut TableDraft<'sql>,
        constraint: Constraint<'sql>,
    ) -> Result<(), ParseError> {
        match constraint {
            Constraint::Name(name) => draft.constraint_name = Some(name),
            Constraint::Default(expr, raw) => self.with_ast_copy(|copy| {
                tables::add_default_value(ctx, Some(draft), copy, expr, raw.bytes)
            })?,
            Constraint::NotNull(action) => tables::add_not_null(ctx, Some(draft), action)?,
            Constraint::Primary(terms, action, auto, sort) => {
                tables::add_primary_key(ctx, self, Some(draft), terms, action, auto, sort)?
            }
            Constraint::Unique(columns, conflict) => indexes::create_index(
                ctx,
                self,
                CreateIndexSpec {
                    first: None,
                    second: None,
                    source: None,
                    columns,
                    conflict,
                    start: None,
                    predicate: None,
                    sort: SortFlags::default(),
                    if_not_exists: false,
                    kind: IndexKind::Unique,
                },
                Some(&mut draft.indexes),
            )?,
            Constraint::Check(expr, raw) => {
                tables::add_check_constraint(ctx, Some(draft), expr, raw.bytes)?
            }
            Constraint::Foreign(spec, deferred) => {
                indexes::create_foreign_key(ctx, Some(draft.table_id()), spec)?;
                if let Some(deferred) = deferred {
                    indexes::defer_foreign_key(ctx, Some(draft.table_id()), deferred)?;
                }
            }
            Constraint::Defer(deferred) => {
                indexes::defer_foreign_key(ctx, Some(draft.table_id()), deferred)?
            }
            Constraint::Collate(token) => tables::add_collate_type(ctx, Some(draft), token)?,
            Constraint::Generated(expr, kind) => {
                tables::add_generated(ctx, Some(draft), expr, kind)?
            }
        }
        Ok(())
    }

    pub(super) fn schema_action<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        let rule = reduction.rule.number();
        let look = reduction.lookahead.token;
        Ok(match rule {
            13 => {
                let draft = tables::start_table(
                    ctx,
                    TableName {
                        first: tok(&rhs[4])?,
                        second: maybe_tok(&rhs[5])?,
                        temporary: take!(rhs, 1, Bool),
                        if_not_exists: take!(rhs, 3, Bool),
                        kind: CreateTableKind::Ordinary,
                    },
                )?;
                ctx.table_reduction = draft.map(|draft| TableReduction::Create(Box::new(draft)));
                Minor::Empty
            }
            14 => rhs[0].take_minor(),
            17 => nt(Value::Bool(
                ctx.connection().schema_load.busy == SchemaLoadState::Idle,
            )),
            15 | 16 | 18 | 47 | 48 | 62..=64 | 80 | 81 | 240 | 241 => {
                nt(Value::Bool(matches!(rule, 16 | 48 | 63 | 80 | 240)))
            }
            19 | 20 => {
                let Some(pending) = ctx.table_reduction.take() else {
                    return Ok(Minor::Empty);
                };
                let TableReduction::Create(mut draft) = pending else {
                    return Err(internal("missing CREATE TABLE state").into());
                };
                if rule == 19 {
                    let close = tok(&rhs[3])?;
                    let (options, last) = match rhs[4].take_minor() {
                        Minor::Empty => (TableFlags::default(), close),
                        Minor::Nonterminal(Value::TableOptions(flags, token)) => (flags, token),
                        _ => return Err(internal("missing table options").into()),
                    };
                    let constraint_start = maybe_tok(&rhs[2])?;
                    let sql = ctx.tail().sql_tail;
                    self.with_lowerer(|lowerer| {
                        tables::end_table(
                            ctx,
                            lowerer,
                            &mut draft,
                            TableEnd::Definition {
                                sql,
                                constraint_start,
                                close,
                                last,
                                options,
                            },
                            random_suffix,
                        )
                    })?;
                } else {
                    let mut select = take!(rhs, 1, Select);
                    self.with_lowerer(|lowerer| {
                        tables::end_table(
                            ctx,
                            lowerer,
                            &mut draft,
                            TableEnd::AsSelect(&mut select),
                            random_suffix,
                        )
                    })?;
                }
                Minor::Empty
            }
            21 | 26 | 65 | 72 | 359 | 361 | 362 | 369..=373 => Minor::Empty,
            66 => {
                if let Some(table) = &mut ctx.table_reduction {
                    table.draft_mut().constraint_name = None;
                }
                Minor::Empty
            }
            22 => {
                let Minor::Nonterminal(Value::TableOptions(first, _)) = rhs[0].take_minor() else {
                    return Err(internal("missing preceding table option").into());
                };
                let Minor::Nonterminal(Value::TableOptions(second, last)) = rhs[2].take_minor()
                else {
                    return Err(internal("missing second table option").into());
                };
                nt(Value::TableOptions(first.union(second), last))
            }
            23 | 24 => {
                let token = tok(&rhs[rhs.len() - 1])?;
                let flag = match rule {
                    23 if token.bytes.eq_ignore_ascii_case(b"rowid") => TableFlags::WITHOUT_ROWID,
                    24 if token.bytes.eq_ignore_ascii_case(b"strict") => TableFlags::STRICT,
                    _ => return Err(crate::delete::error_parts(
                        ResultCode::ERROR,
                        &[b"unknown table option: ", token.bytes],
                    ).into()),
                };
                nt(Value::TableOptions(flag, token))
            }
            25 => {
                let name = tok(&rhs[0])?;
                let ty = type_token(name, maybe_tok(&rhs[1])?);
                if let Some(mut pending) = ctx.table_reduction.take() {
                    tables::add_column(ctx, Some(pending.draft_mut()), name, ty)?;
                    ctx.table_reduction = Some(pending);
                }
                Minor::Empty
            }
            27..=29 => Minor::Token(span(
                ctx,
                tok(&rhs[0])?.offset,
                end(tok(&rhs[rhs.len() - 1])?)?,
            )?),
            32..=46 | 60 | 61 | 67..=71 => self.constraint(ctx, reduction, rhs)?,
            49 => nt(Value::ForeignActions(
                ConflictAction::None,
                ConflictAction::None,
            )),
            50 => {
                let (mut delete, mut update) = actions(&mut rhs[0])?;
                match rhs[1].take_minor() {
                    Minor::Nonterminal(Value::ForeignAction(TK_DELETE, action)) => delete = action,
                    Minor::Nonterminal(Value::ForeignAction(TK_UPDATE, action)) => update = action,
                    Minor::Empty => {}
                    _ => return Err(internal("invalid foreign key action").into()),
                }
                nt(Value::ForeignActions(delete, update))
            }
            51 | 52 => Minor::Empty,
            53 | 54 => nt(Value::ForeignAction(
                code(&rhs[1])?,
                take!(rhs, 2, Conflict),
            )),
            55..=59 => nt(Value::Conflict(match rule {
                55 => ConflictAction::SetNull,
                56 => ConflictAction::SetDefault,
                57 => ConflictAction::Cascade,
                58 => ConflictAction::Restrict,
                _ => ConflictAction::None,
            })),
            79 | 83 => {
                let if_exists = take!(rhs, 2, Bool);
                let (source, _) = take!(rhs, 3, FullName);
                self.with_lowerer(|lowerer| {
                    indexes::drop_table(ctx, lowerer, source, rule == 83, if_exists)
                })?;
                Minor::Empty
            }
            82 => {
                let sql = ctx.tail().sql_tail;
                let definition = ViewDefinition {
                    name: TableName {
                        first: tok(&rhs[4])?,
                        second: maybe_tok(&rhs[5])?,
                        temporary: take!(rhs, 1, Bool),
                        if_not_exists: take!(rhs, 3, Bool),
                        kind: CreateTableKind::View,
                    },
                    sql,
                    last: Token {
                        bytes: b"",
                        offset: look.offset,
                    },
                    column_names: optional!(rhs, 6, ExprIds)
                        .map(|(list, _)| list)
                        .unwrap_or_default(),
                    select: *take!(rhs, 8, Select),
                };
                self.with_lowerer(|lowerer| {
                    tables::create_view(ctx, lowerer, definition, random_suffix)
                })?;
                Minor::Empty
            }
            239 => {
                let unique = take!(rhs, 1, Bool);
                let table_token = tok(&rhs[7])?;
                let source = source_term(
                    self,
                    ctx,
                    None,
                    (Some(table_token), None),
                    None,
                    None,
                    OnOrUsing::None,
                )?;
                let start = span(ctx, tok(&rhs[0])?.offset, look.offset)?;
                let first = tok(&rhs[4])?;
                let second = maybe_tok(&rhs[5])?;
                let spec = CreateIndexSpec {
                    first: Some(first),
                    second,
                    source: Some(source),
                    columns: take!(rhs, 9, List),
                    conflict: if unique {
                        ConflictAction::Abort
                    } else {
                        ConflictAction::None
                    },
                    start: Some(start),
                    predicate: optional!(rhs, 11, Expr).map(|expr| *expr),
                    sort: SortFlags::default(),
                    if_not_exists: take!(rhs, 3, Bool),
                    kind: IndexKind::Application,
                };
                indexes::create_index(ctx, self, spec, None)?;
                if ctx.tail().mode.in_rename_object() && ctx.tail().new_index.is_some() {
                    let target = single_source_target(second.unwrap_or(first));
                    ctx.tail()
                        .rename_tokens
                        .remap(single_source_target(table_token), target);
                    ctx.capture_rename_on_table(target);
                }
                Minor::Empty
            }
            244 | 245 => {
                let index = if rule == 244 { 2 } else { 0 };
                let token = tok(&rhs[index])?;
                let (mut list, identity) = if rule == 244 {
                    take!(rhs, 0, ExprIds)
                } else {
                    (ExprList::default(), ExprListId(token.offset as u32))
                };
                let sort_order = optional!(rhs, index + 2, Bool);
                let legacy = ctx.connection().schema_load.busy != SchemaLoadState::Idle;
                if !legacy && (maybe_tok(&rhs[index + 1])?.is_some() || sort_order.is_some()) {
                    return Err(crate::delete::error_parts(
                        ResultCode::ERROR,
                        &[b"syntax error after column name \"", token.bytes, b"\""],
                    )
                    .into());
                }
                ast::expr_list_append(&mut list, self.leaf(ctx, TK_ID, token)?)?;
                self.name_expression(ctx, &mut list, token, identity)?;
                nt(Value::ExprIds((list, identity)))
            }
            247 => rhs[1].take_minor(),
            248 => {
                let if_exists = take!(rhs, 2, Bool);
                let (source, _) = take!(rhs, 3, FullName);
                indexes::drop_index(ctx, self, source, if_exists)?;
                Minor::Empty
            }
            288 | 289 => {
                let first = if rule == 289 {
                    Some(tok(&rhs[1])?)
                } else {
                    None
                };
                let second = if rule == 289 {
                    maybe_tok(&rhs[2])?
                } else {
                    None
                };
                source::reindex(ctx, first, second, |ctx, db, id| {
                    indexes::refill_index(ctx, self, db, id)
                })?;
                Minor::Empty
            }
            290 | 291 => {
                let name = if rule == 291 {
                    Some(tok(&rhs[1])?)
                } else {
                    None
                };
                let database = if rule == 291 {
                    maybe_tok(&rhs[2])?
                } else {
                    None
                };
                let (row_scan_limit, internal_sql) = ctx.edit_parse(|_, host| {
                    Ok((
                        host.analysis_limit(None)? as i32,
                        host.in_internal_sql_exec(),
                    ))
                })?;
                crate::analyze::sqlite3_analyze(
                    ctx,
                    self,
                    name,
                    database,
                    crate::analyze::AnalyzeOptions {
                        row_scan_limit,
                        expire_statements: !ctx.is_nested() && !internal_sql,
                    },
                )?;
                Minor::Empty
            }
            292 => {
                let (sources, _) = take!(rhs, 2, FullName);
                alter::sqlite3_alter_rename_table(ctx, self, sources, tok(&rhs[5])?)?;
                Minor::Empty
            }
            293 => {
                let Some(TableReduction::AddColumn(add, column)) = ctx.table_reduction.take()
                else {
                    return Err(internal("missing ALTER TABLE ADD state").into());
                };
                let definition = span(ctx, column.offset, look.offset)?;
                alter::sqlite3_alter_finish_add_column(ctx, self, *add, definition)?;
                Minor::Empty
            }
            294 => {
                let (sources, _) = take!(rhs, 2, FullName);
                let column = tok(&rhs[5])?;
                let mut add = self.with_ast_copy(|copy| {
                    alter::sqlite3_alter_begin_add_column(ctx, sources, column, copy)
                })?;
                tables::add_column(
                    ctx,
                    Some(&mut add.draft),
                    column,
                    type_token(column, maybe_tok(&rhs[6])?),
                )?;
                ctx.table_reduction = Some(TableReduction::AddColumn(Box::new(add), column));
                Minor::Empty
            }
            295..=301 => {
                let (sources, _) = take!(rhs, 2, FullName);
                match rule {
                    295 => alter::sqlite3_alter_drop_column(ctx, self, sources, tok(&rhs[5])?)?,
                    296 => alter::sqlite3_alter_rename_column(
                        ctx,
                        self,
                        sources,
                        tok(&rhs[5])?,
                        tok(&rhs[7])?,
                    )?,
                    297 | 298 => {
                        let target = if rule == 297 {
                            ConstraintTarget::Named(tok(&rhs[5])?)
                        } else {
                            ConstraintTarget::NotNull(tok(&rhs[5])?)
                        };
                        alter::sqlite3_alter_drop_constraint(ctx, self, sources, target)?;
                    }
                    299 => {
                        let definition = span(ctx, tok(&rhs[7])?.offset, look.offset)?;
                        alter::sqlite3_alter_set_not_null(
                            ctx,
                            self,
                            sources,
                            tok(&rhs[5])?,
                            definition.bytes,
                        )?;
                    }
                    _ => {
                        let named = rule == 300;
                        let c = if named { 6 } else { 4 };
                        let definition = span(ctx, tok(&rhs[4])?.offset, look.offset)?;
                        let inner = span(ctx, end(tok(&rhs[c + 1])?)?, tok(&rhs[c + 3])?.offset)?;
                        let expr = *take!(rhs, c + 2, Expr);
                        alter::sqlite3_alter_add_constraint(
                            ctx,
                            self,
                            sources,
                            if named { Some(tok(&rhs[5])?) } else { None },
                            definition.bytes,
                            inner.bytes,
                            expr,
                        )?;
                    }
                }
                Minor::Empty
            }
            360 | 374 | 378 => rhs[0].take_minor(),
            // Each constraint is applied on reduction; the list keeps only its leading comma.
            375..=377 => Minor::Empty,
            249 | 250 => {
                let into = optional!(rhs, rhs.len() - 1, Expr);
                let db = if rule == 250 {
                    let name = tok(&rhs[1])?;
                    catalog::two_part_name(ctx, name, Some(name))?.0
                } else {
                    DbId::MAIN
                };
                self.vacuum(ctx, db, into.map(|expr| *expr))?;
                Minor::Empty
            }
            260..=277 | 283 => return self.trigger_action(ctx, reduction, rhs),
            302..=308 | 403..=408 => return self.virtual_action(ctx, reduction, rhs),
            284 | 285 => {
                let filename = if rule == 284 {
                    Some(*take!(rhs, 2, Expr))
                } else {
                    None
                };
                let schema = *take!(rhs, if rule == 284 { 4 } else { 2 }, Expr);
                let key = if rule == 284 {
                    optional!(rhs, 5, Expr).map(|expr| *expr)
                } else {
                    None
                };
                self.attachment(ctx, filename, schema, key)?;
                Minor::Empty
            }
            _ => return Err(internal("unrecognized SQLite grammar reduction").into()),
        })
    }

    fn constraint<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        let rule = reduction.rule.number();
        let constraint = match rule {
            32 | 67 => Constraint::Name(tok(&rhs[1])?),
            33..=37 => {
                let i = if matches!(rule, 35 | 36) { 3 } else { 2 };
                let (expr, first, last) = match rule {
                    34 => (
                        *take!(rhs, 2, Expr),
                        end(tok(&rhs[1])?)?,
                        tok(&rhs[3])?.offset,
                    ),
                    37 => {
                        let token = tok(&rhs[2])?;
                        let mut expr = self.leaf(ctx, TK_STRING, token)?;
                        expr_id_to_true_false(&mut expr);
                        (expr, token.offset, end(token)?)
                    }
                    _ => {
                        let mut expr = *take!(rhs, i, Expr);
                        if rule == 36 {
                            expr = self.node(ctx, TK_UMINUS, Some(expr), None)?;
                        }
                        (expr, tok(&rhs[1])?.offset, end(tok(&rhs[i - 1])?)?)
                    }
                };
                Constraint::Default(expr, span(ctx, first, last)?)
            }
            38 => Constraint::NotNull(take!(rhs, 2, Conflict)),
            39 => Constraint::Primary(
                None,
                take!(rhs, 3, Conflict),
                take!(rhs, 4, Bool),
                sort(optional!(rhs, 2, Bool).unwrap_or(false)),
            ),
            40 => Constraint::Unique(ExprList::default(), take!(rhs, 1, Conflict)),
            41 | 70 => Constraint::Check(
                *take!(rhs, 2, Expr),
                span(ctx, end(tok(&rhs[1])?)?, tok(&rhs[3])?.offset)?,
            ),
            42 => Constraint::Foreign(
                foreign(
                    None,
                    tok(&rhs[1])?,
                    optional!(rhs, 2, ExprIds),
                    actions(&mut rhs[3])?,
                    ctx.tail().mode.in_rename_object(),
                ),
                None,
            ),
            43 => {
                let deferred = take!(rhs, 0, Bool);
                Constraint::Defer(deferred)
            }
            44 => Constraint::Collate(tok(&rhs[1])?),
            45 | 46 => Constraint::Generated(
                *take!(rhs, 1, Expr),
                if rule == 46 {
                    Some(tok(&rhs[3])?)
                } else {
                    None
                },
            ),
            60 => return Ok(nt(Value::Bool(false))),
            61 => return Ok(nt(Value::Bool(take!(rhs, 1, Bool)))),
            68 => Constraint::Primary(
                Some(take!(rhs, 3, List)),
                take!(rhs, 6, Conflict),
                take!(rhs, 4, Bool),
                SortFlags::default(),
            ),
            69 => Constraint::Unique(take!(rhs, 2, List), take!(rhs, 4, Conflict)),
            71 => Constraint::Foreign(
                foreign(
                    Some(take!(rhs, 3, ExprIds)),
                    tok(&rhs[6])?,
                    optional!(rhs, 7, ExprIds),
                    actions(&mut rhs[8])?,
                    ctx.tail().mode.in_rename_object(),
                ),
                optional!(rhs, 9, Bool),
            ),
            _ => return Err(internal("unexpected table constraint reduction").into()),
        };
        if let Some(mut pending) = ctx.table_reduction.take() {
            self.add_constraint(ctx, pending.draft_mut(), constraint)?;
            ctx.table_reduction = Some(pending);
        }
        Ok(Minor::Empty)
    }

    fn trigger_action<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        let rule = reduction.rule.number();
        Ok(match rule {
            260 => {
                let name = tok(&rhs[1])?;
                let steps = take!(rhs, 3, TriggerSteps);
                let sql = span(ctx, name.offset, end(tok(&rhs[4])?)?)?;
                trigger::finish_trigger(ctx, self, steps, sql)?;
                Minor::Empty
            }
            261 => {
                let first = tok(&rhs[3])?;
                let second = maybe_tok(&rhs[4])?;
                let (name, database) = second.map_or((first, None), |name| (name, Some(first)));
                let timing = take!(rhs, 5, U8);
                let Minor::Nonterminal(Value::TriggerEvent(operation, columns)) = rhs[6].take_minor() else {
                    return Err(internal("missing trigger event").into());
                };
                let columns = columns.map(|(list, id)| {
                    if ctx.tail().mode.in_rename_object() {
                        self.rename_trigger_columns = Some(id);
                    }
                    list
                });
                let (table, table_token) = take!(rhs, 8, FullName);
                let spec = CreateTriggerSpec {
                    name, database, timing: if timing == TK_AFTER { TriggerTiming::AFTER } else { TriggerTiming::BEFORE },
                    operation, columns, table, when: optional!(rhs, 10, Expr).map(|expr| *expr),
                    temp: take!(rhs, 0, Bool), if_not_exists: take!(rhs, 2, Bool),
                };
                let target = single_source_target(name);
                trigger::begin_trigger(
                    ctx,
                    self,
                    spec,
                    timing == TK_INSTEAD,
                    Some((single_source_target(table_token), target)),
                )?;
                if ctx.tail().mode.in_rename_object() && ctx.tail().new_trigger.is_some() {
                    ctx.capture_rename_on_table(target);
                }
                Minor::Token(name)
            }
            262 => nt(Value::U8(code(&rhs[0])?)),
            263 => nt(Value::U8(TK_INSTEAD)),
            264 => nt(Value::U8(TK_BEFORE)),
            265..=267 => nt(Value::TriggerEvent(
                match code(&rhs[0])? {
                    TK_INSERT => TriggerOp::Insert,
                    TK_DELETE => TriggerOp::Delete,
                    _ => TriggerOp::Update,
                },
                if rule == 267 { Some(take!(rhs, 2, Ids)) } else { None },
            )),
            270 | 271 => {
                let mut steps = if rule == 270 { take!(rhs, 0, TriggerSteps) } else { Vec::new() };
                let next = *take!(rhs, rhs.len() - 2, TriggerStep);
                push(&mut steps, next)?;
                nt(Value::TriggerSteps(steps))
            }
            272 => return Err(sql_error("the INDEXED BY clause is not allowed on UPDATE or DELETE statements within triggers").into()),
            273 => return Err(sql_error("the NOT INDEXED clause is not allowed on UPDATE or DELETE statements within triggers").into()),
            274..=277 => {
                let sql = span(ctx, tok(&rhs[0])?.offset, tok(&rhs[rhs.len() - 1])?.offset)?;
                let step = match rule {
                    274 => {
                        let source = take!(rhs, 2, Sources);
                        let conflict = take!(rhs, 1, Conflict);
                        let set = take!(rhs, 5, List);
                        let from = take!(rhs, 6, Sources);
                        let predicate = optional!(rhs, 7, Expr).map(|expr| *expr);
                        trigger::trigger_update_step(ctx, source, from, set, predicate, TriggerStepMetadata { conflict, span: sql.bytes })?
                    }
                    275 => {
                        let source = take!(rhs, 3, Sources);
                        let columns = if let Some((list, id)) = optional!(rhs, 4, Ids) {
                            if ctx.tail().mode.in_rename_object() {
                                let cursor = source.0.first().and_then(|item| item.cursor)
                                    .ok_or_else(|| internal("missing trigger INSERT source identity"))?;
                                self.rename_insert_columns.try_reserve(1).map_err(DbError::from)?;
                                self.rename_insert_columns.insert(cursor, id);
                            }
                            Some(list)
                        } else {
                            None
                        };
                        let (upsert, returning) = take_upsert(&mut rhs[6])?;
                        if !returning.0.is_empty() {
                            return Err(sql_error("cannot use RETURNING in a trigger").into());
                        }
                        let values = *take!(rhs, 5, Select);
                        let conflict = take!(rhs, 1, Conflict);
                        trigger::trigger_insert_step(ctx, source, columns, values, upsert, TriggerStepMetadata { conflict, span: sql.bytes })?
                    }
                    276 => {
                        let source = take!(rhs, 2, Sources);
                        let predicate = optional!(rhs, 4, Expr).map(|expr| *expr);
                        trigger::trigger_delete_step(ctx, source, predicate, sql.bytes)?
                    }
                    _ => trigger::trigger_select_step(*take!(rhs, 1, Select), sql.bytes)?,
                };
                nt(Value::TriggerStep(Box::new(step)))
            }
            283 => {
                let exists = take!(rhs, 2, Bool);
                let (source, _) = take!(rhs, 3, FullName);
                trigger::drop_trigger(ctx, self, source, exists)?;
                Minor::Empty
            }
            _ => return Err(internal("unrecognized trigger grammar reduction").into()),
        })
    }

    fn virtual_action<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        Ok(match reduction.rule.number() {
            302 | 303 => {
                let Minor::Nonterminal(Value::VirtualDraft(draft, module)) = rhs[0].take_minor()
                else {
                    return Err(internal("missing CREATE VIRTUAL TABLE draft").into());
                };
                self.append_pending_virtual_argument(ctx)?;
                self.virtual_arguments = None;
                if let Some(draft) = draft {
                    let last = if reduction.rule.number() == 303 {
                        tok(&rhs[3])?
                    } else {
                        module
                    };
                    let sql = ctx.tail().sql_tail;
                    tables::finish_virtual_table(ctx, self, *draft, sql, last)?;
                }
                Minor::Empty
            }
            304 => {
                let module = tok(&rhs[7])?;
                let draft = tables::begin_virtual_table(
                    ctx,
                    TableName {
                        first: tok(&rhs[4])?,
                        second: maybe_tok(&rhs[5])?,
                        temporary: false,
                        if_not_exists: take!(rhs, 3, Bool),
                        kind: CreateTableKind::Virtual,
                    },
                    module,
                )?;
                self.virtual_arguments = draft.as_ref().map(|draft| VirtualArguments {
                    table: draft.table_id(),
                    pending: None,
                });
                nt(Value::VirtualDraft(draft.map(Box::new), module))
            }
            305 => {
                self.append_pending_virtual_argument(ctx)?;
                Minor::Empty
            }
            306 | 307 => {
                let first = tok(&rhs[0])?;
                let last = if reduction.rule.number() == 307 {
                    tok(&rhs[2])?
                } else {
                    first
                };
                if let Some(args) = &mut self.virtual_arguments {
                    let last = end(last)?;
                    match &mut args.pending {
                        Some(pending) => pending.end = last,
                        None => args.pending = Some(first.offset..last),
                    }
                }
                Minor::Empty
            }
            308 => rhs[0].take_minor(),
            403..=408 => Minor::Empty,
            _ => return Err(internal("unrecognized virtual table grammar reduction").into()),
        })
    }

    fn append_pending_virtual_argument(&mut self, ctx: &mut Context<'_, '_, '_>) -> DbResult<()> {
        if let Some(args) = &mut self.virtual_arguments {
            if let Some(pending) = args.pending.take() {
                let token = span(ctx, pending.start, pending.end)?;
                tables::append_virtual_table_argument(ctx, args.table, copy_bytes(token.bytes)?)?;
                crate::delete::parse_status(ctx)?;
            }
        }
        Ok(())
    }

    fn vacuum(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        db: DbId,
        mut into: Option<Expr>,
    ) -> DbResult<()> {
        if db == DbId::TEMP {
            if into.is_none() {
                return Ok(());
            }
            source::open_temp_database(ctx)?;
        }
        let target = if let Some(expr) = &mut into {
            Resolver::new(self, &mut ResolverScopes::default()).resolve_self_reference(
                ctx,
                None,
                NameFlags::default(),
                Some(expr),
                None,
            )?;
            let register = ctx.alloc_registers(NonZeroU32::MIN)?;
            ExprEmitter::new(ctx, self).expr_code_copy(expr, register)?;
            Operand::Register(register)
        } else {
            Operand::Int(0)
        };
        let shared = ctx.catalog_schema(db)?.shared_cache;
        ctx.with_vdbe(|vdbe| {
            vdbe.code().uses_btree(db, shared);
            vdbe.code()
                .emit(Instruction {
                    p1: Operand::Database(db),
                    p2: target,
                    ..Instruction::new(Opcode::Vacuum, 0, 0, 0)
                })
                .map(|_| ())
        })
    }

    fn attachment(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        mut filename: Option<Expr>,
        mut schema: Expr,
        mut key: Option<Expr>,
    ) -> DbResult<()> {
        ctx.read_schema()?;
        for expr in [filename.as_mut(), Some(&mut schema), key.as_mut()]
            .into_iter()
            .flatten()
        {
            if expr.op == ExprOp::Token(TK_ID) {
                expr.op = ExprOp::Token(TK_STRING);
            } else {
                let mut scopes = ResolverScopes::default();
                let scope = scopes.push(NameContext::new(None, None))?;
                Resolver::new(self, &mut scopes).resolve_expr_names(ctx, scope, expr)?;
            }
        }
        let attach = filename.is_some();
        let argument = filename.as_ref().unwrap_or(&schema);
        let authorized = match (&argument.op, &argument.literal) {
            (ExprOp::Token(TK_STRING), ExprLiteral::Token(text)) => Some(text.as_ref()),
            _ => None,
        };
        if crate::auth::auth_check(ctx, if attach { 24 } else { 25 }, authorized, None, None)?
            != AuthorizerDecision::Allow
        {
            return Ok(());
        }
        let count = if attach { 3 } else { 1 };
        let function = ctx.edit_parse(|_, host| host.attachment_function(attach))?;
        let first =
            ctx.alloc_registers(NonZeroU32::new(count + 1).expect("nonempty function frame"))?;
        let result = Register(first.0 + count);
        let mut emitter = ExprEmitter::new(ctx, self);
        if let Some(filename) = &filename {
            emitter.expr_code_copy(filename, first)?;
            emitter.expr_code_copy(&schema, Register(first.0 + 1))?;
            emitter.expr_code(key.as_ref(), Register(first.0 + 2))?;
        } else {
            emitter.expr_code_copy(&schema, first)?;
        }
        ctx.with_vdbe(|vdbe| {
            vdbe.add_function_call(
                function,
                count,
                0,
                Some(first),
                result,
                NameFlags::default(),
            )?;
            vdbe.code()
                .emit_op1(Opcode::Expire, i32::from(attach))
                .map(|_| ())
        })
    }
}

pub(super) fn expression_target(expr: &Expr) -> Option<RenameTarget> {
    let ExprOrigin::Offset(offset) = expr.origin else {
        return None;
    };
    u32::try_from(offset)
        .ok()
        .map(|offset| RenameTarget::Expression(ExprId(offset)))
}

pub(super) fn remap_expression_token(ctx: &mut Context<'_, '_, '_>, from: &Expr, to: &Expr) {
    if let (Some(from), Some(to)) = (expression_target(from), expression_target(to)) {
        ctx.tail().rename_tokens.remap(from, to);
    }
}

pub(super) fn remap_column(
    ctx: &mut Context<'_, '_, '_>,
    original: &Expr,
    bound: &mut Expr,
    table_uses_alias: bool,
) -> DbResult<()> {
    let (database, table, column) = crate::resolve::column_reference_parts(original)?;
    let Some(table) = table else {
        remap_expression_token(ctx, column, bound);
        return Ok(());
    };
    let tokens = &mut ctx.tail().rename_tokens;
    if let Some(database) = database.and_then(expression_target) {
        tokens.unmap(database);
    }
    let mut qualifier = expression_target(table);
    if table_uses_alias {
        if let Some(target) = qualifier.take() {
            tokens.unmap(target);
        }
    }
    let qualifier = qualifier.filter(|&target| tokens.lookup(target).is_some());
    let join = match bound.origin {
        ExprOrigin::Join(cursor) => Some(cursor),
        ExprOrigin::Offset(_) => None,
    };
    if let Some(target @ RenameTarget::Expression(id)) = expression_target(column) {
        // A qualified star has a table token but no written column token.
        if tokens.lookup(target).is_some() || qualifier.is_some() {
            ctx.capture_rename_column(id, qualifier, join)?;
            bound.origin = column.origin;
        }
    }
    Ok(())
}
