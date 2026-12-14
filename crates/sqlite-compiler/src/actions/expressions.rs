use core::malloc::DbMemory;
use core::util::{dequote_number, get_int32};
use syntax::parse::part_01::{
    p_expr_is, p_expr_is_null, parser_double_link_select, token_expr, IsOperator, NullTest,
};

use super::*;
use crate::expr::analysis_subqueries as subquery;
use crate::window::{self, WindowAst};

fn raw_window_name(token: Token<'_>) -> DbResult<Box<[u8]>> {
    let mut name = Vec::new();
    name.try_reserve_exact(token.bytes.len())?;
    name.extend_from_slice(token.bytes);
    Ok(name.into_boxed_slice())
}

fn window_definitions(entry: &mut Entry<'_>) -> DbResult<Vec<Window>> {
    match entry.take_minor() {
        Minor::Nonterminal(Value::Windows(list)) => Ok(list),
        // Lemon can shift the first windowdefn without reducing the list rule.
        Minor::Nonterminal(Value::Window(definition)) => {
            let mut list = Vec::new();
            push(&mut list, *definition)?;
            Ok(list)
        }
        _ => Err(internal("expected window definitions")),
    }
}

impl CompilerActions {
    pub(super) fn leaf<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        op: u8,
        token: Token<'sql>,
    ) -> DbResult<Expr> {
        let kind = TokenKind::from_code(op).ok_or_else(|| internal("invalid expression token"))?;
        if op == TK_INTEGER {
            if let Some(value) = get_int32(token.bytes).filter(|n| *n >= 0) {
                let mut expr = ast::expr_int32(value)?;
                expr.origin = ExprOrigin::Offset(token.offset);
                return Ok(expr);
            }
        }
        let identity = if ctx.tail().mode.in_rename_object() {
            Some(ExprId(
                u32::try_from(token.offset).map_err(|_| internal("invalid expression offset"))?,
            ))
        } else {
            None
        };
        ctx.with_parse(|parse| token_expr(parse, kind, token, identity))
    }

    pub(super) fn binary(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        op: u8,
        left: Expr,
        right: Expr,
    ) -> DbResult<Expr> {
        self.node(ctx, op, Some(left), Some(right))
    }

    pub(super) fn node(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        op: u8,
        left: Option<Expr>,
        right: Option<Expr>,
    ) -> DbResult<Expr> {
        let depth = ctx.connection().limits[EXPR_DEPTH_LIMIT];
        ctx.with_diagnostics(|parse, diag| {
            ast::p_expr(parse, ExprOp::Token(op), left, right, depth, diag)
        })
    }

    fn list_expression(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        op: u8,
        left: Option<Expr>,
        args: ExprList,
    ) -> DbResult<Expr> {
        let mut expr = self.node(ctx, op, left, None)?;
        expr.arguments = ExprArguments::List(args);
        if op == TK_IN {
            subquery::assign_occurrence(&mut expr, self.next_expression_id()?)?;
        }
        let depth = ctx.connection().limits[EXPR_DEPTH_LIMIT];
        ctx.with_diagnostics(|parse, diag| {
            ast::expr_set_height_and_flags(parse, &mut expr, depth, diag)
        })?;
        Ok(expr)
    }

    fn query_expression(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        op: u8,
        left: Option<Expr>,
        query: Select,
    ) -> DbResult<Expr> {
        let mut expr = self.node(ctx, op, left, None)?;
        subquery::assign_occurrence(&mut expr, self.next_expression_id()?)?;
        let depth = ctx.connection().limits[EXPR_DEPTH_LIMIT];
        ctx.with_diagnostics(|parse, diag| {
            ast::p_expr_add_select(parse, &mut expr, query, depth, diag)
        })?;
        Ok(expr)
    }

    fn function(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        token: Token<'_>,
        args: ExprList,
        distinct: bool,
    ) -> DbResult<Expr> {
        let limits = *ctx.connection().limits;
        ctx.with_diagnostics(|parse, diag| {
            ast::expr_function(
                parse,
                args,
                token,
                distinct,
                limits[ast::FUNCTION_ARG_LIMIT],
                limits[EXPR_DEPTH_LIMIT],
                diag,
            )
        })
    }

    fn frame(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        frame: WindowFrame,
        start: FrameBound,
        end: FrameBound,
        exclude: FrameExclude,
    ) -> DbResult<Window> {
        let disabled = ctx.connection().disabled_optimizations;
        window::window_alloc(
            self,
            |actions, expr| actions.unmap_window_offset(ctx, expr),
            frame,
            start,
            end,
            exclude,
            disabled,
        )
    }

    pub(super) fn expression_action<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        let rule = reduction.rule.number();
        let depth = ctx.connection().limits[EXPR_DEPTH_LIMIT];
        let expr = match rule {
            179 => return Ok(rhs[1].take_minor()),
            180 => self.leaf(ctx, TK_ID, tok(&rhs[0])?)?,
            181 | 182 => {
                let first = self.leaf(ctx, TK_ID, tok(&rhs[0])?)?;
                let second = self.leaf(ctx, TK_ID, tok(&rhs[2])?)?;
                if rule == 181 {
                    self.binary(ctx, TK_DOT, first, second)?
                } else {
                    let third = self.leaf(ctx, TK_ID, tok(&rhs[4])?)?;
                    let tail = self.binary(ctx, TK_DOT, second, third)?;
                    self.binary(ctx, TK_DOT, first, tail)?
                }
            }
            183..=185 => self.leaf(ctx, code(&rhs[0])?, tok(&rhs[0])?)?,
            347 => {
                let token = tok(&rhs[0])?;
                let mut expr = self.leaf(ctx, TK_QNUMBER, token)?;
                let mut error = None;
                dequote_number(&mut expr, TK_INTEGER, TK_FLOAT, |bytes| {
                    if error
                        .as_ref()
                        .is_none_or(|error: &DbError| error.code == ResultCode::ERROR)
                    {
                        error = Some(crate::delete::error_parts(
                            ResultCode::ERROR,
                            &[b"unrecognized token: \"", bytes, b"\""],
                        ));
                    }
                })?;
                if let Some(error) = error {
                    return Err(error.into());
                }
                expr
            }
            186 => {
                let token = tok(&rhs[0])?;
                if matches!(token.bytes, [b'#', b'0'..=b'9', ..]) {
                    if !ctx.is_nested() {
                        return Err(syntax::parse::part_01::parser_syntax_error(token));
                    }
                    let number = get_int32(&token.bytes[1..])
                        .filter(|n| *n > 0)
                        .ok_or_else(|| sql_error("invalid nested register reference"))?;
                    let mut expr = Expr::new(ExprOp::Register, ExprOrigin::Offset(token.offset));
                    expr.table_or_register = number;
                    expr
                } else {
                    let mut expr = self.leaf(ctx, TK_VARIABLE, token)?;
                    let limit = ctx.connection().limits[VARIABLE_LIMIT];
                    let mut mem = DbMemory::default();
                    ctx.with_diagnostics(|parse, diag| {
                        ast::expr_assign_var_number(
                            parse,
                            &mut mem.allocator(),
                            &mut expr,
                            limit,
                            diag,
                        )
                    })?;
                    expr
                }
            }
            187 => {
                let child = *take!(rhs, 0, Expr);
                let name = tok(&rhs[2])?;
                ctx.with_diagnostics(|parse, diag| {
                    ast::expr_add_collate_token(parse, child, name, true, depth, diag)
                })?
            }
            188 => {
                let op = ExprOp::Token(TK_CAST);
                let mut expr = match maybe_tok(&rhs[4])? {
                    Some(ty) => ast::expr_alloc(op, Some(ty), true)?,
                    None => ast::expr(op, None)?,
                };
                ast::expr_attach_subtrees(&mut expr, Some(*take!(rhs, 2, Expr)), None);
                expr
            }
            189..=195 => {
                let token = tok(&rhs[0])?;
                let star = matches!(rule, 191 | 194 | 195);
                let distinct = !star && take!(rhs, 2, U8) == TK_DISTINCT;
                let args = if star {
                    ExprList::default()
                } else {
                    optional!(rhs, 3, List).unwrap_or_default()
                };
                let mut expr = self.function(ctx, token, args, distinct)?;
                if matches!(rule, 192..=194) {
                    let window = *take!(rhs, rhs.len() - 1, Window);
                    window::window_attach(&mut expr, self.next_expression_id()?, window)?;
                }
                if matches!(rule, 190 | 193) {
                    let order = take!(rhs, 6, List);
                    let limit = ctx.connection().limits[COLUMN_LIMIT];
                    ctx.with_diagnostics(|parse, diag| {
                        ast::expr_add_function_order_by(parse, &mut expr, order, limit, diag)
                    })?;
                }
                expr
            }
            196 => {
                let mut list = take!(rhs, 1, List);
                ast::expr_list_append(&mut list, *take!(rhs, 3, Expr))?;
                // The vector's list propagates flags but does not contribute to its height.
                let mut expr = self.node(ctx, TK_VECTOR, None, None)?;
                expr.flags.insert(ExprFlags(
                    ast::expr_list_flags(&list).0 & ExprFlags::PROPAGATE.0,
                ));
                expr.arguments = ExprArguments::List(list);
                expr
            }
            197 => {
                let left = *take!(rhs, 0, Expr);
                let right = *take!(rhs, 2, Expr);
                ctx.with_diagnostics(|parse, diag| {
                    ast::expr_and(parse, Some(left), Some(right), depth, diag)
                })?
                .ok_or_else(|| internal("missing AND expression"))?
            }
            198..=204 => {
                let left = *take!(rhs, 0, Expr);
                let right = *take!(rhs, 2, Expr);
                self.binary(ctx, code(&rhs[1])?, left, right)?
            }
            205 => return Ok(nt(Value::Indexed(Some(tok(&rhs[1])?)))),
            206 | 207 => {
                let (op, invert) = match rhs[1].minor() {
                    Minor::Token(token) => (*token, false),
                    Minor::Nonterminal(Value::Indexed(Some(token))) => (*token, true),
                    _ => return Err(internal("invalid LIKE operator").into()),
                };
                let mut args = ExprList::default();
                ast::expr_list_append(&mut args, *take!(rhs, 2, Expr))?;
                ast::expr_list_append(&mut args, *take!(rhs, 0, Expr))?;
                if rule == 207 {
                    ast::expr_list_append(&mut args, *take!(rhs, 4, Expr))?;
                }
                let mut result = self.function(ctx, op, args, false)?;
                if invert {
                    result = self.node(ctx, TK_NOT, Some(result), None)?;
                }
                result.flags.insert(ExprFlags::INFIX_FUNC);
                result
            }
            208 | 209 => {
                let test = if rule == 208 && code(&rhs[1])? == TK_ISNULL {
                    NullTest::IsNull
                } else {
                    NullTest::NotNull
                };
                let left = *take!(rhs, 0, Expr);
                ctx.with_parse(|parse| p_expr_is_null(parse, test, left, depth))?
            }
            210..=213 => {
                let op = if matches!(rule, 210 | 212) {
                    IsOperator::Is
                } else {
                    IsOperator::IsNot
                };
                let left = *take!(rhs, 0, Expr);
                let right = *take!(rhs, rhs.len() - 1, Expr);
                ctx.with_parse(|parse| p_expr_is(parse, op, left, right, depth))?
            }
            214..=216 => {
                let op = match rule {
                    214 => TK_NOT,
                    215 => TK_BITNOT,
                    _ if code(&rhs[0])? == TK_PLUS => TK_UPLUS,
                    _ => TK_UMINUS,
                };
                let mut operand = *take!(rhs, 1, Expr);
                if rule == 216 && operand.op == ExprOp::Token(TK_UPLUS) {
                    operand.op = ExprOp::Token(op);
                    operand
                } else {
                    self.node(ctx, op, Some(operand), None)?
                }
            }
            217 => {
                let mut args = ExprList::default();
                ast::expr_list_append(&mut args, *take!(rhs, 0, Expr))?;
                ast::expr_list_append(&mut args, *take!(rhs, 2, Expr))?;
                self.function(ctx, tok(&rhs[1])?, args, false)?
            }
            218 | 219 | 221 | 222 => return Ok(nt(Value::Bool(matches!(rule, 219 | 222)))),
            220 => {
                let left = *take!(rhs, 0, Expr);
                let invert = take!(rhs, 1, Bool);
                let mut args = ExprList::default();
                ast::expr_list_append(&mut args, *take!(rhs, 2, Expr))?;
                ast::expr_list_append(&mut args, *take!(rhs, 4, Expr))?;
                let expr = self.list_expression(ctx, TK_BETWEEN, Some(left), args)?;
                if invert {
                    self.node(ctx, TK_NOT, Some(expr), None)?
                } else {
                    expr
                }
            }
            223 | 225 | 226 => {
                let left = *take!(rhs, 0, Expr);
                let invert = take!(rhs, 1, Bool);
                let expr = match rule {
                    223 => {
                        let mut args = optional!(rhs, 3, List).unwrap_or_default();
                        match args.0.as_mut_slice() {
                            [] => {
                                let mut constant = ast::expr_int32(i32::from(invert))?;
                                if left.flags.contains(ExprFlags::HAS_FUNC) {
                                    self.binary(
                                        ctx,
                                        if invert { TK_OR } else { TK_AND },
                                        constant,
                                        left,
                                    )?
                                } else {
                                    ctx.with_parse(|parse| {
                                        ast::expr_unmap_and_delete(parse, left, |parse, expr| {
                                            self.rename_expr_unmap(parse, expr);
                                        });
                                        Ok(())
                                    })?;
                                    constant.op2 = 1;
                                    constant
                                }
                            }
                            [item] if item.expr.op == ExprOp::Token(TK_SELECT) => {
                                let ExprArguments::Select(query) =
                                    std::mem::take(&mut item.expr.arguments)
                                else {
                                    return Err(internal("missing IN subquery").into());
                                };
                                self.query_expression(ctx, TK_IN, Some(left), *query)?
                            }
                            _ if left.op == ExprOp::Token(TK_VECTOR) => {
                                let width = ast::expr_vector_size(&left)?;
                                let mut values = ctx.with_diagnostics(|parse, diagnostics| {
                                    ast::expr_list_to_values(parse, width, args, diagnostics)
                                })?;
                                parser_double_link_select(
                                    &mut values,
                                    ctx.connection().limits[COMPOUND_LIMIT],
                                )?;
                                self.query_expression(ctx, TK_IN, Some(left), values)?
                            }
                            [item]
                                if !item.expr.flags.contains(ExprFlags::COLLATE)
                                    && crate::expr::analysis_subqueries::expr_is_constant(
                                        Some(ctx),
                                        &item.expr,
                                    )? =>
                            {
                                let right = args.0.pop().expect("one RHS").expr;
                                let right = self.node(ctx, TK_UPLUS, Some(right), None)?;
                                self.binary(ctx, if invert { TK_NE } else { TK_EQ }, left, right)?
                            }
                            _ => self.list_expression(ctx, TK_IN, Some(left), args)?,
                        }
                    }
                    225 => self.query_expression(ctx, TK_IN, Some(left), *take!(rhs, 3, Select))?,
                    _ => {
                        let mut sources = source_term(
                            self,
                            ctx,
                            None,
                            (Some(tok(&rhs[2])?), maybe_tok(&rhs[3])?),
                            None,
                            None,
                            OnOrUsing::None,
                        )?;
                        if let Some(args) = optional!(rhs, 4, List) {
                            source::src_list_func_args(Some(&mut sources), args)?;
                        }
                        let query = new_select(ctx, None, sources, SelectFlags::default())?;
                        self.query_expression(ctx, TK_IN, Some(left), query)?
                    }
                };
                if invert && expr.op == ExprOp::Token(TK_IN) {
                    self.node(ctx, TK_NOT, Some(expr), None)?
                } else {
                    expr
                }
            }
            224 | 227 => self.query_expression(
                ctx,
                if rule == 224 { TK_SELECT } else { TK_EXISTS },
                None,
                *take!(rhs, if rule == 224 { 1 } else { 2 }, Select),
            )?,
            228 => {
                let operand = optional!(rhs, 1, Expr).map(|expr| *expr);
                let mut args = take!(rhs, 2, List);
                if let Some(otherwise) = optional!(rhs, 3, Expr) {
                    ast::expr_list_append(&mut args, *otherwise)?;
                }
                self.list_expression(ctx, TK_CASE, operand, args)?
            }
            229 | 230 | 235 | 236 => {
                let mut list = if matches!(rule, 229 | 235) {
                    take!(rhs, 0, List)
                } else {
                    ExprList::default()
                };
                if rule <= 230 {
                    ast::expr_list_append(&mut list, *take!(rhs, rhs.len() - 3, Expr))?;
                }
                ast::expr_list_append(&mut list, *take!(rhs, rhs.len() - 1, Expr))?;
                return Ok(nt(Value::List(list)));
            }
            231 => return Ok(rhs[1].take_minor()),
            278 | 279 => {
                let action = if rule == 278 {
                    RaiseAction::Ignore
                } else {
                    match take!(rhs, 2, Conflict) {
                        ConflictAction::Rollback => RaiseAction::Rollback,
                        ConflictAction::Abort => RaiseAction::Abort,
                        ConflictAction::Fail => RaiseAction::Fail,
                        _ => return Err(internal("invalid RAISE action").into()),
                    }
                };
                let message = if rule == 279 {
                    Some(*take!(rhs, 4, Expr))
                } else {
                    None
                };
                let mut expr = ctx.with_diagnostics(|parse, diag| {
                    ast::p_expr(parse, ExprOp::Raise(action), message, None, depth, diag)
                })?;
                expr.origin = ExprOrigin::Offset(tok(&rhs[0])?.offset);
                expr
            }
            318..=346 | 410..=411 => return self.window_action(ctx, rule, rhs),
            _ => return Err(internal("unexpected expression reduction").into()),
        };
        Ok(expression(expr))
    }

    fn window_action<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        rule: u16,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        Ok(match rule {
            318 => {
                let mut definitions = window_definitions(&mut rhs[0])?;
                let mut definition = *take!(rhs, 2, Window);
                window::window_chain(self, &mut definition, &definitions)?;
                push(&mut definitions, definition)?;
                nt(Value::Windows(definitions))
            }
            319 => {
                let mut window = take!(rhs, 3, Window);
                window.name = Some(raw_window_name(tok(&rhs[0])?)?);
                nt(Value::Window(window))
            }
            320..=324 => {
                let len = rhs.len();
                let frame = *take!(rhs, len - 1, Window);
                let base = if matches!(rule, 321 | 323 | 324) {
                    Some(raw_window_name(tok(&rhs[0])?)?)
                } else {
                    None
                };
                let partition = if matches!(rule, 320 | 321) {
                    take!(rhs, len - 3, List)
                } else {
                    ExprList::default()
                };
                let order = if rule == 324 {
                    ExprList::default()
                } else {
                    optional!(rhs, len - 2, List).unwrap_or_default()
                };
                nt(Value::Window(Box::new(window::window_assemble(
                    frame, partition, order, base,
                ))))
            }
            325 => nt(Value::Window(Box::new(self.frame(
                ctx,
                WindowFrame::None,
                FrameBound::Unbounded,
                FrameBound::Current,
                FrameExclude::Unspecified,
            )?))),
            326 | 327 => {
                let mode = take!(rhs, 0, FrameMode);
                let start = take!(rhs, if rule == 326 { 1 } else { 2 }, FrameBound);
                let end = if rule == 327 {
                    take!(rhs, 4, FrameBound)
                } else {
                    FrameBound::Current
                };
                let exclude = take!(rhs, rhs.len() - 1, FrameExclude);
                nt(Value::Window(Box::new(
                    self.frame(ctx, mode, start, end, exclude)?,
                )))
            }
            328 => nt(Value::FrameMode(match code(&rhs[0])? {
                TK_RANGE => WindowFrame::Range,
                TK_ROWS => WindowFrame::Rows,
                _ => WindowFrame::Groups,
            })),
            329 | 331 | 342 | 411 => rhs[0].take_minor(),
            330 | 332 => nt(Value::FrameBound(FrameBound::Unbounded)),
            333 => {
                let expr = take!(rhs, 0, Expr);
                nt(Value::FrameBound(if code(&rhs[1])? == TK_PRECEDING {
                    FrameBound::Preceding(expr)
                } else {
                    FrameBound::Following(expr)
                }))
            }
            334 => nt(Value::FrameBound(FrameBound::Current)),
            335 => nt(Value::FrameExclude(FrameExclude::Unspecified)),
            337..=339 => nt(Value::FrameExclude(match rule {
                337 => FrameExclude::NoOthers,
                338 => FrameExclude::Current,
                _ if code(&rhs[0])? == TK_GROUP => FrameExclude::Group,
                _ => FrameExclude::Ties,
            })),
            340 | 410 => {
                let entry = rhs
                    .last_mut()
                    .ok_or_else(|| internal("missing window definitions"))?;
                nt(Value::Windows(window_definitions(entry)?))
            }
            341 => {
                let mut window = take!(rhs, 1, Window);
                window.filter = Some(take!(rhs, 0, Expr));
                nt(Value::Window(window))
            }
            343 => {
                let mut window = self.frame(
                    ctx,
                    WindowFrame::Filter,
                    FrameBound::Unbounded,
                    FrameBound::Current,
                    FrameExclude::Unspecified,
                )?;
                window.filter = Some(take!(rhs, 0, Expr));
                nt(Value::Window(Box::new(window)))
            }
            344 => rhs[2].take_minor(),
            345 => {
                let mut window = self.frame(
                    ctx,
                    WindowFrame::None,
                    FrameBound::Unbounded,
                    FrameBound::Current,
                    FrameExclude::Unspecified,
                )?;
                window.frame = WindowFrame::None;
                window.name = Some(raw_window_name(tok(&rhs[1])?)?);
                nt(Value::Window(Box::new(window)))
            }
            346 => rhs[3].take_minor(),
            _ => return Err(internal("unexpected window reduction").into()),
        })
    }
}
