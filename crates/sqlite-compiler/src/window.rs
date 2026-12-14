//! Window resolution, SELECT rewriting and frame bytecode.

use std::{any::Any, borrow::Cow, num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    Affinity, BuiltinFunction, ConflictAction, CursorId, DbError, DbResult, Expr, ExprArguments,
    ExprDetail, ExprFlags, ExprId, ExprList, ExprListItem, ExprListRef, ExprLiteral, ExprOp,
    ExprOrigin, FrameBound, FrameExclude, FuncDef, FuncDefHash, FunctionContext, FunctionId,
    FunctionImplementation, FunctionValue, KeyCollation, KeyField, KeyInfo, Optimization, Parse,
    Pc, Register, ResultCode, Select, SelectFlags, SortFlags, SourceBinding, SrcItem, SrcList,
    Subquery, TableId, Value, WalkControl, Walker, Window, WindowCallbacks, WindowFrame,
    OPFLAG_SAVEPOSITION, SQLITE_FUNC_BUILTIN, SQLITE_FUNC_MINMAX, SQLITE_FUNC_NEEDCOLL,
    SQLITE_FUNC_WINDOW, SQLITE_JUMPIFNULL, SQLITE_NULLEQ, SQLITE_SUBTYPE,
};
use core::vdbemem::{value_from_expr, Mem, ValueEnvironment, ValueSettings};
use syntax::parse::{
    TK_AGG_FUNCTION, TK_COLLATE, TK_FUNCTION, TK_IF_NULL_ROW, TK_INTEGER, TK_NULL,
};
use vm::exec::helpers::value_numeric_type;
use vm::vdbeapi::ValueType;
use vm::{Instruction, Label, Opcode, Operand, P4};

use crate::spine::CompileContext;
use crate::walker::{
    walk_expr_list, walk_select, walk_select_expr, walk_select_from, walker_depth_decrease,
    walker_depth_increase,
};

fn sql_error(message: impl Into<Cow<'static, str>>) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn invalid(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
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

fn size(value: usize) -> DbResult<i32> {
    i32::try_from(value).map_err(|_| DbError::new(ResultCode::TOOBIG, "window is too wide"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Builtin {
    RowNumber,
    DenseRank,
    Rank,
    PercentRank,
    CumeDist,
    Ntile,
    LastValue,
    NthValue,
    FirstValue,
    Lead,
    Lag,
}

impl Builtin {
    const ALL: [Self; 11] = [
        Self::RowNumber,
        Self::DenseRank,
        Self::Rank,
        Self::PercentRank,
        Self::CumeDist,
        Self::Ntile,
        Self::LastValue,
        Self::NthValue,
        Self::FirstValue,
        Self::Lead,
        Self::Lag,
    ];

    fn name(self) -> &'static [u8] {
        match self {
            Self::RowNumber => b"row_number",
            Self::DenseRank => b"dense_rank",
            Self::Rank => b"rank",
            Self::PercentRank => b"percent_rank",
            Self::CumeDist => b"cume_dist",
            Self::Ntile => b"ntile",
            Self::LastValue => b"last_value",
            Self::NthValue => b"nth_value",
            Self::FirstValue => b"first_value",
            Self::Lead => b"lead",
            Self::Lag => b"lag",
        }
    }

    fn of(function: &FuncDef) -> Option<Self> {
        let flags = SQLITE_FUNC_BUILTIN | SQLITE_FUNC_WINDOW;
        if function.flags & flags != flags {
            return None;
        }
        Self::ALL
            .into_iter()
            .find(|kind| function.name.as_ref() == kind.name())
    }

    fn arities(self) -> &'static [i16] {
        match self {
            Self::Lead | Self::Lag => &[1, 2, 3],
            Self::Ntile | Self::LastValue | Self::FirstValue => &[1],
            Self::NthValue => &[2],
            _ => &[0],
        }
    }

    fn coerce(self, window: &mut Window) {
        use FrameBound::{Current, Following, Unbounded};
        use WindowFrame::{Groups, Range, Rows};
        let (frame, start, end) = match self {
            Self::RowNumber | Self::Lag => (Rows, Unbounded, Current),
            Self::DenseRank | Self::Rank => (Range, Unbounded, Current),
            Self::PercentRank => (Groups, Current, Unbounded),
            Self::CumeDist => (Groups, Following(Box::new(integer_expr(1))), Unbounded),
            Self::Ntile => (Rows, Current, Unbounded),
            Self::Lead => (Rows, Unbounded, Unbounded),
            Self::LastValue | Self::NthValue | Self::FirstValue => return,
        };
        (window.frame, window.start, window.end) = (frame, start, end);
        window.exclude = FrameExclude::Unspecified;
    }
}

#[derive(Default)]
struct CallCount {
    steps: i64,
    value: i64,
    total: i64,
}

#[derive(Default)]
struct NtileCtx {
    total: i64,
    buckets: i64,
    row: i64,
}

impl NtileCtx {
    fn value(&self) -> Value {
        if self.buckets <= 0 {
            return Value::Null;
        }
        let size = self.total / self.buckets;
        if size == 0 {
            return Value::Integer(self.row + 1);
        }
        let large = self.total % self.buckets;
        let small_start = if large == 0 { 0 } else { large * (size + 1) };
        Value::Integer(if self.row < small_start {
            1 + self.row / (size + 1)
        } else {
            1 + large + (self.row - small_start) / size
        })
    }
}

struct SavedValue(Mem<'static>);

impl SavedValue {
    fn copy(value: FunctionValue<'_>) -> DbResult<Self> {
        let mut cell = Mem::from_value(value.copy_cell()?.into_value()?, ValueSettings::default());
        if !cell.is_null() {
            cell.set_subtype(value.subtype());
        }
        Ok(Self(cell))
    }

    fn publish(&self, context: &mut dyn FunctionContext) {
        context.set_result_value(self.0.callback_value());
    }
}

#[derive(Default)]
struct NthValueCtx {
    steps: i64,
    value: Option<SavedValue>,
}

#[derive(Default)]
struct LastValueCtx {
    value: Option<SavedValue>,
    count: i64,
}

fn state<T: Any + Default + Send>(ctx: &mut dyn FunctionContext) -> &mut T {
    ctx.aggregate_state()
        .get_or_insert_with(|| Box::<T>::default())
        .downcast_mut()
        .expect("window function accumulator type")
}

fn builtin_step(
    kind: Builtin,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
) -> DbResult<()> {
    match kind {
        Builtin::RowNumber => state::<CallCount>(ctx).value += 1,
        Builtin::DenseRank => state::<CallCount>(ctx).steps = 1,
        Builtin::Rank => {
            let count = state::<CallCount>(ctx);
            count.steps += 1;
            if count.value == 0 {
                count.value = count.steps;
            }
        }
        Builtin::PercentRank | Builtin::CumeDist => state::<CallCount>(ctx).total += 1,
        Builtin::Ntile => {
            let tile = state::<NtileCtx>(ctx);
            if tile.total == 0 {
                tile.buckets = args[0].int_value();
                if tile.buckets <= 0 {
                    return Err(sql_error("argument of ntile must be a positive integer"));
                }
            }
            tile.total += 1;
        }
        Builtin::LastValue => {
            let last = state::<LastValueCtx>(ctx);
            last.value = None;
            last.value = Some(SavedValue::copy(args[0])?);
            last.count += 1;
        }
        Builtin::NthValue | Builtin::FirstValue => {
            let nth = state::<NthValueCtx>(ctx);
            if kind == Builtin::NthValue {
                let mut value = args[1].copy_cell()?;
                let index = match value_numeric_type(&mut value)? {
                    ValueType::Integer => value.int_value(),
                    ValueType::Float if value.real_value()? == value.int_value() as f64 => {
                        value.int_value()
                    }
                    _ => 0,
                };
                if index <= 0 {
                    return Err(sql_error(CheckValue::Nth.message()));
                }
                nth.steps += 1;
                if index == nth.steps {
                    nth.value = Some(SavedValue::copy(args[0])?);
                }
            } else if nth.value.is_none() {
                nth.value = Some(SavedValue::copy(args[0])?);
            }
        }
        Builtin::Lead | Builtin::Lag => return Err(invalid("inline window function stepped")),
    }
    Ok(())
}

fn builtin_inverse(kind: Builtin, ctx: &mut dyn FunctionContext) {
    match kind {
        Builtin::PercentRank | Builtin::CumeDist => state::<CallCount>(ctx).steps += 1,
        Builtin::Ntile => state::<NtileCtx>(ctx).row += 1,
        Builtin::LastValue => {
            let last = state::<LastValueCtx>(ctx);
            last.count -= 1;
            if last.count == 0 {
                last.value = None;
            }
        }
        _ => ctx.set_error(invalid("window function has no inverse step")),
    }
}

fn builtin_result(kind: Builtin, ctx: &mut dyn FunctionContext, finish: bool) -> DbResult<()> {
    let value = match kind {
        Builtin::RowNumber => Value::Integer(state::<CallCount>(ctx).value),
        Builtin::DenseRank => {
            let count = state::<CallCount>(ctx);
            count.value += std::mem::take(&mut count.steps);
            Value::Integer(count.value)
        }
        Builtin::Rank => Value::Integer(std::mem::take(&mut state::<CallCount>(ctx).value)),
        Builtin::PercentRank => {
            let count = state::<CallCount>(ctx);
            Value::Real(if count.total > 1 {
                count.steps as f64 / (count.total - 1) as f64
            } else {
                0.0
            })
        }
        Builtin::CumeDist => {
            let count = state::<CallCount>(ctx);
            if count.total == 0 {
                return Ok(());
            }
            Value::Real(count.steps as f64 / count.total as f64)
        }
        Builtin::Ntile => state::<NtileCtx>(ctx).value(),
        Builtin::LastValue | Builtin::NthValue | Builtin::FirstValue => {
            let value = if kind == Builtin::LastValue {
                state::<LastValueCtx>(ctx).value.take()
            } else if finish {
                state::<NthValueCtx>(ctx).value.take()
            } else {
                None
            };
            if let Some(value) = value {
                value.publish(ctx);
                if kind == Builtin::LastValue && !finish {
                    state::<LastValueCtx>(ctx).value = Some(value);
                }
            }
            return Ok(());
        }
        Builtin::Lead | Builtin::Lag => return Ok(()), // Result is read directly from the buffer.
    };
    ctx.set_result(value);
    Ok(())
}

fn callback_result(ctx: &mut dyn FunctionContext, result: DbResult<()>) {
    match result {
        Err(error) if error.code == ResultCode::NOMEM => ctx.set_error_nomem(),
        Err(error) => ctx.set_error(error),
        Ok(()) => {}
    }
}

/// Install the window built-ins into the engine-owned function registry.
pub fn window_functions(builtins: &mut FuncDefHash) -> DbResult<()> {
    for kind in Builtin::ALL {
        let implementation = FunctionImplementation::Aggregate {
            step: Arc::new(move |ctx, args| {
                let result = builtin_step(kind, ctx, args);
                callback_result(ctx, result);
            }),
            finalize: Arc::new(move |ctx| {
                let result = builtin_result(kind, ctx, true);
                callback_result(ctx, result);
            }),
            window: Some(WindowCallbacks {
                value: Arc::new(move |ctx| {
                    let result = builtin_result(kind, ctx, false);
                    callback_result(ctx, result);
                }),
                inverse: Arc::new(move |ctx, _| builtin_inverse(kind, ctx)),
            }),
        };
        for &arity in kind.arities() {
            builtins.insert(FuncDef::builtin(
                Arc::from(kind.name()),
                arity,
                BuiltinFunction::Aggregate {
                    needs_collation: false,
                    flags: SQLITE_FUNC_WINDOW,
                },
                implementation.clone(),
            ))?;
        }
    }
    Ok(())
}

/// Expression/tree operations belong to the compiler's expression and SELECT passes.
pub(crate) trait WindowAst {
    fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr>;
    fn duplicate_list(&mut self, list: &ExprList) -> DbResult<ExprList>;
    fn constant(&mut self, expr: &mut Expr) -> bool;
    fn rename_expr_unmap(&mut self, parse: &mut Parse<'_>, expr: &Expr);
    fn compare_expr(&mut self, left: &Expr, right: &Expr) -> WindowCompare;
    fn is_integer(&mut self, expr: &Expr) -> DbResult<bool>;
}

pub(crate) trait WindowRewriteHost: WindowAst {
    fn preserve_aggregates(&mut self, select: &mut Select) -> DbResult<()>;
    fn reserve_subquery_table(&mut self, ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<TableId>;
    fn finish_subquery_table(&mut self, ctx: &mut CompileContext<'_, '_, '_>, table: TableId, subquery: &mut Select) -> DbResult<()>;
    fn function(&mut self, id: FunctionId) -> DbResult<Arc<FuncDef>>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum WindowCompare {
    Equal,
    Different,
    Indeterminate,
}

fn integer_expr(value: u32) -> Expr {
    let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
    expr.literal = ExprLiteral::Integer(value);
    expr.flags.insert(ExprFlags::INT_VALUE);
    expr
}

pub(crate) fn window_alloc<A: WindowAst>(
    ast: &mut A,
    mut unmap: impl FnMut(&mut A, &mut Expr) -> DbResult<()>,
    frame: WindowFrame,
    mut start: FrameBound,
    mut end: FrameBound,
    mut exclude: FrameExclude,
    disabled_optimizations: u64,
) -> DbResult<Window> {
    use FrameBound::{Current, Following, Preceding};
    if matches!(
        (&start, &end),
        (Current, Preceding(_)) | (Following(_), Preceding(_) | Current)
    ) {
        return Err(sql_error("unsupported frame specification"));
    }
    let implicit_frame = frame == WindowFrame::None;
    if exclude == FrameExclude::Unspecified
        && Optimization::WindowFunc.disabled(disabled_optimizations)
    {
        exclude = FrameExclude::NoOthers;
    }
    for bound in [&mut end, &mut start] {
        if let Preceding(expr) | Following(expr) = bound {
            if !ast.constant(expr) {
                unmap(ast, expr)?;
                **expr = Expr::new(ExprOp::Token(TK_NULL), expr.origin);
            }
        }
    }
    Ok(Window {
        name: None,
        base: None,
        partition: ExprList::default(),
        order_by: ExprList::default(),
        frame: if implicit_frame {
            WindowFrame::Range
        } else {
            frame
        },
        start,
        end,
        implicit_frame,
        exclude,
        filter: None,
        function: None,
        owner: None,
        cursor: None,
        accumulator: None,
        result: None,
        app_cursor: None,
        app_register: None,
        partition_registers: None,
        buffer_columns: 0,
        argument_column: 0,
        one_register: None,
        start_rowid: None,
        end_rowid: None,
        defer_argument_evaluation: false,
    })
}

pub(crate) fn window_assemble(
    mut window: Window,
    partition: ExprList,
    order: ExprList,
    base: Option<Box<[u8]>>,
) -> Window {
    window.partition = partition;
    window.order_by = order;
    window.base = base;
    window
}

fn window_find<'a>(definitions: &'a [Window], name: &[u8]) -> DbResult<&'a Window> {
    definitions
        .iter()
        .rev()
        .find(|window| {
            window
                .name
                .as_deref()
                .is_some_and(|key| key.eq_ignore_ascii_case(name))
        })
        .ok_or_else(|| named_error(b"no such window: ", name, b""))
}

fn dup_bound(ast: &mut impl WindowAst, bound: &FrameBound) -> DbResult<FrameBound> {
    Ok(match bound {
        FrameBound::Unbounded => FrameBound::Unbounded,
        FrameBound::Current => FrameBound::Current,
        FrameBound::Preceding(expr) => FrameBound::Preceding(Box::new(ast.duplicate_expr(expr)?)),
        FrameBound::Following(expr) => FrameBound::Following(Box::new(ast.duplicate_expr(expr)?)),
    })
}

pub(crate) fn window_chain(
    ast: &mut impl WindowAst,
    window: &mut Window,
    definitions: &[Window],
) -> DbResult<()> {
    let Some(name) = &window.base else {
        return Ok(());
    };
    let base = window_find(definitions, name)?;
    let error: Option<&[u8]> = if !window.partition.0.is_empty() {
        Some(b"cannot override PARTITION clause of window: ")
    } else if !base.order_by.0.is_empty() && !window.order_by.0.is_empty() {
        Some(b"cannot override ORDER BY clause of window: ")
    } else if !base.implicit_frame {
        Some(b"cannot override frame specification of window: ")
    } else {
        None
    };
    if let Some(clause) = error {
        return Err(named_error(clause, name, b""));
    }
    window.partition = ast.duplicate_list(&base.partition)?;
    if !base.order_by.0.is_empty() {
        window.order_by = ast.duplicate_list(&base.order_by)?;
    }
    window.base = None;
    Ok(())
}

pub(crate) fn window_update(
    ast: &mut impl WindowAst,
    definitions: &[Window],
    window: &mut Window,
    function_id: FunctionId,
    function: &FuncDef,
) -> DbResult<()> {
    let chain_error = if let Some(name) = window
        .name
        .as_deref()
        .filter(|_| window.frame == WindowFrame::None)
    {
        let definition = window_find(definitions, name)?;
        window.partition = ast.duplicate_list(&definition.partition)?;
        window.order_by = ast.duplicate_list(&definition.order_by)?;
        window.start = dup_bound(ast, &definition.start)?;
        window.end = dup_bound(ast, &definition.end)?;
        window.frame = definition.frame;
        window.exclude = definition.exclude;
        None
    } else {
        match window_chain(ast, window, definitions) {
            Ok(()) => None,
            Err(error) if error.code == ResultCode::ERROR => Some(error),
            Err(error) => return Err(error),
        }
    };
    let diagnostic = if window.frame == WindowFrame::Range
        && (offset_expr(&window.start).is_some() || offset_expr(&window.end).is_some())
        && window.order_by.0.len() != 1
    {
        Some(sql_error(
            "RANGE with offset PRECEDING/FOLLOWING requires one ORDER BY expression",
        ))
    } else if function.flags & SQLITE_FUNC_WINDOW != 0 && window.filter.is_some() {
        Some(sql_error(
            "FILTER clause may only be used with aggregate window functions",
        ))
    } else {
        if let Some(kind) = Builtin::of(function) {
            kind.coerce(window);
        }
        chain_error
    };
    window.function = Some(function_id);
    diagnostic.map_or(Ok(()), Err)
}

pub(crate) fn window_attach(expr: &mut Expr, owner: ExprId, mut window: Window) -> DbResult<()> {
    if expr.op != ExprOp::Token(TK_FUNCTION) || !expr.is_full_size() {
        return Err(invalid("window attached to a non-function expression"));
    }
    let distinct = expr.flags.contains(ExprFlags::DISTINCT) && window.frame != WindowFrame::Filter;
    window.owner = Some(owner);
    expr.detail = ExprDetail::Window(Box::new(window));
    expr.flags
        .insert(ExprFlags::WIN_FUNC.union(ExprFlags::FULL_SIZE));
    if distinct {
        return Err(sql_error("DISTINCT is not supported for window functions"));
    }
    Ok(())
}

fn compare_list(
    ast: &mut impl WindowAst,
    left: &[ExprListItem],
    right: &[ExprListItem],
) -> WindowCompare {
    if left.len() != right.len() {
        return WindowCompare::Different;
    }
    for (left, right) in left.iter().zip(right) {
        if left.sort_flags != right.sort_flags {
            return WindowCompare::Different;
        }
        let result = ast.compare_expr(&left.expr, &right.expr);
        if result != WindowCompare::Equal {
            return result;
        }
    }
    WindowCompare::Equal
}

fn compare_optional(
    ast: &mut impl WindowAst,
    left: Option<&Expr>,
    right: Option<&Expr>,
) -> WindowCompare {
    match (left, right) {
        (None, None) => WindowCompare::Equal,
        (Some(left), Some(right)) => ast.compare_expr(left, right),
        _ => WindowCompare::Indeterminate,
    }
}

pub(crate) fn window_compare(
    ast: &mut impl WindowAst,
    left: &Window,
    right: &Window,
    filter: bool,
) -> WindowCompare {
    use WindowCompare::{Different, Equal};
    if left.frame != right.frame || left.exclude != right.exclude {
        return Different;
    }
    for (left, right) in [(&left.start, &right.start), (&left.end, &right.end)] {
        if std::mem::discriminant(left) != std::mem::discriminant(right)
            || compare_optional(ast, offset_expr(left), offset_expr(right)) != Equal
        {
            return Different;
        }
    }
    for (left, right) in [
        (&left.partition, &right.partition),
        (&left.order_by, &right.order_by),
    ] {
        let result = compare_list(ast, &left.0, &right.0);
        if result != Equal {
            return result;
        }
    }
    if filter {
        compare_optional(ast, left.filter.as_deref(), right.filter.as_deref())
    } else {
        Equal
    }
}

pub(crate) fn window_link(
    ast: &mut impl WindowAst,
    select: &mut Select,
    window: &Window,
    head: Option<&Window>,
) -> DbResult<()> {
    let owner = window.owner.ok_or_else(|| invalid("window has no owner"))?;
    if let Some(head) = head {
        if window_compare(ast, head, window, false) != WindowCompare::Equal {
            if compare_list(ast, &window.partition.0, &head.partition.0) != WindowCompare::Equal {
                select.flags.insert(SelectFlags::MULTI_PART);
            }
            return Ok(());
        }
    }
    select.window_exprs.try_reserve(1)?;
    select.window_exprs.insert(0, owner);
    Ok(())
}

pub(crate) fn window_unlink(select: &mut Select, window: &Window) {
    if let Some(owner) = window.owner {
        select.window_exprs.retain(|&id| id != owner);
    }
}

fn dup_name(name: Option<&[u8]>) -> DbResult<Option<Box<[u8]>>> {
    name.map(|name| {
        let mut copy = Vec::new();
        copy.try_reserve_exact(name.len())?;
        copy.extend_from_slice(name);
        Ok(copy.into_boxed_slice())
    })
    .transpose()
}

pub(crate) fn window_dup(
    ast: &mut impl WindowAst,
    owner: Option<ExprId>,
    window: &Window,
) -> DbResult<Window> {
    Ok(Window {
        name: dup_name(window.name.as_deref())?,
        base: dup_name(window.base.as_deref())?,
        partition: ast.duplicate_list(&window.partition)?,
        order_by: ast.duplicate_list(&window.order_by)?,
        frame: window.frame,
        start: dup_bound(ast, &window.start)?,
        end: dup_bound(ast, &window.end)?,
        implicit_frame: window.implicit_frame,
        exclude: window.exclude,
        filter: window
            .filter
            .as_deref()
            .map(|expr| ast.duplicate_expr(expr).map(Box::new))
            .transpose()?,
        function: window.function,
        owner,
        cursor: window.cursor,
        accumulator: window.accumulator,
        result: window.result,
        app_cursor: None,
        app_register: None,
        partition_registers: None,
        buffer_columns: 0,
        argument_column: window.argument_column,
        one_register: None,
        start_rowid: None,
        end_rowid: None,
        defer_argument_evaluation: window.defer_argument_evaluation,
    })
}

pub(crate) fn window_list_dup(
    windows: &[Window],
    mut duplicate: impl FnMut(&Window) -> DbResult<Window>,
) -> DbResult<Vec<Window>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(windows.len())?;
    for window in windows {
        copy.push(duplicate(window)?);
    }
    Ok(copy)
}

fn offset_expr(bound: &FrameBound) -> Option<&Expr> {
    match bound {
        FrameBound::Preceding(expr) | FrameBound::Following(expr) => Some(expr),
        _ => None,
    }
}

fn list_item(expr: Expr, sort_flags: SortFlags) -> ExprListItem {
    ExprListItem {
        expr,
        name: None,
        name_kind: Default::default(),
        sort_flags,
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
    }
}

fn expr_list_append_list(
    ast: &mut impl WindowAst,
    list: &mut ExprList,
    append: &ExprList,
    int_to_null: bool,
) -> DbResult<()> {
    list.0.try_reserve(append.0.len())?;
    for item in &append.0 {
        let mut expr = ast.duplicate_expr(&item.expr)?;
        if int_to_null {
            let inner = skip_collate_and_likely(&mut expr)?;
            if ast.is_integer(inner)? {
                inner.op = ExprOp::Token(TK_NULL);
                inner.flags.remove(
                    ExprFlags::INT_VALUE
                        .union(ExprFlags::IS_TRUE)
                        .union(ExprFlags::IS_FALSE),
                );
                inner.literal = ExprLiteral::None;
            }
        }
        list.0.push(list_item(expr, item.sort_flags));
    }
    Ok(())
}

fn skip_collate_and_likely(mut expr: &mut Expr) -> DbResult<&mut Expr> {
    while expr
        .flags
        .intersects(ExprFlags::SKIP.union(ExprFlags::UNLIKELY))
    {
        if expr.flags.contains(ExprFlags::UNLIKELY) {
            let ExprArguments::List(args) = &mut expr.arguments else {
                return Err(invalid("likelihood expression has no arguments"));
            };
            expr = &mut args
                .0
                .first_mut()
                .ok_or_else(|| invalid("likelihood expression has no arguments"))?
                .expr;
        } else if expr.op == ExprOp::Token(TK_COLLATE) {
            expr = expr
                .left
                .as_deref_mut()
                .ok_or_else(|| invalid("COLLATE expression has no operand"))?;
        } else {
            break;
        }
    }
    Ok(expr)
}

struct WindowRewrite<'a, A> {
    ast: &'a mut A,
    group: &'a [ExprId],
    source: &'a SrcList,
    cursor: CursorId,
    table: TableId,
    output: &'a mut ExprList,
    error: Option<DbError>,
}

fn select_window_rewrite_expr<A: WindowAst>(
    walker: &mut Walker<'_, '_, WindowRewrite<'_, A>>,
    expr: &mut Expr,
) -> WalkControl {
    let rewrite = &mut walker.context;
    let is_aggregate = expr.op == ExprOp::Token(TK_AGG_FUNCTION);
    if walker.depth != 0 {
        match expr.op {
            ExprOp::Token(TK_AGG_FUNCTION) if i32::from(expr.op2) == walker.depth => {}
            ExprOp::Column
                if rewrite.source.0.iter().any(|item| {
                    item.cursor
                        .is_some_and(|cursor| i32::try_from(cursor.0) == Ok(expr.table_or_register))
                }) => {}
            _ => return WalkControl::Continue,
        }
    }
    let extract = match (&expr.op, &expr.detail) {
        (ExprOp::Token(TK_FUNCTION), ExprDetail::Window(window))
            if expr.flags.contains(ExprFlags::WIN_FUNC) =>
        {
            if window
                .owner
                .is_some_and(|owner| rewrite.group.contains(&owner))
            {
                return WalkControl::Prune;
            }
            true
        }
        (ExprOp::Column | ExprOp::Token(TK_AGG_FUNCTION | TK_IF_NULL_ROW), _) => true,
        _ => false,
    };
    if !extract {
        return WalkControl::Continue;
    }
    let result =
        (|| -> DbResult<()> {
            let index = if let Some(index) =
                rewrite.output.0.iter().position(|item| {
                    rewrite.ast.compare_expr(&item.expr, expr) == WindowCompare::Equal
                }) {
                index
            } else {
                rewrite.output.0.try_reserve(1)?;
                let mut duplicate = rewrite.ast.duplicate_expr(expr)?;
                if is_aggregate {
                    duplicate.op = ExprOp::Token(TK_FUNCTION);
                }
                let index = rewrite.output.0.len();
                rewrite
                    .output
                    .0
                    .push(list_item(duplicate, SortFlags::default()));
                index
            };
            let flags = ExprFlags(
                expr.flags.0
                    & ExprFlags::COLLATE
                        .union(ExprFlags::OUTER_ON)
                        .union(ExprFlags::INNER_ON)
                        .0,
            );
            let mut column = Expr::new(ExprOp::Column, expr.origin);
            column.flags = flags;
            column.table_or_register =
                i32::try_from(rewrite.cursor.0).map_err(|_| invalid("invalid window cursor"))?;
            column.column_or_variable = i16::try_from(index)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many window buffer columns"))?;
            column.detail = ExprDetail::Table(Some(rewrite.table));
            *expr = column;
            Ok(())
        })();
    match result {
        Ok(()) => WalkControl::Continue,
        Err(error) => {
            rewrite.error = Some(error);
            WalkControl::Abort
        }
    }
}

fn select_window_rewrite_elist(
    parse: &mut Parse<'_>,
    list: &mut ExprList,
    rewrite: WindowRewrite<'_, impl WindowAst>,
) -> DbResult<()> {
    let mut walker = Walker {
        parse,
        expr_callback: Some(select_window_rewrite_expr),
        select_callback: Some(select_window_rewrite_select),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: rewrite,
    };
    walk_expr_list(&mut walker, list);
    walker.context.error.map_or(Ok(()), Err)
}

fn select_window_rewrite_select<A>(
    walker: &mut Walker<'_, '_, WindowRewrite<'_, A>>,
    select: &mut Select,
) -> WalkControl {
    let depth = walker.depth;
    let mut term = Some(select);
    while let Some(select) = term {
        walker.depth += 1;
        if walk_select_expr(walker, select) == WalkControl::Abort
            || walk_select_from(walker, select) == WalkControl::Abort
        {
            walker.depth = depth;
            return WalkControl::Abort;
        }
        term = select.prior.as_deref_mut();
    }
    walker.depth = depth;
    WalkControl::Prune
}

fn extra_agg_func_depth(walker: &mut Walker<'_, '_, ()>, expr: &mut Expr) -> WalkControl {
    if expr.op == ExprOp::Token(TK_AGG_FUNCTION) && i32::from(expr.op2) >= walker.depth {
        expr.op2 = expr.op2.wrapping_add(1);
    }
    WalkControl::Continue
}

fn disallow_aggregates_in_order_by(
    walker: &mut Walker<'_, '_, Option<DbError>>,
    expr: &mut Expr,
) -> WalkControl {
    if expr.op == ExprOp::Token(TK_AGG_FUNCTION)
        && expr.aggregate.is_none()
        && i32::from(expr.op2) == walker.depth
    {
        let error = match &expr.literal {
            ExprLiteral::Token(name) => named_error(b"misuse of aggregate: ", name, b"()"),
            _ => invalid("unnamed aggregate in ORDER BY"),
        };
        let fatal = error.code != ResultCode::ERROR;
        walker.context = Some(error);
        if fatal {
            return WalkControl::Abort;
        }
    }
    WalkControl::Continue
}

fn visit_window_exprs<T>(
    parse: &mut Parse<'_>,
    select: &mut Select,
    context: T,
    callback: fn(&mut Walker<'_, '_, T>, &mut Expr) -> WalkControl,
) -> T {
    let mut walker = Walker {
        parse,
        expr_callback: Some(callback),
        select_callback: None,
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context,
    };
    if walk_expr_list(&mut walker, &mut select.result) != WalkControl::Abort {
        walk_expr_list(&mut walker, &mut select.order_by);
    }
    walker.context
}

fn window_args(args: &ExprArguments) -> DbResult<&ExprList> {
    static EMPTY: ExprList = ExprList(Vec::new());
    match args {
        ExprArguments::None => Ok(&EMPTY),
        ExprArguments::List(args) => Ok(args),
        ExprArguments::Select(_) => Err(invalid("window function has subquery arguments")),
    }
}

struct WindowCall {
    function: Arc<FuncDef>,
    args: ExprList,
    accumulator: Register,
    result: Register,
    arg_column: i32,
    filter: bool,
    defer_args: bool,
    app: Application,
    collation: P4,
}

struct CallRewrite<'a, A> {
    rewrite: WindowRewrite<'a, A>,
    owner: ExprId,
    accumulator: Register,
    result: Register,
    buffer_columns: u16,
    call: Option<DbResult<WindowCall>>,
}

fn rewrite_call<A: WindowRewriteHost>(
    walker: &mut Walker<'_, '_, CallRewrite<'_, A>>,
    expr: &mut Expr,
) -> WalkControl {
    let ExprDetail::Window(window) = &mut expr.detail else {
        return WalkControl::Continue;
    };
    let call = &mut walker.context;
    if window.owner != Some(call.owner) {
        return WalkControl::Prune;
    }
    call.call = Some((|| {
        let rewrite = &mut call.rewrite;
        let function = rewrite.ast.function(
            window
                .function
                .ok_or_else(|| invalid("unresolved window function"))?,
        )?;
        let defer_args = function.flags & SQLITE_SUBTYPE != 0;
        if defer_args {
            if let ExprArguments::List(args) = &mut expr.arguments {
                select_window_rewrite_elist(
                    walker.parse,
                    args,
                    WindowRewrite {
                        ast: rewrite.ast,
                        group: rewrite.group,
                        source: rewrite.source,
                        cursor: rewrite.cursor,
                        table: rewrite.table,
                        output: rewrite.output,
                        error: None,
                    },
                )?;
            }
        }
        let arg_column = size(rewrite.output.0.len())?;
        let args = window_args(&expr.arguments)?;
        if !defer_args {
            expr_list_append_list(rewrite.ast, rewrite.output, args, false)?;
        }
        if let Some(filter) = &window.filter {
            let filter = rewrite.ast.duplicate_expr(filter)?;
            rewrite.output.0.try_reserve(1)?;
            rewrite
                .output
                .0
                .push(list_item(filter, SortFlags::default()));
        }
        window.argument_column = u16::try_from(arg_column)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many window arguments"))?;
        window.buffer_columns = call.buffer_columns;
        window.defer_argument_evaluation = defer_args;
        window.cursor = Some(rewrite.cursor);
        window.accumulator = Some(call.accumulator);
        window.result = Some(call.result);
        Ok(WindowCall {
            function,
            args: rewrite.ast.duplicate_list(args)?,
            accumulator: call.accumulator,
            result: call.result,
            arg_column,
            filter: window.filter.is_some(),
            defer_args,
            app: Application::Callback,
            collation: P4::None,
        })
    })());
    WalkControl::Abort
}

enum Application {
    Callback,
    MinMax { cursor: CursorId, regs: Register },
    Value { cursor: CursorId, bounds: Register },
    Offset { cursor: CursorId },
}

/// State shared between the SELECT rewrite, cursor setup and row-loop lowering.
pub(crate) struct WindowPlan {
    frame: Window,
    calls: Vec<WindowCall>,
    buffer: CursorId,
    input: CursorId,
    columns: usize,
    partition: Option<Register>,
    one: Option<Register>,
    scan: Option<(CursorId, Register, Register)>,
}

impl WindowPlan {
    pub(crate) fn buffer_cursor(&self) -> CursorId {
        self.buffer
    }

    fn peer_column(&self) -> usize {
        usize::from(self.frame.buffer_columns) + self.frame.partition.0.len()
    }
}

pub(crate) fn window_rewrite(
    ctx: &mut CompileContext<'_, '_, '_>,
    ast: &mut impl WindowRewriteHost,
    select: &mut Select,
) -> DbResult<Option<WindowPlan>> {
    let Some(&owner) = select.window_exprs.first() else {
        return Ok(None);
    };
    if select.prior.is_some()
        || select.flags.contains(SelectFlags::WIN_REWRITE)
        || ctx.tail().mode.in_rename_object()
    {
        return Ok(None);
    }
    ast.preserve_aggregates(select)?;
    if !select.flags.contains(SelectFlags::AGGREGATE) {
        ctx.with_parse(|parse| {
            let mut walker = Walker {
                parse,
                expr_callback: Some(disallow_aggregates_in_order_by),
                select_callback: Some(walker_depth_increase),
                select_exit: Some(walker_depth_decrease),
                depth: 0,
                code: 0,
                flags: 0,
                context: None,
            };
            walk_expr_list(&mut walker, &mut select.order_by);
            walker.context.map_or(Ok(()), Err)
        })?;
    }

    let mut frame = ctx.with_parse(|parse| {
        let (_, _, frame) =
            visit_window_exprs(parse, select, (owner, &mut *ast, None), |w, expr| {
                if let ExprDetail::Window(window) = &expr.detail {
                    if window.owner == Some(w.context.0) {
                        w.context.2 = Some(window_dup(w.context.1, window.owner, window));
                        return WalkControl::Abort;
                    }
                }
                WalkControl::Continue
            });
        frame.ok_or_else(|| invalid("linked window expression not found"))?
    })?;
    let mut sort = ExprList::default();
    expr_list_append_list(ast, &mut sort, &frame.partition, true)?;
    expr_list_append_list(ast, &mut sort, &frame.order_by, true)?;
    if let Some(prefix) = sort.0.get(..select.order_by.0.len()) {
        if compare_list(ast, prefix, &select.order_by.0) == WindowCompare::Equal {
            select.order_by.0.clear();
        }
    }

    let buffer = ctx.alloc_cursors(NonZeroU32::new(4).unwrap())?;
    let input = ctx.alloc_cursors(NonZeroU32::MIN)?;
    // The SELECT pass reserves a catalog slot before we introduce column
    // references, then fills the descriptor once the projection is complete.
    let table = ast.reserve_subquery_table(ctx)?;
    let source = std::mem::take(&mut select.source);
    let group = std::mem::take(&mut select.window_exprs);
    let mut output = ExprList::default();
    ctx.with_parse(|parse| {
        for list in [&mut select.result, &mut select.order_by] {
            select_window_rewrite_elist(
                parse,
                list,
                WindowRewrite {
                    ast,
                    group: &group,
                    source: &source,
                    cursor: buffer,
                    table,
                    output: &mut output,
                    error: None,
                },
            )?;
        }
        Ok(())
    })?;
    frame.cursor = Some(buffer);
    frame.buffer_columns = u16::try_from(output.0.len())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many window buffer columns"))?;
    expr_list_append_list(ast, &mut output, &frame.partition, false)?;
    expr_list_append_list(ast, &mut output, &frame.order_by, false)?;

    let mut calls = Vec::new();
    calls.try_reserve_exact(group.len())?;
    for &owner in &group {
        let accumulator = ctx.alloc_registers(NonZeroU32::MIN)?;
        let result = ctx.alloc_registers(NonZeroU32::MIN)?;
        let call = ctx.with_parse(|parse| {
            let visit = visit_window_exprs(
                parse,
                select,
                CallRewrite {
                    rewrite: WindowRewrite {
                        ast,
                        group: &group,
                        source: &source,
                        cursor: buffer,
                        table,
                        output: &mut output,
                        error: None,
                    },
                    owner,
                    accumulator,
                    result,
                    buffer_columns: frame.buffer_columns,
                    call: None,
                },
                rewrite_call,
            );
            visit
                .call
                .ok_or_else(|| invalid("window call expression not found"))?
        })?;
        emit(ctx, Opcode::Null, 0, accumulator, 0)?;
        calls.push(call);
    }
    select.window_exprs = group;
    if output.0.is_empty() {
        output.0.try_reserve(1)?;
        output
            .0
            .push(list_item(integer_expr(0), SortFlags::default()));
    }
    let columns = output.0.len();
    let mut subquery = Select {
        result: output,
        source,
        predicate: select.predicate.take(),
        group_by: std::mem::take(&mut select.group_by),
        having: select.having.take(),
        order_by: sort,
        flags: SelectFlags::EXPANDED.union(SelectFlags::ORDER_BY_REQUIRED),
        ..Select::default()
    };
    ast.finish_subquery_table(ctx, table, &mut subquery)?;
    if select.flags.contains(SelectFlags::AGGREGATE) {
        subquery.flags.insert(SelectFlags::AGGREGATE);
    }
    ctx.with_parse(|parse| {
        let mut walker = Walker {
            parse,
            expr_callback: Some(extra_agg_func_depth),
            select_callback: Some(walker_depth_increase),
            select_exit: Some(walker_depth_decrease),
            depth: 0,
            code: 0,
            flags: 0,
            context: (),
        };
        walk_select(&mut walker, Some(&mut subquery));
        Ok(())
    })?;
    select.source.0.try_reserve(1)?;
    select.source.0.push(SrcItem {
        cursor: Some(input),
        table: Some(table),
        correlated: true,
        binding: SourceBinding::Subquery(Subquery {
            select: Box::new(subquery),
            materialize_entry: None,
            return_register: None,
            result_register: None,
        }),
        ..SrcItem::default()
    });
    select.flags.remove(SelectFlags::AGGREGATE);
    select.flags.insert(SelectFlags::WIN_REWRITE);
    Ok(Some(WindowPlan {
        frame,
        calls,
        buffer,
        input,
        columns,
        partition: None,
        one: None,
        scan: None,
    }))
}

/// SELECT and expression code generation supplies collations, expression
/// evaluation, and termination of the surrounding WHERE input loop.
pub(crate) trait WindowCodeHost {
    fn key_info(
        &mut self,
        ctx: &mut CompileContext<'_, '_, '_>,
        list: &ExprList,
    ) -> DbResult<KeyInfo>;
    fn expr(
        &mut self,
        ctx: &mut CompileContext<'_, '_, '_>,
        expr: &Expr,
        target: Register,
    ) -> DbResult<()>;
    fn where_end(&mut self, ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<()>;
    fn values(&self) -> &dyn ValueEnvironment;
}

trait IntoOperand {
    fn operand(self) -> Operand;
}

macro_rules! operands {
        ($($ty:ty => $variant:ident),+ $(,)?) => {$(
            impl IntoOperand for $ty {
                fn operand(self) -> Operand {
                    Operand::$variant(self)
                }
            }
        )+};
    }

operands!(i32 => Int, CursorId => Cursor, Register => Register, Pc => Address, Label => Label);

impl IntoOperand for Operand {
    fn operand(self) -> Operand {
        self
    }
}

fn instruction(
    opcode: Opcode,
    p1: impl IntoOperand,
    p2: impl IntoOperand,
    p3: impl IntoOperand,
) -> Instruction {
    Instruction {
        opcode,
        p1: p1.operand(),
        p2: p2.operand(),
        p3: p3.operand(),
        p4: P4::None,
        p5: 0,
    }
}

fn emit(
    ctx: &mut CompileContext<'_, '_, '_>,
    opcode: Opcode,
    p1: impl IntoOperand,
    p2: impl IntoOperand,
    p3: impl IntoOperand,
) -> DbResult<()> {
    ctx.with_vdbe(|vdbe| {
        vdbe.code()
            .emit(instruction(opcode, p1, p2, p3))
            .map(|_| ())
    })
}

fn label(ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<Label> {
    ctx.with_vdbe(|vdbe| vdbe.new_label())
}

fn next_pc(ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<Pc> {
    ctx.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))
}

fn reg(ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<Register> {
    ctx.alloc_registers(NonZeroU32::MIN)
}

fn regs(ctx: &mut CompileContext<'_, '_, '_>, count: usize) -> DbResult<Register> {
    let count =
        u32::try_from(size(count)?).map_err(|_| invalid("invalid window register count"))?;
    Ok(match NonZeroU32::new(count) {
        Some(count) => ctx.alloc_registers(count)?,
        None => Register(0),
    })
}

fn advance(register: Register, offset: i32) -> Register {
    Register(register.0 + offset as u32)
}

fn cursor(ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<CursorId> {
    ctx.alloc_cursors(NonZeroU32::MIN)
}

fn key_collation(info: &KeyInfo) -> DbResult<P4> {
    let KeyInfo::Index {
        encoding, fields, ..
    } = info
    else {
        return Err(invalid("expected a window index key"));
    };
    match &fields
        .first()
        .ok_or_else(|| invalid("window index has no key fields"))?
        .collation
    {
        KeyCollation::Named(name) => Ok(P4::Collation {
            name: Arc::from(name.as_ref()),
            encoding: *encoding,
        }),
        KeyCollation::IntrinsicBinary => Ok(P4::Collation {
            name: Arc::from(&b"BINARY"[..]),
            encoding: *encoding,
        }),
    }
}

pub(crate) fn window_code_init(
    ctx: &mut CompileContext<'_, '_, '_>,
    host: &mut impl WindowCodeHost,
    plan: &mut WindowPlan,
) -> DbResult<()> {
    use Opcode::*;
    let buffer = plan.buffer_cursor();
    emit(ctx, OpenEphemeral, buffer, size(plan.columns)?, 0)?;
    for offset in 1..=3 {
        emit(ctx, OpenDup, CursorId(buffer.0 + offset), buffer, 0)?;
    }
    let partition = plan.frame.partition.0.len();
    if partition != 0 {
        let first = regs(ctx, partition)?;
        emit(ctx, Null, 0, first, advance(first, size(partition)? - 1))?;
        plan.partition = Some(first);
    }
    let one = reg(ctx)?;
    emit(ctx, Integer, 1, one, 0)?;
    plan.one = Some(one);
    if plan.frame.exclude != FrameExclude::Unspecified {
        let (start, end) = (reg(ctx)?, reg(ctx)?);
        let scan = cursor(ctx)?;
        emit(ctx, Integer, 1, start, 0)?;
        emit(ctx, Integer, 0, end, 0)?;
        emit(ctx, OpenDup, scan, buffer, 0)?;
        plan.scan = Some((scan, start, end));
    }

    for call in &mut plan.calls {
        let minmax = plan.scan.is_none()
            && call.function.flags & SQLITE_FUNC_MINMAX != 0
            && !matches!(plan.frame.start, FrameBound::Unbounded);
        if minmax || call.function.flags & SQLITE_FUNC_NEEDCOLL != 0 {
            let mut info = host.key_info(ctx, &call.args)?;
            call.collation = key_collation(&info)?;
            if minmax {
                let KeyInfo::Index { fields, .. } = &mut info else {
                    return Err(invalid("expected key for window min/max"));
                };
                if call.function.name.as_ref() == b"min" {
                    fields[0].sort.insert(SortFlags::DESC);
                }
                if fields.len() == 1 {
                    fields.try_reserve(1)?;
                    fields.push(KeyField {
                        collation: KeyCollation::IntrinsicBinary,
                        sort: SortFlags::default(),
                    });
                }
                let app = cursor(ctx)?;
                let first = regs(ctx, 3)?;
                let mut op = instruction(OpenEphemeral, app, 2, 0);
                op.p4 = P4::KeyInfo(Arc::new(info));
                ctx.with_vdbe(|vdbe| vdbe.code().emit(op))?;
                emit(ctx, Integer, 0, advance(first, 1), 0)?;
                call.app = Application::MinMax {
                    cursor: app,
                    regs: first,
                };
                continue;
            }
        }
        if plan.scan.is_none() {
            call.app = match Builtin::of(&call.function) {
                Some(Builtin::FirstValue | Builtin::NthValue) => {
                    let app = cursor(ctx)?;
                    emit(ctx, OpenDup, app, buffer, 0)?;
                    Application::Value {
                        cursor: app,
                        bounds: regs(ctx, 2)?,
                    }
                }
                Some(Builtin::Lead | Builtin::Lag) => {
                    let app = cursor(ctx)?;
                    emit(ctx, OpenDup, app, buffer, 0)?;
                    Application::Offset { cursor: app }
                }
                _ => Application::Callback,
            };
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum CheckValue {
    StartInt,
    EndInt,
    Nth,
    StartNum,
    EndNum,
}

impl CheckValue {
    fn message(self) -> &'static str {
        match self {
            Self::StartInt => "frame starting offset must be a non-negative integer",
            Self::EndInt => "frame ending offset must be a non-negative integer",
            Self::Nth => "second argument to nth_value must be a positive integer",
            Self::StartNum => "frame starting offset must be a non-negative number",
            Self::EndNum => "frame ending offset must be a non-negative number",
        }
    }
}

fn window_check_value(
    ctx: &mut CompileContext<'_, '_, '_>,
    value: Register,
    check: CheckValue,
) -> DbResult<()> {
    use Opcode::*;
    let zero = reg(ctx)?;
    let bad = label(ctx)?;
    let good = label(ctx)?;
    let numeric = core::sqliteint::Affinity::Numeric as u8;
    emit(ctx, Integer, 0, zero, 0)?;
    if matches!(check, CheckValue::StartNum | CheckValue::EndNum) {
        let empty = reg(ctx)?;
        ctx.with_vdbe(|vdbe| {
            vdbe.code().emit_load_string(empty, b"")?;
            let mut op = instruction(Ge, empty, bad, value);
            op.p5 = u16::from(numeric | SQLITE_JUMPIFNULL);
            vdbe.code().emit(op)
        })?;
    } else {
        emit(ctx, MustBeInt, value, bad, 0)?;
    }
    let mut check_op = instruction(
        if matches!(check, CheckValue::Nth) {
            Gt
        } else {
            Ge
        },
        zero,
        good,
        value,
    );
    check_op.p5 = u16::from(numeric);
    ctx.with_vdbe(|vdbe| vdbe.code().emit(check_op))?;
    ctx.resolve_label(bad)?;
    let mut halt = instruction(Halt, ResultCode::ERROR.0, ConflictAction::Abort as i32, 0);
    halt.p4 = P4::Bytes(Arc::from(check.message().as_bytes()));
    ctx.edit_vdbe(|vdbe, _| {
        vdbe.parser().may_abort = true;
        vdbe.code().emit(halt)
    })?;
    ctx.resolve_label(good)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum WindowOp {
    ReturnRow,
    Inverse,
    Step,
}

#[derive(Clone, Copy)]
struct WindowCsrAndReg {
    cursor: CursorId,
    peers: Register,
}

struct WindowCodeArg<'a> {
    plan: &'a WindowPlan,
    ret: Register,
    subroutine: Pc,
    args: Register,
    delete: Option<WindowOp>,
    inserted: Option<Register>,
    skip_inv: Option<Register>,
    skip_step: Option<Register>,
    start: WindowCsrAndReg,
    current: WindowCsrAndReg,
    end: WindowCsrAndReg,
    peers: Option<P4>,
    partition: Option<P4>,
    range_collation: P4,
}

impl WindowCodeArg<'_> {
    fn read_peers(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        cursor: CursorId,
        first: Register,
    ) -> DbResult<()> {
        let offset = self.plan.peer_column();
        for i in 0..self.plan.frame.order_by.0.len() {
            emit(
                ctx,
                Opcode::Column,
                cursor,
                size(offset + i)?,
                advance(first, size(i)?),
            )?;
        }
        Ok(())
    }

    fn peer_count(&self) -> DbResult<i32> {
        size(self.plan.frame.order_by.0.len())
    }

    fn agg_step(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        host: &mut impl WindowCodeHost,
        cursor: CursorId,
        inverse: bool,
    ) -> DbResult<()> {
        use Opcode::*;
        for call in &self.plan.calls {
            let argc = size(call.args.0.len())?;
            let buffered_argc = if call.defer_args { 0 } else { argc };
            for i in 0..buffered_argc {
                let from = if i == 1 && Builtin::of(&call.function) == Some(Builtin::NthValue) {
                    self.plan.buffer
                } else {
                    cursor
                };
                emit(
                    ctx,
                    Column,
                    from,
                    call.arg_column + i,
                    advance(self.args, i),
                )?;
            }
            let skip_filter = if call.filter {
                let skip = label(ctx)?;
                let flag = reg(ctx)?;
                emit(ctx, Column, cursor, call.arg_column + buffered_argc, flag)?;
                emit(ctx, IfNot, flag, skip, 1)?;
                Some(skip)
            } else {
                None
            };
            match call.app {
                Application::MinMax { cursor, regs } => {
                    let done = label(ctx)?;
                    emit(ctx, IsNull, self.args, done, 0)?;
                    if inverse {
                        let mut op = instruction(SeekGE, cursor, done, self.args);
                        op.p4 = P4::Int32(1);
                        ctx.with_vdbe(|vdbe| vdbe.code().emit(op))?;
                        emit(ctx, Delete, cursor, 0, 0)?;
                    } else {
                        emit(ctx, AddImm, advance(regs, 1), 1, 0)?;
                        emit(ctx, SCopy, self.args, regs, 0)?;
                        emit(ctx, MakeRecord, regs, 2, advance(regs, 2))?;
                        emit(ctx, IdxInsert, cursor, advance(regs, 2), 0)?;
                    }
                    ctx.resolve_label(done)?;
                }
                Application::Value { bounds, .. } => {
                    emit(ctx, AddImm, advance(bounds, i32::from(!inverse)), 1, 0)?
                }
                Application::Offset { .. } => {}
                Application::Callback => {
                    if call.defer_args {
                        let begin = next_pc(ctx)?;
                        for (i, item) in call.args.0.iter().enumerate() {
                            host.expr(ctx, &item.expr, advance(self.args, size(i)?))?;
                        }
                        let end = next_pc(ctx)?;
                        ctx.with_vdbe(|vdbe| {
                            for pc in begin.0..end.0 {
                                let op = vdbe.code().instruction_mut(Pc(pc))?;
                                if op.opcode == Column && op.p1.as_cursor()? == self.plan.buffer {
                                    op.p1 = Operand::Cursor(cursor);
                                }
                            }
                            Ok(())
                        })?;
                    }
                    let skip = if let Some(count) = if inverse {
                        self.skip_inv
                    } else {
                        self.skip_step
                    } {
                        let skip = label(ctx)?;
                        emit(ctx, IfPos, count, skip, 1)?;
                        Some(skip)
                    } else {
                        None
                    };
                    // Keep CollSeq adjacent to the callback (the VM looks it up by PC).
                    if call.function.flags & SQLITE_FUNC_NEEDCOLL != 0 {
                        let mut op = instruction(CollSeq, 0, 0, 0);
                        op.p4 = call.collation.clone();
                        ctx.with_vdbe(|vdbe| vdbe.code().emit(op))?;
                    }
                    let mut op = instruction(
                        if inverse { AggInverse } else { AggStep },
                        i32::from(inverse),
                        self.args,
                        call.accumulator,
                    );
                    op.p4 = P4::Function(Arc::clone(&call.function));
                    op.p5 =
                        u16::try_from(argc).map_err(|_| invalid("too many aggregate arguments"))?;
                    ctx.edit_vdbe(|vdbe, _| {
                        vdbe.parser().may_abort = true;
                        vdbe.code().emit(op)
                    })?;
                    if let Some(skip) = skip {
                        ctx.resolve_label(skip)?;
                    }
                }
            }
            if let Some(skip) = skip_filter {
                ctx.resolve_label(skip)?;
            }
        }
        Ok(())
    }

    fn agg_final(&self, ctx: &mut CompileContext<'_, '_, '_>, finalize: bool) -> DbResult<()> {
        use Opcode::*;
        for call in &self.plan.calls {
            match call.app {
                Application::MinMax { cursor, .. } => {
                    let empty = label(ctx)?;
                    emit(ctx, Null, 0, call.result, 0)?;
                    emit(ctx, Last, cursor, empty, 0)?;
                    emit(ctx, Column, cursor, 0, call.result)?;
                    ctx.resolve_label(empty)?;
                }
                Application::Value { .. } | Application::Offset { .. } => {}
                Application::Callback => {
                    let argc = size(call.args.0.len())?;
                    let mut op = instruction(
                        if finalize { AggFinal } else { AggValue },
                        call.accumulator,
                        argc,
                        if finalize {
                            Operand::Int(0)
                        } else {
                            call.result.operand()
                        },
                    );
                    op.p4 = P4::Function(Arc::clone(&call.function));
                    ctx.edit_vdbe(|vdbe, _| {
                        vdbe.parser().may_abort = true;
                        vdbe.code().emit(op)
                    })?;
                    if finalize {
                        emit(ctx, Copy, call.accumulator, call.result, 0)?;
                        emit(ctx, Null, 0, call.accumulator, 0)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn branch_on_compare(
    ctx: &mut CompileContext<'_, '_, '_>,
    lhs: Register,
    rhs: Register,
    width: i32,
    key: P4,
    equal: impl IntoOperand,
    unequal: impl IntoOperand,
) -> DbResult<()> {
    let mut compare = instruction(Opcode::Compare, lhs, rhs, width);
    compare.p4 = key;
    let unequal = unequal.operand();
    ctx.with_vdbe(|vdbe| {
        vdbe.code().emit(compare)?;
        vdbe.code()
            .emit(instruction(Opcode::Jump, unequal, equal, unequal))
    })?;
    Ok(())
}

impl WindowCodeArg<'_> {
    fn if_same_peer(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        new: Register,
        old: Register,
        same: impl IntoOperand,
    ) -> DbResult<()> {
        if let Some(key) = &self.peers {
            let different = label(ctx)?;
            let width = self.peer_count()?;
            branch_on_compare(ctx, old, new, width, key.clone(), same, different)?;
            ctx.resolve_label(different)?;
            emit(ctx, Opcode::Copy, new, old, width - 1)
        } else {
            emit(ctx, Opcode::Goto, 0, same, 0)
        }
    }

    fn full_scan(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        host: &mut impl WindowCodeHost,
    ) -> DbResult<()> {
        use Opcode::*;
        let (cursor, start, end) = self
            .plan
            .scan
            .ok_or_else(|| invalid("missing EXCLUDE scan"))?;
        let done = label(ctx)?;
        let next = label(ctx)?;
        let current_id = reg(ctx)?;
        let scan_id = reg(ctx)?;
        let width = self.peer_count()?;
        let peer_regs = usize::try_from(width).map_err(|_| invalid("invalid peer count"))?;
        let current_peer = regs(ctx, peer_regs)?;
        let scan_peer = regs(ctx, peer_regs)?;
        emit(ctx, Rowid, self.current.cursor, current_id, 0)?;
        self.read_peers(ctx, self.current.cursor, current_peer)?;
        for call in &self.plan.calls {
            emit(ctx, Null, 0, call.accumulator, 0)?;
        }
        emit(ctx, SeekGE, cursor, done, start)?;
        let visit = next_pc(ctx)?;
        emit(ctx, Rowid, cursor, scan_id, 0)?;
        emit(ctx, Gt, end, done, scan_id)?;
        match self.plan.frame.exclude {
            FrameExclude::Current => emit(ctx, Eq, current_id, next, scan_id)?,
            FrameExclude::Ties | FrameExclude::Group => {
                let include = label(ctx)?;
                if self.plan.frame.exclude == FrameExclude::Ties {
                    emit(ctx, Eq, current_id, include, scan_id)?;
                }
                if let Some(key) = &self.peers {
                    self.read_peers(ctx, cursor, scan_peer)?;
                    branch_on_compare(
                        ctx,
                        scan_peer,
                        current_peer,
                        width,
                        key.clone(),
                        next,
                        include,
                    )?;
                } else {
                    emit(ctx, Goto, 0, next, 0)?;
                }
                ctx.resolve_label(include)?;
            }
            FrameExclude::NoOthers | FrameExclude::Unspecified => {}
        }
        self.agg_step(ctx, host, cursor, false)?;
        ctx.resolve_label(next)?;
        emit(ctx, Next, cursor, visit, 0)?;
        ctx.resolve_label(done)?;
        self.agg_final(ctx, true)
    }

    fn return_one_row(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        host: &mut impl WindowCodeHost,
    ) -> DbResult<()> {
        use Opcode::*;
        if self.plan.scan.is_some() {
            self.full_scan(ctx, host)?;
        } else {
            for call in &self.plan.calls {
                let current = self.current.cursor;
                let value_col = call.arg_column;
                match call.app {
                    Application::Value { cursor, bounds } => {
                        let missing = label(ctx)?;
                        let index = reg(ctx)?;
                        emit(ctx, Null, 0, call.result, 0)?;
                        if Builtin::of(&call.function) == Some(Builtin::NthValue) {
                            emit(ctx, Column, current, value_col + 1, index)?;
                            window_check_value(ctx, index, CheckValue::Nth)?;
                        } else {
                            emit(ctx, Integer, 1, index, 0)?;
                        }
                        emit(ctx, Add, index, bounds, index)?;
                        emit(ctx, Gt, advance(bounds, 1), missing, index)?;
                        emit(ctx, SeekRowid, cursor, missing, index)?;
                        emit(ctx, Column, cursor, value_col, call.result)?;
                        ctx.resolve_label(missing)?;
                    }
                    Application::Offset { cursor } => {
                        let missing = label(ctx)?;
                        let rowid = reg(ctx)?;
                        let lead = Builtin::of(&call.function) == Some(Builtin::Lead);
                        let argc = call.args.0.len();
                        if argc < 3 {
                            emit(ctx, Null, 0, call.result, 0)?;
                        } else {
                            emit(ctx, Column, current, value_col + 2, call.result)?;
                        }
                        emit(ctx, Rowid, current, rowid, 0)?;
                        if argc < 2 {
                            emit(ctx, AddImm, rowid, if lead { 1 } else { -1 }, 0)?;
                        } else {
                            let offset = reg(ctx)?;
                            emit(ctx, Column, current, value_col + 1, offset)?;
                            emit(ctx, if lead { Add } else { Subtract }, offset, rowid, rowid)?;
                        }
                        emit(ctx, SeekRowid, cursor, missing, rowid)?;
                        emit(ctx, Column, cursor, value_col, call.result)?;
                        ctx.resolve_label(missing)?;
                    }
                    Application::Callback | Application::MinMax { .. } => {}
                }
            }
        }
        emit(ctx, Gosub, self.ret, self.subroutine, 0)
    }

    fn init_accum(&self, ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<()> {
        use Opcode::*;
        for call in &self.plan.calls {
            emit(ctx, Null, 0, call.accumulator, 0)?;
            match call.app {
                Application::Value { bounds, .. } => {
                    emit(ctx, Integer, 0, bounds, 0)?;
                    emit(ctx, Integer, 0, advance(bounds, 1), 0)?;
                }
                Application::MinMax { cursor, regs } => {
                    emit(ctx, ResetSorter, cursor, 0, 0)?;
                    emit(ctx, Integer, 0, advance(regs, 1), 0)?;
                }
                Application::Callback | Application::Offset { .. } => {}
            }
        }
        Ok(())
    }

    fn range_test(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        mut op: Opcode,
        lhs: CursorId,
        offset: Register,
        rhs: CursorId,
        taken: Label,
    ) -> DbResult<()> {
        use Opcode::*;
        let left = reg(ctx)?;
        let right = reg(ctx)?;
        let empty = reg(ctx)?;
        let compare = label(ctx)?;
        let done = label(ctx)?;
        let [term] = self.plan.frame.order_by.0.as_slice() else {
            return Err(invalid("RANGE offset has no single sort key"));
        };
        let desc = term.sort_flags.contains(SortFlags::DESC);
        let arithmetic = if desc { right } else { left };
        self.read_peers(ctx, lhs, left)?;
        self.read_peers(ctx, rhs, right)?;
        if desc {
            op = match op {
                Ge => Le,
                Gt => Lt,
                Le => Ge,
                _ => return Err(invalid("invalid RANGE comparison")),
            };
        }
        if term.sort_flags.contains(SortFlags::BIG_NULL) {
            let left_not_null = label(ctx)?;
            emit(ctx, NotNull, left, left_not_null, 0)?;
            match op {
                Ge => emit(ctx, Goto, 0, taken, 0)?,
                Gt => emit(ctx, NotNull, right, taken, 0)?,
                Le => emit(ctx, IsNull, right, taken, 0)?,
                Lt => {}
                _ => return Err(invalid("invalid RANGE NULL comparison")),
            }
            emit(ctx, Goto, 0, done, 0)?;
            ctx.resolve_label(left_not_null)?;
            emit(
                ctx,
                IsNull,
                right,
                if matches!(op, Gt | Ge) { done } else { taken },
                0,
            )?;
        }
        ctx.with_vdbe(|vdbe| vdbe.code().emit_load_string(empty, b""))?;
        emit(ctx, Ge, empty, compare, arithmetic)?;
        if (!desc && matches!(op, Ge | Gt)) || (desc && matches!(op, Le | Lt)) {
            // Adding a real offset can round a large integer down.
            emit(ctx, op, right, taken, left)?;
        }
        emit(ctx, Add, offset, arithmetic, arithmetic)?;
        ctx.resolve_label(compare)?;
        let mut comparison = instruction(op, right, taken, left);
        comparison.p4 = self.range_collation.clone();
        comparison.p5 = u16::from(SQLITE_NULLEQ);
        ctx.with_vdbe(|vdbe| vdbe.code().emit(comparison))?;
        ctx.resolve_label(done)
    }

    fn code_op(
        &self,
        ctx: &mut CompileContext<'_, '_, '_>,
        host: &mut impl WindowCodeHost,
        op: WindowOp,
        countdown: Option<Register>,
        on_eof: Option<Label>,
    ) -> DbResult<()> {
        use Opcode::*;
        use WindowOp::*;
        let frame = &self.plan.frame;
        if op == Inverse && matches!(frame.start, FrameBound::Unbounded) {
            return Ok(());
        }
        let done = label(ctx)?;
        let mut range_loop = None;
        let range = frame.frame == WindowFrame::Range;
        let peer = frame.frame != WindowFrame::Rows;
        if let Some(count) = countdown {
            if range {
                range_loop = Some(next_pc(ctx)?);
                if op == Step {
                    self.range_test(ctx, Gt, self.end.cursor, count, self.current.cursor, done)?;
                } else if matches!(frame.start, FrameBound::Following(_)) {
                    self.range_test(ctx, Le, self.current.cursor, count, self.start.cursor, done)?;
                } else {
                    self.range_test(ctx, Ge, self.start.cursor, count, self.current.cursor, done)?;
                }
            } else {
                emit(ctx, IfPos, count, done, 1)?;
            }
        }
        if op == ReturnRow && self.plan.scan.is_none() {
            self.agg_final(ctx, false)?;
        }
        let again = next_pc(ctx)?;
        if range_loop.is_some()
            && std::mem::discriminant(&frame.start) == std::mem::discriminant(&frame.end)
        {
            if op == Inverse {
                let start = reg(ctx)?;
                let end = reg(ctx)?;
                emit(ctx, Rowid, self.start.cursor, start, 0)?;
                emit(ctx, Rowid, self.end.cursor, end, 0)?;
                emit(ctx, Ge, end, done, start)?;
            } else if let Some(inserted) = self.inserted {
                let end = reg(ctx)?;
                emit(ctx, Rowid, self.end.cursor, end, 0)?;
                emit(ctx, Ge, inserted, done, end)?;
            }
        }
        let position = match op {
            ReturnRow => {
                self.return_one_row(ctx, host)?;
                self.current
            }
            Inverse | Step => {
                let position = if op == Inverse { self.start } else { self.end };
                if let Some((_, start, end)) = self.plan.scan {
                    emit(ctx, AddImm, if op == Inverse { start } else { end }, 1, 0)?;
                } else {
                    self.agg_step(ctx, host, position.cursor, op == Inverse)?;
                }
                position
            }
        };
        if self.delete == Some(op) {
            let mut delete = instruction(Delete, position.cursor, 0, 0);
            delete.p5 = u16::from(OPFLAG_SAVEPOSITION);
            ctx.with_vdbe(|vdbe| vdbe.code().emit(delete))?;
        }
        if peer || on_eof.is_some() {
            let moved = label(ctx)?;
            emit(ctx, Next, position.cursor, moved, 0)?;
            emit(ctx, Goto, 0, on_eof.unwrap_or(done), 0)?;
            ctx.resolve_label(moved)?;
        } else {
            let moved = label(ctx)?;
            emit(ctx, Next, position.cursor, moved, 0)?;
            ctx.resolve_label(moved)?;
        }
        if peer {
            let temp = regs(ctx, frame.order_by.0.len())?;
            self.read_peers(ctx, position.cursor, temp)?;
            self.if_same_peer(ctx, temp, position.peers, again)?;
        }
        if let Some(range_loop) = range_loop {
            emit(ctx, Goto, 0, range_loop, 0)?;
        }
        ctx.resolve_label(done)
    }
}

fn window_cache_frame(plan: &WindowPlan) -> bool {
    plan.scan.is_some()
        || plan.calls.iter().any(|call| {
            matches!(
                call.app,
                Application::Value { .. } | Application::Offset { .. }
            )
        })
}

fn window_expr_gt_zero(env: &dyn ValueEnvironment, expr: &Expr) -> DbResult<bool> {
    Ok(value_from_expr(
        env,
        Some(expr),
        env.connection_encoding(),
        Affinity::Numeric,
    )?
    .is_some_and(|value| Mem::from_value(value, env.value_settings()).int_value() > 0))
}

fn key_for_list(
    ctx: &mut CompileContext<'_, '_, '_>,
    host: &mut impl WindowCodeHost,
    list: &ExprList,
) -> DbResult<Option<Arc<KeyInfo>>> {
    if list.0.is_empty() {
        Ok(None)
    } else {
        Ok(Some(Arc::new(host.key_info(ctx, list)?)))
    }
}

pub(crate) fn window_code_step(
    ctx: &mut CompileContext<'_, '_, '_>,
    host: &mut impl WindowCodeHost,
    plan: &WindowPlan,
    ret: Register,
    subroutine: Pc,
) -> DbResult<()> {
    use FrameBound::{Current, Following, Preceding, Unbounded};
    use Opcode::*;
    use WindowOp::{Inverse, ReturnRow, Step};
    let frame = &plan.frame;
    let range = frame.frame == WindowFrame::Range;
    let rows = frame.frame == WindowFrame::Rows;
    let follows = matches!(frame.start, Following(_));
    let precedes = matches!(frame.end, Preceding(_));
    let unbounded_end = matches!(frame.end, Unbounded);
    let range_preceding = range && precedes && matches!(frame.start, Preceding(_));
    let one = plan
        .one
        .ok_or_else(|| invalid("window cursors were not initialized"))?;
    let write = CursorId(plan.buffer.0 + 1);
    let finish_input = label(ctx)?;
    let flush = label(ctx)?;
    let input_regs = regs(ctx, plan.columns)?;
    let record = reg(ctx)?;
    let inserted = reg(ctx)?;
    let (skip_step, skip_inv) = if follows && rows && plan.scan.is_none() {
        (Some(reg(ctx)?), Some(reg(ctx)?))
    } else {
        (None, None)
    };
    let start_expr = offset_expr(&frame.start);
    let end_expr = offset_expr(&frame.end);
    let start = start_expr.map(|_| reg(ctx)).transpose()?;
    let end = end_expr.map(|_| reg(ctx)).transpose()?;
    let peer_count = if rows { 0 } else { frame.order_by.0.len() };
    let new_peer = advance(input_regs, size(plan.peer_column())?);
    let old_peer = regs(ctx, peer_count)?;
    let peers = key_for_list(ctx, host, &frame.order_by)?;
    let range_collation = if range && (start.is_some() || end.is_some()) {
        key_collation(
            peers
                .as_deref()
                .ok_or_else(|| invalid("RANGE offset is missing ORDER BY"))?,
        )?
    } else {
        P4::None
    };
    let partition = key_for_list(ctx, host, &frame.partition)?.map(P4::KeyInfo);
    let cache = window_cache_frame(plan);
    let delete = match &frame.start {
        Following(expr) if !range && window_expr_gt_zero(host.values(), expr)? => Some(ReturnRow),
        Following(_) => None,
        Unbounded if cache => None,
        Unbounded if precedes => {
            if !range && window_expr_gt_zero(host.values(), end_expr.expect("PRECEDING offset"))? {
                Some(Step)
            } else {
                None
            }
        }
        Unbounded => Some(ReturnRow),
        Current | Preceding(_) => Some(Inverse),
    };
    let max_args = plan
        .calls
        .iter()
        .map(|call| call.args.0.len())
        .max()
        .unwrap_or(0);
    let mut code = WindowCodeArg {
        plan,
        ret,
        subroutine,
        args: regs(ctx, max_args)?,
        delete,
        inserted: Some(inserted),
        skip_step,
        skip_inv,
        start: WindowCsrAndReg {
            cursor: CursorId(plan.buffer.0 + 2),
            peers: regs(ctx, peer_count)?,
        },
        current: WindowCsrAndReg {
            cursor: plan.buffer,
            peers: regs(ctx, peer_count)?,
        },
        end: WindowCsrAndReg {
            cursor: CursorId(plan.buffer.0 + 3),
            peers: regs(ctx, peer_count)?,
        },
        peers: peers.map(P4::KeyInfo),
        partition,
        range_collation,
    };

    for i in 0..plan.columns {
        let i = size(i)?;
        emit(ctx, Column, plan.input, i, advance(input_regs, i))?;
    }
    emit(ctx, MakeRecord, input_regs, size(plan.columns)?, record)?;
    let flush_ret = if let Some(partition) = plan.partition {
        let new_part = advance(input_regs, i32::from(frame.buffer_columns));
        let width = size(frame.partition.0.len())?;
        let same = label(ctx)?;
        let changed = label(ctx)?;
        let return_reg = reg(ctx)?;
        let key = code
            .partition
            .clone()
            .ok_or_else(|| invalid("missing partition key"))?;
        branch_on_compare(ctx, new_part, partition, width, key, same, changed)?;
        ctx.resolve_label(changed)?;
        emit(ctx, Gosub, return_reg, flush, 0)?;
        emit(ctx, Copy, new_part, partition, width - 1)?;
        ctx.resolve_label(same)?;
        Some(return_reg)
    } else {
        None
    };

    emit(ctx, NewRowid, write, inserted, 0)?;
    emit(ctx, Insert, write, record, inserted)?;
    let more = label(ctx)?;
    emit(ctx, Ne, one, more, inserted)?;
    code.init_accum(ctx)?;
    if let Some((expr, target)) = start_expr.zip(start) {
        host.expr(ctx, expr, target)?;
        window_check_value(
            ctx,
            target,
            if range {
                CheckValue::StartNum
            } else {
                CheckValue::StartInt
            },
        )?;
    }
    if let Some((expr, target)) = end_expr.zip(end) {
        host.expr(ctx, expr, target)?;
        window_check_value(
            ctx,
            target,
            if range {
                CheckValue::EndNum
            } else {
                CheckValue::EndInt
            },
        )?;
    }

    if let (Some(start), Some(end)) = (start, end) {
        if !range && (follows || precedes) {
            let nonempty = label(ctx)?;
            emit(ctx, if follows { Ge } else { Le }, start, nonempty, end)?;
            code.agg_final(ctx, false)?;
            emit(ctx, Rewind, code.current.cursor, 0, 0)?;
            code.return_one_row(ctx, host)?;
            emit(ctx, ResetSorter, code.current.cursor, 0, 0)?;
            emit(ctx, Goto, 0, finish_input, 0)?;
            ctx.resolve_label(nonempty)?;
        }
    }
    if let Some((step, inv)) = skip_step.zip(skip_inv) {
        let start = start.ok_or_else(|| invalid("missing FOLLOWING offset"))?;
        emit(ctx, Copy, start, step, 0)?;
        emit(ctx, Copy, start, inv, 0)?;
    }
    if let Some(end) = end.filter(|_| follows && !range) {
        let start = start.ok_or_else(|| invalid("missing FOLLOWING offset"))?;
        emit(ctx, Subtract, start, end, start)?;
    }
    if !matches!(frame.start, Unbounded) {
        emit(ctx, Rewind, code.start.cursor, 0, 0)?;
    }
    emit(ctx, Rewind, code.current.cursor, 0, 0)?;
    emit(ctx, Rewind, code.end.cursor, 0, 0)?;
    if peer_count != 0 {
        let tail = size(peer_count)? - 1;
        for dest in [
            old_peer,
            code.start.peers,
            code.current.peers,
            code.end.peers,
        ] {
            emit(ctx, Copy, new_peer, dest, tail)?;
        }
    }
    emit(ctx, Goto, 0, finish_input, 0)?;

    ctx.resolve_label(more)?;
    if !rows {
        code.if_same_peer(ctx, new_peer, old_peer, finish_input)?;
    }
    if follows {
        code.code_op(ctx, host, Step, None, None)?;
        if !unbounded_end {
            if range {
                let ready = label(ctx)?;
                let again = next_pc(ctx)?;
                let end = end.ok_or_else(|| invalid("missing RANGE ending offset"))?;
                code.range_test(ctx, Ge, code.current.cursor, end, code.end.cursor, ready)?;
                code.code_op(ctx, host, Inverse, start, None)?;
                code.code_op(ctx, host, ReturnRow, None, None)?;
                emit(ctx, Goto, 0, again, 0)?;
                ctx.resolve_label(ready)?;
            } else {
                code.code_op(ctx, host, ReturnRow, end, None)?;
                code.code_op(ctx, host, Inverse, start, None)?;
            }
        }
    } else if precedes {
        code.code_op(ctx, host, Step, end, None)?;
        if range_preceding {
            code.code_op(ctx, host, Inverse, start, None)?;
        }
        code.code_op(ctx, host, ReturnRow, None, None)?;
        if !range_preceding {
            code.code_op(ctx, host, Inverse, start, None)?;
        }
    } else {
        code.code_op(ctx, host, Step, None, None)?;
        if !unbounded_end {
            if let Some(end) = end.filter(|_| range) {
                let enough = label(ctx)?;
                let again = next_pc(ctx)?;
                code.range_test(ctx, Ge, code.current.cursor, end, code.end.cursor, enough)?;
                code.code_op(ctx, host, ReturnRow, None, None)?;
                code.code_op(ctx, host, Inverse, start, None)?;
                emit(ctx, Goto, 0, again, 0)?;
                ctx.resolve_label(enough)?;
            } else {
                let skip = label(ctx)?;
                if let Some(end) = end {
                    emit(ctx, IfPos, end, skip, 1)?;
                }
                code.code_op(ctx, host, ReturnRow, None, None)?;
                code.code_op(ctx, host, Inverse, start, None)?;
                ctx.resolve_label(skip)?;
            }
        }
    }

    ctx.resolve_label(finish_input)?;
    host.where_end(ctx)?;
    let flush_entry = if let Some(ret) = flush_ret {
        let pc = next_pc(ctx)?;
        emit(ctx, Integer, 0, ret, 0)?;
        Some(pc)
    } else {
        None
    };
    ctx.resolve_label(flush)?;
    code.inserted = None;
    let empty = label(ctx)?;
    emit(ctx, Rewind, write, empty, 0)?;
    if precedes {
        code.code_op(ctx, host, Step, end, None)?;
        if range_preceding {
            code.code_op(ctx, host, Inverse, start, None)?;
        }
        code.code_op(ctx, host, ReturnRow, None, None)?;
    } else if follows {
        code.code_op(ctx, host, Step, None, None)?;
        let done = label(ctx)?;
        let drain = label(ctx)?;
        if range {
            let again = next_pc(ctx)?;
            code.code_op(ctx, host, Inverse, start, Some(drain))?;
            code.code_op(ctx, host, ReturnRow, None, Some(done))?;
            emit(ctx, Goto, 0, again, 0)?;
        } else {
            let (out_count, inverse_count) = if unbounded_end {
                (start, None)
            } else {
                let start = start.ok_or_else(|| invalid("missing FOLLOWING offset"))?;
                let end = end.ok_or_else(|| invalid("missing FOLLOWING offset"))?;
                emit(ctx, Subtract, start, end, end)?;
                emit(ctx, Integer, 0, start, 0)?;
                (Some(end), Some(start))
            };
            let again = next_pc(ctx)?;
            code.code_op(ctx, host, ReturnRow, out_count, Some(done))?;
            code.code_op(ctx, host, Inverse, inverse_count, Some(drain))?;
            emit(ctx, Goto, 0, again, 0)?;
        }
        ctx.resolve_label(drain)?;
        let again = next_pc(ctx)?;
        code.code_op(ctx, host, ReturnRow, None, Some(done))?;
        emit(ctx, Goto, 0, again, 0)?;
        ctx.resolve_label(done)?;
    } else {
        let done = label(ctx)?;
        code.code_op(ctx, host, Step, None, None)?;
        let again = next_pc(ctx)?;
        code.code_op(ctx, host, ReturnRow, None, Some(done))?;
        code.code_op(ctx, host, Inverse, start, None)?;
        emit(ctx, Goto, 0, again, 0)?;
        ctx.resolve_label(done)?;
    }
    ctx.resolve_label(empty)?;
    emit(ctx, ResetSorter, code.current.cursor, 0, 0)?;
    if let Some((entry, ret)) = flush_entry.zip(flush_ret) {
        if let Some((_, start, end)) = plan.scan {
            emit(ctx, Integer, 1, start, 0)?;
            emit(ctx, Integer, 0, end, 0)?;
        }
        let ret_pc = next_pc(ctx)?;
        ctx.with_vdbe(|vdbe| {
            let address = Operand::Address(ret_pc).as_i32()?;
            vdbe.code().change_p1(entry, Operand::Int(address))
        })?;
        emit(ctx, Return, ret, 0, 0)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;
    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, CollationHost, ConnectionFlags, ConnectionId,
        ConnectionView, DbFlags, DbId, DbMask, DiagnosticHost, Encoding, FunctionResolution, Index,
        IndexId, IndexSample, InterruptFlag, OpenState, ParseTail, SchemaInitInfo,
        SqlHost, StatementId, Table, Trigger, TriggerId, VirtualTableId, SQLITE_N_LIMIT,
    };
    use syntax::parse::{TK_SELECT, TK_VARIABLE};
    use syntax::tokenize::ParseOptions;
    use vm::vdbe::{HaltContext, HaltOutcome, LockedRun, TriggerCounters};
    use vm::{Program, Step, VmHost, VmState};

    fn builtins() -> FuncDefHash {
        let mut registry = FuncDefHash::default();
        window_functions(&mut registry).unwrap();
        registry
    }

    fn function(registry: &FuncDefHash, kind: Builtin) -> &FuncDef {
        registry.overloads(kind.name()).next().unwrap()
    }

    fn step(accum: &mut Mem<'_>, function: &FuncDef, args: &[Value]) -> DbResult<()> {
        let cells: Vec<_> = args
            .iter()
            .cloned()
            .map(|value| Mem::from_value(value, ValueSettings::default()))
            .collect();
        let args: Vec<_> = cells.iter().map(Mem::callback_value).collect();
        accum
            .call_aggregate_step(function, &args, None, None)
            .result
    }

    fn inverse(accum: &mut Mem<'_>, function: &FuncDef) {
        let FunctionImplementation::Aggregate {
            finalize,
            window: Some(window),
            ..
        } = &function.implementation
        else {
            panic!("expected window callbacks")
        };
        let callback = FuncDef {
            name: Arc::clone(&function.name),
            arity: function.arity,
            encoding: function.encoding,
            flags: function.flags,
            destructor: None,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::clone(&window.inverse),
                finalize: Arc::clone(finalize),
                window: None,
            },
        };
        step(accum, &callback, &[]).unwrap();
    }

    fn current(accum: &mut Mem<'_>, function: &FuncDef) -> Value {
        let mut out = Mem::default();
        accum.agg_value(&mut out, function).unwrap();
        out.into_value().unwrap()
    }

    #[test]
    fn rank_callbacks_distinguish_row_count_and_peer_group_count() {
        let registry = builtins();
        for (kind, expected) in [(Builtin::DenseRank, [1, 2, 3]), (Builtin::Rank, [1, 3, 6])] {
            let f = function(&registry, kind);
            let mut accum = Mem::default();
            for (count, expected) in [2, 3, 1].into_iter().zip(expected) {
                for _ in 0..count {
                    step(&mut accum, f, &[]).unwrap();
                }
                assert_eq!(current(&mut accum, f), Value::Integer(expected));
            }
        }
        for (kind, initial, expected) in [
            (Builtin::PercentRank, 0, [0.0, 2.0 / 5.0, 1.0]),
            (Builtin::CumeDist, 2, [2.0 / 6.0, 5.0 / 6.0, 1.0]),
        ] {
            let f = function(&registry, kind);
            let mut accum = Mem::default();
            for _ in 0..6 {
                step(&mut accum, f, &[]).unwrap();
            }
            for (removed, expected) in [
                initial,
                if initial == 0 { 2 } else { 3 },
                if initial == 0 { 3 } else { 1 },
            ]
            .into_iter()
            .zip(expected)
            {
                for _ in 0..removed {
                    inverse(&mut accum, f);
                }
                assert_eq!(current(&mut accum, f), Value::Real(expected));
            }
        }
    }

    #[test]
    fn ntile_uses_first_argument_and_places_larger_tiles_first() {
        let registry = builtins();
        let f = function(&registry, Builtin::Ntile);
        for (buckets, expected) in [
            (3, [1, 1, 1, 2, 2, 3, 3]),
            (i64::MAX, [1, 2, 3, 4, 5, 6, 7]),
        ] {
            let mut accum = Mem::default();
            step(&mut accum, f, &[Value::Integer(buckets)]).unwrap();
            for _ in 1..7 {
                step(&mut accum, f, &[Value::Null]).unwrap();
            }
            for result in expected {
                assert_eq!(current(&mut accum, f), Value::Integer(result));
                inverse(&mut accum, f);
            }
        }
        let error = step(&mut Mem::default(), f, &[Value::Real(0.9)]).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"argument of ntile must be a positive integer"
        );
    }

    #[test]
    fn value_callbacks_preserve_nulls_and_validate_slow_nth_arguments() {
        let registry = builtins();
        let first = function(&registry, Builtin::FirstValue);
        let mut accum = Mem::default();
        step(&mut accum, first, &[Value::Null]).unwrap();
        step(&mut accum, first, &[Value::Integer(3)]).unwrap();
        accum.finalize(first).unwrap();
        assert_eq!(accum.into_value().unwrap(), Value::Null);

        let last = function(&registry, Builtin::LastValue);
        let mut accum = Mem::default();
        let blob = Value::Blob(vec![0, 0xff]);
        step(&mut accum, last, &[Value::Integer(3)]).unwrap();
        step(&mut accum, last, std::slice::from_ref(&blob)).unwrap();
        inverse(&mut accum, last);
        assert_eq!(current(&mut accum, last), blob);
        assert_eq!(current(&mut accum, last), blob);
        inverse(&mut accum, last);
        assert_eq!(current(&mut accum, last), Value::Null);

        let nth = function(&registry, Builtin::NthValue);
        let mut accum = Mem::default();
        let index = Value::Text {
            bytes: b"2.0".to_vec(),
            encoding: Encoding::Utf8,
        };
        step(&mut accum, nth, &[Value::Null, index.clone()]).unwrap();
        step(&mut accum, nth, &[Value::Integer(17), index]).unwrap();
        accum.finalize(nth).unwrap();
        assert_eq!(accum.into_value().unwrap(), Value::Integer(17));
        for invalid in [
            Value::Real(1.5),
            Value::Integer(0),
            Value::Null,
            Value::Blob(b"2".to_vec()),
        ] {
            let error = step(&mut Mem::default(), nth, &[Value::Null, invalid]).unwrap_err();
            assert_eq!(error.message_bytes(), CheckValue::Nth.message().as_bytes());
        }
    }

    struct Ast(FuncDefHash, Vec<ExprOrigin>);

    impl WindowAst for Ast {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            let mut copy = Expr::new(expr.op, expr.origin);
            copy.flags = expr.flags;
            copy.op2 = expr.op2;
            copy.table_or_register = expr.table_or_register;
            copy.column_or_variable = expr.column_or_variable;
            copy.literal = match &expr.literal {
                ExprLiteral::None => ExprLiteral::None,
                ExprLiteral::Integer(n) => ExprLiteral::Integer(*n),
                ExprLiteral::Token(bytes) => ExprLiteral::Token(bytes.clone()),
            };
            Ok(copy)
        }
        fn duplicate_list(&mut self, list: &ExprList) -> DbResult<ExprList> {
            let mut copy = ExprList::default();
            expr_list_append_list(self, &mut copy, list, false)?;
            Ok(copy)
        }
        fn constant(&mut self, expr: &mut Expr) -> bool {
            !matches!(expr.op, ExprOp::Token(TK_VARIABLE) | ExprOp::Column)
        }
        fn rename_expr_unmap(&mut self, _: &mut Parse<'_>, expr: &Expr) {
            self.1.push(expr.origin);
        }
        fn compare_expr(&mut self, left: &Expr, right: &Expr) -> WindowCompare {
            if left.op == right.op
                && left.table_or_register == right.table_or_register
                && left.column_or_variable == right.column_or_variable
                && match (&left.literal, &right.literal) {
                    (ExprLiteral::None, ExprLiteral::None) => true,
                    (ExprLiteral::Integer(left), ExprLiteral::Integer(right)) => left == right,
                    _ => false,
                }
            {
                WindowCompare::Equal
            } else {
                WindowCompare::Indeterminate
            }
        }
        fn is_integer(&mut self, expr: &Expr) -> DbResult<bool> {
            Ok(expr.flags.contains(ExprFlags::INT_VALUE))
        }
    }

    impl WindowRewriteHost for Ast {
        fn preserve_aggregates(&mut self, _: &mut Select) -> DbResult<()> {
            Ok(())
        }
        fn reserve_subquery_table(&mut self, _: &mut CompileContext<'_, '_, '_>) -> DbResult<TableId> {
            Ok(TableId(1))
        }
        fn finish_subquery_table(&mut self, _: &mut CompileContext<'_, '_, '_>, _: TableId, _: &mut Select) -> DbResult<()> {
            Ok(())
        }
        fn function(&mut self, id: FunctionId) -> DbResult<Arc<FuncDef>> {
            let f = function(&self.0, Builtin::ALL[id.0 as usize]);
            Ok(Arc::new(FuncDef::builtin(
                f.name.clone(),
                f.arity,
                BuiltinFunction::Aggregate {
                    needs_collation: false,
                    flags: SQLITE_FUNC_WINDOW,
                },
                f.implementation.clone(),
            )))
        }
    }

    fn list(items: impl IntoIterator<Item = Expr>) -> ExprList {
        ExprList(
            items
                .into_iter()
                .map(|expr| list_item(expr, SortFlags::default()))
                .collect(),
        )
    }

    fn column(cursor: CursorId, index: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = cursor.0 as i32;
        expr.column_or_variable = index;
        expr
    }

    #[test]
    fn named_frames_validate_inheritance_offsets_and_filter_before_coercion() {
        use FrameBound::{Current, Following, Preceding, Unbounded};
        let mut ast = Ast(builtins(), Vec::new());
        let funcs = builtins();
        let rank = function(&funcs, Builtin::Rank);
        let mut base = window_alloc(
            &mut ast,
            |_, _| Ok(()),
            WindowFrame::None,
            Unbounded,
            Current,
            FrameExclude::Unspecified,
            0,
        )
        .unwrap();
        base.name = Some(b"MiXeD".as_slice().into());
        base.order_by = list([integer_expr(4)]);
        let offset = || {
            Preceding(Box::new(Expr::new(
                ExprOp::Token(TK_VARIABLE),
                ExprOrigin::Offset(8),
            )))
        };
        let frame = window_alloc(
            &mut ast,
            |ast, expr| {
                ast.rename_expr_unmap(&mut Parse::default(), expr);
                Ok(())
            },
            WindowFrame::Range,
            offset(),
            Current,
            FrameExclude::Ties,
            0,
        )
        .unwrap();
        assert_eq!(ast.1, [ExprOrigin::Offset(8)]);
        assert_eq!(
            offset_expr(&frame.start).unwrap().op,
            ExprOp::Token(TK_NULL)
        );
        let mut frame = window_assemble(
            frame,
            ExprList::default(),
            ExprList::default(),
            Some(b"mixed".as_slice().into()),
        );
        let definitions = [base];
        window_update(&mut ast, &definitions, &mut frame, FunctionId(2), rank).unwrap();
        assert!(matches!(frame.start, Unbounded));
        assert_eq!(frame.exclude, FrameExclude::Unspecified);
        assert_eq!(frame.order_by.0.len(), 1);

        frame.filter = Some(Box::new(integer_expr(1)));
        assert_eq!(
            window_update(&mut ast, &definitions, &mut frame, FunctionId(2), rank)
                .unwrap_err()
                .message_bytes(),
            b"FILTER clause may only be used with aggregate window functions"
        );
        frame.base = Some(b"MIXED".as_slice().into());
        assert_eq!(
            window_chain(&mut ast, &mut frame, &definitions)
                .unwrap_err()
                .message_bytes(),
            b"cannot override ORDER BY clause of window: MIXED"
        );
        assert_eq!(
            window_alloc(
                &mut ast,
                |_, _| Ok(()),
                WindowFrame::Rows,
                Following(Box::new(integer_expr(0))),
                Current,
                FrameExclude::Unspecified,
                0
            )
            .unwrap_err()
            .message_bytes(),
            b"unsupported frame specification"
        );
        let mut missing_order = window_alloc(
            &mut ast,
            |_, _| Ok(()),
            WindowFrame::Range,
            offset(),
            Current,
            FrameExclude::Unspecified,
            0,
        )
        .unwrap();
        assert_eq!(
            window_update(&mut ast, &[], &mut missing_order, FunctionId(2), rank)
                .unwrap_err()
                .message_bytes(),
            b"RANGE with offset PRECEDING/FOLLOWING requires one ORDER BY expression"
        );
    }

    #[test]
    fn inline_chain_errors_yield_to_range_and_filter_validation() {
        let mut host = crate::delete::tests::Host::new();
        window_functions(&mut host.window_functions).unwrap();
        for (sql, expected) in [
            (
                "SELECT row_number() OVER (missing)",
                "no such window: missing",
            ),
            (
                "SELECT row_number() FILTER (WHERE 1) OVER (missing)",
                "FILTER clause may only be used with aggregate window functions",
            ),
            (
                "SELECT row_number() OVER (missing RANGE 1 PRECEDING)",
                "RANGE with offset PRECEDING/FOLLOWING requires one ORDER BY expression",
            ),
            (
                "SELECT row_number() FILTER (WHERE 1) OVER (missing RANGE 1 PRECEDING)",
                "RANGE with offset PRECEDING/FOLLOWING requires one ORDER BY expression",
            ),
            (
                "SELECT row_number() FILTER (WHERE 1) OVER missing",
                "no such window: missing",
            ),
        ] {
            let result = crate::prepare_first(sql.as_bytes(), &mut host, Default::default()).result;
            let error = result.err().expect(sql).error;
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), expected.as_bytes(), "{sql}");
        }
    }

    #[test]
    fn duplicating_and_deleting_windows_does_not_unlink_the_original_owner() {
        let mut ast = Ast(builtins(), Vec::new());
        let owner = ExprId(11);
        let mut original = window_alloc(
            &mut ast,
            |_, _| Ok(()),
            WindowFrame::Rows,
            FrameBound::Preceding(Box::new(integer_expr(2))),
            FrameBound::Current,
            FrameExclude::Unspecified,
            0,
        )
        .unwrap();
        original.owner = Some(owner);
        original.accumulator = Some(Register(4));
        original.app_cursor = Some(CursorId(2));
        let mut select = Select::default();
        window_link(&mut ast, &mut select, &original, None).unwrap();
        let mut copies = window_list_dup(std::slice::from_ref(&original), |window| {
            window_dup(&mut ast, None, window)
        })
        .unwrap();
        assert_eq!(copies[0].owner, None);
        assert_eq!(copies[0].accumulator, Some(Register(4)));
        assert_eq!(copies[0].app_cursor, None);
        assert_eq!(
            window_compare(&mut ast, &copies[0], &original, true),
            WindowCompare::Equal
        );
        copies[0].start = FrameBound::Current;
        assert_eq!(
            window_compare(&mut ast, &copies[0], &original, true),
            WindowCompare::Different
        );
        for copy in &copies {
            window_unlink(&mut select, copy);
        }
        drop(copies);
        assert_eq!(select.window_exprs, [owner]);
        window_unlink(&mut select, &original);
        drop(original);
        assert!(select.window_exprs.is_empty());
    }

    #[derive(Default)]
    struct Host {
        schema_load: SchemaInitInfo,
        interrupt: InterruptFlag,
        counters: TriggerCounters,
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(1),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: ConnectionFlags::default(),
                db_flags: DbFlags::default(),
                disabled_optimizations: 0,
                limits: &[0; SQLITE_N_LIMIT],
                schema_load: &self.schema_load,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }
        fn schema(&self, _: DbId) -> DbResult<CatalogSchema<'_>> {
            unreachable!()
        }
        fn table(&self, _: TableId) -> DbResult<&Table> {
            unreachable!()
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
        fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_> {
            unreachable!()
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            unreachable!()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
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
            unreachable!()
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

    impl DiagnosticHost for Host {
        fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode {
            unreachable!()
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
        fn error_msg(&mut self, _: &mut Parse<'_>, _: DbError) {
            unreachable!()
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
        fn record_error_byte_offset(&mut self, _: Option<usize>) {
            unreachable!()
        }
        fn record_error_offset_of_expr(&mut self, _: &Expr) {
            unreachable!()
        }
        fn api_exit(&mut self, _: ResultCode) -> ResultCode {
            unreachable!()
        }
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn with_btree_locks(&mut self, _: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
            run(self);
            Ok(())
        }
        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
        fn trigger_counters(&self) -> TriggerCounters {
            self.counters
        }
        fn publish_trigger_changes(&mut self, changes: i64) {
            self.counters.changes = changes;
        }
        fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
            self.counters = counters;
        }
    }

    fn compile(
        host: &mut Host,
        lower: impl FnOnce(&mut CompileContext<'_, '_, '_>) -> DbResult<()>,
    ) -> Arc<Program> {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 10_000);
        let mut ctx =
            CompileContext::new(&mut state, ParseOptions::default(), ParseTail::default(), 0);
        lower(&mut ctx).unwrap();
        let tail = ctx.into_tail();
        state
            .finish(b"SELECT", tail, false, false, false)
            .unwrap()
            .unwrap()
            .program
    }

    struct Lower {
        loop_start: Option<Pc>,
        input: Option<CursorId>,
    }

    impl ValueEnvironment for Lower {
        fn value_settings(&self) -> ValueSettings {
            ValueSettings::default()
        }
    }

    impl WindowCodeHost for Lower {
        fn key_info(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            list: &ExprList,
        ) -> DbResult<KeyInfo> {
            Ok(KeyInfo::Index {
                encoding: Encoding::Utf8,
                key_fields: list.0.len() as u16,
                fields: list
                    .0
                    .iter()
                    .map(|item| KeyField {
                        collation: KeyCollation::IntrinsicBinary,
                        sort: item.sort_flags,
                    })
                    .collect(),
            })
        }
        fn expr(
            &mut self,
            ctx: &mut CompileContext<'_, '_, '_>,
            expr: &Expr,
            target: Register,
        ) -> DbResult<()> {
            let ExprLiteral::Integer(value) = expr.literal else {
                unreachable!()
            };
            emit(ctx, Opcode::Integer, value as i32, target, 0)
        }
        fn where_end(&mut self, ctx: &mut CompileContext<'_, '_, '_>) -> DbResult<()> {
            emit(
                ctx,
                Opcode::Next,
                self.input.unwrap(),
                self.loop_start.unwrap(),
                0,
            )
        }
        fn values(&self) -> &dyn ValueEnvironment {
            self
        }
    }

    #[test]
    fn rewritten_range_exclusion_emits_partition_flush_and_scan() {
        use Opcode::*;
        let mut host = Host::default();
        let program = compile(&mut host, |ctx| {
            let mut ast = Ast(builtins(), Vec::new());
            let input = cursor(ctx)?;
            let frame = window_alloc(
                &mut ast,
                |_, _| Ok(()),
                WindowFrame::Range,
                FrameBound::Preceding(Box::new(integer_expr(1))),
                FrameBound::Following(Box::new(integer_expr(2))),
                FrameExclude::Ties,
                0,
            )?;
            let mut order = list([column(input, 1)]);
            order.0[0].sort_flags = SortFlags::DESC.union(SortFlags::BIG_NULL);
            let mut frame = window_assemble(
                frame,
                list([column(input, 0), integer_expr(1)]),
                order,
                None,
            );
            frame.function = Some(FunctionId(6)); // last_value()
            let mut expr = Expr::new(ExprOp::Token(TK_FUNCTION), ExprOrigin::Offset(0));
            expr.arguments = ExprArguments::List(list([column(input, 2)]));
            let owner = ExprId(1);
            window_attach(&mut expr, owner, frame)?;
            let mut scalar = Expr::new(ExprOp::Token(TK_SELECT), ExprOrigin::Offset(0));
            scalar.arguments = ExprArguments::Select(Box::new(Select {
                result: list([column(input, 1)]),
                ..Select::default()
            }));
            let mut select = Select {
                result: list([column(input, 1), expr, scalar]),
                source: SrcList(vec![SrcItem {
                    cursor: Some(input),
                    ..SrcItem::default()
                }]),
                order_by: list([column(input, 0)]),
                ..Select::default()
            };
            let ExprDetail::Window(window) = &select.result.0[1].expr.detail else {
                unreachable!()
            };
            // Resolution normally owns the expression while linking it to SELECT.
            let head = window_dup(&mut ast, Some(owner), window)?;
            window_link(&mut ast, &mut select, &head, None)?;
            let mut plan = window_rewrite(ctx, &mut ast, &mut select)?.unwrap();
            assert!(select.order_by.0.is_empty());
            let SourceBinding::Subquery(sub) = &select.source.0[0].binding else {
                unreachable!()
            };
            assert_eq!(sub.select.result.0.len(), 5);
            assert_eq!(sub.select.order_by.0[1].expr.op, ExprOp::Token(TK_NULL));
            assert_eq!(sub.select.result.0[2].expr.op, ExprOp::Token(TK_INTEGER));
            let ExprArguments::Select(scalar) = &select.result.0[2].expr.arguments else {
                unreachable!()
            };
            assert_eq!(
                scalar.result.0[0].expr.table_or_register,
                plan.buffer_cursor().0 as i32
            );
            assert_eq!(scalar.result.0[0].expr.column_or_variable, 0);
            assert_eq!(
                select.result.0[0].expr.table_or_register,
                plan.buffer_cursor().0 as i32
            );
            let mut lower = Lower {
                loop_start: None,
                input: Some(plan.input),
            };
            window_code_init(ctx, &mut lower, &mut plan)?;
            let ret = reg(ctx)?;
            let skip_sub = label(ctx)?;
            emit(ctx, Goto, 0, skip_sub, 0)?;
            let subroutine = next_pc(ctx)?;
            emit(ctx, Return, ret, 0, 0)?;
            ctx.resolve_label(skip_sub)?;
            lower.loop_start = Some(next_pc(ctx)?);
            window_code_step(ctx, &mut lower, &plan, ret, subroutine)?;
            emit(ctx, Halt, 0, 0, 0)
        });
        let ops = program.instructions();
        assert_eq!(ops.iter().filter(|op| op.opcode == OpenDup).count(), 4);
        assert!(ops.iter().any(|op| op.opcode == SeekGE));
        assert!(ops.iter().any(|op| op.opcode == AggFinal));
        assert!(!ops.iter().any(|op| op.opcode == AggInverse));
        assert!(ops
            .iter()
            .any(|op| op.opcode == Le && op.p5 == u16::from(SQLITE_NULLEQ)));
    }

    #[test]
    fn emitted_offset_checks_use_runtime_storage_class_and_report_boundary() {
        let mut host = Host::default();
        for (value, check, succeeds) in [
            (Value::Real(2.5), CheckValue::StartNum, true),
            (Value::Real(2.5), CheckValue::EndInt, false),
            (Value::Null, CheckValue::EndNum, false),
            (Value::Integer(0), CheckValue::Nth, false),
            (Value::Integer(i64::MAX), CheckValue::Nth, true),
        ] {
            let program = compile(&mut host, |ctx| {
                let target = reg(ctx)?;
                match value {
                    Value::Real(n) => ctx.with_vdbe(|v| v.code().emit_real(n, target))?,
                    Value::Integer(n) => ctx.with_vdbe(|v| v.code().emit_int64(n, target))?,
                    Value::Null => {
                        ctx.with_vdbe(|v| v.code().emit(instruction(Opcode::Null, 0, target, 0)))?
                    }
                    _ => unreachable!(),
                };
                window_check_value(ctx, target, check)?;
                emit(ctx, Opcode::Halt, 0, 0, 0)
            });
            let mut vm = VmState::new(program, &host).unwrap();
            let outcome = vm.step(&mut host);
            if succeeds {
                assert!(matches!(outcome, Ok(Step::Done)), "{:?}", outcome.err());
            } else {
                assert_eq!(
                    outcome.err().unwrap().message_bytes(),
                    check.message().as_bytes()
                );
            }
        }
    }
}
