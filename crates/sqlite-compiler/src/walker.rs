//! Mutable pre-order traversal of the compiler's parse trees.

use core::sqliteint::{
    Expr, ExprArguments, ExprDetail, ExprFlags, ExprList, FrameBound, Select, SourceArguments,
    SourceBinding, WalkControl, Walker, Window,
};

use WalkControl::{Abort, Continue, Prune};

const WALK_WINDOW_DEFS: u16 = 1 << 15;

type SelectExit<'a, 'sql, T> = fn(&mut Walker<'a, 'sql, T>, &mut Select);

/// Enable window definition traversal for schema fixing or the SELECT
/// expansion/CTE-pop pass, without relying on function-pointer identity.
pub(crate) fn set_window_defn_exit<'a, 'sql, T>(
    walker: &mut Walker<'a, 'sql, T>,
    exit: Option<SelectExit<'a, 'sql, T>>,
) {
    walker.flags |= WALK_WINDOW_DEFS;
    walker.select_exit = Some(exit.unwrap_or(walk_win_defn_dummy_callback));
}

pub(crate) fn walk_expr<T>(walker: &mut Walker<'_, '_, T>, expr: Option<&mut Expr>) -> WalkControl {
    expr.map_or(Continue, |expr| walk_expr_nn(walker, expr))
}

pub(crate) fn walk_expr_nn<T>(walker: &mut Walker<'_, '_, T>, mut expr: &mut Expr) -> WalkControl {
    loop {
        if let Some(callback) = walker.expr_callback {
            match callback(walker, expr) {
                Prune => return Continue,
                Abort => return Abort,
                Continue => {}
            }
        }
        if expr
            .flags
            .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
        {
            return Continue;
        }
        if walk_expr(walker, expr.left.as_deref_mut()) == Abort {
            return Abort;
        }
        if let Some(right) = &mut expr.right {
            expr = right;
            continue;
        }
        match &mut expr.arguments {
            ExprArguments::Select(select) => return walk_select(walker, Some(select)),
            ExprArguments::List(list) => {
                if walk_expr_list(walker, list) == Abort {
                    return Abort;
                }
            }
            ExprArguments::None => {}
        }
        return match &mut expr.detail {
            ExprDetail::Window(window) => {
                walk_window_list(walker, std::iter::once(window.as_mut()))
            }
            _ => Continue,
        };
    }
}

pub(crate) fn walk_expr_list<T>(
    walker: &mut Walker<'_, '_, T>,
    list: &mut ExprList,
) -> WalkControl {
    for item in &mut list.0 {
        if walk_expr_nn(walker, &mut item.expr) == Abort {
            return Abort;
        }
    }
    Continue
}

fn walk_window_list<'w, T>(
    walker: &mut Walker<'_, '_, T>,
    windows: impl IntoIterator<Item = &'w mut Window>,
) -> WalkControl {
    fn bound_expr(bound: &mut FrameBound) -> Option<&mut Expr> {
        match bound {
            FrameBound::Preceding(expr) | FrameBound::Following(expr) => Some(expr),
            FrameBound::Unbounded | FrameBound::Current => None,
        }
    }

    for window in windows {
        if walk_expr_list(walker, &mut window.order_by) == Abort
            || walk_expr_list(walker, &mut window.partition) == Abort
            || walk_expr(walker, window.filter.as_deref_mut()) == Abort
            || walk_expr(walker, bound_expr(&mut window.start)) == Abort
            || walk_expr(walker, bound_expr(&mut window.end)) == Abort
        {
            return Abort;
        }
    }
    Continue
}

pub(crate) fn walk_select_expr<T>(
    walker: &mut Walker<'_, '_, T>,
    select: &mut Select,
) -> WalkControl {
    if walk_expr_list(walker, &mut select.result) == Abort
        || walk_expr(walker, select.predicate.as_mut()) == Abort
        || walk_expr_list(walker, &mut select.group_by) == Abort
        || walk_expr(walker, select.having.as_mut()) == Abort
        || walk_expr_list(walker, &mut select.order_by) == Abort
        || walk_expr(walker, select.limit.as_mut()) == Abort
    {
        return Abort;
    }
    if walker.parse.tail.mode.in_rename_object()
        || (walker.select_exit.is_some() && walker.flags & WALK_WINDOW_DEFS != 0)
    {
        return walk_window_list(walker, &mut select.window_defs);
    }
    Continue
}

pub(crate) fn walk_select_from<T>(
    walker: &mut Walker<'_, '_, T>,
    select: &mut Select,
) -> WalkControl {
    for source in &mut select.source.0 {
        if let SourceBinding::Subquery(subquery) = &mut source.binding {
            if walk_select(walker, Some(&mut subquery.select)) == Abort {
                return Abort;
            }
        }
        if let SourceArguments::TableFunction(arguments) = &mut source.arguments {
            if walk_expr_list(walker, arguments) == Abort {
                return Abort;
            }
        }
    }
    Continue
}

pub(crate) fn walk_select<T>(
    walker: &mut Walker<'_, '_, T>,
    mut select: Option<&mut Select>,
) -> WalkControl {
    while let (Some(term), Some(callback)) = (select, walker.select_callback) {
        match callback(walker, term) {
            Prune => return Continue,
            Abort => return Abort,
            Continue => {}
        }
        if walk_select_expr(walker, term) == Abort || walk_select_from(walker, term) == Abort {
            return Abort;
        }
        if let Some(exit) = walker.select_exit {
            exit(walker, term);
        }
        select = term.prior.as_deref_mut();
    }
    Continue
}

pub(crate) fn walker_depth_increase<T>(
    walker: &mut Walker<'_, '_, T>,
    _: &mut Select,
) -> WalkControl {
    walker.depth += 1;
    Continue
}

pub(crate) fn walker_depth_decrease<T>(walker: &mut Walker<'_, '_, T>, _: &mut Select) {
    walker.depth -= 1;
}

#[cfg(test)]
fn expr_walk_noop<T>(_: &mut Walker<'_, '_, T>, _: &mut Expr) -> WalkControl {
    Continue
}

pub(crate) fn select_walk_noop<T>(_: &mut Walker<'_, '_, T>, _: &mut Select) -> WalkControl {
    Continue
}

#[cfg(test)]
fn select_walk_fail<T>(walker: &mut Walker<'_, '_, T>, _: &mut Select) -> WalkControl {
    walker.code = 0;
    Abort
}

pub(crate) fn walk_win_defn_dummy_callback<T>(_: &mut Walker<'_, '_, T>, _: &mut Select) {}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        ExprListItem, ExprListRef, ExprOp, ExprOrigin, FrameExclude, OnOrUsing, Parse, ParseMode,
        SelectId, SrcItem, SrcList, Subquery, WindowFrame,
    };

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Expr(usize),
        Enter(u32, i32),
        Exit(u32, i32),
    }

    #[derive(Default)]
    struct Trace {
        events: Vec<Event>,
        prune_expr: Option<usize>,
        abort_expr: Option<usize>,
        prune_select: Option<u32>,
    }

    fn walker<'a>(parse: &'a mut Parse<'static>) -> Walker<'a, 'static, Trace> {
        Walker {
            parse,
            expr_callback: Some(|walker, expr| {
                let ExprOrigin::Offset(id) = expr.origin else {
                    panic!("test expression has no offset");
                };
                walker.context.events.push(Event::Expr(id));
                if walker.context.prune_expr == Some(id) {
                    Prune
                } else if walker.context.abort_expr == Some(id) {
                    Abort
                } else {
                    Continue
                }
            }),
            select_callback: Some(|walker, select| {
                let id = select.id.unwrap().0;
                walker.context.events.push(Event::Enter(id, walker.depth));
                if walker.context.prune_select == Some(id) {
                    Prune
                } else {
                    walker_depth_increase(walker, select)
                }
            }),
            select_exit: Some(|walker, select| {
                walker_depth_decrease(walker, select);
                walker
                    .context
                    .events
                    .push(Event::Exit(select.id.unwrap().0, walker.depth));
            }),
            depth: 0,
            code: 0,
            flags: 0,
            context: Trace::default(),
        }
    }

    fn expr(id: usize) -> Expr {
        Expr::new(ExprOp::Column, ExprOrigin::Offset(id))
    }

    fn list(expressions: impl IntoIterator<Item = Expr>) -> ExprList {
        ExprList(
            expressions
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

    fn select(id: u32) -> Select {
        Select {
            id: Some(SelectId(id)),
            ..Select::default()
        }
    }

    fn window(id: usize) -> Window {
        Window {
            name: None,
            base: None,
            partition: list([expr(id + 1)]),
            order_by: list([expr(id)]),
            frame: WindowFrame::Rows,
            start: FrameBound::Preceding(Box::new(expr(id + 3))),
            end: FrameBound::Following(Box::new(expr(id + 4))),
            implicit_frame: false,
            exclude: FrameExclude::Unspecified,
            filter: Some(Box::new(expr(id + 2))),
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
        }
    }

    #[test]
    fn expression_prune_continues_siblings_but_abort_stops_the_list() {
        let mut parse = Parse::default();
        let mut walker = walker(&mut parse);
        walker.context.prune_expr = Some(2);
        walker.context.abort_expr = Some(6);

        let mut root = expr(1);
        let mut left = expr(2);
        left.right = Some(Box::new(expr(20)));
        root.left = Some(Box::new(left));
        let mut right = expr(3);
        right.flags.insert(ExprFlags::REDUCED);
        let mut leaf = expr(4);
        leaf.flags.insert(ExprFlags::LEAF);
        leaf.left = Some(Box::new(expr(40)));
        let mut token = expr(5);
        token.flags.insert(ExprFlags::TOKEN_ONLY);
        token.right = Some(Box::new(expr(50)));
        right.arguments = ExprArguments::List(list([leaf, token]));
        root.right = Some(Box::new(right));
        let mut expressions = list([root, expr(6), expr(7)]);

        assert_eq!(walk_expr(&mut walker, None), Continue);
        assert_eq!(walk_expr_list(&mut walker, &mut expressions), Abort);
        assert_eq!(walker.context.events, [1, 2, 3, 4, 5, 6].map(Event::Expr),);
    }

    #[test]
    fn select_walk_visits_clauses_and_sources_before_exit_and_prior() {
        use Event::{Enter, Exit, Expr as Visit};

        let mut parse = Parse::default();
        let mut walker = walker(&mut parse);
        let mut scalar = expr(10);
        scalar.arguments = ExprArguments::Select(Box::new(select(2)));
        let mut limit = expr(16);
        limit.left = Some(Box::new(expr(17)));
        limit.right = Some(Box::new(expr(18)));
        let mut query = Select {
            result: list([scalar, expr(11)]),
            predicate: Some(expr(12)),
            group_by: list([expr(13)]),
            having: Some(expr(14)),
            order_by: list([expr(15)]),
            limit: Some(limit),
            source: SrcList(vec![
                SrcItem {
                    binding: SourceBinding::Subquery(Subquery {
                        select: Box::new(select(3)),
                        materialize_entry: None,
                        return_register: None,
                        result_register: None,
                    }),
                    on_or_using: OnOrUsing::On(Box::new(expr(90))),
                    ..SrcItem::default()
                },
                SrcItem {
                    arguments: SourceArguments::TableFunction(list([expr(19)])),
                    ..SrcItem::default()
                },
            ]),
            prior: Some(Box::new(select(4))),
            ..select(1)
        };
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Continue);
        assert_eq!(walker.depth, 0);
        assert_eq!(
            walker.context.events,
            [
                Enter(1, 0),
                Visit(10),
                Enter(2, 1),
                Exit(2, 1),
                Visit(11),
                Visit(12),
                Visit(13),
                Visit(14),
                Visit(15),
                Visit(16),
                Visit(17),
                Visit(18),
                Enter(3, 1),
                Exit(3, 1),
                Visit(19),
                Exit(1, 0),
                Enter(4, 0),
                Exit(4, 0),
            ],
        );

        walker.context.events.clear();
        walker.context.prune_select = Some(1);
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Continue);
        assert_eq!(walker.context.events, [Enter(1, 0)]);

        walker.context.events.clear();
        walker.context.prune_select = None;
        walker.context.abort_expr = Some(12);
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Abort);
        assert_eq!(
            walker.context.events,
            [
                Enter(1, 0),
                Visit(10),
                Enter(2, 1),
                Exit(2, 1),
                Visit(11),
                Visit(12)
            ],
        );
    }

    #[test]
    fn window_definitions_are_opt_in_but_attached_filter_is_always_walked() {
        let mut parse = Parse::default();
        let mut walker = walker(&mut parse);
        walker.select_callback = Some(select_walk_noop);
        walker.select_exit = None;
        let mut function = expr(1);
        function.arguments = ExprArguments::List(list([expr(2)]));
        let mut filter = window(3);
        filter.frame = WindowFrame::Filter;
        filter.order_by = ExprList::default();
        filter.partition = ExprList::default();
        filter.start = FrameBound::Unbounded;
        filter.end = FrameBound::Current;
        function.detail = ExprDetail::Window(Box::new(filter));
        let mut query = Select {
            result: list([function]),
            window_defs: vec![window(10), window(20)],
            ..select(1)
        };
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Continue);
        assert_eq!(walker.context.events, [1, 2, 5].map(Event::Expr));

        let expected = [1, 2, 5, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24].map(Event::Expr);
        walker.context.events.clear();
        walker.parse.tail.mode = ParseMode::Unmap;
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Continue);
        assert_eq!(walker.context.events, expected);

        walker.context.events.clear();
        walker.parse.tail.mode = ParseMode::Normal;
        set_window_defn_exit(&mut walker, None);
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Continue);
        assert_eq!(walker.context.events, expected);

        walker.context.events.clear();
        walker.code = 7;
        walker.context.abort_expr = Some(13);
        set_window_defn_exit(&mut walker, Some(|walker, _| walker.code = 0));
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Abort);
        assert_eq!(
            walker.context.events,
            [1, 2, 5, 10, 11, 12, 13].map(Event::Expr)
        );
        assert_eq!(walker.code, 7);
    }

    #[test]
    fn select_without_an_entry_callback_is_untouched_and_fail_clears_the_code() {
        let mut parse = Parse::default();
        let mut walker = walker(&mut parse);
        let mut query = Select {
            result: list([expr(1)]),
            ..select(1)
        };
        walker.select_callback = None;
        assert_eq!(walk_select(&mut walker, Some(&mut query)), Continue);
        assert!(walker.context.events.is_empty());

        let mut scalar = expr(2);
        scalar.arguments = ExprArguments::Select(Box::new(query));
        walker.expr_callback = Some(expr_walk_noop);
        walker.select_callback = Some(select_walk_fail);
        walker.code = 1;
        assert_eq!(walk_expr_nn(&mut walker, &mut scalar), Abort);
        assert_eq!(walker.code, 0);
        assert!(walker.context.events.is_empty());
    }
}
