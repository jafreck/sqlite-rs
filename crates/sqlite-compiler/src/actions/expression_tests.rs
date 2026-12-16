use core::sqliteint::{Parse, ParseTail};
use syntax::tokenize::ParseOptions;

use super::*;
use crate::delete::tests::Host;
use crate::dispatch::{prepare_first, run_reductions, CompileOptions};
use crate::dispatch_tests::virtual_constraint_ops;
use crate::spine::CompileState;

#[derive(Default)]
struct CaptureSelect {
    actions: CompilerActions,
    select: Option<Box<Select>>,
}

impl CompileActions for CaptureSelect {
    type Value<'sql> = Value<'sql>;

    fn reduce<'sql>(
        &mut self,
        ctx: &mut Context<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [Entry<'sql>],
    ) -> Output<'sql> {
        match reduction.rule.number() {
            84 => {
                self.select = Some(take!(rhs, 0, Select));
                Ok(Minor::Empty)
            }
            2 => Ok(Minor::Empty),
            _ => self.actions.reduce(ctx, reduction, rhs),
        }
    }
}

fn select<'sql>(
    sql: &'sql [u8],
    depth: i32,
    mode: ParseMode,
) -> Result<(Select, ParseTail<'sql>), ParseError> {
    let mut host = Host::new();
    host.limits[EXPR_DEPTH_LIMIT] = depth;
    let mut parse = Parse::default();
    let mut state = CompileState::new(&mut host, &mut parse, usize::MAX);
    let mut context = Context::new(
        &mut state,
        ParseOptions::default(),
        ParseTail {
            mode,
            ..ParseTail::default()
        },
        0,
    );
    let mut capture = CaptureSelect::default();
    let result = run_reductions(sql, &mut context, &mut capture);
    let tail = context.into_tail();
    drop(state);
    for cleanup in parse.cleanup.drain(..).rev() {
        cleanup.run();
    }
    result.result?;
    Ok((*capture.select.expect("expected a SELECT"), tail))
}

pub(crate) fn parse_result_expr(sql: &[u8]) -> Expr {
    let (mut select, _) = select(sql, 1000, ParseMode::Normal).unwrap();
    assert_eq!(select.result.0.len(), 1);
    select.result.0.pop().unwrap().expr
}

#[test]
fn parenthesized_from_term_keeps_arguments_in_the_join_scope() {
    let (select, _) = select(
        b"SELECT j.value FROM t LEFT JOIN (json_each(t.doc)) AS j ON j.key = 0 \
          JOIN (main.lookup INDEXED BY lookup_key) AS l;",
        1000,
        ParseMode::Normal,
    )
    .unwrap();
    let [_, function, lookup] = select.source.0.as_slice() else {
        panic!("expected three sources in the same scope");
    };
    assert_eq!(function.name.as_deref(), Some(&b"json_each"[..]));
    assert_eq!(function.alias.as_deref(), Some(&b"j"[..]));
    assert!(function.join.contains(JoinType::LEFT));
    assert!(matches!(function.on_or_using, OnOrUsing::On(_)));
    let SourceArguments::TableFunction(args) = &function.arguments else {
        panic!("expected the original table-function arguments");
    };
    assert_eq!(args.0[0].expr.op, ExprOp::Token(TK_DOT));
    assert!(matches!(&lookup.binding, SourceBinding::Database(db) if db.as_ref() == b"main"));
    assert!(matches!(
        &lookup.arguments,
        SourceArguments::IndexedBy { name, .. } if name.as_ref() == b"lookup_key"
    ));
}

#[test]
fn false_and_discards_names_but_retains_functions_and_rename_tokens() {
    let sql = b"SELECT 0 AND missing_column;";
    assert!(
        prepare_first(sql, &mut Host::new(), CompileOptions::default())
            .result
            .is_ok()
    );
    let (renamed, tail) = select(sql, 1000, ParseMode::Rename).unwrap();
    assert_eq!(renamed.result.0[0].expr.op, ExprOp::Token(TK_AND));
    assert!(tail
        .rename_tokens
        .lookup(RenameTarget::Expression(ExprId(13)))
        .is_some());

    assert_eq!(
        parse_result_expr(b"SELECT 0 AND missing_function();").op,
        ExprOp::Token(TK_AND)
    );
}

#[test]
fn empty_in_keeps_functions_but_unmaps_discarded_names() {
    for (sql, op, value) in [
        (&b"SELECT sum(x) IN () FROM t;"[..], TK_AND, 0),
        (&b"SELECT sum(x) NOT IN () FROM t;"[..], TK_OR, 1),
        (
            &b"SELECT CASE missing_function() WHEN 0 THEN 1 END IN ();"[..],
            TK_AND,
            0,
        ),
    ] {
        let expr = parse_result_expr(sql);
        assert_eq!(expr.op, ExprOp::Token(op));
        assert!(matches!(expr.left.unwrap().literal, ExprLiteral::Integer(n) if n == value));
        assert!(expr.right.unwrap().flags.contains(ExprFlags::HAS_FUNC));
    }
    let (select, tail) = select(
        b"SELECT discarded NOT IN (), kept;",
        1000,
        ParseMode::Rename,
    )
    .unwrap();
    let folded = &select.result.0[0].expr;
    assert!(matches!(folded.literal, ExprLiteral::Integer(1)));
    assert_eq!(folded.op2, 1);
    assert_eq!(
        tail.rename_tokens
            .lookup(RenameTarget::Expression(ExprId(7))),
        None
    );
    assert_eq!(
        tail.rename_tokens
            .lookup(RenameTarget::Expression(ExprId(28)))
            .unwrap()
            .bytes,
        b"kept"
    );
}

#[test]
fn singleton_not_in_wraps_equality_with_a_unary_plus_rhs() {
    let negation = parse_result_expr(b"SELECT x NOT IN (1);");
    assert_eq!(negation.op, ExprOp::Token(TK_NOT));
    let equality = negation.left.unwrap();
    assert_eq!(equality.op, ExprOp::Token(TK_EQ));
    assert!(matches!(
        equality.left.unwrap().literal,
        ExprLiteral::Token(name) if name.as_ref() == b"x"
    ));
    let plus = equality.right.unwrap();
    assert_eq!(plus.op, ExprOp::Token(TK_UPLUS));
    assert!(matches!(plus.left.unwrap().literal, ExprLiteral::Integer(1)));
}

#[test]
fn singleton_not_in_counts_the_negation_towards_the_depth_limit() {
    let sql = b"SELECT 2 NOT IN (1);";
    assert!(select(b"SELECT 2 IN (1);", 3, ParseMode::Normal).is_ok());
    let Err(error) = select(sql, 3, ParseMode::Normal) else {
        panic!("NOT IN accepted an expression exceeding the depth limit");
    };
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"Expression tree is too large (maximum depth 3)"
    );
    assert!(select(sql, 4, ParseMode::Normal).is_ok());
}

#[test]
fn singleton_not_in_does_not_offer_an_inequality_constraint_to_best_index() {
    const SQLITE_INDEX_CONSTRAINT_NE: u8 = 68;
    assert!(virtual_constraint_ops(b"SELECT value FROM v WHERE value != 1;")
        .contains(&SQLITE_INDEX_CONSTRAINT_NE));
    assert!(virtual_constraint_ops(b"SELECT value FROM v WHERE value NOT IN (1);").is_empty());
}

#[test]
fn depth_limits_apply_at_the_reference_reduction() {
    let cast = b"SELECT CAST(1 AS TEXT);";
    let (parsed, _) = select(cast, 1, ParseMode::Normal).unwrap();
    assert_eq!(parsed.result.0[0].expr.height, 2);

    let vector = b"SELECT (1 + 2, 3) = (3, 3);";
    assert!(select(vector, 2, ParseMode::Normal).is_ok());
    assert!(select(vector, 1, ParseMode::Normal).is_err());

    let raise = b"SELECT RAISE(FAIL, 'message');";
    assert!(select(raise, 2, ParseMode::Normal).is_ok());
    let Err(error) = select(raise, 1, ParseMode::Normal) else {
        panic!("RAISE accepted a message exceeding the depth limit");
    };
    assert_eq!(
        error.error.message_bytes(),
        b"Expression tree is too large (maximum depth 1)"
    );
}

#[test]
fn case_operand_propagates_its_explicit_collation_to_the_comparison() {
    let comparison =
        parse_result_expr(b"SELECT (CASE 'A' COLLATE NOCASE WHEN 'a' THEN 'A' END) = 'a';");
    assert!(comparison.flags.contains(ExprFlags::COLLATE));
    let case = comparison.left.unwrap();
    assert!(case.flags.contains(ExprFlags::COLLATE));
    assert!(matches!(
        case.left.unwrap().literal,
        ExprLiteral::Token(name) if name.as_ref() == b"NOCASE"
    ));
}

#[test]
fn later_window_definitions_inherit_and_validate_against_preceding_definitions() {
    let (select, _) = select(
        b"SELECT row_number() OVER w WINDOW base AS (ORDER BY x), w AS (base);",
        1000,
        ParseMode::Normal,
    )
    .unwrap();
    let inherited = &select.window_defs[1].order_by.0;
    assert_eq!(inherited.len(), 1);
    assert!(matches!(
        &inherited[0].expr.literal,
        ExprLiteral::Token(name) if name.as_ref() == b"x"
    ));
    assert!(select.window_defs[1].base.is_none());
}

#[test]
fn discarded_window_bound_unmaps_its_original_sources_and_aliases() {
    let sql = b"SELECT row_number() OVER (ROWS \
        (SELECT sum(x) OVER (PARTITION BY z) AS a, y AS b FROM p JOIN q USING (x)) \
        PRECEDING) FROM r;";
    let (_, tail) = select(sql, 1000, ParseMode::Rename).unwrap();
    let offset = |bytes: &[u8]| sql.windows(bytes.len()).position(|part| part == bytes).unwrap() as u32;
    for (name, item) in [(b"p ".as_slice(), 0), (b"q ", 1)] {
        assert!(tail.rename_tokens.lookup(RenameTarget::SourceName {
            list: SourceListId(offset(name)), item,
        }).is_none());
    }
    for (alias, item) in [(b"a,".as_slice(), 0), (b"b FROM", 1)] {
        assert!(tail.rename_tokens.lookup(RenameTarget::ExpressionListName {
            list: ExprListId(offset(alias)), item,
        }).is_none());
    }
    assert!(tail.rename_tokens.lookup(RenameTarget::Identifier {
        list: IdListId(offset(b"USING (x)") + b"USING (".len() as u32), item: 0,
    }).is_none());
    assert!(tail.rename_tokens.lookup(RenameTarget::Expression(ExprId(offset(b"z)")))).is_none());
    assert!(tail.rename_tokens.lookup(RenameTarget::SourceName {
        list: SourceListId(offset(b"r;")), item: 0,
    }).is_some());
}

#[test]
fn unused_later_window_definitions_cannot_override_the_base() {
    let Err(error) = select(
        b"SELECT 1 WINDOW base AS (ORDER BY 1), unused AS (base ORDER BY 2);",
        1000,
        ParseMode::Normal,
    ) else {
        panic!("an unused window illegally overrode its base");
    };
    assert_eq!(
        error.error.message_bytes(),
        b"cannot override ORDER BY clause of window: base"
    );
}

#[test]
fn window_references_match_raw_spellings_and_use_the_newest_definition() {
    for (sql, expected) in [
        (
            &b"SELECT row_number() OVER w WINDOW w AS (ORDER BY 1), w AS (ORDER BY 2);"[..],
            Ok(2),
        ),
        (
            &b"SELECT row_number() OVER \"W\" WINDOW \"w\" AS (\"b\"), \"b\" AS (ORDER BY 5);"[..],
            Ok(0),
        ),
        (
            &b"SELECT row_number() OVER \"W\" WINDOW \"b\" AS (ORDER BY 5), \"w\" AS (\"b\");"[..],
            Ok(5),
        ),
        (
            &b"SELECT row_number() OVER w WINDOW \"w\" AS ();"[..],
            Err(&b"no such window: w"[..]),
        ),
        (
            &b"SELECT row_number() OVER w WINDOW \"b\" AS (), w AS (b);"[..],
            Err(&b"no such window: b"[..]),
        ),
    ] {
        let order = (|| {
            let (mut query, _) =
                select(sql, 1000, ParseMode::Normal).map_err(|error| error.error)?;
            let ExprDetail::Window(window) = &mut query.result.0[0].expr.detail else {
                panic!("expected an OVER clause");
            };
            let mut registry = FuncDefHash::default();
            crate::window::window_functions(&mut registry)?;
            let function = registry.overloads(b"row_number").next().unwrap();
            crate::window::window_update(
                &mut CompilerActions::default(),
                &query.window_defs,
                window,
                FunctionId(1),
                function,
            )?;
            Ok::<_, DbError>(window.order_by.0.first().map_or(0, |item| {
                let ExprLiteral::Integer(value) = item.expr.literal else {
                    panic!("expected an integer ordering term");
                };
                value
            }))
        })();
        assert_eq!(
            order.as_ref().copied().map_err(DbError::message_bytes),
            expected
        );
    }
}

#[test]
fn quoted_numbers_are_classified_and_invalid_separators_point_to_the_token() {
    let (select, _) = select(b"SELECT 1_000, 0xA_F, 1_2e+1_0;", 1000, ParseMode::Normal).unwrap();
    let [decimal, hex, exponent] = select.result.0.as_slice() else {
        panic!("expected three numeric expressions");
    };
    assert_eq!(decimal.expr.op, ExprOp::Token(TK_INTEGER));
    assert!(matches!(decimal.expr.literal, ExprLiteral::Integer(1000)));
    assert_eq!(hex.expr.op, ExprOp::Token(TK_INTEGER));
    assert!(matches!(hex.expr.literal, ExprLiteral::Integer(175)));
    assert_eq!(exponent.expr.op, ExprOp::Token(TK_FLOAT));
    assert!(
        matches!(&exponent.expr.literal, ExprLiteral::Token(text) if text.as_ref() == b"12e+10")
    );
    for (sql, expected) in [
        (
            &b"SELECT 10e+2_;"[..],
            &b"unrecognized token: \"10e+2_\""[..],
        ),
        (
            &b"SELECT 1_0e+2_;"[..],
            &b"unrecognized token: \"10e+22_\""[..],
        ),
        (
            &b"SELECT 0xA__F;"[..],
            &b"unrecognized token: \"0xA__F\""[..],
        ),
    ] {
        let output = prepare_first(sql, &mut Host::new(), CompileOptions::default());
        let Err(error) = output.result else {
            panic!("accepted an invalid digit separator");
        };
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), expected);
        assert_eq!(error.span, None);
        assert_eq!(output.first_error_span, None);
    }
}
