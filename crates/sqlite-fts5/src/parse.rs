//! Lemon's FTS5 MATCH automaton with owned Rust semantic values.

use crate::expr::matching::{Fts5ExprLexToken, Fts5ExprLexer, Fts5ExprTokenKind};
use crate::expr::phrases::{
    invert_colset, parse_colset, Fts5ExprNearset, Fts5ExprOperator, Fts5ExprPhrase, Fts5ParseNode,
    QueryTokenizer,
};
use crate::spine::{Fts5Config, Fts5Tokenizer};
use crate::types::Fts5Colset;
use core::sqliteint::{DbError, DbResult, ResultCode};

const STACK_DEPTH: usize = 100;
const MAX_SHIFT: u8 = 34;
const MIN_SHIFT_REDUCE: u8 = 52;
const MAX_SHIFT_REDUCE: u8 = 79;
const ERROR: u8 = 80;
const ACCEPT: u8 = 81;
const MIN_REDUCE: u8 = 83;
const MAX_REDUCE: u8 = 110;

const ACTION: [u8; 105] = [
    81, 20, 96, 6, 28, 99, 98, 26, 26, 18, 96, 6, 28, 17, 98, 56, 26, 19, 96, 6, 28, 14, 98, 14,
    26, 31, 92, 96, 6, 28, 108, 98, 25, 26, 21, 96, 6, 28, 78, 98, 58, 26, 29, 96, 6, 28, 107, 98,
    22, 26, 24, 16, 12, 11, 1, 13, 13, 24, 16, 23, 11, 33, 34, 13, 97, 8, 27, 32, 98, 7, 26, 3, 4,
    5, 3, 4, 5, 3, 83, 4, 5, 3, 63, 5, 3, 62, 12, 2, 86, 13, 9, 30, 10, 10, 54, 57, 75, 78, 78, 53,
    57, 15, 82, 82, 71,
];
const LOOKAHEAD: [u8; ACTION.len()] = [
    16, 17, 18, 19, 20, 22, 22, 24, 24, 17, 18, 19, 20, 7, 22, 9, 24, 17, 18, 19, 20, 9, 22, 9, 24,
    13, 17, 18, 19, 20, 26, 22, 24, 24, 17, 18, 19, 20, 15, 22, 9, 24, 17, 18, 19, 20, 26, 22, 21,
    24, 6, 7, 9, 9, 10, 12, 12, 6, 7, 21, 9, 24, 25, 12, 18, 5, 20, 14, 22, 5, 24, 3, 1, 2, 3, 1,
    2, 3, 0, 1, 2, 3, 11, 2, 3, 11, 9, 10, 5, 12, 23, 24, 10, 10, 8, 9, 9, 15, 15, 8, 9, 9, 27, 27,
    11,
];
const SHIFT_OFFSET: [u8; MAX_SHIFT as usize + 1] = [
    44, 44, 44, 44, 44, 44, 51, 77, 43, 12, 14, 83, 82, 14, 23, 23, 31, 31, 71, 74, 78, 81, 86, 91,
    6, 53, 53, 60, 64, 68, 53, 87, 92, 53, 93,
];
const REDUCE_OFFSET: [i8; 18] = [
    -16, -8, 0, 9, 17, 25, 46, -17, -17, 37, 67, 4, 4, 8, 4, 20, 27, 38,
];
const DEFAULT: [u8; SHIFT_OFFSET.len()] = [
    80, 80, 80, 80, 80, 80, 95, 80, 80, 105, 80, 110, 110, 80, 110, 110, 80, 80, 80, 80, 80, 91,
    80, 80, 80, 101, 100, 80, 80, 90, 103, 80, 80, 104, 80,
];

// (LHS symbol, RHS length), in the same order as the semantic actions.
const RULES: [(u8, usize); (MAX_REDUCE - MIN_REDUCE + 1) as usize] = [
    (16, 1), // input ::= expr
    (20, 4), // colset ::= MINUS LCP colsetlist RCP
    (20, 3), // colset ::= LCP colsetlist RCP
    (20, 1), // colset ::= STRING
    (20, 2), // colset ::= MINUS STRING
    (21, 2), // colsetlist ::= colsetlist STRING
    (21, 1), // colsetlist ::= STRING
    (17, 3), // expr ::= expr AND expr
    (17, 3), // expr ::= expr OR expr
    (17, 3), // expr ::= expr NOT expr
    (17, 5), // expr ::= colset COLON LP expr RP
    (17, 3), // expr ::= LP expr RP
    (17, 1), // expr ::= exprlist
    (19, 1), // exprlist ::= cnearset
    (19, 2), // exprlist ::= exprlist cnearset
    (18, 1), // cnearset ::= nearset
    (18, 3), // cnearset ::= colset COLON nearset
    (22, 1), // nearset ::= phrase
    (22, 2), // nearset ::= CARET phrase
    (22, 5), // nearset ::= STRING LP nearphrases neardist_opt RP
    (23, 1), // nearphrases ::= phrase
    (23, 2), // nearphrases ::= nearphrases phrase
    (25, 0), // neardist_opt ::=
    (25, 2), // neardist_opt ::= COMMA STRING
    (24, 4), // phrase ::= phrase PLUS STRING star_opt
    (24, 2), // phrase ::= STRING star_opt
    (26, 1), // star_opt ::= STAR
    (26, 0), // star_opt ::=
];

fn terminal(kind: Fts5ExprTokenKind) -> u8 {
    use Fts5ExprTokenKind::*;
    match kind {
        Eof => 0,
        Or => 1,
        And => 2,
        Not => 3,
        // 4 (FTS5_TERM) is an expression-node tag, not a lexer token.
        Colon => 5,
        Minus => 6,
        LeftBrace => 7,
        RightBrace => 8,
        String => 9,
        LeftParen => 10,
        RightParen => 11,
        Caret => 12,
        Comma => 13,
        Plus => 14,
        Star => 15,
    }
}

fn shift_action(state: u8, lookahead: u8) -> u8 {
    if state > MAX_SHIFT {
        return state; // Pending reduction or accept.
    }
    let state = usize::from(state);
    let index = usize::from(SHIFT_OFFSET[state]) + usize::from(lookahead);
    if LOOKAHEAD.get(index) == Some(&lookahead) {
        ACTION[index]
    } else {
        DEFAULT[state] // This grammar has no token fallback or wildcard.
    }
}

fn reduce_action(state: u8, lhs: u8) -> u8 {
    let index = i16::from(REDUCE_OFFSET[usize::from(state)]) + i16::from(lhs);
    let index = usize::try_from(index).expect("valid FTS5 reduce offset");
    debug_assert_eq!(LOOKAHEAD[index], lhs);
    ACTION[index]
}

fn syntax_error(token: &[u8]) -> DbError {
    const PREFIX: &[u8] = b"fts5: syntax error near \"";
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(token.len().saturating_add(PREFIX.len() + 1)) {
        return error.into();
    }
    message.extend_from_slice(PREFIX);
    message.extend_from_slice(token);
    message.push(b'"');
    DbError::from_bytes(ResultCode::ERROR, message)
}

enum Value<'a> {
    Empty,
    Token(&'a [u8]),
    Prefix(bool),
    Distance(&'a [u8]),
    Columns(Fts5Colset),
    Phrase(Fts5ExprPhrase),
    Near(Fts5ExprNearset),
    Node(Fts5ParseNode),
}

struct ParseContext<'a, 'tokenize> {
    config: &'a Fts5Config,
    phrase_to_and: bool,
    tokenize: &'a mut QueryTokenizer<'tokenize>,
    locale: Option<&'a [u8]>,
}

impl ParseContext<'_, '_> {
    fn term(
        &mut self,
        append: Option<Fts5ExprPhrase>,
        token: &[u8],
        prefix: bool,
    ) -> DbResult<Fts5ExprPhrase> {
        Fts5ExprPhrase::parse_term_with(
            append,
            token,
            prefix,
            self.config.token_data,
            self.locale,
            self.tokenize,
        )
    }

    fn columns(&self, mut set: Fts5Colset, token: &[u8]) -> DbResult<Fts5Colset> {
        parse_colset(self.config, &mut set, token)?;
        Ok(set)
    }

    fn leaf(&self, near: Fts5ExprNearset) -> DbResult<Fts5ParseNode> {
        Fts5ParseNode::near(near, self.config.detail, self.phrase_to_and)
    }

    fn reduce<'a>(&mut self, rule: u8, rhs: [Value<'a>; 5]) -> DbResult<Value<'a>> {
        use Value::*;
        Ok(match (rule, rhs) {
            (0 | 12 | 13, [value @ Node(_), ..]) => value,
            (1, [_, _, Columns(set), ..]) => Columns(invert_colset(self.config, set)?),
            (2, [_, set @ Columns(_), ..]) => set,
            (3 | 6, [Token(name), ..]) => Columns(self.columns(Fts5Colset::default(), name)?),
            (4, [_, Token(name), ..]) => Columns(invert_colset(
                self.config,
                self.columns(Fts5Colset::default(), name)?,
            )?),
            (5, [Columns(set), Token(name), ..]) => Columns(self.columns(set, name)?),
            (rule @ 7..=9, [Node(left), _, Node(right), ..]) => {
                let op = match rule {
                    7 => Fts5ExprOperator::And,
                    8 => Fts5ExprOperator::Or,
                    _ => Fts5ExprOperator::Not,
                };
                Node(
                    Fts5ParseNode::boolean(op, Some(left), Some(right))?
                        .expect("binary FTS5 expression"),
                )
            }
            (10, [Columns(set), _, _, Node(mut node), _]) => {
                node.set_colset(&set, self.config.detail)?;
                Node(node)
            }
            (11, [_, node @ Node(_), ..]) => node,
            (14, [Node(left), Node(right), ..]) => Node(Fts5ParseNode::implicit_and(left, right)?),
            (15, [Near(near), ..]) => Node(self.leaf(near)?),
            (16, [Columns(set), _, Near(near), ..]) => {
                let mut node = self.leaf(near)?;
                node.set_colset(&set, self.config.detail)?;
                Node(node)
            }
            (17 | 20, [Phrase(phrase), ..]) => Near(Fts5ExprNearset::new(phrase)?),
            (18, [_, Phrase(mut phrase), ..]) => {
                phrase.set_caret();
                Near(Fts5ExprNearset::new(phrase)?)
            }
            (19, [Token(name), _, Near(mut near), Distance(distance), _]) => {
                Fts5ExprNearset::parse_near(name)?;
                near.set_distance(distance)?;
                Near(near)
            }
            (21, [Near(mut near), Phrase(phrase), ..]) => {
                near.push_phrase(phrase)?;
                Near(near)
            }
            (22, _) => Distance(b""),
            (23, [_, Token(distance), ..]) => Distance(distance),
            (24, [Phrase(phrase), _, Token(text), Prefix(prefix), ..]) => {
                Phrase(self.term(Some(phrase), text, prefix)?)
            }
            (25, [Token(text), Prefix(prefix), ..]) => Phrase(self.term(None, text, prefix)?),
            (26, _) => Prefix(true),
            (27, _) => Prefix(false),
            _ => unreachable!("invalid FTS5 reduction for rule {rule}"),
        })
    }
}

struct StackEntry<'a> {
    state: u8,
    value: Value<'a>,
}

struct Parser<'a> {
    stack: Vec<StackEntry<'a>>,
}

impl<'a> Parser<'a> {
    fn new() -> DbResult<Self> {
        let mut stack = Vec::new();
        stack.try_reserve_exact(STACK_DEPTH)?;
        stack.push(StackEntry {
            state: 0,
            value: Value::Empty,
        });
        Ok(Self { stack })
    }

    fn check_space(&self, lexer_error: &mut Option<DbError>) -> DbResult<()> {
        if self.stack.len() == STACK_DEPTH {
            Err(lexer_error
                .take()
                .unwrap_or_else(|| DbError::new(ResultCode::ERROR, "fts5: parser stack overflow")))
        } else {
            Ok(())
        }
    }

    fn feed(
        &mut self,
        token: DbResult<Fts5ExprLexToken<'a>>,
        context: &mut ParseContext<'_, '_>,
    ) -> DbResult<Option<Fts5ParseNode>> {
        let (token, mut lexer_error) = match token {
            Ok(token) => (token, None),
            Err(error) => (
                Fts5ExprLexToken {
                    kind: Fts5ExprTokenKind::Eof,
                    text: b"",
                },
                Some(error),
            ),
        };
        let lookahead = terminal(token.kind);
        loop {
            let state = self.stack.last().expect("initial FTS5 state").state;
            match shift_action(state, lookahead) {
                action @ MIN_REDUCE..=MAX_REDUCE => {
                    let rule = action - MIN_REDUCE;
                    let (lhs, len) = RULES[usize::from(rule)];
                    if len == 0 {
                        self.check_space(&mut lexer_error)?;
                    }
                    let start = self.stack.len() - len;
                    let args = {
                        let mut rhs = self.stack.drain(start..);
                        std::array::from_fn(|_| {
                            rhs.next().map_or(Value::Empty, |entry| entry.value)
                        })
                    };
                    // ParseTerm can replace the parser's result code after a lexer
                    // error. Tokenizer loading may separately set a table diagnostic.
                    let value = match &mut lexer_error {
                        None => context.reduce(rule, args)?,
                        Some(error) if matches!(rule, 24..=27) => {
                            match context.reduce(rule, args) {
                                Ok(value) => value,
                                Err(term_error) => {
                                    error.code = term_error.code;
                                    Value::Empty
                                }
                            }
                        }
                        Some(_) => Value::Empty,
                    };
                    let state = reduce_action(self.stack[start - 1].state, lhs);
                    self.stack.push(StackEntry { state, value });
                }
                action @ (0..=MAX_SHIFT | MIN_SHIFT_REDUCE..=MAX_SHIFT_REDUCE) => {
                    self.check_space(&mut lexer_error)?;
                    let state = if action > MAX_SHIFT {
                        action - MIN_SHIFT_REDUCE + MIN_REDUCE
                    } else {
                        action
                    };
                    self.stack.push(StackEntry {
                        state,
                        value: Value::Token(token.text),
                    });
                    return lexer_error.map_or(Ok(None), Err);
                }
                ACCEPT => {
                    debug_assert_eq!(token.kind, Fts5ExprTokenKind::Eof);
                    debug_assert_eq!(self.stack.len(), 2);
                    if let Some(error) = lexer_error {
                        return Err(error);
                    }
                    let Value::Node(root) = self.stack.pop().expect("accepted FTS5 input").value
                    else {
                        unreachable!("accepted FTS5 input is an expression");
                    };
                    return Ok(Some(root));
                }
                ERROR => return Err(lexer_error.unwrap_or_else(|| syntax_error(token.text))),
                action => unreachable!("invalid FTS5 parser action {action}"),
            }
        }
    }
}

/// Drive the MATCH grammar with the table's tokenizer and the current query's
/// byte-oriented locale. Expression finalization and implicit column filtering
/// are performed by the caller in `expr::matching`.
pub fn parse_match(
    lexer: Fts5ExprLexer<'_>,
    config: &Fts5Config,
    phrase_to_and: bool,
    tokenizer: &dyn Fts5Tokenizer,
    locale: Option<&[u8]>,
) -> DbResult<Fts5ParseNode> {
    parse_match_with(lexer, config, phrase_to_and, locale, &mut |input, emit| {
        tokenizer.tokenize(input, emit)
    })
}

pub(crate) fn parse_match_with(
    lexer: Fts5ExprLexer<'_>,
    config: &Fts5Config,
    phrase_to_and: bool,
    locale: Option<&[u8]>,
    tokenize: &mut QueryTokenizer<'_>,
) -> DbResult<Fts5ParseNode> {
    let mut parser = Parser::new()?;
    let mut context = ParseContext {
        config,
        phrase_to_and,
        tokenize,
        locale,
    };
    for token in lexer {
        if let Some(root) = parser.feed(token, &mut context)? {
            return Ok(root);
        }
    }
    Err(syntax_error(b""))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::matching::sqlite3_fts5_expr_new;
    use crate::expr::phrases::{Fts5Expr, Fts5ExprAccess, Fts5ExprNode, Fts5ExprNodeId};
    use crate::spine::{
        Fts5Column, Fts5Detail, Fts5Token, Fts5TokenCallback, Fts5TokenizeInput, Fts5TokenizeMode,
    };
    use crate::types::FTS5_DEFAULT_NEARDIST;
    use std::{cell::RefCell, ops::ControlFlow};

    #[derive(Default)]
    struct Tokenizer {
        calls: RefCell<Vec<(Vec<u8>, Fts5TokenizeMode)>>,
        expected_locale: Option<&'static [u8]>,
    }

    impl Fts5Tokenizer for Tokenizer {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(input.locale, self.expected_locale);
            self.calls
                .borrow_mut()
                .push((input.text.to_vec(), input.mode));
            if input.text == b"broken" {
                return Err(DbError::new(ResultCode::IOERR, "tokenizer failed"));
            }
            let mut start = 0;
            for word in input.text.split(|byte| byte.is_ascii_whitespace()) {
                let end = start + word.len();
                if !word.is_empty()
                    && emit(Fts5Token {
                        text: word,
                        start,
                        end,
                        flags: 0,
                    })?
                    .is_break()
                {
                    return Ok(ControlFlow::Break(()));
                }
                start = end + 1;
            }
            Ok(ControlFlow::Continue(()))
        }
    }

    fn config() -> Fts5Config {
        let mut config = Fts5Config::new(b"main".to_vec(), b"docs".to_vec());
        config.columns = [b"head".as_slice(), b"title", b"body"]
            .map(|name| Fts5Column {
                name: name.to_vec(),
                unindexed: false,
            })
            .into();
        config
    }

    fn compile(config: &Fts5Config, input: &[u8]) -> DbResult<Fts5Expr> {
        sqlite3_fts5_expr_new(config, false, None, input, |lexer, config, rewrite| {
            parse_match(lexer, config, rewrite, &Tokenizer::default(), None)
        })
    }

    fn children(
        expr: &Fts5Expr,
        id: Fts5ExprNodeId,
        operator: Fts5ExprOperator,
    ) -> &[Fts5ExprNodeId] {
        match expr.node(id) {
            Fts5ExprNode::Boolean { op, children } if *op == operator => children,
            node => panic!("expected {operator:?}, got {node:?}"),
        }
    }

    #[test]
    fn precedence_and_left_associative_not() {
        use Fts5ExprOperator::{And, Not, Or};

        let expr = compile(&config(), b"a OR b AND c NOT d NOT e f").unwrap();
        let or = children(&expr, expr.root(), Or);
        let and = children(&expr, or[1], And);
        let not = children(&expr, and[1], Not);
        let inner_not = children(&expr, not[0], Not);
        let implicit = children(&expr, not[1], And);
        for (phrase, id) in [
            or[0],
            and[0],
            inner_not[0],
            inner_not[1],
            implicit[0],
            implicit[1],
        ]
        .into_iter()
        .enumerate()
        {
            assert!(matches!(
                expr.node(id),
                Fts5ExprNode::Near { access: Fts5ExprAccess::Term, phrases, .. }
                    if *phrases == (phrase..phrase + 1)
            ));
            assert_eq!(
                expr.phrase(phrase).terms[0].token.query(),
                &[b'a' + phrase as u8]
            );
        }
        assert_eq!(expr.phrase_count(), 6);
    }

    #[test]
    fn column_filters_near_caret_and_concatenated_prefixes() {
        let config = config();
        let locale = Some(b"en\0\xff".as_slice());
        let tokenizer = Tokenizer {
            expected_locale: locale,
            ..Tokenizer::default()
        };
        let input = b"-{\"HEAD\" title title}:(body:^\"one two\"+thr* OR NEAR(four+five \"six\", 21474836470))";
        let expr = sqlite3_fts5_expr_new(&config, false, None, input, |lexer, config, rewrite| {
            parse_match(lexer, config, rewrite, &tokenizer, locale)
        })
        .unwrap();
        let arms = children(&expr, expr.root(), Fts5ExprOperator::Or);
        for (&arm, expected_phrases, expected_distance) in
            [(&arms[0], 0..1, 0), (&arms[1], 1..3, 214_748_364)]
        {
            assert!(matches!(
                expr.node(arm),
                Fts5ExprNode::Near {
                    access: Fts5ExprAccess::String,
                    phrases,
                    distance,
                    columns: Some(set),
                } if *phrases == expected_phrases && *distance == expected_distance && set.columns == [2]
            ));
        }
        let terms = &expr.phrase(0).terms;
        assert!(terms[0].first && !terms[0].prefix);
        assert!(!terms[1].first && !terms[1].prefix);
        assert!(!terms[2].first && terms[2].prefix);
        let calls = tokenizer.calls.borrow();
        assert_eq!(
            calls
                .iter()
                .map(|(text, mode)| (text.as_slice(), *mode))
                .collect::<Vec<_>>(),
            [
                (b"one two".as_slice(), Fts5TokenizeMode::Query),
                (b"thr", Fts5TokenizeMode::QueryPrefix),
                (b"four", Fts5TokenizeMode::Query),
                (b"five", Fts5TokenizeMode::Query),
                (b"six", Fts5TokenizeMode::Query),
            ],
        );
        let expr = compile(&config, b"-head:NEAR(\"\" a b \"\")").unwrap();
        assert!(matches!(
            expr.node(expr.root()),
            Fts5ExprNode::Near { phrases, distance: FTS5_DEFAULT_NEARDIST, columns: Some(set), .. }
                if *phrases == (0..2) && set.columns == [1, 2]
        ));
    }

    #[test]
    fn reports_raw_lookahead_and_semantic_errors() {
        let config = config();
        for (query, message) in [
            (b"".as_slice(), b"fts5: syntax error near \"\"".as_slice()),
            (b"a AND", b"fts5: syntax error near \"\""),
            (b"(a) \xff", b"fts5: syntax error near \"\xff\""),
            (b"a (b)", b"fts5: syntax error near \"a\""),
            (b"{title,body}:x", b"fts5: syntax error near \",\""),
            (b"a OR \"unclosed", b"unterminated string"),
            (b"near(a, x)", b"fts5: syntax error near \"near\""),
            (b"NEAR(a, \"2\")", b"expected integer, got \"\"2\"\""),
            (b"-\"unknown\":a", b"no such column: unknown"),
        ] {
            let error = compile(&config, query).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR, "{query:?}");
            assert_eq!(error.message_bytes(), message, "{query:?}");
        }
    }

    #[test]
    fn tokenizer_error_precedes_later_grammar_and_lexer_errors() {
        let error = compile(&config(), b"near(broken) @").unwrap_err();
        assert_eq!(error.code, ResultCode::IOERR);
        assert_eq!(error.message_bytes(), b"tokenizer failed");
    }

    #[test]
    fn lexer_error_still_reduces_pending_terms_at_eof() {
        use Fts5TokenizeMode::{Query, QueryPrefix};

        let config = config();
        for (input, code, message, expected_calls) in [
            (
                b"broken @".as_slice(),
                ResultCode::IOERR,
                b"fts5: syntax error near \"@\"".as_slice(),
                &[(b"broken".as_slice(), Query)][..],
            ),
            (
                b"ok+broken* \"unclosed",
                ResultCode::IOERR,
                b"unterminated string",
                &[(b"ok".as_slice(), Query), (b"broken", QueryPrefix)],
            ),
            (
                b"ok @",
                ResultCode::ERROR,
                b"fts5: syntax error near \"@\"",
                &[(b"ok".as_slice(), Query)],
            ),
        ] {
            let tokenizer = Tokenizer::default();
            let error =
                sqlite3_fts5_expr_new(&config, false, None, input, |lexer, config, rewrite| {
                    parse_match(lexer, config, rewrite, &tokenizer, None)
                })
                .unwrap_err();
            assert_eq!(error.code, code, "{input:?}");
            assert_eq!(error.message_bytes(), message, "{input:?}");
            let calls = tokenizer.calls.borrow();
            assert_eq!(
                calls
                    .iter()
                    .map(|(text, mode)| (text.as_slice(), *mode))
                    .collect::<Vec<_>>(),
                expected_calls,
                "{input:?}",
            );
        }
    }

    #[test]
    fn stack_limit_applies_to_shifts_and_empty_reductions() {
        let config = config();
        let nested = |depth| {
            let mut input = vec![b'('; depth];
            input.push(b'a');
            input.resize(2 * depth + 1, b')');
            input
        };
        assert_eq!(compile(&config, &nested(97)).unwrap().phrase_count(), 1);
        for depth in [98, 99] {
            let error = compile(&config, &nested(depth)).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), b"fts5: parser stack overflow");
        }
    }

    #[test]
    fn detail_restrictions_and_phrase_rewrite() {
        let mut config = config();
        config.detail = Fts5Detail::Columns;
        for (query, message) in [
            (
                b"^a".as_slice(),
                b"fts5: phrase queries are not supported (detail!=full)".as_slice(),
            ),
            (
                b"NEAR(a b)",
                b"fts5: NEAR queries are not supported (detail!=full)",
            ),
        ] {
            assert_eq!(
                compile(&config, query).unwrap_err().message_bytes(),
                message
            );
        }
        let expr =
            sqlite3_fts5_expr_new(&config, true, None, b"\"a b\"", |lexer, config, rewrite| {
                parse_match(lexer, config, rewrite, &Tokenizer::default(), None)
            })
            .unwrap();
        assert_eq!(children(&expr, expr.root(), Fts5ExprOperator::And).len(), 2);

        config.detail = Fts5Detail::None;
        assert_eq!(
            compile(&config, b"head:(a OR b)")
                .unwrap_err()
                .message_bytes(),
            b"fts5: column queries are not supported (detail=none)",
        );
    }
}
