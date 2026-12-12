//! Public token entry points to the generated Lemon parser.

use super::part_01::{fallback, GrammarActions, Lookahead, ParseError, ParseStep, Parser};
use super::TokenKind;

/// Feed a token (or EOF) to the parser, including any pending reductions.
/// A syntax error ends parsing without error recovery.
pub fn sqlite3_parser<'sql, A: GrammarActions<'sql>>(
    parser: &mut Parser<'sql, A::Value>,
    lookahead: Lookahead<'sql>,
    actions: &mut A,
) -> Result<ParseStep, ParseError> {
    parser.step(lookahead, actions)
}

/// Return the fallback terminal, if the grammar has one for this token.
pub fn sqlite3_parser_fallback(kind: TokenKind) -> Option<TokenKind> {
    fallback(kind)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::part_01::{Minor, Reduction, StackEntry};
    use core::sqliteint::{ResultCode, Token};

    struct Actions;

    impl<'sql> GrammarActions<'sql> for Actions {
        type Value = ();

        fn reduce(
            &mut self,
            _: Reduction<'sql>,
            _: &mut [StackEntry<'sql, ()>],
        ) -> Result<Minor<'sql, ()>, ParseError> {
            Ok(Minor::Empty)
        }
    }

    #[test]
    fn parser_entry_accepts_eof_and_stops_on_first_syntax_error() {
        let eof = Lookahead {
            kind: None,
            token: Token {
                bytes: b"",
                offset: 0,
            },
        };
        let mut parser = Parser::default();
        let semi = Lookahead {
            kind: Some(TokenKind::Semi),
            ..eof
        };
        assert_eq!(
            sqlite3_parser(&mut parser, semi, &mut Actions).unwrap(),
            ParseStep::Shifted
        );
        assert_eq!(
            sqlite3_parser(&mut parser, eof, &mut Actions).unwrap(),
            ParseStep::Accepted
        );

        let mut parser = Parser::default();
        let from = Lookahead {
            kind: Some(TokenKind::From),
            token: Token {
                bytes: b"frOM",
                offset: 4,
            },
        };
        let error = sqlite3_parser(&mut parser, from, &mut Actions).unwrap_err();
        assert_eq!(error.span, Some(4..8));
        assert_eq!(error.error.message_bytes(), b"near \"frOM\": syntax error");
        assert_eq!(
            sqlite3_parser(&mut parser, eof, &mut Actions)
                .unwrap_err()
                .error
                .code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn fallback_does_not_conflate_window_disambiguation_or_join_keywords() {
        use TokenKind::*;
        assert_eq!(sqlite3_parser_fallback(After), Some(Id));
        assert_eq!(sqlite3_parser_fallback(CtimeKw), Some(Id));
        for kind in [
            Id, JoinKw, String, Select, Window, Filter, Over, QNumber, Illegal,
        ] {
            assert_eq!(sqlite3_parser_fallback(kind), None, "{kind:?}");
        }
    }
}
