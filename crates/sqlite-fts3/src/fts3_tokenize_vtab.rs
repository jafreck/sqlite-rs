use crate::fts3_tokenizer::{
    c_string, copy_bytes, dequote_argument, unknown_tokenizer, ConfiguredTokenizer, Fts3Registry,
    TokenizerCursor, TokenizerCursorLease, TokenizerInput, TokenizerRegistry,
};
use core::sqliteint::{DbError, DbResult, Encoding, FunctionValue, ResultCode, Value};
use std::collections::TryReserveError;
use std::sync::Arc;

pub const FTS3_TOK_SCHEMA: &[u8] = b"CREATE TABLE x(input, token, start, end, position)";

const SQLITE_INDEX_CONSTRAINT_EQ: u8 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenizeConstraint {
    pub column: i32,
    pub op: u8,
    pub usable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TokenizePlan {
    pub idx_num: i32,
    /// Index into the planner's constraints. If present, pass it as argv[0] and omit its recheck.
    pub input_constraint: Option<usize>,
    /// `None` leaves the planner's default estimate unchanged.
    pub estimated_cost: Option<f64>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum TokenizeConnectError {
    /// No constructor-supplied message; the host applies its table-name fallback.
    Status(ResultCode),
    Diagnostic(DbError),
}

impl TokenizeConnectError {
    fn status(error: DbError) -> Self {
        Self::Status(error.code)
    }
}

impl From<TryReserveError> for TokenizeConnectError {
    fn from(_: TryReserveError) -> Self {
        Self::Status(ResultCode::NOMEM)
    }
}

#[derive(Clone)]
pub struct Fts3TokenizeModule {
    tokenizers: Arc<TokenizerRegistry>,
}

impl Fts3TokenizeModule {
    pub const NAME: &'static [u8] = b"fts3tokenize";
    pub const VERSION: i32 = 0;

    pub fn new(tokenizers: Arc<TokenizerRegistry>) -> Self {
        Self { tokenizers }
    }

    /// xCreate and xConnect share this implementation. The host passes only
    /// module arguments, not SQLite's leading module/database/table names.
    pub fn connect(
        &self,
        declare: impl FnOnce(&[u8]) -> DbResult<()>,
        arguments: &[&[u8]],
    ) -> Result<Fts3tokTable, TokenizeConnectError> {
        declare(FTS3_TOK_SCHEMA).map_err(TokenizeConnectError::status)?;
        let mut dequoted = Vec::new();
        dequoted.try_reserve_exact(arguments.len())?;
        for argument in arguments {
            dequoted.push(dequote_argument(argument).map_err(TokenizeConnectError::status)?);
        }
        let (name, args) = dequoted
            .split_first()
            .map_or((b"simple".as_slice(), &[][..]), |(name, rest)| {
                (name.as_slice(), rest)
            });
        let Some(module) = self
            .tokenizers
            .find(name)
            .map_err(TokenizeConnectError::status)?
        else {
            return Err(match unknown_tokenizer(Some(name)) {
                Ok(error) => TokenizeConnectError::Diagnostic(error),
                // The status is SQLITE_ERROR even if formatting pzErr fails.
                Err(error) if error.code == ResultCode::NOMEM => {
                    TokenizeConnectError::Status(ResultCode::ERROR)
                }
                Err(error) => TokenizeConnectError::status(error),
            });
        };
        let mut refs = Vec::new();
        refs.try_reserve_exact(args.len())?;
        refs.extend(args.iter().map(Vec::as_slice));
        Ok(Fts3tokTable {
            tokenizer: ConfiguredTokenizer::create(module, &refs)
                .map_err(TokenizeConnectError::status)?,
        })
    }

    pub fn best_index(constraints: &[TokenizeConstraint]) -> TokenizePlan {
        let input_constraint = constraints.iter().position(|constraint| {
            constraint.usable
                && constraint.column == 0
                && constraint.op == SQLITE_INDEX_CONSTRAINT_EQ
        });
        TokenizePlan {
            idx_num: i32::from(input_constraint.is_some()),
            input_constraint,
            estimated_cost: input_constraint.map(|_| 1.0),
        }
    }
}

pub fn fts3_init_tok(
    registry: &mut impl Fts3Registry,
    tokenizers: Arc<TokenizerRegistry>,
) -> DbResult<()> {
    registry.register_tokenize_module(Fts3TokenizeModule::new(tokenizers))
}

pub struct Fts3tokTable {
    tokenizer: ConfiguredTokenizer,
}

impl Fts3tokTable {
    pub fn open(&self) -> Fts3tokCursor {
        Fts3tokCursor {
            cursor: None,
            input: None,
            row: TokenRow::default(),
            tokenizer: self.tokenizer.clone(),
        }
    }

    pub fn disconnect(self) {
        drop(self);
    }
}

#[derive(Default)]
struct TokenRow {
    text: Vec<u8>,
    start: i32,
    end: i32,
    position: i32,
    rowid: i64,
}

pub struct Fts3tokCursor {
    cursor: Option<TokenizerCursorLease>,
    input: Option<Arc<Vec<u8>>>,
    row: TokenRow,
    tokenizer: ConfiguredTokenizer,
}

impl Fts3tokCursor {
    fn reset(&mut self) {
        self.cursor = None;
        self.input = None;
        self.row = TokenRow::default();
    }

    pub fn close(mut self) {
        self.reset();
    }

    pub fn filter(&mut self, idx_num: i32, args: &[FunctionValue<'_>]) -> DbResult<()> {
        self.reset();
        if idx_num != 1 {
            return Err(DbError::new(ResultCode::ERROR, "SQL logic error"));
        }
        let [value] = args else {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid fts3tokenize filter arguments",
            ));
        };
        let mut value = value.copy_cell()?;
        let input = Arc::new(copy_bytes(
            value.value_text(Encoding::Utf8)?.unwrap_or_default(),
        )?);
        let cursor = self
            .tokenizer
            .open(TokenizerInput::from_shared(Arc::clone(&input))?)?;
        self.input = Some(input);
        self.cursor = Some(cursor);
        self.advance()
    }

    pub fn advance(&mut self) -> DbResult<()> {
        let Some(cursor) = &mut self.cursor else {
            return Ok(());
        };
        self.row.rowid += 1;
        let result = cursor.next().and_then(|token| {
            let Some(token) = token else { return Ok(false) };
            self.row.text.clear();
            self.row.text.try_reserve_exact(token.text.len())?;
            self.row.text.extend_from_slice(token.text);
            self.row.start = token.start;
            self.row.end = token.end;
            self.row.position = token.position;
            Ok(true)
        });
        match result {
            Ok(true) => Ok(()),
            Ok(false) => {
                self.reset();
                Ok(())
            }
            Err(error) => {
                self.reset();
                Err(error)
            }
        }
    }

    pub fn eof(&self) -> bool {
        self.cursor.is_none()
    }

    pub fn column(&self, column: usize) -> DbResult<Value> {
        let input = self.input.as_deref().ok_or_else(|| {
            DbError::new(ResultCode::MISUSE, "fts3tokenize cursor has no current row")
        })?;
        let text = |bytes| {
            Ok(Value::Text {
                bytes: copy_bytes(bytes)?,
                encoding: Encoding::Utf8,
            })
        };
        match column {
            0 => text(c_string(input)),
            1 => text(&self.row.text),
            2 => Ok(Value::Integer(i64::from(self.row.start))),
            3 => Ok(Value::Integer(i64::from(self.row.end))),
            4 => Ok(Value::Integer(i64::from(self.row.position))),
            _ => Err(DbError::new(
                ResultCode::RANGE,
                "invalid fts3tokenize column",
            )),
        }
    }

    pub fn rowid(&self) -> i64 {
        self.row.rowid
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_tokenizer::{Token, Tokenizer, TokenizerInstance, TokenizerModule};
    use core::vdbemem::{Mem, ValueSettings};

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    #[test]
    fn constructor_distinguishes_callback_status_from_unknown_tokenizer_diagnostic() {
        let module = Fts3TokenizeModule::new(Arc::new(
            TokenizerRegistry::with_simple_and_porter().unwrap(),
        ));
        assert!(matches!(
            module.connect(|_| Ok(()), &[b"simple", b"unused", b"'\xff'"]),
            Err(TokenizeConnectError::Status(ResultCode::ERROR))
        ));
        assert!(matches!(
            module.connect(|_| Ok(()), &[b"'missing'"]),
            Err(TokenizeConnectError::Diagnostic(error))
                if error.code == ResultCode::ERROR
                    && error.message_bytes() == b"unknown tokenizer: missing"
        ));
    }

    #[test]
    fn plans_only_first_usable_input_equality_and_requires_it_at_filter() {
        let eq = TokenizeConstraint {
            column: 0,
            op: SQLITE_INDEX_CONSTRAINT_EQ,
            usable: true,
        };
        let constraints = [
            TokenizeConstraint {
                usable: false,
                ..eq
            },
            TokenizeConstraint { column: 1, ..eq },
            TokenizeConstraint { op: 4, ..eq },
            eq,
            eq,
        ];
        let unfiltered = Fts3TokenizeModule::best_index(&constraints[..3]);
        assert_eq!(
            unfiltered,
            TokenizePlan {
                idx_num: 0,
                input_constraint: None,
                estimated_cost: None,
            }
        );
        assert_eq!(
            Fts3TokenizeModule::best_index(&constraints),
            TokenizePlan {
                idx_num: 1,
                input_constraint: Some(3),
                estimated_cost: Some(1.0),
            }
        );
        let module = Fts3TokenizeModule::new(Arc::new(
            TokenizerRegistry::with_simple_and_porter().unwrap(),
        ));
        let table = module
            .connect(
                |schema| {
                    assert_eq!(schema, FTS3_TOK_SCHEMA);
                    Ok(())
                },
                &[],
            )
            .unwrap();
        let mut cursor = table.open();
        assert_eq!(
            cursor.filter(unfiltered.idx_num, &[]).unwrap_err().code,
            ResultCode::ERROR
        );
        assert!(cursor.eof());
    }

    #[test]
    fn cursor_columns_preserve_token_bytes_and_refilter_resets_rows() {
        let module = Fts3TokenizeModule::new(Arc::new(
            TokenizerRegistry::with_simple_and_porter().unwrap(),
        ));
        let table = module
            .connect(|_| Ok(()), &[b"'simple'", b"unused", b"';'"])
            .unwrap();
        let input = Mem::from_value(text(b"A\0B;C"), ValueSettings::default());
        let mut cursor = table.open();
        cursor.filter(1, &[input.callback_value()]).unwrap();
        assert_eq!(cursor.rowid(), 1);
        assert_eq!(cursor.column(0).unwrap(), text(b"A"));
        assert_eq!(cursor.column(1).unwrap(), text(b"a\0b"));
        assert_eq!(cursor.column(2).unwrap(), Value::Integer(0));
        assert_eq!(cursor.column(3).unwrap(), Value::Integer(3));
        cursor.advance().unwrap();
        assert_eq!(cursor.rowid(), 2);
        assert_eq!(cursor.column(1).unwrap(), text(b"c"));
        assert_eq!(cursor.column(2).unwrap(), Value::Integer(4));
        assert_eq!(cursor.column(4).unwrap(), Value::Integer(1));
        cursor.advance().unwrap();
        assert!(cursor.eof());

        cursor.filter(1, &[input.callback_value()]).unwrap();
        assert_eq!(cursor.rowid(), 1);
        let null = Mem::from_value(Value::Null, ValueSettings::default());
        cursor.filter(1, &[null.callback_value()]).unwrap();
        assert!(cursor.eof());
    }

    #[test]
    fn next_error_closes_and_resets_the_cursor() {
        struct FailingModule;
        impl TokenizerModule for FailingModule {
            fn create(&self, _: &[&[u8]]) -> DbResult<TokenizerInstance> {
                Ok(Box::new(Self))
            }
        }
        impl Tokenizer for FailingModule {
            fn open(&self, _: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
                Ok(Box::new(Self))
            }
        }
        impl TokenizerCursor for FailingModule {
            fn next(&mut self) -> DbResult<Option<Token<'_>>> {
                Err(DbError::new(ResultCode::IOERR, "tokenizer failed"))
            }
        }
        let registry = Arc::new(TokenizerRegistry::default());
        registry
            .replace(b"fail", Some(Arc::new(FailingModule)))
            .unwrap();
        let table = Fts3TokenizeModule::new(registry)
            .connect(|_| Ok(()), &[b"fail"])
            .unwrap();
        let mut cursor = table.open();
        let input = Mem::from_value(Value::Integer(123), ValueSettings::default());
        assert_eq!(
            cursor
                .filter(1, &[input.callback_value()])
                .unwrap_err()
                .code,
            ResultCode::IOERR
        );
        assert!(cursor.eof());
        assert_eq!(cursor.rowid(), 0);
    }
}
