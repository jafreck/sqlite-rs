use std::ops::Range;

use core::malloc::ConnectionMemory;
use core::sqliteint::{
    DbError, DbId, DbResult, Index, Parse, ParseMode, ParseTail, ResultCode, SchemaFlags,
    SchemaLoadState, StatementId, Table,
};
use core::sqlitelimit::SQLITE_MAX_VDBE_OP;
use core::util::fault_sim;
use syntax::parse::part_01::{
    GrammarActions, Minor, ParseError, ParserTrace, Reduction, ReductionDiagnostic, StackEntry,
};
use syntax::parse::TokenKind;
use syntax::tokenize::{
    sqlite3_get_token, sqlite3_run_parser, ParseOptions, ParseOutput, StatementStatus,
};
use vm::vdbeaux::part_01::PreparedCode;
use vm::vdbeint::ExplainMode;

use crate::actions::CompilerActions;
use crate::spine::CompileState;
use crate::{CompileContext, CompileHost};

/// The first statement's compile outcome and the input left for the caller.
pub struct CompileOutput<'sql> {
    pub tail: &'sql [u8],
    pub first_error_span: Option<Range<usize>>,
    pub result: Result<CompileStatement, ParseError>,
}

pub enum CompileStatement {
    Empty,
    /// A stored schema statement completed without a VM program.
    SchemaOnly,
    Program(PreparedCode),
}

pub struct CompileOptions<'a> {
    pub parser: ParseOptions<'a>,
    pub opcode_limit: usize,
    /// The retained statement, supplied together with its current or requested mode.
    pub reprepare: Option<StatementId>,
    /// Required with `reprepare`; takes precedence over the saved SQL prefix.
    pub reprepare_mode: Option<ReprepareMode>,
    pub keep_statement_journal: bool,
    pub trigger_query_plan: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReprepareMode {
    Normal,
    Explain(ExplainMode),
}

impl Default for CompileOptions<'_> {
    fn default() -> Self {
        Self {
            parser: ParseOptions::default(),
            opcode_limit: SQLITE_MAX_VDBE_OP as usize,
            reprepare: None,
            reprepare_mode: None,
            keep_statement_journal: false,
            trigger_query_plan: false,
        }
    }
}

/// Prepare the first SQL statement using the compiler's native semantic reductions.
pub fn prepare_first<'sql>(
    sql: &'sql [u8],
    host: &mut dyn CompileHost,
    options: CompileOptions<'_>,
) -> CompileOutput<'sql> {
    compile_first(sql, host, options, &mut CompilerActions::default())
}

/// Parse the first `CREATE TABLE` for a virtual-table module without installing
/// schema objects or generating VM code. Only the parser options apply.
///
/// The returned table is an ordinary, transient descriptor. Its primary-key
/// index, if any, is returned separately with a statement-local table ID;
/// the caller must rebind the index before installing it.
pub fn parse_vtab_declaration(
    sql: &[u8],
    host: &mut dyn CompileHost,
    options: CompileOptions<'_>,
) -> DbResult<(Table, Option<Index>)> {
    let mut prefix = sql;
    for expected in [TokenKind::Create, TokenKind::Table] {
        loop {
            let (kind, len) = sqlite3_get_token(prefix);
            prefix = &prefix[len..];
            match kind {
                TokenKind::Space | TokenKind::Comment => {}
                _ if kind == expected => break,
                _ => return Err(DbError::new(ResultCode::ERROR, "syntax error")),
            }
        }
    }

    let mut parse = Parse {
        prep_flags: options.parser.prep_flags,
        query_loop_estimate: 1,
        disable_triggers: true,
        ..Parse::default()
    };
    let result = (|| {
        let mut state = CompileState::new(host, &mut parse, 0);
        let mut context = CompileContext::new(
            &mut state,
            ParseOptions {
                nested: false,
                ..options.parser
            },
            ParseTail {
                mode: ParseMode::DeclareVtab,
                ..ParseTail::default()
            },
            0,
        );
        run_reductions(sql, &mut context, &mut CompilerActions::default())
            .result
            .map_err(|error| error.error)?;
        context.validate_planning_catalog()?;
        let tail = context.into_tail();
        state.check_error()?;
        let table = tail.new_table.ok_or_else(|| {
            DbError::new(
                ResultCode::ERROR,
                "expected a virtual-table column declaration",
            )
        })?;
        Ok((table, tail.new_index))
    })();
    for cleanup in parse.cleanup.drain(..).rev() {
        cleanup.run();
    }
    result
}

/// Semantic reduction backend. Lowering state lives in the context, and values
/// on each Lemon stack may borrow only that parser invocation's SQL.
pub trait CompileActions {
    type Value<'sql>;

    fn reduce<'sql>(
        &mut self,
        context: &mut CompileContext<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        rhs: &mut [StackEntry<'sql, Self::Value<'sql>>],
    ) -> Result<Minor<'sql, Self::Value<'sql>>, ParseError>;

    fn trace(&mut self, _event: ParserTrace) {}

    fn fault(&mut self, probe: i32) -> ResultCode {
        fault_sim(probe)
    }
}

/// Compile only the first statement. The backend emits the statement epilogue
/// during the outer FINISH_STATEMENT reduction; only this entry packages it.
pub fn compile_first<'sql>(
    sql: &'sql [u8],
    host: &mut dyn CompileHost,
    mut options: CompileOptions<'_>,
    actions: &mut impl CompileActions,
) -> CompileOutput<'sql> {
    if options.reprepare.is_some() != options.reprepare_mode.is_some() {
        return CompileOutput {
            tail: sql,
            first_error_span: None,
            result: Err(DbError::new(
                ResultCode::MISUSE,
                "reprepare requires both a retained statement and an EXPLAIN mode",
            )
            .into()),
        };
    }
    let schema_loading = host.connection().schema_load.busy != SchemaLoadState::Idle;
    options.parser.schema_reparse |= schema_loading;
    options.parser.nested = false;
    let mut parse = Parse {
        prep_flags: options.parser.prep_flags,
        ..Parse::default()
    };
    let mut state = CompileState::new(host, &mut parse, options.opcode_limit);
    let mut context = CompileContext::new(
        &mut state,
        options.parser,
        ParseTail {
            reprepare: options.reprepare,
            ..ParseTail::default()
        },
        0,
    );
    if let Some(mode) = options.reprepare_mode {
        let explain = match mode {
            ReprepareMode::Normal => 0,
            ReprepareMode::Explain(ExplainMode::Bytecode) => 1,
            ReprepareMode::Explain(ExplainMode::QueryPlan { include_triggers }) => {
                options.trigger_query_plan = include_triggers;
                2
            }
        };
        context.override_explain(explain);
    }
    let parsed = run_reductions(sql, &mut context, actions);
    let parsed_result = parsed.result.map_err(|mut error| {
        if !matches!(
            error.error.code,
            ResultCode::NOMEM | ResultCode::IOERR_NOMEM
        ) {
            match context.edit_parse(|parse, host| {
                if parse.check_schema && host.connection().schema_load.busy == SchemaLoadState::Idle
                {
                    schema_cookies_changed(host)
                } else {
                    Ok(false)
                }
            }) {
                Ok(true) => error.error.code = ResultCode::SCHEMA,
                Ok(false) => {}
                Err(probe_error) => error.error = probe_error,
            }
        }
        error
    });
    let tail = context.into_tail();
    let result = match (state, tail, parsed_result) {
        (mut state, _, Ok(StatementStatus::Empty)) => state
            .check_error()
            .map(|()| CompileStatement::Empty)
            .map_err(ParseError::from),
        (state, tail, Ok(StatementStatus::Statement)) => state
            .finish(
                &sql[parsed.consumed],
                tail,
                schema_loading,
                options.keep_statement_journal,
                options.trigger_query_plan,
            )
            .map(|code| code.map_or(CompileStatement::SchemaOnly, CompileStatement::Program))
            .map_err(ParseError::from),
        (_, _, Err(error)) => Err(error),
    };
    for cleanup in parse.cleanup.drain(..).rev() {
        cleanup.run();
    }
    CompileOutput {
        tail: parsed.tail,
        first_error_span: parsed.first_error_span,
        result,
    }
}

fn schema_cookies_changed(host: &mut dyn CompileHost) -> DbResult<bool> {
    let mut stale = false;
    for slot in 0..host.connection().databases.len() {
        let db = u8::try_from(slot)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "invalid schema-cookie database slot"))?;
        let open = host
            .connection()
            .databases
            .get(slot)
            .is_some_and(|db| db.btree.is_some());
        if !open {
            continue;
        }
        let (expected, loaded) = {
            let schema = host.schema(db)?.schema;
            (schema.cookie, schema.flags.contains(SchemaFlags::LOADED))
        };
        match host.probe_schema_cookie(db, expected) {
            Ok(current) => stale |= loaded && !current,
            Err(mut error) if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) => {
                error.code = ResultCode::NOMEM;
                return Err(error);
            }
            // SQLite stops validation if the read transaction cannot be opened,
            // keeping the prepare diagnostic (or a mismatch already observed).
            Err(_) => break,
        }
    }
    Ok(stale)
}

pub(crate) fn run_reductions<'sql>(
    sql: &'sql [u8],
    context: &mut CompileContext<'_, 'sql, '_>,
    actions: &mut impl CompileActions,
) -> ParseOutput<'sql> {
    context.tail().sql_tail = sql;
    let options = context.options;
    let parsed = sqlite3_run_parser(sql, options, &mut ReductionAdapter { context, actions });
    context.tail().last_token = parsed.last_token;
    context.tail().sql_tail = parsed.tail;
    parsed
}

struct ReductionAdapter<'a, 'scope, 'sql, 'draft, A> {
    context: &'a mut CompileContext<'scope, 'sql, 'draft>,
    actions: &'a mut A,
}

impl<'sql, A: CompileActions> GrammarActions<'sql> for ReductionAdapter<'_, '_, 'sql, '_, A> {
    type Value = A::Value<'sql>;

    fn reduce(
        &mut self,
        reduction: Reduction<'sql>,
        rhs: &mut [StackEntry<'sql, Self::Value>],
    ) -> Result<Minor<'sql, Self::Value>, ParseError> {
        self.context.tail().last_token = Some(reduction.lookahead.token);
        self.actions.reduce(self.context, reduction, rhs)
    }

    fn take_reduction_diagnostic(&mut self) -> Option<ReductionDiagnostic<'sql>> {
        self.context.diagnostic.take()
    }

    fn trace(&mut self, event: ParserTrace) {
        self.actions.trace(event);
    }

    fn fault(&mut self, probe: i32) -> ResultCode {
        self.actions.fault(probe)
    }

    fn connection_memory(&self) -> Option<&ConnectionMemory> {
        self.context.connection_memory()
    }
}
