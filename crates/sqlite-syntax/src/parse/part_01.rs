//! SQLite's Lemon automaton. The grammar's semantic actions are supplied by
//! the caller; syntax does not own compiler state or execute nested SQL.

use super::TokenKind;
use core::malloc::{ConnectionMemory, DbMemory};
use core::printf::{
    sqlite3_vmprintf_for_connection, PrintfArg, PrintfContext, SQLITE_PRINT_BUF_SIZE,
};
use core::sqliteint::{
    CompoundOp, DbError, DbResult, Expr, ExprFlags, ExprId, ExprLiteral, ExprOp, ExprOrigin,
    IdList, IdListId, IdListItem, Parse, ParseCleanup, ParseMode, Pc, Register, RenameTarget,
    ResultCode, Select, SelectFlags, Token, With, SQLITE_U64_DIGITS,
};
use core::sqlitelimit::{SQLITE_MAX_LENGTH, SQLITE_MAX_PARSER_DEPTH};
use core::util::{dequote, dequote_expr, fault_sim, int64_to_text};
use std::borrow::Cow;
use std::mem;
use std::ops::Range;

pub use core::sqliteint::FrameBound;

type Action = u16;
const INITIAL_DEPTH: usize = 50;
const LAST_SHIFT: Action = 599;
const FIRST_SHIFT_REDUCE: Action = 867;
const LAST_SHIFT_REDUCE: Action = 1278;
const ERROR: Action = 1279;
const ACCEPT: Action = 1280;
const FIRST_REDUCE: Action = 1282;
const WILDCARD: Symbol = Symbol(TokenKind::Any.code() as u16);
const TERMINALS: usize = 187;
const RULES_WITH_ACTION: u16 = 348;

/// A Lemon terminal or nonterminal. Symbol 0 is end of input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Symbol(u16);

impl Symbol {
    pub const EOF: Self = Self(0);

    pub const fn code(self) -> u16 {
        self.0
    }

    pub const fn terminal(self) -> Option<TokenKind> {
        if (self.0 as usize) < TERMINALS {
            TokenKind::from_code(self.0 as u8)
        } else {
            None
        }
    }
}

/// A stable reduction ID in this version of `generated/parse.c`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rule(u16);

impl Rule {
    /// `cmdx ::= cmd`: the compiler finishes a top-level statement here,
    /// before the lexer advances to the following statement.
    pub const FINISH_STATEMENT: Self = Self(2);
    pub const COUNT: usize = RULE_LHS.len();

    pub const fn from_number(number: u16) -> Option<Self> {
        if (number as usize) < Self::COUNT {
            Some(Self(number))
        } else {
            None
        }
    }

    pub const fn number(self) -> u16 {
        self.0
    }

    pub const fn lhs(self) -> Symbol {
        Symbol(RULE_LHS[self.0 as usize])
    }

    pub const fn rhs_len(self) -> usize {
        RULE_RHS_LEN[self.0 as usize] as usize
    }

    pub const fn has_source_action(self) -> bool {
        self.0 < RULES_WITH_ACTION
    }
}

/// The owned replacement for Lemon's minor-value union. `V` is the action
/// consumer's typed vocabulary; discarded values are destroyed by Rust.
#[derive(Debug, Default)]
pub enum Minor<'sql, V> {
    #[default]
    Empty,
    Token(Token<'sql>),
    Nonterminal(V),
}

#[derive(Debug)]
pub struct StackEntry<'sql, V> {
    state: Action,
    symbol: Symbol,
    minor: Minor<'sql, V>,
}

impl<'sql, V> StackEntry<'sql, V> {
    const EMPTY: Self = Self {
        state: 0,
        symbol: Symbol::EOF,
        minor: Minor::Empty,
    };

    /// This is the original major symbol even for keyword fallback or `ANY`.
    pub const fn symbol(&self) -> Symbol {
        self.symbol
    }

    pub const fn minor(&self) -> &Minor<'sql, V> {
        &self.minor
    }

    pub fn take_minor(&mut self) -> Minor<'sql, V> {
        mem::take(&mut self.minor)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Lookahead<'sql> {
    /// `None` is end of input, not a synthetic semicolon.
    pub kind: Option<TokenKind>,
    pub token: Token<'sql>,
}

impl Lookahead<'_> {
    fn symbol(self) -> Symbol {
        self.kind
            .map_or(Symbol::EOF, |kind| Symbol(u16::from(kind.code())))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reduction<'sql> {
    pub rule: Rule,
    pub lookahead: Lookahead<'sql>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseError {
    pub error: DbError,
    /// Byte range of the reported diagnostic, relative to the original SQL.
    pub span: Option<Range<usize>>,
}

/// An error recorded by a reduction without aborting Lemon's current token.
pub enum ReductionDiagnostic<'sql> {
    Syntax(Token<'sql>),
    Recorded(ParseError),
    Message {
        message: Cow<'sql, [u8]>,
        span: Option<Range<usize>>,
    },
}

pub(crate) struct ParseFailure {
    pub(crate) error: ParseError,
    pub(crate) first_error_span: Option<Range<usize>>,
    pub(crate) has_diagnostic: bool,
}

impl ParseFailure {
    fn new(error: ParseError, has_diagnostic: bool) -> Self {
        Self {
            first_error_span: error.span.clone(),
            error,
            has_diagnostic,
        }
    }

    pub(crate) fn finalized(error: ParseError) -> Self {
        let has_diagnostic = error.error.code != ResultCode::NOMEM;
        Self::new(error, has_diagnostic)
    }

    fn after(mut self, previous: Option<Self>) -> Self {
        // Keep the first location separately from SQLite's replacement diagnostic.
        if let Some(previous) = previous {
            self.first_error_span = previous.first_error_span;
        }
        self
    }
}

impl From<DbError> for ParseError {
    fn from(error: DbError) -> Self {
        Self { error, span: None }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShiftTarget {
    State(u16),
    PendingReduction(Rule),
    Accept,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParserTrace {
    Fallback {
        from: Symbol,
        to: Symbol,
    },
    Wildcard(Symbol),
    Reduce(Rule),
    Shift {
        symbol: Symbol,
        target: ShiftTarget,
        after_reduction: bool,
    },
    Grow {
        old: usize,
        new: usize,
    },
    Pop(Symbol),
    Overflow,
    SyntaxError,
    Accept,
}

/// Source-equivalent reduction boundary. The callback sees RHS values in
/// grammar order and may move them into its LHS value without cloning. Rules
/// with no external action are also reported so an AST builder can carry
/// values through them. Lexer policy, statement tails, and semantic errors
/// belong to the caller.
pub trait GrammarActions<'sql> {
    type Value;

    /// Return the LHS value even when recording a SQLite-style diagnostic.
    /// `Err` is reserved for finalized failures that abort the token step.
    fn reduce(
        &mut self,
        reduction: Reduction<'sql>,
        rhs: &mut [StackEntry<'sql, Self::Value>],
    ) -> Result<Minor<'sql, Self::Value>, ParseError>;

    /// Drain the diagnostic, if any, after a successful `reduce`. For
    /// `parserSyntaxError` (such as top-level `#NNN`), report `Syntax(token)`.
    fn take_reduction_diagnostic(&mut self) -> Option<ReductionDiagnostic<'sql>> {
        None
    }

    fn trace(&mut self, _event: ParserTrace) {}

    fn fault(&mut self, probe: i32) -> ResultCode {
        fault_sim(probe)
    }

    fn connection_memory(&self) -> Option<&ConnectionMemory> {
        None
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseStep {
    Shifted,
    Accepted,
}

/// A push parser for already classified tokens. The lexer skips trivia,
/// reports illegal tokens, and supplies the implicit semicolon at EOF.
pub struct Parser<'sql, V> {
    inline: [StackEntry<'sql, V>; INITIAL_DEPTH],
    inline_len: usize,
    heap: Vec<StackEntry<'sql, V>>,
    capacity: usize,
    depth_limit: i32,
    finished: bool,
}

impl<V> Default for Parser<'_, V> {
    fn default() -> Self {
        Self::new(SQLITE_MAX_PARSER_DEPTH)
    }
}

impl<'sql, V> Parser<'sql, V> {
    /// The runtime limit caps growth but does not reduce the initial 50 slots.
    pub fn new(depth_limit: i32) -> Self {
        Self {
            inline: [const { StackEntry::EMPTY }; INITIAL_DEPTH],
            inline_len: 1,
            heap: Vec::new(),
            capacity: INITIAL_DEPTH,
            depth_limit,
            finished: false,
        }
    }

    pub fn step(
        &mut self,
        lookahead: Lookahead<'sql>,
        actions: &mut impl GrammarActions<'sql, Value = V>,
    ) -> Result<ParseStep, ParseError> {
        self.step_with_diagnostics(lookahead, actions, SQLITE_MAX_LENGTH as u32)
            .map_err(|failure| failure.error)
    }

    pub(crate) fn step_with_diagnostics(
        &mut self,
        lookahead: Lookahead<'sql>,
        actions: &mut impl GrammarActions<'sql, Value = V>,
        maximum: u32,
    ) -> Result<ParseStep, ParseFailure> {
        if self.finished {
            return Err(ParseFailure::finalized(
                DbError::new(ResultCode::MISUSE, "parser has already finished").into(),
            ));
        }
        let mut diagnostic = None;
        let result = match self.advance(lookahead, actions, maximum, &mut diagnostic) {
            Ok(step) => diagnostic.map_or(Ok(step), Err),
            Err(failure) => Err(failure.after(diagnostic)),
        };
        self.finished = !matches!(result, Ok(ParseStep::Shifted));
        result
    }

    /// Release pending reductions and any grown stack without dropping the
    /// caller's parse context or the borrowed SQL.
    pub fn finalize(&mut self, actions: &mut impl GrammarActions<'sql, Value = V>) {
        self.clear(|symbol| trace(actions, ParserTrace::Pop(symbol)));
        self.heap = Vec::new();
        self.capacity = INITIAL_DEPTH;
        self.finished = true;
    }

    fn advance(
        &mut self,
        lookahead: Lookahead<'sql>,
        actions: &mut impl GrammarActions<'sql, Value = V>,
        maximum: u32,
        diagnostic: &mut Option<ParseFailure>,
    ) -> Result<ParseStep, ParseFailure> {
        let symbol = lookahead.symbol();
        loop {
            let state = self.stack()[self.len() - 1].state;
            match find_shift_action(state, symbol, |event| trace(actions, event)) {
                action if action >= FIRST_REDUCE => {
                    let rule = Rule(action - FIRST_REDUCE);
                    self.reduce(Reduction { rule, lookahead }, actions, maximum)?;
                    if let Some(report) = actions.take_reduction_diagnostic() {
                        let memory = actions.connection_memory();
                        let failure = match report {
                            ReductionDiagnostic::Syntax(token) => {
                                syntax_diagnostic(token, maximum, memory)
                            }
                            ReductionDiagnostic::Recorded(error) => ParseFailure::new(error, true),
                            ReductionDiagnostic::Message { message, span } => {
                                text_diagnostic(&message, span, maximum, memory)
                            }
                        };
                        *diagnostic = Some(failure.after(diagnostic.take()));
                    }
                }
                action @ (0..=LAST_SHIFT | FIRST_SHIFT_REDUCE..=LAST_SHIFT_REDUCE) => {
                    self.ensure_room(actions, maximum)?;
                    let state = if action <= LAST_SHIFT {
                        action
                    } else {
                        action + (FIRST_REDUCE - FIRST_SHIFT_REDUCE)
                    };
                    self.push(StackEntry {
                        state,
                        symbol,
                        minor: Minor::Token(lookahead.token),
                    });
                    trace_shift(actions, state, symbol, false);
                    return Ok(ParseStep::Shifted);
                }
                ACCEPT => {
                    self.pop();
                    debug_assert_eq!(self.len(), 1);
                    trace(actions, ParserTrace::Accept);
                    return Ok(ParseStep::Accepted);
                }
                ERROR => {
                    trace(actions, ParserTrace::SyntaxError);
                    return Err(syntax_diagnostic(
                        lookahead.token,
                        maximum,
                        actions.connection_memory(),
                    ));
                }
                _ => unreachable!("invalid terminal action in Lemon table"),
            }
        }
    }

    fn reduce(
        &mut self,
        reduction: Reduction<'sql>,
        actions: &mut impl GrammarActions<'sql, Value = V>,
        maximum: u32,
    ) -> Result<(), ParseFailure> {
        let rule = reduction.rule;
        let width = rule.rhs_len();
        trace(actions, ParserTrace::Reduce(rule));
        if width == 0 {
            self.ensure_room(actions, maximum)?;
        }
        let start = self.len() - width;
        let symbol = rule.lhs();
        let state = find_reduce_action(self.stack()[start - 1].state, symbol);
        let minor = actions
            .reduce(reduction, &mut self.stack_mut()[start..])
            .inspect_err(|error| {
                if error.error.code == ResultCode::NOMEM {
                    latch_oom(actions);
                }
            })
            .map_err(ParseFailure::finalized)?;
        while self.len() > start {
            self.pop();
        }
        self.push(StackEntry {
            state,
            symbol,
            minor,
        });
        trace_shift(actions, state, symbol, true);
        Ok(())
    }

    fn len(&self) -> usize {
        self.stack().len()
    }

    fn stack(&self) -> &[StackEntry<'sql, V>] {
        if self.heap.is_empty() {
            &self.inline[..self.inline_len]
        } else {
            &self.heap
        }
    }

    fn stack_mut(&mut self) -> &mut [StackEntry<'sql, V>] {
        if self.heap.is_empty() {
            &mut self.inline[..self.inline_len]
        } else {
            &mut self.heap
        }
    }

    fn push(&mut self, entry: StackEntry<'sql, V>) {
        debug_assert!(self.len() < self.capacity);
        if self.heap.is_empty() {
            self.inline[self.inline_len] = entry;
            self.inline_len += 1;
        } else {
            self.heap.push(entry);
        }
    }

    fn pop(&mut self) -> StackEntry<'sql, V> {
        debug_assert!(self.len() > 1);
        if self.heap.is_empty() {
            self.inline_len -= 1;
            mem::replace(&mut self.inline[self.inline_len], StackEntry::EMPTY)
        } else {
            self.heap.pop().expect("nonempty parser stack")
        }
    }

    fn clear(&mut self, mut on_pop: impl FnMut(Symbol)) {
        while self.len() > 1 {
            let entry = self.pop();
            on_pop(entry.symbol);
            drop(entry);
        }
    }

    fn ensure_room(
        &mut self,
        actions: &mut impl GrammarActions<'sql, Value = V>,
        maximum: u32,
    ) -> Result<(), ParseFailure> {
        if self.len() < self.capacity {
            return Ok(());
        }
        let old = self.capacity;
        let limit = self.depth_limit.max(0) as usize;
        let new = (old.saturating_mul(2).saturating_add(100)).min(limit);
        let code = if new <= old {
            ResultCode::ERROR
        } else if actions.fault(700) != ResultCode::OK
            || self.heap.try_reserve_exact(new - self.heap.len()).is_err()
        {
            latch_oom(actions);
            ResultCode::NOMEM
        } else {
            if self.heap.is_empty() {
                self.heap.extend(
                    self.inline[..self.inline_len]
                        .iter_mut()
                        .map(|entry| mem::replace(entry, StackEntry::EMPTY)),
                );
                self.inline_len = 1;
            }
            self.capacity = new;
            trace(actions, ParserTrace::Grow { old, new });
            return Ok(());
        };
        trace(actions, ParserTrace::Overflow);
        self.clear(|symbol| trace(actions, ParserTrace::Pop(symbol)));
        Err(if code == ResultCode::NOMEM {
            ParseFailure::finalized(DbError::new(code, "out of memory").into())
        } else {
            text_diagnostic(
                b"Recursion limit",
                None,
                maximum,
                actions.connection_memory(),
            )
        })
    }
}

impl<V> Drop for Parser<'_, V> {
    fn drop(&mut self) {
        self.clear(|_| ());
    }
}

fn latch_oom<'sql>(actions: &impl GrammarActions<'sql>) {
    if let Some(memory) = actions.connection_memory() {
        memory.oom_fault();
    }
}

fn trace<'sql>(actions: &mut impl GrammarActions<'sql>, event: ParserTrace) {
    if cfg!(debug_assertions) {
        actions.trace(event);
    }
}

fn trace_shift<'sql>(
    actions: &mut impl GrammarActions<'sql>,
    state: Action,
    symbol: Symbol,
    after_reduction: bool,
) {
    trace(
        actions,
        ParserTrace::Shift {
            symbol,
            target: match state {
                ACCEPT => ShiftTarget::Accept,
                FIRST_REDUCE.. => ShiftTarget::PendingReduction(Rule(state - FIRST_REDUCE)),
                _ => ShiftTarget::State(state),
            },
            after_reduction,
        },
    );
}

fn find_shift_action(
    state: Action,
    mut symbol: Symbol,
    mut trace: impl FnMut(ParserTrace),
) -> Action {
    if state > LAST_SHIFT {
        return state;
    }
    let offset = usize::from(SHIFT_OFFSET[usize::from(state)]);
    loop {
        let index = offset + usize::from(symbol.0);
        if LOOKAHEAD[index] == symbol.0 {
            return ACTION[index];
        }
        let id = FALLBACK[usize::from(symbol.0)];
        if id != 0 {
            let fallback = Symbol(id);
            trace(ParserTrace::Fallback {
                from: symbol,
                to: fallback,
            });
            symbol = fallback;
        } else {
            let index = offset + usize::from(WILDCARD.0);
            return if symbol != Symbol::EOF && LOOKAHEAD[index] == WILDCARD.0 {
                trace(ParserTrace::Wildcard(symbol));
                ACTION[index]
            } else {
                DEFAULT_ACTION[usize::from(state)]
            };
        }
    }
}

fn find_reduce_action(state: Action, symbol: Symbol) -> Action {
    let index = i32::from(REDUCE_OFFSET[usize::from(state)]) + i32::from(symbol.0);
    let index = usize::try_from(index).expect("negative Lemon goto index");
    debug_assert_eq!(LOOKAHEAD[index], symbol.0);
    let action = ACTION[index];
    debug_assert!(matches!(action, 0..=LAST_SHIFT | ACCEPT | FIRST_REDUCE..));
    action
}

/// Keyword fallback is context dependent; this only returns its candidate.
pub fn fallback(kind: TokenKind) -> Option<TokenKind> {
    Symbol(FALLBACK[usize::from(kind.code())]).terminal()
}

fn syntax_message(parts: &[&[u8]]) -> DbError {
    let Some(size) = parts
        .iter()
        .try_fold(0usize, |len, part| len.checked_add(part.len()))
    else {
        return DbError::new(ResultCode::NOMEM, "out of memory");
    };
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(size) {
        return error.into();
    }
    for part in parts {
        message.extend_from_slice(part);
    }
    DbError::from_bytes(ResultCode::ERROR, message)
}

/// A standalone syntax error. Reductions should report
/// `ReductionDiagnostic::Syntax` so the driver can bound the formatting.
pub fn parser_syntax_error(token: Token<'_>) -> ParseError {
    ParseError {
        error: syntax_message(&[b"near \"", token.bytes, b"\": syntax error"]),
        span: token_span(token),
    }
}

fn token_span(token: Token<'_>) -> Option<Range<usize>> {
    if token.bytes.is_empty() {
        return None;
    }
    token
        .offset
        .checked_add(token.bytes.len())
        .map(|end| token.offset..end)
}

fn syntax_diagnostic(
    token: Token<'_>,
    maximum: u32,
    memory: Option<&ConnectionMemory>,
) -> ParseFailure {
    match token.bytes.first() {
        Some(1..=u8::MAX) => {
            token_diagnostic(token, b"near \"", b"\": syntax error", maximum, memory)
        }
        _ => text_diagnostic(b"incomplete input", None, maximum, memory),
    }
}

pub(crate) fn token_diagnostic(
    token: Token<'_>,
    prefix: &[u8],
    suffix: &[u8],
    maximum: u32,
    memory: Option<&ConnectionMemory>,
) -> ParseFailure {
    format_diagnostic(
        token_span(token),
        maximum,
        memory,
        b"%s%T%s",
        &[
            PrintfArg::Text(Some(prefix)),
            PrintfArg::Token(Some(token)),
            PrintfArg::Text(Some(suffix)),
        ],
        &[prefix, token.bytes, suffix],
    )
}

fn text_diagnostic(
    message: &[u8],
    span: Option<Range<usize>>,
    maximum: u32,
    memory: Option<&ConnectionMemory>,
) -> ParseFailure {
    let message = message.split(|&byte| byte == 0).next().unwrap_or_default();
    format_diagnostic(
        span,
        maximum,
        memory,
        b"%s",
        &[PrintfArg::Text(Some(message))],
        &[message],
    )
}

fn format_diagnostic(
    span: Option<Range<usize>>,
    maximum: u32,
    memory: Option<&ConnectionMemory>,
    format: &[u8],
    args: &[PrintfArg<'_>],
    parts: &[&[u8]],
) -> ParseFailure {
    let formatted = if let Some(memory) = memory {
        sqlite3_vmprintf_for_connection(
            memory,
            maximum,
            format,
            args,
            &mut PrintfContext::default(),
        )
        .and_then(|text| copy_bytes(&text))
        .map(|bytes| DbError::from_bytes(ResultCode::ERROR, bytes))
    } else {
        let size = parts
            .iter()
            .fold(0usize, |len, part| len.saturating_add(part.len()));
        // The formatting buffer and allocation limit both include the terminator.
        if size >= SQLITE_PRINT_BUF_SIZE.max(maximum as usize) {
            Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"))
        } else {
            let error = syntax_message(parts);
            if error.code == ResultCode::ERROR {
                Ok(error)
            } else {
                Err(error)
            }
        }
    };
    let (error, has_diagnostic) = match formatted {
        Ok(error) => (error, true),
        // sqlite3ErrorMsg drops oversized text without changing the parse status.
        Err(error) if error.code == ResultCode::TOOBIG => {
            (DbError::new(ResultCode::ERROR, "SQL logic error"), false)
        }
        Err(error) => {
            if error.code == ResultCode::NOMEM {
                if let Some(memory) = memory {
                    memory.oom_fault();
                }
            }
            (error, false)
        }
    };
    ParseFailure::new(ParseError { error, span }, has_diagnostic)
}

#[derive(Debug)]
pub enum TriggerEvent {
    Delete,
    Insert,
    Update(Option<IdList>),
}

/// Masked foreign-key action from the `refarg` production.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ReferenceAction {
    pub value: u32,
    pub mask: u32,
}

impl ReferenceAction {
    pub const fn apply(self, previous: u32) -> u32 {
        (previous & !self.mask) | self.value
    }
}

/// Workspace valid only for CREATE/ALTER ADD reductions, separate from the
/// compiler's RETURNING state.
#[derive(Default)]
pub struct CreateState<'sql> {
    pub create_btree: Option<Pc>,
    pub rowid: Option<Register>,
    pub root: Option<Register>,
    pub constraint_name: Option<Token<'sql>>,
}

pub fn disable_lookaside<'sql>(
    parse: &mut Parse<'sql>,
    memory: &mut DbMemory,
) -> CreateState<'sql> {
    parse.disable_lookaside = parse.disable_lookaside.wrapping_add(1);
    memory.lookaside_disable();
    CreateState::default()
}

/// Iterate the owned chain in Lemon's order (rightmost term first), exposing
/// the same successor relationship as `pPrior->pNext` without a back pointer.
pub fn compound_terms(select: &Select) -> impl Iterator<Item = (&Select, Option<&Select>)> {
    std::iter::successors(Some((select, None)), |&(term, _)| {
        term.prior.as_deref().map(|prior| (prior, Some(term)))
    })
}

pub fn parser_double_link_select(select: &mut Select, limit: i32) -> DbResult<()> {
    if select.prior.is_none() {
        return Ok(());
    }
    let exempt = select
        .flags
        .intersects(SelectFlags::MULTI_VALUE.union(SelectFlags::VALUES));
    let mut term = select;
    let mut count = 1;
    let mut misplaced_clause = None;
    loop {
        term.flags.insert(SelectFlags::COMPOUND);
        let Some(prior) = term.prior.as_deref_mut() else {
            break;
        };
        count += 1;
        let clause = if !prior.order_by.0.is_empty() {
            Some("ORDER BY")
        } else if prior.limit.is_some() {
            Some("LIMIT")
        } else {
            None
        };
        if let Some(clause) = clause {
            let op = match term.compound_op {
                None | Some(CompoundOp::Union) => "UNION",
                Some(CompoundOp::UnionAll) => "UNION ALL",
                Some(CompoundOp::Intersect) => "INTERSECT",
                Some(CompoundOp::Except) => "EXCEPT",
            };
            misplaced_clause = Some((clause, op));
            break;
        }
        term = prior;
    }
    if !exempt && limit > 0 && count > limit as usize {
        return Err(DbError::new(
            ResultCode::ERROR,
            "too many terms in compound SELECT",
        ));
    }
    if let Some((clause, op)) = misplaced_clause {
        return Err(syntax_message(&[
            clause.as_bytes(),
            b" clause should come after ",
            op.as_bytes(),
            b" not before",
        ]));
    }
    Ok(())
}

pub fn attach_with_to_select(
    select: Option<&mut Select>,
    with: Option<With>,
    compound_limit: i32,
) -> DbResult<Option<&mut Select>> {
    let Some(select) = select else {
        return Ok(None);
    };
    select.with = with;
    parser_double_link_select(select, compound_limit)?;
    Ok(Some(select))
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

pub fn token_expr<'sql>(
    parse: &mut Parse<'sql>,
    op: TokenKind,
    token: Token<'sql>,
    identity: Option<ExprId>,
) -> DbResult<Expr> {
    let mut expr = Expr::new(ExprOp::Token(op.code()), ExprOrigin::Offset(token.offset));
    expr.flags.insert(ExprFlags::LEAF);
    expr.literal = ExprLiteral::Token(copy_bytes(token.bytes)?.into_boxed_slice());
    dequote_expr(&mut expr)?;
    if parse.tail.mode == ParseMode::Rename {
        let identity = identity.ok_or_else(|| {
            DbError::new(
                ResultCode::MISUSE,
                "rename expression has no stable identity",
            )
        })?;
        parse
            .tail
            .rename_tokens
            .map(RenameTarget::Expression(identity), token)?;
    }
    Ok(expr)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NullTest {
    IsNull,
    NotNull,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IsOperator {
    Is,
    IsNot,
}

fn defer_expr_delete(parse: &mut Parse<'_>, expr: Expr) -> DbResult<()> {
    if fault_sim(300) != ResultCode::OK {
        return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
    }
    parse.cleanup.try_reserve(1)?;
    parse.cleanup.push(ParseCleanup::new(move || drop(expr)));
    Ok(())
}

fn comparison_expr(op: TokenKind, left: Expr, right: Option<Expr>, limit: i32) -> DbResult<Expr> {
    let height = left
        .height
        .max(right.as_ref().map_or(0, |expr| expr.height));
    let Some(height) = height.checked_add(1).filter(|&height| height <= limit) else {
        let mut text = [0; SQLITE_U64_DIGITS + 1];
        let digits = int64_to_text(i64::from(limit), &mut text)?;
        return Err(syntax_message(&[
            b"Expression tree is too large (maximum depth ",
            &text[..digits],
            b")",
        ]));
    };
    let right_flags = right.as_ref().map_or(0, |expr| expr.flags.0);
    let mut expr = Expr::new(ExprOp::Token(op.code()), ExprOrigin::Offset(0));
    expr.aggregate_index = -1;
    expr.height = height;
    expr.flags = ExprFlags((left.flags.0 | right_flags) & ExprFlags::PROPAGATE.0);
    expr.left = Some(Box::new(left));
    expr.right = right.map(Box::new);
    Ok(expr)
}

pub fn p_expr_is_null(
    parse: &mut Parse<'_>,
    test: NullTest,
    left: Expr,
    expr_limit: i32,
) -> DbResult<Expr> {
    use super::{TK_BLOB, TK_FLOAT, TK_INTEGER, TK_STRING, TK_UMINUS, TK_UPLUS};
    let mut operand = &left;
    while matches!(operand.op, ExprOp::Token(TK_UPLUS | TK_UMINUS)) {
        operand = operand
            .left
            .as_deref()
            .expect("unary sign requires an operand");
    }
    let invert = test == NullTest::NotNull;
    if matches!(
        operand.op,
        ExprOp::Token(TK_INTEGER | TK_STRING | TK_FLOAT | TK_BLOB)
    ) {
        defer_expr_delete(parse, left)?;
        let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        expr.aggregate_index = -1;
        expr.op2 = 1;
        expr.literal = ExprLiteral::Integer(u32::from(invert));
        expr.flags = ExprFlags::INT_VALUE
            .union(ExprFlags::LEAF)
            .union(if invert {
                ExprFlags::IS_TRUE
            } else {
                ExprFlags::IS_FALSE
            });
        Ok(expr)
    } else {
        comparison_expr(
            if invert {
                TokenKind::NotNull
            } else {
                TokenKind::IsNull
            },
            left,
            None,
            expr_limit,
        )
    }
}

pub fn p_expr_is(
    parse: &mut Parse<'_>,
    op: IsOperator,
    left: Expr,
    right: Expr,
    expr_limit: i32,
) -> DbResult<Expr> {
    if right.op == ExprOp::Token(TokenKind::Null.code()) {
        defer_expr_delete(parse, right)?;
        let test = match op {
            IsOperator::Is => NullTest::IsNull,
            IsOperator::IsNot => NullTest::NotNull,
        };
        return p_expr_is_null(parse, test, left, expr_limit);
    }
    comparison_expr(
        match op {
            IsOperator::Is => TokenKind::Is,
            IsOperator::IsNot => TokenKind::IsNot,
        },
        left,
        Some(right),
        expr_limit,
    )
}

/// `eidlist` has no expressions. Legacy schema input accepts and discards
/// COLLATE and explicit sort direction rather than attaching them to a name.
pub fn parser_add_expr_id_list_term<'sql>(
    parse: &mut Parse<'sql>,
    list: &mut IdList,
    token: Token<'sql>,
    has_collate: bool,
    has_sort_order: bool,
    reading_schema: bool,
    identity: Option<IdListId>,
) -> DbResult<()> {
    list.0.try_reserve(1)?;
    let mut name = copy_bytes(token.bytes)?;
    dequote(&mut name)?;
    if parse.tail.mode == ParseMode::Rename {
        let list_id = identity.ok_or_else(|| {
            DbError::new(
                ResultCode::MISUSE,
                "rename identifier list has no stable identity",
            )
        })?;
        let item = u16::try_from(list.0.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "identifier list is too large"))?;
        parse.tail.rename_tokens.map(
            RenameTarget::Identifier {
                list: list_id,
                item,
            },
            token,
        )?;
    }
    list.0.push(IdListItem {
        name: name.into_boxed_slice(),
    });
    if (has_collate || has_sort_order) && !reading_schema {
        let bytes = token
            .bytes
            .split(|&byte| byte == 0)
            .next()
            .unwrap_or_default();
        return Err(syntax_message(&[
            b"syntax error after column name \"",
            bytes,
            b"\"",
        ]));
    }
    Ok(())
}

// Lemon tables transcribed from generated/parse.c. RHS lengths are unsigned.
// See tests/grammar-provenance.md for offline verification.

const ACTION: [Action; 2379] = [
    134, 131, 238, 290, 290, 1353, 593, 1332, 478, 1606, 593, 1315, 593, 7, 593, 1353, 590, 593,
    579, 424, 1566, 134, 131, 238, 1318, 541, 478, 477, 575, 84, 84, 1005, 303, 84, 84, 51, 51, 63,
    63, 1006, 84, 84, 498, 141, 142, 93, 442, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140,
    140, 140, 140, 424, 296, 296, 498, 296, 296, 567, 553, 296, 296, 1306, 574, 1358, 1358, 590,
    542, 579, 590, 574, 579, 548, 590, 1304, 579, 141, 142, 93, 576, 1254, 1254, 1085, 1088, 1075,
    1075, 139, 139, 140, 140, 140, 140, 399, 478, 395, 6, 138, 138, 138, 138, 137, 137, 136, 136,
    136, 135, 132, 463, 44, 342, 593, 305, 1127, 1280, 1, 1, 599, 2, 1284, 598, 1200, 1284, 1200,
    330, 424, 158, 330, 1613, 158, 390, 116, 308, 1366, 51, 51, 1366, 138, 138, 138, 138, 137, 137,
    136, 136, 136, 135, 132, 463, 141, 142, 93, 515, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139,
    140, 140, 140, 140, 1230, 329, 584, 296, 296, 212, 296, 296, 568, 568, 488, 143, 1072, 1072,
    1086, 1089, 590, 1195, 579, 590, 340, 579, 140, 140, 140, 140, 133, 392, 564, 536, 1195, 250,
    425, 1195, 250, 137, 137, 136, 136, 136, 135, 132, 463, 291, 138, 138, 138, 138, 137, 137, 136,
    136, 136, 135, 132, 463, 966, 1230, 1231, 1230, 412, 965, 467, 412, 424, 467, 489, 357, 1611,
    391, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 463, 134, 131, 238, 555, 1076,
    141, 142, 93, 593, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 1317, 134,
    131, 238, 424, 549, 1597, 1531, 333, 97, 83, 83, 140, 140, 140, 140, 138, 138, 138, 138, 137,
    137, 136, 136, 136, 135, 132, 463, 141, 142, 93, 1657, 1254, 1254, 1085, 1088, 1075, 1075, 139,
    139, 140, 140, 140, 140, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 591, 1230,
    958, 958, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 44, 398, 547, 1306, 136,
    136, 136, 135, 132, 463, 386, 593, 442, 595, 145, 595, 138, 138, 138, 138, 137, 137, 136, 136,
    136, 135, 132, 463, 500, 1230, 112, 550, 460, 459, 51, 51, 424, 296, 296, 479, 334, 1259, 1230,
    1231, 1230, 1599, 1261, 388, 312, 444, 590, 246, 579, 546, 1260, 271, 235, 329, 584, 551, 141,
    142, 93, 429, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 22, 22, 1230,
    1262, 424, 1262, 216, 296, 296, 98, 1230, 1231, 1230, 264, 884, 45, 528, 525, 524, 1041, 590,
    1269, 579, 421, 420, 393, 523, 44, 141, 142, 93, 498, 1254, 1254, 1085, 1088, 1075, 1075, 139,
    139, 140, 140, 140, 140, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 593, 1611,
    561, 1230, 1231, 1230, 23, 264, 515, 200, 528, 525, 524, 127, 585, 509, 4, 355, 487, 506, 523,
    593, 498, 84, 84, 134, 131, 238, 329, 584, 588, 1627, 138, 138, 138, 138, 137, 137, 136, 136,
    136, 135, 132, 463, 19, 19, 435, 1230, 1460, 297, 297, 311, 424, 1565, 464, 1631, 599, 2, 1284,
    437, 574, 1107, 590, 330, 579, 158, 582, 489, 357, 573, 593, 592, 1366, 409, 1274, 1230, 141,
    142, 93, 1364, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 389, 84, 84,
    1062, 567, 1230, 313, 1523, 593, 125, 125, 970, 1230, 1231, 1230, 296, 296, 126, 46, 464, 594,
    464, 296, 296, 1050, 1230, 218, 439, 590, 1604, 579, 84, 84, 7, 403, 590, 515, 579, 325, 417,
    1230, 1231, 1230, 250, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 1050, 1050,
    1052, 1053, 35, 1275, 1230, 1231, 1230, 424, 1370, 993, 574, 371, 414, 274, 412, 1597, 467,
    1302, 552, 451, 590, 543, 579, 1530, 1230, 1231, 1230, 1214, 201, 409, 1174, 141, 142, 93, 223,
    1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 296, 296, 1250, 593, 424,
    296, 296, 236, 529, 296, 296, 515, 100, 590, 1600, 579, 48, 1605, 590, 1230, 579, 7, 590, 577,
    579, 904, 84, 84, 141, 142, 93, 496, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140,
    140, 140, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 1365, 1230, 296, 296,
    1250, 115, 1275, 326, 233, 539, 1062, 40, 282, 127, 585, 590, 4, 579, 329, 584, 1230, 1231,
    1230, 1598, 593, 388, 904, 1051, 1356, 1356, 588, 1050, 138, 138, 138, 138, 137, 137, 136, 136,
    136, 135, 132, 463, 185, 593, 1230, 19, 19, 1230, 971, 1597, 424, 1651, 464, 129, 908, 1195,
    1230, 1231, 1230, 1325, 443, 1050, 1050, 1052, 582, 1603, 149, 149, 1195, 7, 5, 1195, 1687,
    410, 141, 142, 93, 1536, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140,
    1214, 397, 593, 1062, 424, 1536, 1538, 50, 901, 125, 125, 1230, 1231, 1230, 1230, 1231, 1230,
    126, 1230, 464, 594, 464, 515, 1230, 1050, 84, 84, 3, 141, 142, 93, 924, 1254, 1254, 1085,
    1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 138, 138, 138, 138, 137, 137, 136, 136, 136,
    135, 132, 463, 1050, 1050, 1052, 1053, 35, 442, 457, 532, 433, 1230, 1062, 1361, 540, 540,
    1598, 925, 388, 7, 1129, 1230, 1231, 1230, 1129, 1536, 1230, 1231, 1230, 1051, 570, 1214, 593,
    1050, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 6, 185, 1195, 1230, 231, 593,
    382, 992, 424, 151, 151, 510, 1213, 557, 482, 1195, 381, 160, 1195, 1050, 1050, 1052, 1230,
    1231, 1230, 422, 593, 447, 84, 84, 593, 217, 141, 142, 93, 593, 1254, 1254, 1085, 1088, 1075,
    1075, 139, 139, 140, 140, 140, 140, 1214, 19, 19, 593, 424, 19, 19, 442, 1063, 442, 19, 19,
    1230, 1231, 1230, 515, 445, 458, 1597, 386, 315, 1175, 1685, 556, 1685, 450, 84, 84, 141, 142,
    93, 505, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 138, 138, 138, 138,
    137, 137, 136, 136, 136, 135, 132, 463, 442, 1147, 454, 1597, 362, 1041, 593, 462, 1460, 1233,
    47, 1393, 324, 565, 565, 115, 1148, 449, 7, 460, 459, 307, 375, 354, 593, 113, 593, 329, 584,
    19, 19, 1149, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 209, 1173, 563, 19,
    19, 19, 19, 49, 424, 944, 1175, 1686, 1046, 1686, 218, 355, 484, 343, 210, 945, 569, 562, 1262,
    1233, 1262, 490, 314, 423, 424, 1598, 1206, 388, 141, 142, 93, 440, 1254, 1254, 1085, 1088,
    1075, 1075, 139, 139, 140, 140, 140, 140, 352, 316, 531, 316, 141, 142, 93, 549, 1254, 1254,
    1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 446, 10, 1598, 274, 388, 915, 281, 299,
    383, 534, 378, 533, 269, 593, 1206, 587, 587, 587, 374, 293, 1579, 991, 1173, 302, 138, 138,
    138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 53, 53, 520, 1250, 593, 1147, 1576, 431, 138,
    138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 1148, 301, 593, 1577, 593, 1307, 431,
    54, 54, 593, 268, 593, 461, 461, 461, 1149, 347, 492, 424, 135, 132, 463, 1146, 1195, 474, 68,
    68, 69, 69, 550, 332, 287, 21, 21, 55, 55, 1195, 581, 424, 1195, 309, 1250, 141, 142, 93, 119,
    1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 593, 237, 480, 1476, 141,
    142, 93, 593, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 344, 430, 346,
    70, 70, 494, 991, 1132, 1132, 512, 56, 56, 1269, 593, 268, 593, 369, 374, 593, 481, 215, 384,
    1624, 481, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 71, 71, 72, 72, 225, 73,
    73, 593, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 586, 431, 593, 872, 873,
    874, 593, 911, 593, 1602, 74, 74, 593, 7, 1460, 242, 593, 306, 424, 1578, 472, 306, 364, 219,
    367, 75, 75, 430, 345, 57, 57, 58, 58, 432, 187, 59, 59, 593, 424, 61, 61, 1475, 141, 142, 93,
    123, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 424, 570, 62, 62, 141,
    142, 93, 911, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 161, 384, 1624,
    1474, 141, 130, 93, 441, 1254, 1254, 1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 267,
    266, 265, 1460, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 593, 1336, 593,
    1269, 1460, 384, 1624, 231, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 593,
    163, 593, 76, 76, 77, 77, 593, 138, 138, 138, 138, 137, 137, 136, 136, 136, 135, 132, 463, 475,
    593, 483, 78, 78, 20, 20, 1249, 424, 491, 79, 79, 495, 422, 295, 235, 1574, 38, 511, 896, 422,
    335, 240, 422, 147, 147, 112, 593, 424, 593, 101, 222, 991, 142, 93, 455, 1254, 1254, 1085,
    1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 593, 39, 148, 148, 80, 80, 93, 551, 1254, 1254,
    1085, 1088, 1075, 1075, 139, 139, 140, 140, 140, 140, 328, 923, 922, 64, 64, 502, 1656, 1005,
    933, 896, 124, 422, 121, 254, 593, 1006, 593, 226, 593, 127, 585, 164, 4, 16, 138, 138, 138,
    138, 137, 137, 136, 136, 136, 135, 132, 463, 588, 81, 81, 65, 65, 82, 82, 593, 138, 138, 138,
    138, 137, 137, 136, 136, 136, 135, 132, 463, 593, 226, 237, 966, 464, 593, 298, 593, 965, 593,
    66, 66, 593, 1170, 593, 411, 582, 353, 469, 115, 593, 471, 169, 173, 173, 593, 44, 991, 174,
    174, 89, 89, 67, 67, 593, 85, 85, 150, 150, 1114, 1043, 593, 273, 86, 86, 1062, 593, 503, 171,
    171, 593, 125, 125, 497, 593, 273, 336, 152, 152, 126, 1335, 464, 594, 464, 146, 146, 1050,
    593, 545, 172, 172, 593, 1054, 165, 165, 256, 339, 156, 156, 127, 585, 1586, 4, 329, 584, 499,
    358, 273, 115, 348, 155, 155, 930, 931, 153, 153, 588, 1114, 1050, 1050, 1052, 1053, 35, 1554,
    521, 593, 270, 1008, 1009, 9, 593, 372, 593, 115, 593, 168, 593, 115, 593, 1110, 464, 270, 996,
    964, 273, 129, 1645, 1214, 154, 154, 1054, 1404, 582, 88, 88, 90, 90, 87, 87, 52, 52, 60, 60,
    1405, 504, 537, 559, 1179, 961, 507, 129, 558, 127, 585, 1126, 4, 1126, 1125, 894, 1125, 162,
    1062, 963, 359, 129, 1401, 363, 125, 125, 588, 366, 368, 370, 1349, 1334, 126, 1333, 464, 594,
    464, 377, 387, 1050, 1391, 1414, 1618, 1459, 1387, 1399, 208, 580, 1464, 1314, 464, 243, 516,
    1305, 1293, 1384, 1292, 1294, 1638, 288, 170, 228, 582, 12, 408, 321, 322, 241, 323, 245, 1446,
    1050, 1050, 1052, 1053, 35, 559, 304, 350, 351, 501, 560, 127, 585, 1441, 4, 1451, 1434, 310,
    1450, 526, 1062, 1332, 415, 380, 232, 1527, 125, 125, 588, 1214, 1396, 356, 1526, 583, 126,
    1397, 464, 594, 464, 1641, 535, 1050, 1581, 1395, 1269, 1583, 1582, 213, 402, 277, 214, 227,
    464, 1573, 239, 1571, 1266, 1394, 434, 198, 100, 224, 96, 183, 582, 191, 485, 193, 486, 194,
    195, 196, 519, 1050, 1050, 1052, 1053, 35, 559, 113, 252, 413, 1447, 558, 493, 13, 1455, 416,
    1453, 1452, 14, 202, 1521, 1062, 1532, 508, 258, 106, 514, 125, 125, 99, 1214, 1543, 289, 260,
    206, 126, 365, 464, 594, 464, 361, 517, 1050, 261, 448, 1295, 262, 418, 1352, 1351, 108, 1350,
    1655, 1654, 1343, 915, 419, 1322, 233, 452, 319, 379, 1321, 453, 1623, 320, 1320, 275, 1653,
    544, 276, 1609, 1608, 1342, 1050, 1050, 1052, 1053, 35, 1630, 1218, 466, 385, 456, 300, 1419,
    144, 1418, 570, 407, 407, 406, 284, 404, 11, 1508, 881, 396, 120, 127, 585, 394, 4, 1214, 327,
    114, 1375, 1374, 220, 247, 400, 338, 401, 554, 42, 1224, 588, 596, 283, 337, 285, 286, 188,
    597, 1290, 1285, 175, 1558, 176, 1559, 1557, 1556, 159, 317, 229, 177, 868, 230, 91, 465, 464,
    221, 331, 468, 1165, 470, 473, 94, 244, 95, 249, 189, 582, 1124, 1122, 341, 427, 190, 178,
    1249, 179, 43, 192, 947, 349, 428, 1138, 197, 251, 180, 181, 436, 102, 182, 438, 103, 104, 199,
    248, 1140, 253, 1062, 105, 255, 1137, 166, 24, 125, 125, 257, 1264, 273, 360, 513, 259, 126,
    15, 464, 594, 464, 204, 883, 1050, 518, 263, 373, 381, 92, 585, 1130, 4, 203, 205, 426, 107,
    522, 25, 26, 329, 584, 913, 572, 527, 376, 588, 926, 530, 109, 184, 318, 167, 110, 27, 538,
    1050, 1050, 1052, 1053, 35, 1211, 1091, 17, 476, 111, 1181, 234, 292, 1180, 464, 294, 207, 994,
    129, 1201, 272, 1000, 28, 1197, 29, 30, 582, 1199, 1205, 1214, 31, 1204, 32, 1186, 41, 566, 33,
    1105, 211, 8, 115, 1092, 1090, 1094, 34, 278, 578, 1095, 117, 122, 118, 1145, 36, 18, 128,
    1062, 1055, 895, 957, 37, 589, 125, 125, 279, 186, 280, 1646, 157, 405, 126, 1220, 464, 594,
    464, 1218, 466, 1050, 1219, 300, 1281, 1281, 1281, 1281, 407, 407, 406, 284, 404, 1281, 1281,
    881, 1281, 300, 1281, 1281, 571, 1281, 407, 407, 406, 284, 404, 1281, 247, 881, 338, 1281,
    1281, 1050, 1050, 1052, 1053, 35, 337, 1281, 1281, 1281, 247, 1281, 338, 1281, 1281, 1281,
    1281, 1281, 1281, 1281, 337, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1214, 1281,
    1281, 1281, 1281, 1281, 1281, 249, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 178, 1281, 1281,
    43, 1281, 1281, 249, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 178, 1281, 1281, 43, 1281, 1281,
    248, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 248, 1281,
    1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281,
    1281, 1281, 1281, 426, 1281, 1281, 1281, 1281, 329, 584, 1281, 1281, 1281, 1281, 1281, 1281,
    1281, 426, 1281, 1281, 1281, 1281, 329, 584, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281,
    476, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 1281, 476,
];

const LOOKAHEAD: [u16; 2566] = [
    277, 278, 279, 241, 242, 225, 195, 227, 195, 312, 195, 218, 195, 316, 195, 235, 254, 195, 256,
    19, 297, 277, 278, 279, 218, 206, 213, 214, 206, 218, 219, 31, 206, 218, 219, 218, 219, 218,
    219, 39, 218, 219, 195, 43, 44, 45, 195, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 19,
    241, 242, 195, 241, 242, 195, 255, 241, 242, 195, 255, 237, 238, 254, 255, 256, 254, 255, 256,
    264, 254, 207, 256, 43, 44, 45, 264, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 251, 287,
    253, 215, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 82, 265, 195, 271, 11,
    187, 188, 189, 190, 191, 192, 190, 87, 192, 89, 197, 19, 199, 197, 317, 199, 319, 25, 271, 206,
    218, 219, 206, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 43, 44, 45, 195, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 139, 140, 241, 242, 289, 241, 242, 309, 310,
    294, 70, 47, 48, 49, 50, 254, 77, 256, 254, 195, 256, 55, 56, 57, 58, 59, 221, 88, 109, 90,
    269, 240, 93, 269, 107, 108, 109, 110, 111, 112, 113, 114, 215, 103, 104, 105, 106, 107, 108,
    109, 110, 111, 112, 113, 114, 136, 117, 118, 119, 298, 141, 300, 298, 19, 300, 129, 130, 317,
    318, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 114, 277, 278, 279, 146, 122,
    43, 44, 45, 195, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 218, 277, 278, 279, 19, 19,
    195, 286, 23, 68, 218, 219, 55, 56, 57, 58, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 43, 44, 45, 232, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 103, 104, 105, 106,
    107, 108, 109, 110, 111, 112, 113, 114, 135, 60, 137, 138, 103, 104, 105, 106, 107, 108, 109,
    110, 111, 112, 113, 114, 82, 281, 206, 195, 109, 110, 111, 112, 113, 114, 195, 195, 195, 205,
    22, 207, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 60, 116, 117, 107,
    108, 218, 219, 19, 241, 242, 121, 23, 116, 117, 118, 119, 306, 121, 308, 206, 234, 254, 15,
    256, 195, 129, 259, 260, 139, 140, 145, 43, 44, 45, 200, 47, 48, 49, 50, 51, 52, 53, 54, 55,
    56, 57, 58, 218, 219, 60, 154, 19, 156, 265, 241, 242, 24, 117, 118, 119, 120, 21, 73, 123,
    124, 125, 74, 254, 61, 256, 107, 108, 221, 133, 82, 43, 44, 45, 195, 47, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 58, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 317,
    318, 117, 118, 119, 22, 120, 195, 22, 123, 124, 125, 19, 20, 284, 22, 128, 81, 288, 133, 195,
    195, 218, 219, 277, 278, 279, 139, 140, 36, 195, 103, 104, 105, 106, 107, 108, 109, 110, 111,
    112, 113, 114, 218, 219, 62, 60, 195, 241, 242, 271, 19, 240, 60, 189, 190, 191, 192, 233, 255,
    124, 254, 197, 256, 199, 72, 129, 130, 264, 195, 195, 206, 22, 23, 60, 43, 44, 45, 206, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 195, 218, 219, 101, 195, 60, 271, 162, 195, 107, 108,
    109, 117, 118, 119, 241, 242, 115, 73, 117, 118, 119, 241, 242, 122, 60, 195, 266, 254, 312,
    256, 218, 219, 316, 203, 254, 195, 256, 255, 208, 117, 118, 119, 269, 103, 104, 105, 106, 107,
    108, 109, 110, 111, 112, 113, 114, 154, 155, 156, 157, 158, 102, 117, 118, 119, 19, 242, 144,
    255, 23, 206, 24, 298, 195, 300, 206, 195, 264, 254, 206, 256, 240, 117, 118, 119, 183, 22, 22,
    23, 43, 44, 45, 151, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 241, 242, 60, 195, 19,
    241, 242, 195, 23, 241, 242, 195, 152, 254, 310, 256, 243, 312, 254, 60, 256, 316, 254, 206,
    256, 60, 218, 219, 43, 44, 45, 272, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 103, 104,
    105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 240, 60, 241, 242, 118, 25, 102, 255, 166,
    167, 101, 22, 26, 19, 20, 254, 22, 256, 139, 140, 117, 118, 119, 306, 195, 308, 117, 118, 237,
    238, 36, 122, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 195, 60, 218,
    219, 60, 109, 195, 19, 217, 60, 25, 23, 77, 117, 118, 119, 225, 233, 154, 155, 156, 72, 312,
    218, 219, 90, 316, 22, 93, 303, 304, 43, 44, 45, 195, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
    57, 58, 183, 195, 195, 101, 19, 213, 214, 243, 23, 107, 108, 117, 118, 119, 117, 118, 119, 115,
    60, 117, 118, 119, 195, 60, 122, 218, 219, 22, 43, 44, 45, 35, 47, 48, 49, 50, 51, 52, 53, 54,
    55, 56, 57, 58, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 154, 155, 156, 157,
    158, 195, 255, 67, 195, 60, 101, 240, 311, 312, 306, 75, 308, 316, 29, 117, 118, 119, 33, 287,
    117, 118, 119, 118, 146, 183, 195, 122, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 215, 195, 77, 60, 25, 195, 122, 144, 19, 218, 219, 66, 23, 88, 246, 90, 132, 25, 93, 154,
    155, 156, 117, 118, 119, 257, 195, 131, 218, 219, 195, 265, 43, 44, 45, 195, 47, 48, 49, 50,
    51, 52, 53, 54, 55, 56, 57, 58, 183, 218, 219, 195, 19, 218, 219, 195, 23, 195, 218, 219, 117,
    118, 119, 195, 233, 255, 195, 195, 233, 22, 23, 146, 25, 233, 218, 219, 43, 44, 45, 294, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 195, 12, 234, 195, 240, 74, 195, 255, 195, 60, 243, 262, 263, 311, 312, 25, 27, 19,
    316, 107, 108, 265, 24, 265, 195, 150, 195, 139, 140, 218, 219, 42, 103, 104, 105, 106, 107,
    108, 109, 110, 111, 112, 113, 114, 233, 102, 67, 218, 219, 218, 219, 243, 19, 64, 22, 23, 23,
    25, 195, 128, 129, 130, 233, 74, 233, 86, 154, 118, 156, 130, 265, 208, 19, 306, 95, 308, 43,
    44, 45, 266, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 153, 230, 96, 232, 43, 44, 45, 19,
    47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 114, 22, 306, 24, 308, 127, 120, 121, 122, 123,
    124, 125, 126, 195, 147, 212, 213, 214, 132, 23, 195, 25, 102, 100, 103, 104, 105, 106, 107,
    108, 109, 110, 111, 112, 113, 114, 218, 219, 19, 60, 195, 12, 210, 211, 103, 104, 105, 106,
    107, 108, 109, 110, 111, 112, 113, 114, 27, 134, 195, 195, 195, 210, 211, 218, 219, 195, 47,
    195, 212, 213, 214, 42, 16, 130, 19, 112, 113, 114, 23, 77, 195, 218, 219, 218, 219, 117, 163,
    164, 218, 219, 218, 219, 90, 64, 19, 93, 153, 118, 43, 44, 45, 160, 47, 48, 49, 50, 51, 52, 53,
    54, 55, 56, 57, 58, 195, 119, 272, 276, 43, 44, 45, 195, 47, 48, 49, 50, 51, 52, 53, 54, 55,
    56, 57, 58, 78, 116, 80, 218, 219, 116, 144, 128, 129, 130, 218, 219, 61, 195, 47, 195, 16,
    132, 195, 263, 195, 314, 315, 267, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
    218, 219, 218, 219, 151, 218, 219, 195, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 210, 211, 195, 7, 8, 9, 195, 60, 195, 312, 218, 219, 195, 316, 195, 120, 195, 263, 19,
    195, 125, 267, 78, 24, 80, 218, 219, 116, 162, 218, 219, 218, 219, 301, 302, 218, 219, 195, 19,
    218, 219, 276, 43, 44, 45, 160, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 19, 146, 218,
    219, 43, 44, 45, 118, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 165, 314, 315, 276, 43,
    44, 45, 266, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 128, 129, 130, 195, 103, 104, 105,
    106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 228, 195, 61, 195, 314, 315, 25, 103, 104,
    105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 22, 195, 218, 219, 218, 219, 195, 103,
    104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 195, 246, 218, 219, 218, 219, 25,
    19, 246, 218, 219, 246, 257, 259, 260, 195, 22, 266, 60, 257, 195, 120, 257, 218, 219, 116,
    195, 19, 195, 150, 151, 25, 44, 45, 266, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 195,
    54, 218, 219, 218, 219, 45, 145, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 246, 121, 122,
    218, 219, 19, 23, 31, 25, 118, 159, 257, 161, 24, 195, 39, 195, 143, 195, 19, 20, 22, 22, 24,
    103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 36, 218, 219, 218, 219, 218, 219,
    195, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 195, 143, 119, 136, 60, 195,
    22, 195, 141, 195, 218, 219, 195, 23, 195, 25, 72, 23, 131, 25, 195, 134, 23, 218, 219, 195,
    82, 144, 218, 219, 218, 219, 218, 219, 195, 218, 219, 218, 219, 60, 23, 195, 25, 218, 219, 101,
    195, 117, 218, 219, 195, 107, 108, 23, 195, 25, 195, 218, 219, 115, 228, 117, 118, 119, 218,
    219, 122, 195, 19, 218, 219, 195, 60, 218, 219, 142, 195, 218, 219, 19, 20, 195, 22, 139, 140,
    23, 23, 25, 25, 195, 218, 219, 7, 8, 218, 219, 36, 118, 154, 155, 156, 157, 158, 195, 23, 195,
    25, 84, 85, 49, 195, 23, 195, 25, 195, 23, 195, 25, 195, 23, 60, 25, 23, 23, 25, 25, 142, 183,
    218, 219, 118, 195, 72, 218, 219, 218, 219, 218, 219, 218, 219, 218, 219, 195, 195, 146, 86,
    98, 23, 195, 25, 91, 19, 20, 154, 22, 156, 154, 23, 156, 25, 101, 23, 195, 25, 195, 195, 107,
    108, 36, 195, 195, 195, 195, 228, 115, 195, 117, 118, 119, 195, 195, 122, 261, 195, 321, 195,
    195, 195, 258, 238, 195, 195, 60, 299, 291, 195, 195, 258, 195, 195, 195, 290, 244, 216, 72,
    245, 193, 258, 258, 299, 258, 299, 274, 154, 155, 156, 157, 158, 86, 247, 295, 248, 295, 91,
    19, 20, 270, 22, 274, 270, 248, 274, 222, 101, 227, 274, 221, 231, 221, 107, 108, 36, 183, 262,
    247, 221, 283, 115, 262, 117, 118, 119, 198, 116, 122, 220, 262, 61, 220, 220, 251, 247, 142,
    251, 245, 60, 202, 299, 202, 38, 262, 202, 22, 152, 151, 296, 43, 72, 236, 18, 239, 202, 239,
    239, 239, 18, 154, 155, 156, 157, 158, 86, 150, 201, 248, 275, 91, 248, 273, 236, 248, 275,
    275, 273, 236, 248, 101, 286, 202, 201, 159, 63, 107, 108, 296, 183, 293, 202, 201, 22, 115,
    202, 117, 118, 119, 292, 223, 122, 201, 65, 202, 201, 223, 220, 220, 22, 220, 226, 226, 229,
    127, 223, 220, 166, 24, 285, 220, 222, 114, 315, 285, 220, 202, 220, 307, 92, 320, 320, 229,
    154, 155, 156, 157, 158, 0, 1, 2, 223, 83, 5, 268, 149, 268, 146, 10, 11, 12, 13, 14, 22, 280,
    17, 202, 159, 19, 20, 251, 22, 183, 282, 148, 252, 252, 250, 30, 249, 32, 248, 147, 25, 13, 36,
    204, 196, 40, 196, 6, 302, 194, 194, 194, 209, 215, 209, 215, 215, 215, 224, 224, 216, 209, 4,
    216, 215, 3, 60, 22, 122, 19, 122, 19, 125, 22, 15, 22, 71, 16, 72, 23, 23, 140, 305, 152, 79,
    25, 131, 82, 143, 20, 16, 305, 1, 143, 145, 131, 131, 62, 54, 131, 37, 54, 54, 152, 99, 117,
    34, 101, 54, 24, 1, 5, 22, 107, 108, 116, 76, 25, 162, 41, 142, 115, 24, 117, 118, 119, 116,
    20, 122, 19, 126, 23, 132, 19, 20, 69, 22, 69, 22, 134, 22, 68, 22, 22, 139, 140, 60, 141, 68,
    24, 36, 28, 97, 22, 37, 68, 23, 150, 34, 22, 154, 155, 156, 157, 158, 23, 23, 22, 163, 25, 23,
    142, 23, 98, 60, 23, 22, 144, 25, 76, 34, 117, 34, 89, 34, 34, 72, 87, 76, 183, 34, 94, 34, 23,
    22, 24, 34, 23, 25, 44, 25, 23, 23, 23, 22, 22, 25, 11, 143, 25, 143, 23, 22, 22, 22, 101, 23,
    23, 136, 22, 25, 107, 108, 142, 25, 142, 142, 23, 15, 115, 1, 117, 118, 119, 1, 2, 122, 1, 5,
    322, 322, 322, 322, 10, 11, 12, 13, 14, 322, 322, 17, 322, 5, 322, 322, 141, 322, 10, 11, 12,
    13, 14, 322, 30, 17, 32, 322, 322, 154, 155, 156, 157, 158, 40, 322, 322, 322, 30, 322, 32,
    322, 322, 322, 322, 322, 322, 322, 40, 322, 322, 322, 322, 322, 322, 322, 322, 322, 183, 322,
    322, 322, 322, 322, 322, 71, 322, 322, 322, 322, 322, 322, 322, 79, 322, 322, 82, 322, 322, 71,
    322, 322, 322, 322, 322, 322, 322, 79, 322, 322, 82, 322, 322, 99, 322, 322, 322, 322, 322,
    322, 322, 322, 322, 322, 322, 322, 322, 99, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322,
    322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 134, 322, 322, 322, 322, 139, 140, 322, 322,
    322, 322, 322, 322, 322, 134, 322, 322, 322, 322, 139, 140, 322, 322, 322, 322, 322, 322, 322,
    322, 163, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 163, 322, 322, 322,
    322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322,
    322, 322, 322, 322, 322, 322, 322, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
    187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
];

const SHIFT_OFFSET: [u16; 600] = [
    2201, 1973, 2215, 1552, 1552, 33, 368, 1668, 1741, 1814, 726, 726, 726, 265, 33, 33, 33, 33,
    33, 0, 0, 216, 1349, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726,
    272, 272, 111, 111, 316, 365, 516, 867, 867, 916, 916, 916, 916, 40, 112, 260, 364, 408, 512,
    617, 661, 765, 809, 913, 957, 1061, 1081, 1195, 1215, 1329, 1349, 1349, 1349, 1349, 1349, 1349,
    1349, 1349, 1349, 1349, 1349, 1349, 1349, 1349, 1349, 1349, 1349, 1349, 1369, 1349, 1473, 1493,
    1493, 473, 1974, 2082, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726,
    726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726,
    726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726,
    138, 232, 232, 232, 232, 232, 232, 232, 188, 99, 242, 718, 416, 1159, 867, 867, 940, 940, 867,
    1103, 417, 574, 574, 574, 611, 139, 139, 2379, 2379, 1026, 1026, 1026, 536, 466, 466, 466, 466,
    1017, 1017, 849, 718, 971, 1060, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867,
    867, 867, 867, 867, 867, 867, 867, 261, 712, 712, 867, 108, 1142, 1142, 977, 1108, 1108, 977,
    977, 1243, 2379, 2379, 2379, 2379, 2379, 2379, 2379, 641, 789, 789, 635, 366, 721, 673, 782,
    494, 787, 829, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 959, 867, 867, 867, 867,
    867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 820, 820, 820, 867, 867, 867, 1136, 867, 867,
    867, 1119, 1007, 867, 1169, 867, 867, 867, 867, 867, 867, 867, 867, 1225, 1153, 869, 196, 618,
    618, 618, 618, 1491, 196, 196, 91, 339, 1326, 1386, 383, 1163, 1364, 1426, 1364, 1538, 903,
    1163, 1163, 903, 1163, 1426, 1538, 1018, 1535, 1241, 1528, 1528, 1528, 1394, 1394, 1394, 1394,
    762, 762, 1403, 1466, 1475, 1551, 1746, 1805, 1746, 1746, 1729, 1729, 1840, 1840, 1729, 1730,
    1732, 1859, 1842, 1870, 1870, 1870, 1870, 1729, 1876, 1751, 1732, 1732, 1751, 1859, 1842, 1751,
    1842, 1751, 1729, 1876, 1760, 1857, 1729, 1876, 1906, 1729, 1876, 1729, 1876, 1906, 1746, 1746,
    1746, 1873, 1922, 1922, 1906, 1746, 1822, 1746, 1873, 1746, 1746, 1786, 1929, 1843, 1843, 1906,
    1729, 1872, 1872, 1894, 1894, 1831, 1836, 1966, 1729, 1833, 1831, 1851, 1860, 1751, 1983, 1996,
    1996, 2009, 2009, 2009, 2379, 2379, 2379, 2379, 2379, 2379, 2379, 2379, 2379, 2379, 2379, 2379,
    2379, 2379, 2379, 136, 1063, 1196, 530, 636, 1274, 1300, 1443, 1598, 1495, 1479, 967, 1083,
    1602, 463, 1625, 1638, 1670, 1541, 1671, 1689, 1696, 1277, 1432, 1693, 808, 1700, 1607, 1657,
    1587, 1704, 1707, 1631, 1708, 1733, 1608, 1611, 1743, 1747, 1620, 1592, 2026, 2030, 2013, 1914,
    2018, 1916, 2020, 2019, 2021, 1915, 2027, 2029, 2024, 2025, 1909, 1899, 1923, 2028, 2028, 1913,
    2037, 1917, 2042, 2059, 1918, 1932, 2028, 1933, 2003, 2031, 2028, 1919, 2012, 2015, 2016, 2022,
    1936, 1956, 2040, 2053, 2077, 2074, 2058, 1967, 1924, 2034, 2060, 2036, 2008, 2046, 1946, 1978,
    2066, 2075, 2078, 1968, 1972, 2084, 2041, 2086, 2088, 2076, 2089, 2048, 2054, 2093, 2023, 2091,
    2099, 2055, 2085, 2101, 2092, 1975, 2105, 2110, 2111, 2112, 2115, 2113, 2043, 1997, 2117, 2120,
    2032, 2114, 2122, 2001, 2121, 2116, 2118, 2119, 2124, 2062, 2071, 2068, 2123, 2080, 2065, 2126,
    2138, 2140, 2139, 2141, 2143, 2130, 2033, 2035, 2142, 2121, 2146, 2147, 2148, 2150, 2149, 2152,
    2156, 2151, 2164, 2158, 2159, 2161, 2162, 2160, 2165, 2163, 2050, 2049, 2051, 2052, 2167, 2172,
    2181, 2197, 2204,
];

const REDUCE_OFFSET: [i16; 424] = [
    -67, 345, -64, -178, -181, 143, 435, -78, -183, 163, -185, 284, 384, -174, 189, 352, 440, 444,
    493, -23, 227, -277, -1, 305, 561, 755, 759, 764, -189, 839, 857, 354, 484, 859, 631, 67, 734,
    780, -187, 616, 581, 730, 891, 449, 588, 795, 836, -238, 287, -238, 287, -256, -256, -256,
    -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256,
    -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256, -256,
    -256, -256, -256, -256, -256, 205, 582, 715, 958, 985, 1003, 1005, 1010, 1012, 1059, 1066,
    1092, 1094, 1097, 1122, 1137, 1141, 1143, 1147, 1151, 1172, 1249, 1251, 1269, 1271, 1276, 1290,
    1316, 1318, 1337, 1371, 1373, 1375, 1400, 1413, 1418, 1420, 1422, 1425, 1427, 1433, 1438, 1447,
    1454, 1459, 1463, 1467, 1480, 1484, 1518, 1523, 1525, 1527, 1529, 1531, -256, -256, -256, -256,
    -256, -256, -256, -256, -256, -256, -256, 155, 210, -220, 86, -130, 943, 996, 402, -256, -113,
    981, 1095, 1135, 395, -256, -256, -256, -256, 568, 568, 568, -4, -153, -133, 259, 306, -166,
    523, -303, -126, 503, 503, -37, -149, 164, 690, 292, 412, 492, 651, 784, 332, 786, 841, 1149,
    833, 1236, 792, 162, 796, 1253, 777, 288, 381, 380, 709, 487, 1027, 972, 1030, 1084, 991, 1120,
    -152, 1062, 692, 1240, 1247, 1250, 1239, 1306, -207, -194, 57, 180, 74, 315, 355, 376, 452,
    488, 630, 693, 965, 1004, 1025, 1099, 1154, 1289, 1305, 1310, 1469, 1489, 984, 1494, 1502,
    1516, 1544, 1556, 1557, 1562, 1576, 1578, 1579, 1583, 1584, 1585, 1586, 1217, 1440, 1554, 1589,
    1593, 1594, 1530, 1597, 1599, 1600, 1539, 1472, 1601, 1560, 1604, 355, 1605, 1609, 1610, 1612,
    1613, 1614, 1503, 1512, 1520, 1567, 1548, 1558, 1559, 1561, 1530, 1567, 1567, 1569, 1596, 1622,
    1519, 1521, 1547, 1565, 1581, 1568, 1534, 1582, 1563, 1566, 1591, 1570, 1606, 1536, 1619, 1615,
    1616, 1624, 1626, 1633, 1590, 1595, 1603, 1617, 1618, 1621, 1572, 1623, 1628, 1663, 1644, 1577,
    1647, 1648, 1673, 1675, 1588, 1627, 1678, 1630, 1629, 1634, 1651, 1650, 1652, 1653, 1654, 1688,
    1701, 1655, 1635, 1636, 1658, 1639, 1672, 1661, 1677, 1666, 1715, 1717, 1632, 1642, 1724, 1726,
    1712, 1728, 1736, 1737, 1739, 1718, 1722, 1723, 1725, 1719, 1720, 1721, 1727, 1731, 1734, 1735,
    1738, 1740, 1742, 1643, 1656, 1669, 1674, 1753, 1759, 1645, 1646, 1711, 1713, 1748, 1744, 1709,
    1789, 1716, 1749, 1752, 1755, 1758, 1807, 1816, 1818, 1823, 1824, 1825, 1745, 1754, 1714, 1811,
    1806, 1808, 1809, 1810, 1813, 1802, 1803, 1812, 1815, 1817, 1820,
];

const DEFAULT_ACTION: [Action; 600] = [
    1691, 1691, 1691, 1516, 1279, 1392, 1279, 1279, 1279, 1279, 1516, 1516, 1516, 1279, 1279, 1279,
    1279, 1279, 1279, 1422, 1422, 1568, 1312, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1515, 1279, 1279, 1279, 1279, 1607, 1607, 1279, 1279, 1279, 1279, 1279, 1592,
    1591, 1279, 1279, 1279, 1431, 1279, 1279, 1279, 1438, 1279, 1279, 1279, 1279, 1279, 1517, 1518,
    1279, 1279, 1279, 1279, 1567, 1569, 1533, 1445, 1444, 1443, 1442, 1551, 1410, 1436, 1429, 1433,
    1512, 1513, 1511, 1670, 1518, 1517, 1279, 1432, 1480, 1496, 1479, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1488, 1495, 1494, 1493, 1502, 1492, 1489, 1482, 1481, 1483, 1484, 1303, 1300, 1354,
    1279, 1279, 1279, 1279, 1279, 1485, 1312, 1473, 1472, 1471, 1279, 1499, 1486, 1498, 1497, 1575,
    1644, 1643, 1534, 1279, 1279, 1279, 1279, 1279, 1279, 1607, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1412, 1607, 1607, 1279, 1312, 1607, 1607, 1308, 1413, 1413, 1308, 1308, 1416, 1587, 1383, 1383,
    1383, 1383, 1392, 1383, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1572, 1570, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1388, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1637, 1683,
    1279, 1546, 1368, 1388, 1388, 1388, 1388, 1390, 1369, 1367, 1382, 1313, 1286, 1683, 1683, 1448,
    1437, 1389, 1437, 1680, 1435, 1448, 1448, 1435, 1448, 1389, 1680, 1329, 1659, 1324, 1422, 1422,
    1422, 1412, 1412, 1412, 1412, 1416, 1416, 1514, 1389, 1382, 1279, 1355, 1683, 1355, 1355, 1398,
    1398, 1682, 1682, 1398, 1534, 1667, 1457, 1357, 1363, 1363, 1363, 1363, 1398, 1297, 1435, 1667,
    1667, 1435, 1457, 1357, 1435, 1357, 1435, 1398, 1297, 1550, 1678, 1398, 1297, 1524, 1398, 1297,
    1398, 1297, 1524, 1355, 1355, 1355, 1344, 1279, 1279, 1524, 1355, 1329, 1355, 1344, 1355, 1355,
    1625, 1279, 1528, 1528, 1524, 1398, 1617, 1617, 1425, 1425, 1430, 1416, 1519, 1398, 1279, 1430,
    1428, 1426, 1435, 1347, 1640, 1640, 1636, 1636, 1636, 1688, 1688, 1587, 1652, 1312, 1312, 1312,
    1312, 1652, 1331, 1331, 1313, 1313, 1312, 1652, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1647,
    1279, 1279, 1535, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1402, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1593, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1462, 1279, 1282, 1584, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1439, 1440, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1454, 1279, 1279, 1279, 1449,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1403, 1279, 1279, 1279, 1279, 1279, 1279, 1549,
    1548, 1279, 1279, 1400, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1327, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1427, 1279, 1279, 1279, 1279, 1279, 1279,
    1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1622, 1417, 1279, 1279, 1279, 1279, 1671, 1279,
    1279, 1279, 1279, 1377, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1663, 1371,
    1463, 1279, 1466, 1301, 1279, 1291, 1279, 1279,
];

const FALLBACK: [u16; 187] = [
    0, 0, 60, 60, 60, 60, 0, 60, 60, 60, 0, 60, 60, 60, 60, 0, 0, 0, 60, 0, 0, 60, 0, 0, 0, 0, 60,
    60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 0, 0, 0, 0, 60, 60, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60,
    60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

const RULE_LHS: [u16; 412] = [
    191, 191, 190, 192, 193, 193, 193, 193, 192, 192, 192, 192, 192, 197, 199, 201, 201, 200, 200,
    198, 198, 205, 205, 207, 207, 208, 210, 210, 210, 211, 215, 216, 217, 217, 217, 217, 217, 217,
    217, 217, 217, 217, 217, 217, 217, 226, 226, 222, 222, 224, 224, 227, 227, 227, 227, 228, 228,
    228, 228, 228, 225, 225, 229, 229, 229, 204, 231, 232, 232, 232, 232, 232, 235, 220, 220, 236,
    236, 237, 237, 192, 239, 239, 192, 192, 192, 206, 206, 206, 241, 244, 244, 244, 242, 242, 254,
    242, 256, 256, 245, 245, 245, 257, 246, 246, 246, 258, 258, 247, 247, 260, 260, 259, 259, 259,
    259, 259, 202, 202, 240, 240, 265, 265, 265, 265, 261, 261, 261, 261, 262, 262, 262, 267, 263,
    263, 251, 251, 233, 233, 221, 221, 221, 268, 268, 268, 249, 249, 250, 250, 252, 252, 252, 252,
    192, 248, 248, 270, 270, 270, 270, 192, 271, 271, 271, 271, 192, 192, 274, 274, 274, 274, 274,
    274, 275, 272, 272, 273, 273, 266, 266, 219, 219, 219, 219, 218, 218, 218, 219, 219, 219, 219,
    219, 219, 219, 219, 219, 218, 219, 219, 219, 219, 219, 219, 219, 219, 219, 277, 219, 219, 219,
    219, 219, 219, 219, 219, 219, 219, 219, 219, 278, 278, 219, 279, 279, 219, 219, 219, 219, 219,
    219, 282, 282, 283, 283, 281, 264, 255, 255, 280, 280, 192, 284, 284, 223, 223, 234, 234, 285,
    285, 192, 192, 192, 286, 286, 192, 192, 192, 192, 192, 213, 214, 192, 288, 290, 290, 290, 291,
    291, 291, 293, 293, 289, 289, 295, 295, 294, 294, 294, 294, 219, 219, 238, 238, 238, 192, 192,
    192, 297, 297, 192, 192, 192, 192, 192, 192, 298, 192, 192, 192, 192, 192, 192, 192, 192, 192,
    300, 302, 303, 303, 304, 269, 269, 307, 307, 307, 306, 308, 243, 243, 309, 310, 311, 311, 311,
    311, 311, 312, 312, 312, 316, 318, 318, 319, 319, 317, 317, 320, 320, 321, 321, 321, 253, 276,
    276, 276, 315, 315, 314, 218, 187, 188, 188, 189, 189, 189, 194, 194, 194, 196, 196, 192, 205,
    203, 203, 195, 195, 210, 211, 212, 212, 209, 209, 217, 217, 217, 204, 230, 230, 231, 235, 237,
    241, 242, 257, 258, 267, 275, 219, 277, 281, 264, 287, 287, 287, 287, 287, 213, 292, 292, 295,
    296, 296, 299, 299, 301, 301, 302, 305, 305, 305, 269, 309, 311,
];

const RULE_RHS_LEN: [u8; 412] = [
    1, 3, 1, 3, 0, 1, 1, 1, 2, 2, 2, 3, 5, 6, 1, 0, 3, 1, 0, 5, 2, 0, 3, 2, 1, 2, 0, 4, 6, 2, 0, 0,
    2, 3, 4, 4, 4, 3, 3, 5, 2, 4, 4, 1, 2, 3, 4, 0, 1, 0, 2, 2, 3, 3, 3, 2, 2, 1, 1, 2, 3, 2, 0, 2,
    2, 0, 1, 2, 7, 5, 5, 10, 0, 0, 3, 0, 2, 1, 1, 4, 2, 0, 9, 4, 1, 3, 4, 1, 3, 1, 2, 1, 9, 10, 4,
    1, 5, 5, 1, 1, 0, 0, 5, 3, 5, 2, 0, 0, 2, 2, 0, 5, 6, 8, 6, 6, 0, 2, 1, 3, 1, 3, 3, 5, 1, 2, 3,
    4, 2, 4, 0, 0, 3, 2, 0, 3, 5, 3, 1, 1, 0, 2, 2, 0, 0, 3, 0, 2, 0, 2, 4, 4, 6, 0, 2, 0, 2, 2, 4,
    9, 5, 7, 3, 5, 7, 8, 0, 2, 12, 9, 5, 8, 2, 2, 1, 0, 3, 3, 1, 3, 1, 3, 5, 1, 1, 1, 1, 3, 6, 5,
    8, 4, 6, 9, 5, 1, 5, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 5, 2, 3, 3, 4, 6, 5, 2, 2, 2, 3, 1, 2, 5, 1,
    2, 5, 3, 5, 5, 4, 5, 5, 4, 2, 0, 0, 0, 3, 1, 0, 3, 12, 1, 0, 0, 3, 5, 3, 0, 2, 4, 2, 3, 2, 0,
    3, 5, 6, 5, 6, 2, 2, 5, 11, 1, 2, 0, 1, 1, 3, 0, 2, 3, 2, 3, 2, 9, 8, 6, 3, 4, 6, 1, 1, 1, 4,
    6, 3, 0, 2, 1, 3, 1, 3, 6, 2, 7, 6, 8, 6, 9, 10, 11, 9, 1, 4, 8, 0, 1, 3, 1, 2, 3, 1, 2, 3, 6,
    1, 1, 3, 3, 5, 5, 6, 4, 5, 2, 0, 3, 6, 1, 1, 2, 1, 2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 1, 1, 4, 2, 5,
    1, 1, 2, 1, 1, 2, 3, 0, 1, 2, 1, 0, 2, 1, 4, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 3, 1, 0, 1,
    1, 1, 1, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 3, 0, 1, 0, 0, 1, 1, 3, 2, 0, 4, 2, 0, 1,
    1,
];

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::rc::Rc;

    fn token(bytes: &[u8], offset: usize) -> Token<'_> {
        Token { bytes, offset }
    }

    fn input(kind: TokenKind, bytes: &'static [u8]) -> Lookahead<'static> {
        Lookahead {
            kind: Some(kind),
            token: token(bytes, 0),
        }
    }

    const EOF: Lookahead<'static> = Lookahead {
        kind: None,
        token: Token {
            bytes: b"",
            offset: 0,
        },
    };

    #[derive(Default)]
    struct Recorder {
        reductions: Vec<u16>,
        tokens: Vec<(u16, Symbol, Token<'static>)>,
        traces: Vec<ParserTrace>,
        probes: Vec<i32>,
        fail_growth: bool,
        memory: Option<ConnectionMemory>,
    }

    impl GrammarActions<'static> for Recorder {
        type Value = ();

        fn reduce(
            &mut self,
            reduction: Reduction<'static>,
            rhs: &mut [StackEntry<'static, ()>],
        ) -> Result<Minor<'static, ()>, ParseError> {
            let rule = reduction.rule.number();
            self.reductions.push(rule);
            for entry in rhs {
                if let Minor::Token(token) = *entry.minor() {
                    self.tokens.push((rule, entry.symbol(), token));
                }
            }
            Ok(Minor::Empty)
        }

        fn trace(&mut self, event: ParserTrace) {
            self.traces.push(event);
        }

        fn fault(&mut self, probe: i32) -> ResultCode {
            self.probes.push(probe);
            if self.fail_growth {
                ResultCode::ERROR
            } else {
                ResultCode::OK
            }
        }

        fn connection_memory(&self) -> Option<&ConnectionMemory> {
            self.memory.as_ref()
        }
    }

    #[test]
    fn public_parser_accepts_empty_statements_without_finishing_a_command() {
        use crate::parse::part_01::{ParseStep, Parser, Rule};

        let mut parser = Parser::default();
        let mut recorder = Recorder::default();
        for _ in 0..2 {
            assert_eq!(
                parser
                    .step(input(TokenKind::Semi, b";"), &mut recorder)
                    .unwrap(),
                ParseStep::Shifted
            );
        }
        assert_eq!(
            parser.step(EOF, &mut recorder).unwrap(),
            ParseStep::Accepted
        );
        assert!(!recorder
            .reductions
            .contains(&Rule::FINISH_STATEMENT.number()));
    }

    #[test]
    fn dispatches_lemon_rule_numbers_for_a_transaction() {
        use TokenKind::*;
        let mut parser = Parser::default();
        let mut recorder = Recorder::default();
        for (kind, bytes) in [
            (Begin, &b"BEGIN"[..]),
            (Immediate, b"IMMEDIATE"),
            (Transaction, b"TRANSACTION"),
            (Semi, b";"),
        ] {
            assert_eq!(
                parser.step(input(kind, bytes), &mut recorder).unwrap(),
                ParseStep::Shifted
            );
        }
        assert_eq!(recorder.reductions, [6, 355, 3, 2]);
        assert_eq!(
            parser.step(EOF, &mut recorder).unwrap(),
            ParseStep::Accepted
        );
        // Lemon folds `cmdlist ::= ecmd` away between ecmd and input.
        assert_eq!(&recorder.reductions[4..], [352, 348]);
    }

    #[test]
    fn reduces_multiplication_before_addition_and_finishes_at_semicolon() {
        use TokenKind::*;
        let mut parser = Parser::default();
        let mut recorder = Recorder::default();
        for (kind, bytes) in [
            (Select, &b"SELECT"[..]),
            (Integer, b"2"),
            (Plus, b"+"),
            (Integer, b"3"),
            (Star, b"*"),
            (Integer, b"4"),
            (Semi, b";"),
        ] {
            assert_eq!(
                parser.step(input(kind, bytes), &mut recorder).unwrap(),
                ParseStep::Shifted
            );
        }
        assert_eq!(
            recorder
                .reductions
                .iter()
                .copied()
                .filter(|n| [185, 202, 203, 2].contains(n))
                .collect::<Vec<_>>(),
            [185, 185, 185, 203, 202, Rule::FINISH_STATEMENT.number()],
        );
        assert_eq!(
            parser.step(EOF, &mut recorder).unwrap(),
            ParseStep::Accepted
        );
    }

    #[test]
    fn fallback_and_wildcard_preserve_the_original_major_and_bytes() {
        use TokenKind::*;
        let mut parser = Parser::default();
        let mut recorder = Recorder::default();
        for (kind, bytes) in [(Select, &b"select"[..]), (After, b"AfTeR"), (Semi, b";")] {
            parser.step(input(kind, bytes), &mut recorder).unwrap();
        }
        assert!(recorder
            .tokens
            .contains(&(180, input(After, b"").symbol(), token(b"AfTeR", 0))));

        let mut parser = Parser::default();
        for (kind, bytes) in [
            (Create, &b"create"[..]),
            (Virtual, b"virtual"),
            (Table, b"table"),
            (Id, b"v"),
            (Using, b"using"),
            (Id, b"module"),
            (Lp, b"("),
            (Select, b"SeLeCt"),
            (Rp, b")"),
            (Semi, b";"),
        ] {
            parser.step(input(kind, bytes), &mut recorder).unwrap();
        }
        assert_eq!(
            parser.step(EOF, &mut recorder).unwrap(),
            ParseStep::Accepted
        );
        assert!(recorder
            .tokens
            .contains(&(306, input(Select, b"").symbol(), token(b"SeLeCt", 0))));
        if cfg!(debug_assertions) {
            assert!(recorder.traces.contains(&ParserTrace::Fallback {
                from: input(After, b"").symbol(),
                to: input(Id, b"").symbol(),
            }));
            assert!(recorder
                .traces
                .contains(&ParserTrace::Wildcard(input(Select, b"").symbol())));
        }
    }

    #[test]
    fn error_distinguishes_raw_token_span_from_incomplete_input() {
        let mut recorder = Recorder::default();
        let mut parser = Parser::default();
        parser
            .step(input(TokenKind::Select, b"select"), &mut recorder)
            .unwrap();
        let error = parser
            .step(
                Lookahead {
                    kind: Some(TokenKind::From),
                    token: token(b"Fr\xffm", 7),
                },
                &mut recorder,
            )
            .unwrap_err();
        assert_eq!(
            error.error.message_bytes(),
            b"near \"Fr\xffm\": syntax error"
        );
        assert_eq!(error.span, Some(7..11));

        let mut parser = Parser::default();
        parser
            .step(input(TokenKind::Select, b"select"), &mut recorder)
            .unwrap();
        let error = parser.step(EOF, &mut recorder).unwrap_err();
        assert_eq!(error.error.message_bytes(), b"incomplete input");
        assert_eq!(error.span, None);
    }

    fn open_parentheses(
        parser: &mut Parser<'static, ()>,
        recorder: &mut Recorder,
        depth: usize,
    ) -> usize {
        assert!(depth > 2);
        parser
            .step(input(TokenKind::Select, b"select"), recorder)
            .unwrap();
        let mut opened = 0;
        while parser.len() < depth {
            parser.step(input(TokenKind::Lp, b"("), recorder).unwrap();
            opened += 1;
        }
        assert_eq!(parser.len(), depth);
        opened
    }

    #[test]
    fn stack_limit_has_inline_floor_and_fault_700_reports_connection_oom() {
        let mut recorder = Recorder::default();
        let mut parser = Parser::new(1);
        open_parentheses(&mut parser, &mut recorder, INITIAL_DEPTH);
        let error = parser
            .step(input(TokenKind::Lp, b"("), &mut recorder)
            .unwrap_err();
        assert_eq!(error.error.message_bytes(), b"Recursion limit");
        assert_eq!(parser.len(), 1);
        assert!(recorder.probes.is_empty());

        let memory = DbMemory::default().memory();
        let mut recorder = Recorder {
            fail_growth: true,
            memory: Some(memory.clone()),
            ..Recorder::default()
        };
        let mut parser = Parser::default();
        open_parentheses(&mut parser, &mut recorder, INITIAL_DEPTH);
        let error = parser
            .step(input(TokenKind::Lp, b"("), &mut recorder)
            .unwrap_err();
        assert_eq!(error.error.code, ResultCode::NOMEM);
        assert_eq!(recorder.probes, [700]);
        assert!(memory.malloc_failed());
        assert_eq!(parser.len(), 1);
    }

    #[test]
    fn empty_reduction_grows_at_the_boundary_and_preserves_pending_values() {
        let mut parser = Parser::new(100);
        let mut recorder = Recorder::default();
        let opened = open_parentheses(&mut parser, &mut recorder, INITIAL_DEPTH - 1);
        parser
            .step(input(TokenKind::Select, b"SELECT"), &mut recorder)
            .unwrap();
        assert_eq!(parser.len(), INITIAL_DEPTH);
        parser
            .step(input(TokenKind::Integer, b"1"), &mut recorder)
            .unwrap();
        assert_eq!(recorder.probes, [700]);
        assert_eq!(parser.capacity, 100);
        for _ in 0..opened {
            parser
                .step(input(TokenKind::Rp, b")"), &mut recorder)
                .unwrap();
        }
        parser
            .step(input(TokenKind::Semi, b";"), &mut recorder)
            .unwrap();
        assert_eq!(
            parser.step(EOF, &mut recorder).unwrap(),
            ParseStep::Accepted
        );
        assert!(recorder.tokens.contains(&(
            92,
            input(TokenKind::Select, b"").symbol(),
            token(b"SELECT", 0)
        )));
    }

    #[test]
    fn finalization_drops_owned_minors_once_after_a_syntax_error() {
        struct CountDrop(Rc<Cell<usize>>);
        impl Drop for CountDrop {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        struct RetainDistinct(Rc<Cell<usize>>);
        impl GrammarActions<'static> for RetainDistinct {
            type Value = CountDrop;

            fn reduce(
                &mut self,
                r: Reduction<'static>,
                _: &mut [StackEntry<'static, CountDrop>],
            ) -> Result<Minor<'static, CountDrop>, ParseError> {
                if r.rule.number() == 100 {
                    Ok(Minor::Nonterminal(CountDrop(self.0.clone())))
                } else {
                    Ok(Minor::Empty)
                }
            }
        }

        let count = Rc::new(Cell::new(0));
        let mut actions = RetainDistinct(count.clone());
        let mut parser = Parser::default();
        parser
            .step(input(TokenKind::Select, b"select"), &mut actions)
            .unwrap();
        parser
            .step(input(TokenKind::Lp, b"("), &mut actions)
            .unwrap();
        assert!(parser.step(EOF, &mut actions).is_err());
        assert_eq!(count.get(), 0);
        parser.finalize(&mut actions);
        assert_eq!(count.get(), 1);
        drop(parser);
        assert_eq!(count.get(), 1);
    }

    #[test]
    fn token_expr_dequotes_but_maps_the_unmodified_rename_token() {
        let mut parse = Parse::default();
        parse.tail.mode = ParseMode::Rename;
        let original = token(b"\"a\"\"\xff\"", 19);
        let id = ExprId(7);
        let expr = token_expr(&mut parse, TokenKind::Id, original, Some(id)).unwrap();
        assert_eq!(expr.origin, ExprOrigin::Offset(19));
        assert!(expr.flags.contains(
            ExprFlags::LEAF
                .union(ExprFlags::QUOTED)
                .union(ExprFlags::DBL_QUOTED)
        ));
        assert!(matches!(expr.literal, ExprLiteral::Token(bytes) if &*bytes == b"a\"\xff"));
        assert_eq!(
            parse
                .tail
                .rename_tokens
                .lookup(RenameTarget::Expression(id)),
            Some(original)
        );
    }

    #[test]
    fn unmap_mode_does_not_add_expression_or_identifier_provenance() {
        let mut parse = Parse::default();
        let mut list = IdList::default();
        let expr_id = ExprId(7);
        let list_id = IdListId(2);
        let targets = [
            RenameTarget::Expression(expr_id),
            RenameTarget::Identifier {
                list: list_id,
                item: 1,
            },
        ];
        let original = token(b"old", 3);
        for target in targets {
            parse.tail.rename_tokens.map(target, original).unwrap();
        }
        parse.tail.mode = ParseMode::Unmap;
        let replacement = token(b"new", 19);
        for (expr_id, list_id) in [(None, None), (Some(expr_id), Some(list_id))] {
            token_expr(&mut parse, TokenKind::Id, replacement, expr_id).unwrap();
            parser_add_expr_id_list_term(
                &mut parse,
                &mut list,
                replacement,
                false,
                false,
                false,
                list_id,
            )
            .unwrap();
        }
        assert_eq!(list.0.len(), 2);
        for target in targets {
            assert_eq!(parse.tail.rename_tokens.unmap(target), Some(original));
            assert_eq!(parse.tail.rename_tokens.lookup(target), None);
        }
    }

    #[test]
    fn create_lookaside_bypasses_the_pool_until_all_parse_disables_are_restored() {
        let mut memory = DbMemory::new(core::malloc::Heap::new(true), Default::default());
        memory.configure_lookaside(32, 2).unwrap();
        let conn = memory.memory();
        let mut parse = Parse::default();
        let slot = conn.allocate(8).unwrap();
        assert_eq!(memory.lookaside_status(false).0, 1);
        drop(slot);
        let mut create = disable_lookaside(&mut parse, &mut memory);
        create.constraint_name = Some(token(b"first", 0));
        assert!(disable_lookaside(&mut parse, &mut memory)
            .constraint_name
            .is_none());
        for _ in 0..parse.disable_lookaside {
            let heap = conn.allocate(8).unwrap();
            assert_eq!(memory.lookaside_status(false).0, 0);
            drop(heap);
            memory.lookaside_enable();
        }
        let slot = conn.allocate(8).unwrap();
        assert_eq!(memory.lookaside_status(false).0, 1);
        drop(slot);
        assert_eq!(create.constraint_name, Some(token(b"first", 0)));
    }

    #[test]
    fn null_test_folds_signed_literals_but_not_null_or_identifier() {
        let mut parse = Parse::default();
        let literal = token_expr(&mut parse, TokenKind::Integer, token(b"9", 1), None).unwrap();
        let mut signed = Expr::new(
            ExprOp::Token(TokenKind::UMinus.code()),
            ExprOrigin::Offset(0),
        );
        signed.left = Some(Box::new(literal));
        signed.height = 2;
        let right = Expr::new(
            ExprOp::Token(TokenKind::Null.code()),
            ExprOrigin::Offset(11),
        );
        let folded = p_expr_is(&mut parse, IsOperator::IsNot, signed, right, 2).unwrap();
        assert!(matches!(folded.literal, ExprLiteral::Integer(1)));
        assert!(folded.always_true());
        assert_eq!(folded.op2, 1);
        assert_eq!(parse.cleanup.len(), 2);

        let null = Expr::new(ExprOp::Token(TokenKind::Null.code()), ExprOrigin::Offset(0));
        let test = p_expr_is_null(&mut parse, NullTest::IsNull, null, 2).unwrap();
        assert_eq!(test.op, ExprOp::Token(TokenKind::IsNull.code()));
        assert_eq!(test.height, 2);
        let error = p_expr_is_null(&mut parse, NullTest::NotNull, test, 2).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"Expression tree is too large (maximum depth 2)"
        );

        let mut expr = Expr::new(ExprOp::Token(TokenKind::Id.code()), ExprOrigin::Offset(0));
        expr.height = i32::MAX;
        let error = p_expr_is_null(&mut parse, NullTest::IsNull, expr, i32::MAX).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"Expression tree is too large (maximum depth 2147483647)"
        );
    }

    #[test]
    fn cleanup_fault_during_reduction_latches_oom_and_interrupts_active_vm() {
        use core::global::SQLITE3_CONFIG;
        use core::malloc::Heap;
        use core::sqliteint::InterruptFlag;
        use std::sync::Arc;
        use std::thread;

        struct FoldNull {
            parse: Parse<'static>,
            memory: ConnectionMemory,
        }

        impl GrammarActions<'static> for FoldNull {
            type Value = Expr;

            fn reduce(
                &mut self,
                reduction: Reduction<'static>,
                rhs: &mut [StackEntry<'static, Expr>],
            ) -> Result<Minor<'static, Expr>, ParseError> {
                match reduction.rule.number() {
                    185 => {
                        let Minor::Token(token) = rhs[0].take_minor() else {
                            unreachable!("expected integer token");
                        };
                        let expr = token_expr(&mut self.parse, TokenKind::Integer, token, None)?;
                        Ok(Minor::Nonterminal(expr))
                    }
                    208 => {
                        let Minor::Nonterminal(operand) = rhs[0].take_minor() else {
                            unreachable!("expected null-test operand");
                        };
                        let expr = p_expr_is_null(&mut self.parse, NullTest::IsNull, operand, 10)?;
                        Ok(Minor::Nonterminal(expr))
                    }
                    _ => Ok(Minor::Empty),
                }
            }

            fn connection_memory(&self) -> Option<&ConnectionMemory> {
                Some(&self.memory)
            }
        }

        let interrupt = Arc::new(InterruptFlag::default());
        let mut db = DbMemory::new(Heap::new(true), interrupt.clone());
        db.set_vm_depth(1);
        let mut actions = FoldNull {
            parse: Parse::default(),
            memory: db.memory(),
        };
        let mut parser = Parser::default();
        for lookahead in [
            input(TokenKind::Select, b"SELECT"),
            input(TokenKind::Integer, b"1"),
            input(TokenKind::IsNull, b"ISNULL"),
        ] {
            parser.step(lookahead, &mut actions).unwrap();
        }
        let owner = thread::current().id();
        let old = SQLITE3_CONFIG
            .write()
            .unwrap()
            .fault_hook
            .replace(Arc::new(move |probe| {
                if probe == 300 && thread::current().id() == owner {
                    ResultCode::ERROR
                } else {
                    ResultCode::OK
                }
            }));
        let result = parser.step(input(TokenKind::Semi, b";"), &mut actions);
        SQLITE3_CONFIG.write().unwrap().fault_hook = old;
        assert_eq!(result.unwrap_err().error.code, ResultCode::NOMEM);
        assert!(db.malloc_failed());
        assert!(interrupt.load());
        assert!(actions.parse.cleanup.is_empty());
    }

    #[test]
    fn compound_flags_successors_limits_and_misplaced_limit() {
        let mut select = Select {
            compound_op: Some(CompoundOp::Except),
            row_estimate: 22,
            prior: Some(Box::new(Select {
                row_estimate: 11,
                ..Select::default()
            })),
            ..Select::default()
        };
        let err = parser_double_link_select(&mut select, 1).unwrap_err();
        assert_eq!(err.message_bytes(), b"too many terms in compound SELECT");
        select.flags.insert(SelectFlags::MULTI_VALUE);
        assert!(
            attach_with_to_select(Some(&mut select), Some(With::default()), 1)
                .unwrap()
                .is_some()
        );
        assert!(select.with.is_some());
        assert!(compound_terms(&select).all(|(term, _)| term.flags.contains(SelectFlags::COMPOUND)));
        assert_eq!(
            compound_terms(&select)
                .map(|(term, next)| (term.row_estimate, next.map(|next| next.row_estimate)))
                .collect::<Vec<_>>(),
            [(22, None), (11, Some(22))]
        );

        select.prior.as_deref_mut().unwrap().limit = Some(Expr::new(
            ExprOp::Token(TokenKind::Integer.code()),
            ExprOrigin::Offset(0),
        ));
        let err = parser_double_link_select(&mut select, 0).unwrap_err();
        assert_eq!(
            err.message_bytes(),
            b"LIMIT clause should come after EXCEPT not before"
        );
        select.flags.remove(SelectFlags::MULTI_VALUE);
        let err = parser_double_link_select(&mut select, 1).unwrap_err();
        assert_eq!(err.message_bytes(), b"too many terms in compound SELECT");
    }

    #[test]
    fn legacy_identifier_list_discards_modifiers_and_keeps_provenance() {
        let mut list = IdList::default();
        let mut parse = Parse::default();
        let name = token(b"`a``b`", 3);
        let error =
            parser_add_expr_id_list_term(&mut parse, &mut list, name, true, false, false, None)
                .unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"syntax error after column name \"`a``b`\""
        );
        let list_id = IdListId(2);
        parse.tail.mode = ParseMode::Rename;
        parser_add_expr_id_list_term(
            &mut parse,
            &mut list,
            name,
            false,
            true,
            true,
            Some(list_id),
        )
        .unwrap();
        assert_eq!(&*list.0[1].name, b"a`b");
        assert_eq!(
            parse.tail.rename_tokens.lookup(RenameTarget::Identifier {
                list: list_id,
                item: 1
            }),
            Some(name),
        );
    }
}
