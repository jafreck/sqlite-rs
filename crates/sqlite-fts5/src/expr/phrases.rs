//! MATCH grammar actions and phrase metadata for a live expression cursor.

use crate::buffer::{fts5_poslist_writer_append, PoslistView};
use crate::config::fts5_dequote;
use crate::index::{
    format::Fts5Index,
    query::{
        sqlite3_fts5_index_iter_clear_tokendata, sqlite3_fts5_index_iter_write_tokendata,
        sqlite3_fts5_iter_close, sqlite3_fts5_iter_posting, sqlite3_fts5_iter_token, Fts5QueryIter,
        Fts5TokenLocation,
    },
};
use crate::spine::{
    Fts5Config, Fts5Detail, Fts5Token, Fts5TokenCallback, Fts5TokenizeInput, Fts5TokenizeMode,
    Fts5Tokenizer,
};
use crate::types::{
    fts5_pos2column, fts5_pos2offset, Fts5Buffer, Fts5Colset, Fts5PoslistWriter,
    FTS5_DEFAULT_NEARDIST, FTS5_MAX_TOKEN_SIZE,
};
use core::sqliteint::{DbError, DbResult, Encoding, ResultCode, SqlHost};
use std::{
    cmp::Ordering,
    collections::VecDeque,
    ops::{ControlFlow, Range},
};

pub const SQLITE_FTS5_MAX_EXPR_DEPTH: usize = 256;

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn query_length(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len())
}

fn dequoted(token: &[u8]) -> DbResult<Vec<u8>> {
    let mut bytes = copy_bytes(&token[..query_length(token)])?;
    fts5_dequote(&mut bytes);
    Ok(bytes)
}

fn token_error(prefix: &[u8], token: &[u8], suffix: &[u8]) -> DbError {
    let mut message = Vec::new();
    let token = &token[..query_length(token)];
    if let Err(error) = message.try_reserve_exact(
        prefix
            .len()
            .saturating_add(token.len())
            .saturating_add(suffix.len()),
    ) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(token);
    message.extend_from_slice(suffix);
    DbError::from_bytes(ResultCode::ERROR, message)
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn token_range() -> DbError {
    DbError::new(ResultCode::RANGE, "FTS5 phrase or token index out of range")
}

#[derive(Debug)]
pub struct Fts5ExprToken {
    full: Vec<u8>,
    query_len: usize,
}

impl Fts5ExprToken {
    fn new(bytes: &[u8], token_data: bool) -> DbResult<Self> {
        let bytes = &bytes[..bytes.len().min(FTS5_MAX_TOKEN_SIZE)];
        Ok(Self {
            full: copy_bytes(bytes)?,
            query_len: if token_data {
                query_length(bytes)
            } else {
                bytes.len()
            },
        })
    }

    pub fn full(&self) -> &[u8] {
        &self.full
    }

    pub fn query(&self) -> &[u8] {
        &self.full[..self.query_len]
    }

    fn matches(&self, query: &[u8], prefix: bool) -> bool {
        if prefix {
            query.starts_with(self.query())
        } else {
            query == self.query()
        }
    }
}

#[derive(Debug)]
pub struct Fts5ExprTerm {
    pub token: Fts5ExprToken,
    /// Reverse callback order, as in SQLite's prepend-only synonym chain.
    pub synonyms: VecDeque<Fts5ExprToken>,
    pub prefix: bool,
    pub first: bool,
}

#[derive(Debug, Default)]
pub struct Fts5ExprPhrase {
    pub terms: Vec<Fts5ExprTerm>,
}

pub(crate) type QueryTokenizer<'a> =
    dyn FnMut(Fts5TokenizeInput<'_>, &mut Fts5TokenCallback<'_>) -> DbResult<ControlFlow<()>> + 'a;

impl Fts5ExprPhrase {
    /// Append one bare or quoted grammar token using the query tokenizer.
    pub fn parse_term(
        append: Option<Self>,
        token: &[u8],
        prefix: bool,
        token_data: bool,
        locale: Option<&[u8]>,
        tokenizer: &dyn Fts5Tokenizer,
    ) -> DbResult<Self> {
        Self::parse_term_with(
            append,
            token,
            prefix,
            token_data,
            locale,
            &mut |input, emit| tokenizer.tokenize(input, emit),
        )
    }

    pub(crate) fn parse_term_with(
        append: Option<Self>,
        token: &[u8],
        prefix: bool,
        token_data: bool,
        locale: Option<&[u8]>,
        tokenize: &mut QueryTokenizer<'_>,
    ) -> DbResult<Self> {
        let text = dequoted(token)?;
        let mut phrase = append.unwrap_or_default();
        let mut callback_error: Option<DbError> = None;
        let result = tokenize(
            Fts5TokenizeInput {
                mode: if prefix {
                    Fts5TokenizeMode::QueryPrefix
                } else {
                    Fts5TokenizeMode::Query
                },
                text: &text,
                locale,
            },
            &mut |token| {
                if let Some(error) = &callback_error {
                    return Err(error.clone());
                }
                if let Err(error) = phrase.push_token(token, token_data) {
                    callback_error = Some(error.clone());
                    return Err(error);
                }
                Ok(ControlFlow::Continue(()))
            },
        );
        let _flow = result?;
        if let Some(error) = callback_error {
            return Err(error);
        }
        if let Some(last) = phrase.terms.last_mut() {
            last.prefix = prefix;
        }
        Ok(phrase)
    }

    fn push_token(&mut self, token: Fts5Token<'_>, token_data: bool) -> DbResult<()> {
        let bytes = Fts5ExprToken::new(token.text, token_data)?;
        if token.flags & Fts5Token::COLOCATED != 0 {
            if let Some(term) = self.terms.last_mut() {
                term.synonyms.try_reserve(1)?;
                term.synonyms.push_front(bytes);
                return Ok(());
            }
        }
        self.terms.try_reserve(1)?;
        self.terms.push(Fts5ExprTerm {
            token: bytes,
            synonyms: VecDeque::new(),
            prefix: false,
            first: false,
        });
        Ok(())
    }

    pub fn set_caret(&mut self) {
        if let Some(term) = self.terms.first_mut() {
            term.first = true;
        }
    }

    fn clone_for_query(&self, token_data: bool) -> DbResult<Self> {
        let mut phrase = Self::default();
        phrase.terms.try_reserve_exact(self.terms.len())?;
        for term in &self.terms {
            let mut synonyms = VecDeque::new();
            synonyms.try_reserve_exact(term.synonyms.len())?;
            // Cloning in SQLite replays the existing chain through the prepend callback.
            for synonym in term.synonyms.iter().rev() {
                synonyms.push_back(Fts5ExprToken::new(synonym.full(), token_data)?);
            }
            phrase.terms.push(Fts5ExprTerm {
                token: Fts5ExprToken::new(term.token.full(), token_data)?,
                synonyms,
                prefix: term.prefix,
                first: term.first,
            });
        }
        Ok(phrase)
    }
}

#[derive(Debug)]
pub struct Fts5ExprNearset {
    phrases: Vec<Fts5ExprPhrase>,
    distance: i32,
    columns: Option<Fts5Colset>,
}

impl Fts5ExprNearset {
    pub fn new(phrase: Fts5ExprPhrase) -> DbResult<Self> {
        let mut phrases = Vec::new();
        phrases.try_reserve_exact(1)?;
        phrases.push(phrase);
        Ok(Self {
            phrases,
            distance: 0,
            columns: None,
        })
    }

    pub fn push_phrase(&mut self, phrase: Fts5ExprPhrase) -> DbResult<()> {
        if phrase.terms.is_empty() {
            return Ok(());
        }
        let last = self
            .phrases
            .last_mut()
            .expect("nearset contains at least one phrase");
        if last.terms.is_empty() {
            *last = phrase;
        } else {
            self.phrases.try_reserve(1)?;
            self.phrases.push(phrase);
        }
        Ok(())
    }

    pub fn parse_near(token: &[u8]) -> DbResult<()> {
        if token == b"NEAR" {
            Ok(())
        } else {
            Err(token_error(b"fts5: syntax error near \"", token, b"\""))
        }
    }

    pub fn set_distance(&mut self, token: &[u8]) -> DbResult<()> {
        let mut distance = 0;
        for &byte in token {
            if !byte.is_ascii_digit() {
                return Err(token_error(b"expected integer, got \"", token, b"\""));
            }
            if distance < 214_748_363 {
                distance = distance * 10 + i32::from(byte - b'0');
            }
        }
        self.distance = if token.is_empty() {
            FTS5_DEFAULT_NEARDIST
        } else {
            distance
        };
        Ok(())
    }
}

pub fn parse_colset(config: &Fts5Config, set: &mut Fts5Colset, token: &[u8]) -> DbResult<()> {
    let name = dequoted(token)?;
    let column = config
        .columns
        .iter()
        .position(|col| col.name.eq_ignore_ascii_case(&name))
        .ok_or_else(|| token_error(b"no such column: ", &name, b""))?;
    let column = i32::try_from(column).map_err(|_| token_range())?;
    if let Err(index) = set.columns.binary_search(&column) {
        set.columns.try_reserve(1)?;
        set.columns.insert(index, column);
    }
    Ok(())
}

pub fn invert_colset(config: &Fts5Config, set: Fts5Colset) -> DbResult<Fts5Colset> {
    let count = i32::try_from(config.columns.len()).map_err(|_| token_range())?;
    let mut columns = Vec::new();
    columns.try_reserve_exact(config.columns.len().saturating_sub(set.columns.len()))?;
    let mut old = set.columns.into_iter().peekable();
    for column in 0..count {
        if old.peek() == Some(&column) {
            old.next();
        } else {
            columns.try_reserve(1)?;
            columns.push(column);
        }
    }
    Ok(Fts5Colset { columns })
}

fn clone_colset(set: &Fts5Colset) -> DbResult<Fts5Colset> {
    let mut columns = Vec::new();
    columns.try_reserve_exact(set.columns.len())?;
    columns.extend_from_slice(&set.columns);
    Ok(Fts5Colset { columns })
}

fn merge_colset(set: &mut Fts5Colset, filter: &Fts5Colset) {
    let mut other = filter.columns.iter().copied().peekable();
    set.columns.retain(|column| {
        while other.peek().is_some_and(|next| next < column) {
            other.next();
        }
        other.peek() == Some(column)
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fts5ExprOperator {
    And,
    Or,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fts5ExprAccess {
    Eof,
    Term,
    String,
}

#[derive(Debug)]
enum ParseNode {
    Near(Fts5ExprAccess, Fts5ExprNearset),
    Boolean(Fts5ExprOperator, Vec<Fts5ParseNode>),
}

#[derive(Debug)]
pub struct Fts5ParseNode {
    node: ParseNode,
    height: usize,
}

fn assign_access(near: &Fts5ExprNearset) -> Fts5ExprAccess {
    match near.phrases.as_slice() {
        [phrase] => match phrase.terms.as_slice() {
            [term] if term.synonyms.is_empty() && !term.first => Fts5ExprAccess::Term,
            [] => Fts5ExprAccess::Eof,
            _ => Fts5ExprAccess::String,
        },
        _ => Fts5ExprAccess::String,
    }
}

impl Fts5ParseNode {
    pub fn near(near: Fts5ExprNearset, detail: Fts5Detail, phrase_to_and: bool) -> DbResult<Self> {
        let phrase = &near.phrases[0];
        if phrase_to_and && near.phrases.len() == 1 && phrase.terms.len() > 1 {
            return Self::phrase_to_and(near);
        }
        if detail != Fts5Detail::Full
            && (near.phrases.len() != 1
                || phrase.terms.len() > 1
                || phrase.terms.first().is_some_and(|term| term.first))
        {
            let message = if near.phrases.len() == 1 {
                "fts5: phrase queries are not supported (detail!=full)"
            } else {
                "fts5: NEAR queries are not supported (detail!=full)"
            };
            return Err(DbError::new(ResultCode::ERROR, message));
        }
        Ok(Self {
            node: ParseNode::Near(assign_access(&near), near),
            height: 0,
        })
    }

    fn phrase_to_and(near: Fts5ExprNearset) -> DbResult<Self> {
        let phrase = near
            .phrases
            .into_iter()
            .next()
            .expect("single-phrase nearset");
        let mut children = Vec::new();
        children.try_reserve_exact(phrase.terms.len())?;
        for term in phrase.terms {
            let mut phrase = Fts5ExprPhrase::default();
            phrase.terms.try_reserve_exact(1)?;
            phrase.terms.push(Fts5ExprTerm {
                token: term.token,
                synonyms: VecDeque::new(),
                prefix: false,
                first: false,
            });
            children.push(Self {
                node: ParseNode::Near(Fts5ExprAccess::Term, Fts5ExprNearset::new(phrase)?),
                height: 0,
            });
        }
        Ok(Self {
            node: ParseNode::Boolean(Fts5ExprOperator::And, children),
            height: 1,
        })
    }

    pub fn boolean(
        op: Fts5ExprOperator,
        left: Option<Self>,
        right: Option<Self>,
    ) -> DbResult<Option<Self>> {
        match (left, right) {
            (Some(left), Some(right)) => Self::combine(op, left, right).map(Some),
            (left, right) => Ok(left.or(right)),
        }
    }

    fn add_children(children: &mut Vec<Self>, op: Fts5ExprOperator, node: Self) -> DbResult<()> {
        match node.node {
            ParseNode::Boolean(child_op, sub) if op != Fts5ExprOperator::Not && op == child_op => {
                children.try_reserve(sub.len())?;
                children.extend(sub);
            }
            _ => {
                children.try_reserve(1)?;
                children.push(node);
            }
        }
        Ok(())
    }

    fn combine(op: Fts5ExprOperator, left: Self, right: Self) -> DbResult<Self> {
        let mut children = Vec::new();
        Self::add_children(&mut children, op, left)?;
        Self::add_children(&mut children, op, right)?;
        let height = 1 + children.iter().map(|child| child.height).max().unwrap_or(0);
        if height > SQLITE_FTS5_MAX_EXPR_DEPTH {
            return Err(DbError::new(ResultCode::ERROR,
                format!("fts5 expression tree is too large (maximum depth {SQLITE_FTS5_MAX_EXPR_DEPTH})")));
        }
        Ok(Self {
            node: ParseNode::Boolean(op, children),
            height,
        })
    }

    pub fn implicit_and(mut left: Self, right: Self) -> DbResult<Self> {
        if right.is_eof() {
            return Ok(left);
        }
        if left.is_eof() {
            return Ok(right);
        }
        if let ParseNode::Boolean(Fts5ExprOperator::And, children) = &mut left.node {
            if let Some(last) = children.last_mut() {
                if last.is_eof() {
                    *last = right;
                    left.height = left.height.max(last.height + 1);
                    return Ok(left);
                }
            }
        }
        Self::combine(Fts5ExprOperator::And, left, right)
    }

    fn is_eof(&self) -> bool {
        matches!(self.node, ParseNode::Near(Fts5ExprAccess::Eof, _))
    }

    pub fn set_colset(&mut self, filter: &Fts5Colset, detail: Fts5Detail) -> DbResult<()> {
        if detail == Fts5Detail::None {
            return Err(DbError::new(
                ResultCode::ERROR,
                "fts5: column queries are not supported (detail=none)",
            ));
        }
        self.apply_colset(filter)
    }

    fn apply_colset(&mut self, filter: &Fts5Colset) -> DbResult<()> {
        match &mut self.node {
            ParseNode::Near(access, near) if *access != Fts5ExprAccess::Eof => {
                if let Some(columns) = &mut near.columns {
                    merge_colset(columns, filter);
                    if columns.columns.is_empty() {
                        *access = Fts5ExprAccess::Eof;
                    }
                } else {
                    near.columns = Some(clone_colset(filter)?);
                }
            }
            ParseNode::Boolean(_, children) => {
                for child in children {
                    child.apply_colset(filter)?;
                }
            }
            ParseNode::Near(_, _) => {}
        }
        Ok(())
    }
}

pub type Fts5ExprNodeId = usize;

#[derive(Debug)]
pub enum Fts5ExprNode {
    Near {
        access: Fts5ExprAccess,
        phrases: Range<usize>,
        distance: i32,
        columns: Option<Fts5Colset>,
    },
    Boolean {
        op: Fts5ExprOperator,
        children: Vec<Fts5ExprNodeId>,
    },
}

#[derive(Debug)]
pub struct Fts5Expr {
    pub(super) detail: Fts5Detail,
    pub(super) token_data: bool,
    pub(super) root: Fts5ExprNodeId,
    pub(super) nodes: Vec<Fts5ExprNode>,
    pub(super) phrases: Vec<(Fts5ExprNodeId, Fts5ExprPhrase)>,
}

impl Fts5Expr {
    /// Finish the grammar actions and number surviving phrases in input order.
    pub fn parse_finished(root: Fts5ParseNode, config: &Fts5Config) -> DbResult<Self> {
        Self::from_parse_node(root, config.detail, config.token_data)
    }

    fn from_parse_node(
        root: Fts5ParseNode,
        detail: Fts5Detail,
        token_data: bool,
    ) -> DbResult<Self> {
        let mut expr = Self {
            detail,
            token_data,
            root: 0,
            nodes: Vec::new(),
            phrases: Vec::new(),
        };
        expr.root = expr.push_node(root)?;
        Ok(expr)
    }

    fn push_node(&mut self, node: Fts5ParseNode) -> DbResult<Fts5ExprNodeId> {
        self.nodes.try_reserve(1)?;
        let node = match node.node {
            ParseNode::Near(access, near) => {
                let first = self.phrases.len();
                let node = self.nodes.len();
                self.phrases.try_reserve(near.phrases.len())?;
                self.phrases
                    .extend(near.phrases.into_iter().map(|phrase| (node, phrase)));
                Fts5ExprNode::Near {
                    access,
                    phrases: first..self.phrases.len(),
                    distance: near.distance,
                    columns: near.columns,
                }
            }
            ParseNode::Boolean(op, children) => {
                let mut ids = Vec::new();
                ids.try_reserve_exact(children.len())?;
                for child in children {
                    ids.push(self.push_node(child)?);
                }
                self.nodes.try_reserve(1)?;
                Fts5ExprNode::Boolean { op, children: ids }
            }
        };
        let id = self.nodes.len();
        self.nodes.push(node);
        Ok(id)
    }

    pub fn root(&self) -> Fts5ExprNodeId {
        self.root
    }

    pub fn node(&self, id: Fts5ExprNodeId) -> &Fts5ExprNode {
        &self.nodes[id]
    }

    pub fn phrase(&self, phrase: usize) -> &Fts5ExprPhrase {
        &self.phrases[phrase].1
    }

    pub fn phrase_count(&self) -> usize {
        self.phrases.len()
    }

    pub fn phrase_size(&self, phrase: i32) -> usize {
        self.phrase_index(phrase)
            .map_or(0, |phrase| self.phrase(phrase).terms.len())
    }

    fn phrase_index(&self, phrase: i32) -> DbResult<usize> {
        usize::try_from(phrase)
            .ok()
            .filter(|&phrase| phrase < self.phrase_count())
            .ok_or_else(token_range)
    }

    fn token_index(&self, phrase: usize, token: i32) -> DbResult<usize> {
        usize::try_from(token)
            .ok()
            .filter(|&token| token < self.phrase(phrase).terms.len())
            .ok_or_else(token_range)
    }

    pub fn query_token(&self, phrase: i32, token: i32) -> DbResult<&[u8]> {
        let phrase = self.phrase_index(phrase)?;
        let token = self.token_index(phrase, token)?;
        Ok(self.phrase(phrase).terms[token].token.full())
    }

    pub fn clone_phrase(&self, phrase: i32) -> DbResult<Self> {
        let (node, phrase) = &self.phrases[self.phrase_index(phrase)?];
        let Fts5ExprNode::Near { columns, .. } = self.node(*node) else {
            return Err(misuse("FTS5 phrase does not belong to a leaf"));
        };
        let mut near = Fts5ExprNearset::new(phrase.clone_for_query(self.token_data)?)?;
        near.columns = columns.as_ref().map(clone_colset).transpose()?;
        let access = match assign_access(&near) {
            Fts5ExprAccess::Eof => Fts5ExprAccess::String,
            access => access,
        };
        Self::from_parse_node(
            Fts5ParseNode {
                node: ParseNode::Near(access, near),
                height: 0,
            },
            self.detail,
            self.token_data,
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fts5ExprMatch {
    Eof,
    Candidate(i64),
    Match(i64),
}

impl Fts5ExprMatch {
    pub fn rowid(self) -> Option<i64> {
        match self {
            Self::Eof => None,
            Self::Candidate(rowid) | Self::Match(rowid) => Some(rowid),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fts5ExprOrder {
    Ascending,
    Descending,
}

impl Fts5ExprOrder {
    pub fn compare(self, left: i64, right: i64) -> Ordering {
        match self {
            Self::Ascending => left.cmp(&right),
            Self::Descending => right.cmp(&left),
        }
    }
}

/// Node-level first/next dispatch belongs to the expression evaluator.
/// `from`, when present, is an inclusive seek in the cursor's iteration order.
pub trait Fts5ExprIteration {
    fn first(&mut self, cursor: &mut Fts5ExprCursor, node: Fts5ExprNodeId) -> DbResult<()>;
    fn next(
        &mut self,
        cursor: &mut Fts5ExprCursor,
        node: Fts5ExprNodeId,
        from: Option<i64>,
    ) -> DbResult<()>;
}

pub struct Fts5ExprIndex<'a> {
    pub index: &'a mut Fts5Index,
    pub host: &'a mut dyn SqlHost,
    pub config: &'a mut Fts5Config,
    pub encoding: Encoding,
}

struct PhraseState {
    poslist: Fts5Buffer,
    poslist_len: usize,
    collist: Fts5Buffer,
    // Each term has one iterator slot for its primary token, then its synonyms.
    iters: Vec<Vec<Option<Fts5QueryIter>>>,
}

#[derive(Clone, Default)]
struct NodeState {
    rowid: i64,
    matched: Option<bool>,
}

pub struct Fts5ExprCursor {
    expr: std::sync::Arc<Fts5Expr>,
    order: Fts5ExprOrder,
    nodes: Vec<NodeState>,
    phrases: Vec<PhraseState>,
}

#[derive(Debug, Default)]
pub struct Fts5PoslistPopulator {
    writer: Fts5PoslistWriter,
    miss: bool,
    ok: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct Fts5ExprInstance {
    pub rowid: i64,
    pub phrase: i32,
    pub column: i32,
    pub offset: i32,
}

impl Fts5ExprCursor {
    pub fn new(expr: std::sync::Arc<Fts5Expr>) -> DbResult<Self> {
        let mut nodes = Vec::new();
        nodes.try_reserve_exact(expr.nodes.len())?;
        nodes.resize(expr.nodes.len(), NodeState::default());
        let mut phrases = Vec::new();
        phrases.try_reserve_exact(expr.phrase_count())?;
        for (_, phrase) in &expr.phrases {
            let mut iters = Vec::new();
            iters.try_reserve_exact(phrase.terms.len())?;
            for term in &phrase.terms {
                let mut slots = Vec::new();
                let count = 1 + term.synonyms.len();
                slots.try_reserve_exact(count)?;
                slots.resize_with(count, || None);
                iters.push(slots);
            }
            phrases.push(PhraseState {
                poslist: Fts5Buffer::default(),
                poslist_len: 0,
                collist: Fts5Buffer::default(),
                iters,
            });
        }
        Ok(Self {
            expr,
            order: Fts5ExprOrder::Ascending,
            nodes,
            phrases,
        })
    }

    pub fn expression(&self) -> &Fts5Expr {
        &self.expr
    }

    pub(super) fn shared_expression(&self) -> std::sync::Arc<Fts5Expr> {
        self.expr.clone()
    }

    pub fn order(&self) -> Fts5ExprOrder {
        self.order
    }

    pub fn node_match(&self, node: Fts5ExprNodeId) -> Fts5ExprMatch {
        let state = &self.nodes[node];
        match state.matched {
            None => Fts5ExprMatch::Eof,
            Some(false) => Fts5ExprMatch::Candidate(state.rowid),
            Some(true) => Fts5ExprMatch::Match(state.rowid),
        }
    }

    pub fn set_node_match(&mut self, node: Fts5ExprNodeId, state: Fts5ExprMatch) {
        let node = &mut self.nodes[node];
        if let Some(rowid) = state.rowid() {
            node.rowid = rowid;
        }
        node.matched = match state {
            Fts5ExprMatch::Eof => None,
            Fts5ExprMatch::Candidate(_) => Some(false),
            Fts5ExprMatch::Match(_) => Some(true),
        };
    }

    pub(super) fn set_node_rowid(&mut self, node: Fts5ExprNodeId, rowid: i64) {
        self.nodes[node].rowid = rowid;
    }

    pub(super) fn node_rowid(&self, node: Fts5ExprNodeId) -> i64 {
        self.nodes[node].rowid
    }

    pub fn term_iters(
        &mut self,
        phrase: usize,
        term: usize,
    ) -> &mut [Option<Fts5QueryIter>] {
        &mut self.phrases[phrase].iters[term]
    }

    pub fn set_poslist(&mut self, phrase: usize, positions: &[u8]) -> DbResult<()> {
        let state = &mut self.phrases[phrase];
        let initialized = state.poslist.bytes.len();
        if positions.len() > initialized {
            state.poslist.grow(positions.len() - initialized)?;
            state.poslist.bytes.resize(positions.len(), 0);
        }
        // NEAR rewrites only the prefix, leaving initialized bytes past the logical end.
        state.poslist.bytes[..positions.len()].copy_from_slice(positions);
        state.poslist_len = positions.len();
        Ok(())
    }

    pub(super) fn poslist_view(&self, phrase: usize) -> PoslistView<'_> {
        let state = &self.phrases[phrase];
        PoslistView {
            backing: &state.poslist.bytes,
            logical_len: state.poslist_len,
        }
    }

    pub fn first(
        &mut self,
        iteration: &mut impl Fts5ExprIteration,
        first: i64,
        last: i64,
        order: Fts5ExprOrder,
    ) -> DbResult<()> {
        self.order = order;
        let root = self.expr.root;
        let result = (|| {
            iteration.first(self, root)?;
            if self
                .rowid()
                .is_some_and(|rowid| order.compare(rowid, first).is_lt())
            {
                iteration.next(self, root, Some(first))?;
            }
            self.skip_candidates(iteration)
        })();
        self.apply_end_bound(last);
        result
    }

    pub fn next(&mut self, iteration: &mut impl Fts5ExprIteration, last: i64) -> DbResult<()> {
        if !matches!(self.node_match(self.expr.root), Fts5ExprMatch::Match(_)) {
            return Err(misuse(
                "FTS5 expression cursor is not positioned on a match",
            ));
        }
        let result = iteration
            .next(self, self.expr.root, None)
            .and_then(|()| self.skip_candidates(iteration));
        self.apply_end_bound(last);
        result
    }

    fn skip_candidates(&mut self, iteration: &mut impl Fts5ExprIteration) -> DbResult<()> {
        let root = self.expr.root;
        while matches!(self.node_match(root), Fts5ExprMatch::Candidate(_)) {
            iteration.next(self, root, None)?;
        }
        Ok(())
    }

    fn apply_end_bound(&mut self, last: i64) {
        if self
            .rowid()
            .is_some_and(|rowid| self.order.compare(rowid, last).is_gt())
        {
            self.set_node_match(self.expr.root, Fts5ExprMatch::Eof);
        }
    }

    pub fn eof(&self) -> bool {
        self.node_match(self.expr.root) == Fts5ExprMatch::Eof
    }

    pub fn rowid(&self) -> Option<i64> {
        self.node_match(self.expr.root).rowid()
    }

    fn phrase_on_row(&self, phrase: usize) -> Option<i64> {
        let rowid = self.node_match(self.expr.phrases[phrase].0).rowid()?;
        (self.rowid() == Some(rowid)).then_some(rowid)
    }

    pub fn poslist(&self, phrase: i32) -> DbResult<Option<&[u8]>> {
        let phrase = self.expr.phrase_index(phrase)?;
        Ok(self.phrase_on_row(phrase).map(|_| {
            let list = self.poslist_view(phrase);
            &list.backing[..list.logical_len]
        }))
    }

    pub fn clear_poslists(&mut self, live: bool) -> DbResult<Vec<Fts5PoslistPopulator>> {
        if self.expr.detail == Fts5Detail::Full {
            return Err(misuse("FTS5 full-detail positions come from the index"));
        }
        let mut pops = Vec::new();
        pops.try_reserve_exact(self.phrases.len())?;
        for phrase in 0..self.phrases.len() {
            let miss = live
                && (self.phrase_on_row(phrase).is_none() || self.phrases[phrase].poslist_len == 0);
            if !miss {
                let state = &mut self.phrases[phrase];
                state.poslist.bytes.clear();
                state.poslist_len = 0;
            }
            pops.push(Fts5PoslistPopulator {
                miss,
                ..Default::default()
            });
        }
        Ok(pops)
    }

    pub fn populate_poslists(
        &mut self,
        pops: &mut [Fts5PoslistPopulator],
        tokenizer: &dyn Fts5Tokenizer,
        _rowid: i64,
        column: i32,
        text: Option<&[u8]>,
        locale: Option<&[u8]>,
    ) -> DbResult<()> {
        if self.expr.detail == Fts5Detail::Full || pops.len() != self.phrases.len() || column < 0 {
            return Err(misuse("invalid FTS5 position population"));
        }
        for ((node, phrase), pop) in self.expr.phrases.iter().zip(pops.iter_mut()) {
            let Fts5ExprNode::Near { columns, .. } = self.expr.node(*node) else {
                return Err(misuse("FTS5 phrase does not belong to a leaf"));
            };
            pop.ok = !pop.miss
                && !phrase.terms.is_empty()
                && columns
                    .as_ref()
                    .is_none_or(|set| set.columns.binary_search(&column).is_ok());
        }
        let Some(text) = text else { return Ok(()) };
        let rowid = self.nodes[self.expr.root].rowid;
        let mut offset = (i64::from(column) << 32) - 1;
        tokenizer
            .tokenize(
                Fts5TokenizeInput {
                    mode: Fts5TokenizeMode::Document,
                    text,
                    locale,
                },
                &mut |token| {
                    if token.flags & Fts5Token::COLOCATED == 0 {
                        offset = offset.checked_add(1).ok_or_else(token_range)?;
                    }
                    self.populate_token(pops, rowid, offset, token.text)?;
                    Ok(ControlFlow::Continue(()))
                },
            )
            .map(|_| ())
    }

    fn populate_token(
        &mut self,
        pops: &mut [Fts5PoslistPopulator],
        rowid: i64,
        offset: i64,
        full: &[u8],
    ) -> DbResult<()> {
        let query = &full[..full.len().min(FTS5_MAX_TOKEN_SIZE)];
        let query = if self.expr.token_data {
            &query[..query_length(query)]
        } else {
            query
        };
        for (phrase, pop) in pops.iter_mut().enumerate().filter(|(_, pop)| pop.ok) {
            let term = &self.expr.phrase(phrase).terms[0];
            let matching = if term.token.matches(query, term.prefix) {
                Some((0, term.prefix))
            } else {
                term.synonyms
                    .iter()
                    .position(|token| token.matches(query, false))
                    .map(|index| (index + 1, false))
            };
            if let Some((slot, prefix)) = matching {
                let state = &mut self.phrases[phrase];
                fts5_poslist_writer_append(&mut state.poslist, &mut pop.writer, offset)?;
                state.poslist_len = state.poslist.bytes.len();
                if self.expr.token_data || prefix {
                    let iter = state.iters[0][slot]
                        .as_mut()
                        .ok_or_else(|| misuse("FTS5 term has no index iterator"))?;
                    sqlite3_fts5_index_iter_write_tokendata(
                        iter,
                        self.expr.detail,
                        full,
                        rowid,
                        fts5_pos2column(offset),
                        fts5_pos2offset(offset),
                    )?;
                }
            }
        }
        Ok(())
    }

    fn clear_subtree_poslists(&mut self, node: Fts5ExprNodeId) {
        match self.shared_expression().node(node) {
            Fts5ExprNode::Near {
                access: Fts5ExprAccess::Eof,
                ..
            } => {}
            Fts5ExprNode::Near { phrases, .. } => self.phrases[phrases.start].poslist_len = 0,
            Fts5ExprNode::Boolean { children, .. } => {
                for &child in children {
                    self.clear_subtree_poslists(child);
                }
            }
        }
    }

    pub fn check_poslists(&mut self, rowid: i64) -> bool {
        self.check_node_poslists(self.expr.root, rowid)
    }

    fn check_node_poslists(&mut self, node: Fts5ExprNodeId, rowid: i64) -> bool {
        self.set_node_match(node, Fts5ExprMatch::Match(rowid));
        let matched = match self.shared_expression().node(node) {
            Fts5ExprNode::Near { phrases, .. } => self.phrases[phrases.start].poslist_len != 0,
            Fts5ExprNode::Boolean {
                op: Fts5ExprOperator::And,
                children,
            } => children
                .iter()
                .all(|&child| self.check_node_poslists(child, rowid)),
            Fts5ExprNode::Boolean {
                op: Fts5ExprOperator::Or,
                children,
            } => {
                let mut matched = false;
                for &child in children {
                    matched |= self.check_node_poslists(child, rowid);
                }
                return matched;
            }
            Fts5ExprNode::Boolean {
                op: Fts5ExprOperator::Not,
                children,
            } => {
                self.check_node_poslists(children[0], rowid)
                    && !self.check_node_poslists(children[1], rowid)
            }
        };
        if !matched {
            self.clear_subtree_poslists(node);
        }
        matched
    }

    pub fn phrase_collist(&mut self, phrase: i32) -> DbResult<Option<&[u8]>> {
        let phrase = self.expr.phrase_index(phrase)?;
        if self.expr.detail != Fts5Detail::Columns {
            return Err(misuse("FTS5 column lists require detail=column"));
        }
        let Some(rowid) = self.phrase_on_row(phrase) else {
            return Ok(None);
        };
        let state = &mut self.phrases[phrase];
        if state.poslist_len == 0 {
            return Ok(None);
        }
        let slots = &state.iters[0];
        if let [slot] = slots.as_slice() {
            let posting = sqlite3_fts5_iter_posting(
                slot.as_ref()
                    .ok_or_else(|| misuse("FTS5 term has no index iterator"))?,
            )?;
            return Ok(posting.map(|posting| posting.poslist));
        }

        let list = super::matching::term_poslist(slots, rowid)?;
        match list.backing {
            std::borrow::Cow::Borrowed(bytes) => Ok(Some(&bytes[..list.len])),
            std::borrow::Cow::Owned(bytes) => {
                state.collist.bytes = bytes;
                Ok(Some(&state.collist.bytes))
            }
        }
    }

    pub fn inst_token(
        &mut self,
        index: &mut Fts5ExprIndex<'_>,
        instance: Fts5ExprInstance,
        token: i32,
    ) -> DbResult<Option<&[u8]>> {
        let phrase = self.expr.phrase_index(instance.phrase)?;
        let term_index = self.expr.token_index(phrase, token)?;
        let term = &self.expr.phrase(phrase).terms[term_index];
        if !self.expr.token_data && !term.prefix {
            return Ok(Some(term.token.full()));
        }
        let offset = instance.offset.checked_add(token).ok_or_else(token_range)?;
        let iter = self.phrases[phrase].iters[term_index][0]
            .as_mut()
            .ok_or_else(|| misuse("FTS5 term has no index iterator"))?;
        sqlite3_fts5_iter_token(
            index.index,
            index.host,
            index.config,
            index.encoding,
            iter,
            Some(term.token.query()),
            Fts5TokenLocation {
                rowid: instance.rowid,
                column: instance.column,
                offset,
            },
        )
    }

    pub fn clear_tokens(&mut self) {
        for phrase in &mut self.phrases {
            if let Some(slots) = phrase.iters.first_mut() {
                for iter in slots.iter_mut().flatten() {
                    sqlite3_fts5_index_iter_clear_tokendata(iter, self.expr.detail);
                }
            }
        }
    }

    pub fn close(self, index: &mut Fts5Index, host: &mut dyn SqlHost) -> DbResult<()> {
        for iter in self
            .phrases
            .into_iter()
            .flat_map(|phrase| phrase.iters)
            .flatten()
            .flatten()
        {
            let _ = sqlite3_fts5_iter_close(index, host, iter);
        }
        Ok(())
    }
}

/// The Unix default profile does not register debug/test expression functions.
pub fn sqlite3_fts5_expr_init() -> DbResult<()> {
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use super::*;
    use crate::index::format::{Fts5IterOutput, Fts5PoslistSource};
    use crate::spine::{Fts5Column, Fts5TokenCallback};
    use core::sqliteint::{
        BlobId, BlobMode, PrepareFlags, StatementId, StepOutcome, Value, VariableNumber,
    };

    struct Script<'a> {
        mode: Fts5TokenizeMode,
        text: &'a [u8],
        locale: Option<&'a [u8]>,
        tokens: &'a [(&'a [u8], i32)],
        error: Option<DbError>,
    }

    impl Fts5Tokenizer for Script<'_> {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(
                (input.mode, input.text, input.locale),
                (self.mode, self.text, self.locale)
            );
            for &(text, flags) in self.tokens {
                if emit(Fts5Token {
                    text,
                    start: 0,
                    end: input.text.len(),
                    flags,
                })?
                .is_break()
                {
                    return Ok(ControlFlow::Break(()));
                }
            }
            self.error
                .as_ref()
                .map_or(Ok(ControlFlow::Continue(())), |error| Err(error.clone()))
        }
    }

    fn term(text: &[u8]) -> Fts5ExprPhrase {
        Fts5ExprPhrase::parse_term(
            None,
            text,
            false,
            false,
            None,
            &Script {
                mode: Fts5TokenizeMode::Query,
                text,
                locale: None,
                tokens: &[(text, 0)],
                error: None,
            },
        )
        .unwrap()
    }

    fn config(detail: Fts5Detail) -> Fts5Config {
        let mut config = Fts5Config::new(b"main".to_vec(), b"test".to_vec());
        config.detail = detail;
        config.columns = [b"title".as_slice(), b"body", b"meta"]
            .into_iter()
            .map(|name| Fts5Column {
                name: name.to_vec(),
                unindexed: false,
            })
            .collect();
        config
    }

    fn leaf(text: &[u8], detail: Fts5Detail) -> Fts5ParseNode {
        Fts5ParseNode::near(Fts5ExprNearset::new(term(text)).unwrap(), detail, false).unwrap()
    }

    #[test]
    fn query_tokenization_and_clone_keep_bytes_flags_and_synonym_order() {
        let oversized = vec![b'x'; FTS5_MAX_TOKEN_SIZE + 2];
        let tokens = &[
            (b"red\0annotations".as_slice(), 0),
            (b"pink\0x", Fts5Token::COLOCATED),
            (b"ruby", Fts5Token::COLOCATED),
            (&oversized, 0),
        ];
        let script = Script {
            mode: Fts5TokenizeMode::QueryPrefix,
            text: b"red\"blue",
            locale: Some(b"en\0x"),
            tokens,
            error: None,
        };
        let mut phrase = Fts5ExprPhrase::parse_term(
            None,
            b"\"red\"\"blue\"",
            true,
            true,
            script.locale,
            &script,
        )
        .unwrap();
        phrase.set_caret();
        assert_eq!(phrase.terms[0].token.query(), b"red");
        assert_eq!(phrase.terms[0].synonyms[0].query(), b"ruby");
        assert!(phrase.terms[0].first && !phrase.terms[0].prefix);
        assert!(phrase.terms[1].prefix);

        let mut config = config(Fts5Detail::Full);
        config.token_data = true;
        let mut root =
            Fts5ParseNode::near(Fts5ExprNearset::new(phrase).unwrap(), config.detail, false)
                .unwrap();
        root.set_colset(&Fts5Colset { columns: vec![2] }, config.detail)
            .unwrap();
        let expr = Fts5Expr::parse_finished(root, &config).unwrap();
        let cloned = expr.clone_phrase(0).unwrap();
        assert_eq!(cloned.query_token(0, 0).unwrap(), b"red\0annotations");
        assert_eq!(cloned.query_token(0, 1).unwrap().len(), FTS5_MAX_TOKEN_SIZE);
        assert_eq!(cloned.phrase(0).terms[0].synonyms[0].full(), b"pink\0x");
        assert!(cloned.phrase(0).terms[0].first && cloned.phrase(0).terms[1].prefix);
        assert!(matches!(cloned.node(cloned.root()), Fts5ExprNode::Near {
            access: Fts5ExprAccess::String, columns: Some(set), .. } if set.columns == [2]));
        assert_eq!(cloned.phrase_size(-1), 0);
        assert_eq!(
            cloned.query_token(0, -1).unwrap_err().code,
            ResultCode::RANGE
        );
        assert_eq!(cloned.clone_phrase(1).unwrap_err().code, ResultCode::RANGE);

        let error = DbError::from_bytes(ResultCode::IOERR, b"tokenizer \xff".as_slice());
        let rejected = Script {
            error: Some(error.clone()),
            ..script
        };
        assert_eq!(
            Fts5ExprPhrase::parse_term(
                None,
                b"\"red\"\"blue\"",
                true,
                true,
                rejected.locale,
                &rejected
            )
            .unwrap_err(),
            error
        );
    }

    #[test]
    fn near_and_column_builders_preserve_empty_phrase_and_error_rules() {
        let config = config(Fts5Detail::Full);
        let mut columns = Fts5Colset {
            columns: Vec::new(),
        };
        for name in [b"\"META\"".as_slice(), b"title", b"TITLE"] {
            parse_colset(&config, &mut columns, name).unwrap();
        }
        assert_eq!(columns.columns, [0, 2]);
        assert_eq!(
            parse_colset(&config, &mut columns, b"\xff")
                .unwrap_err()
                .message_bytes(),
            b"no such column: \xff"
        );
        let complement = invert_colset(&config, columns).unwrap();
        assert_eq!(complement.columns, [1]);

        Fts5ExprNearset::parse_near(b"NEAR").unwrap();
        assert_eq!(
            Fts5ExprNearset::parse_near(b"near")
                .unwrap_err()
                .message_bytes(),
            b"fts5: syntax error near \"near\""
        );
        let mut near = Fts5ExprNearset::new(Fts5ExprPhrase::default()).unwrap();
        near.push_phrase(term(b"one")).unwrap();
        near.push_phrase(Fts5ExprPhrase::default()).unwrap();
        near.push_phrase(term(b"two")).unwrap();
        near.set_distance(b"").unwrap();
        assert_eq!(near.distance, FTS5_DEFAULT_NEARDIST);
        near.set_distance(b"2147483629999999999").unwrap();
        assert_eq!(
            near.set_distance(b"214748363x")
                .unwrap_err()
                .message_bytes(),
            b"expected integer, got \"214748363x\""
        );

        let mut node = Fts5ParseNode::near(near, config.detail, false).unwrap();
        node.set_colset(&complement, config.detail).unwrap();
        node.set_colset(&Fts5Colset { columns: vec![2] }, config.detail)
            .unwrap();
        let expr = Fts5Expr::parse_finished(node, &config).unwrap();
        assert_eq!(expr.phrase_count(), 2);
        assert_eq!(expr.query_token(1, 0).unwrap(), b"two");
        assert!(matches!(expr.node(expr.root()), Fts5ExprNode::Near {
            access: Fts5ExprAccess::Eof, distance: 2_147_483_629, columns: Some(set), .. } if set.columns.is_empty()));
    }

    #[test]
    fn detail_constraints_trigram_rewrite_and_actual_tree_depth() {
        let config = config(Fts5Detail::None);
        let make_phrase = || {
            Fts5ExprNearset::new(Fts5ExprPhrase {
                terms: [b"one", b"two"]
                    .into_iter()
                    .flat_map(|token| term(token).terms)
                    .collect(),
            })
            .unwrap()
        };
        assert_eq!(
            Fts5ParseNode::near(make_phrase(), config.detail, false)
                .unwrap_err()
                .message_bytes(),
            b"fts5: phrase queries are not supported (detail!=full)"
        );
        let rewritten = Fts5ParseNode::near(make_phrase(), config.detail, true).unwrap();
        let empty = Fts5ParseNode::near(
            Fts5ExprNearset::new(Fts5ExprPhrase::default()).unwrap(),
            config.detail,
            false,
        )
        .unwrap();
        let mut root = Fts5ParseNode::implicit_and(rewritten, empty).unwrap();
        root = Fts5ParseNode::implicit_and(root, leaf(b"three", config.detail)).unwrap();
        assert_eq!(
            root.set_colset(&Fts5Colset { columns: vec![0] }, config.detail)
                .unwrap_err()
                .message_bytes(),
            b"fts5: column queries are not supported (detail=none)"
        );
        let expr = Fts5Expr::parse_finished(root, &config).unwrap();
        assert!(
            matches!(expr.node(expr.root()), Fts5ExprNode::Boolean { op: Fts5ExprOperator::And, children } if children.len() == 3)
        );
        assert_eq!(expr.query_token(2, 0).unwrap(), b"three");

        let mut deep = leaf(b"first", config.detail);
        for _ in 0..SQLITE_FTS5_MAX_EXPR_DEPTH {
            deep =
                Fts5ParseNode::combine(Fts5ExprOperator::Not, deep, leaf(b"other", config.detail))
                    .unwrap();
        }
        let error =
            Fts5ParseNode::combine(Fts5ExprOperator::Not, deep, leaf(b"other", config.detail))
                .unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"fts5 expression tree is too large (maximum depth 256)"
        );
    }

    struct Rows<'a> {
        rows: &'a [Fts5ExprMatch],
        position: usize,
        seeks: Vec<i64>,
        failure: Option<DbError>,
    }

    impl Fts5ExprIteration for Rows<'_> {
        fn first(&mut self, cursor: &mut Fts5ExprCursor, node: Fts5ExprNodeId) -> DbResult<()> {
            self.position = 0;
            cursor.set_node_match(
                node,
                self.rows.first().copied().unwrap_or(Fts5ExprMatch::Eof),
            );
            Ok(())
        }

        fn next(
            &mut self,
            cursor: &mut Fts5ExprCursor,
            node: Fts5ExprNodeId,
            from: Option<i64>,
        ) -> DbResult<()> {
            if let Some(error) = self.failure.take() {
                return Err(error);
            }
            self.position += 1;
            if let Some(from) = from {
                self.seeks.push(from);
                while self
                    .rows
                    .get(self.position)
                    .and_then(|row| row.rowid())
                    .is_some_and(|rowid| cursor.order().compare(rowid, from).is_lt())
                {
                    self.position += 1;
                }
            }
            cursor.set_node_match(
                node,
                self.rows
                    .get(self.position)
                    .copied()
                    .unwrap_or(Fts5ExprMatch::Eof),
            );
            Ok(())
        }
    }

    #[test]
    fn match_iteration_seeks_skips_nonmatches_and_applies_inclusive_bounds() {
        use Fts5ExprMatch::{Candidate, Match};
        let config = config(Fts5Detail::Full);
        let expr = Fts5Expr::parse_finished(leaf(b"test", config.detail), &config).unwrap();
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        let range = [
            Match(i64::MIN),
            Candidate(-1),
            Match(0),
            Candidate(1),
            Match(i64::MAX),
        ];
        let mut asc = Rows {
            rows: &range,
            position: 0,
            seeks: Vec::new(),
            failure: None,
        };
        cursor
            .first(&mut asc, -1, 0, Fts5ExprOrder::Ascending)
            .unwrap();
        assert_eq!(asc.seeks, [-1]);
        assert_eq!(cursor.rowid(), Some(0));
        cursor.next(&mut asc, 0).unwrap();
        assert!(cursor.eof());

        let reverse = [Match(i64::MAX), Candidate(1), Match(0), Match(i64::MIN)];
        let mut desc = Rows {
            rows: &reverse,
            position: 0,
            seeks: Vec::new(),
            failure: None,
        };
        cursor
            .first(&mut desc, 1, i64::MIN, Fts5ExprOrder::Descending)
            .unwrap();
        assert_eq!(desc.seeks, [1]);
        assert_eq!(cursor.rowid(), Some(0));
        cursor.next(&mut desc, i64::MIN).unwrap();
        assert_eq!(cursor.rowid(), Some(i64::MIN));
        let error = DbError::new(ResultCode::IOERR, "index advance failed");
        desc.failure = Some(error.clone());
        assert_eq!(cursor.next(&mut desc, i64::MIN), Err(error));
    }

    #[test]
    fn reduced_detail_reconstructs_only_live_allowed_phrases_and_clears_boolean_misses() {
        let config = config(Fts5Detail::Columns);
        let mut one = leaf(b"one", config.detail);
        one.set_colset(&Fts5Colset { columns: vec![1] }, config.detail)
            .unwrap();
        let and = Fts5ParseNode::combine(Fts5ExprOperator::And, one, leaf(b"two", config.detail))
            .unwrap();
        let root = Fts5ParseNode::combine(Fts5ExprOperator::Or, and, leaf(b"three", config.detail))
            .unwrap();
        let expr = Arc::new(Fts5Expr::parse_finished(root, &config).unwrap());
        let mut cursor = Fts5ExprCursor::new(Arc::clone(&expr)).unwrap();
        let rowid = 9;
        cursor.set_node_match(expr.root(), Fts5ExprMatch::Match(rowid));
        for (phrase, id) in expr.phrases.iter().map(|(id, _)| *id).enumerate() {
            cursor.set_node_match(
                id,
                Fts5ExprMatch::Match(if phrase == 1 { 10 } else { rowid }),
            );
            cursor.set_poslist(phrase, &[2]).unwrap();
        }
        let mut pops = cursor.clear_poslists(true).unwrap();
        let doc = Script {
            mode: Fts5TokenizeMode::Document,
            text: b"document",
            locale: Some(b"\xff"),
            tokens: &[
                (b"ignore", 0),
                (b"one", Fts5Token::COLOCATED),
                (b"two", 0),
                (b"three", 0),
            ],
            error: None,
        };
        cursor
            .populate_poslists(&mut pops, &doc, rowid, 0, None, None)
            .unwrap();
        for column in [0, 1] {
            cursor
                .populate_poslists(&mut pops, &doc, rowid, column, Some(doc.text), doc.locale)
                .unwrap();
        }
        assert_eq!(cursor.poslist(0).unwrap(), Some([1, 1, 2].as_slice()));
        assert_eq!(cursor.poslist(1).unwrap(), None);
        assert_eq!(cursor.poslist(2).unwrap(), Some([4, 1, 1, 4].as_slice()));

        let mut pops = cursor.clear_poslists(false).unwrap();
        cursor
            .populate_poslists(&mut pops, &doc, rowid, 0, Some(doc.text), doc.locale)
            .unwrap();
        assert!(cursor.check_poslists(rowid));
        assert_eq!(cursor.poslist(1).unwrap(), None);
        assert_eq!(cursor.poslist(2).unwrap(), Some([4].as_slice()));
    }

    #[test]
    fn column_lists_union_only_synonyms_on_the_current_row() {
        let config = config(Fts5Detail::Columns);
        let script = Script {
            mode: Fts5TokenizeMode::Query,
            text: b"one",
            locale: None,
            tokens: &[
                (b"one", 0),
                (b"two", Fts5Token::COLOCATED),
                (b"three", Fts5Token::COLOCATED),
            ],
            error: None,
        };
        let phrase =
            Fts5ExprPhrase::parse_term(None, script.text, false, false, None, &script).unwrap();
        let root = Fts5ParseNode::near(Fts5ExprNearset::new(phrase).unwrap(), config.detail, false)
            .unwrap();
        let expr = Arc::new(Fts5Expr::parse_finished(root, &config).unwrap());
        let mut cursor = Fts5ExprCursor::new(Arc::clone(&expr)).unwrap();
        cursor.set_node_match(expr.root(), Fts5ExprMatch::Match(9));
        cursor.set_poslist(0, &[2]).unwrap();
        for (slot, rowid, bytes) in [(0, 9, &[2, 2][..]), (1, 10, &[8]), (2, 9, &[3])] {
            let mut iter = Fts5QueryIter::new(1, None).unwrap();
            iter.output = Some(Fts5IterOutput {
                rowid,
                poslist: Fts5PoslistSource::Buffer,
            });
            iter.poslist.bytes.extend_from_slice(bytes);
            cursor.term_iters(0, 0)[slot] = Some(iter);
        }
        assert_eq!(
            cursor.phrase_collist(0).unwrap(),
            Some([2, 2, 3].as_slice())
        );
        for slot in [0, 2] {
            cursor.term_iters(0, 0)[slot]
                .as_mut()
                .unwrap()
                .poslist
                .bytes = vec![1, 1, 1];
        }
        assert_eq!(cursor.phrase_collist(0).unwrap(), Some([].as_slice()));
        cursor.set_node_match(expr.root(), Fts5ExprMatch::Match(11));
        assert_eq!(cursor.phrase_collist(0).unwrap(), Some([].as_slice()));
    }

    struct NoSql;

    impl SqlHost for NoSql {
        fn prepare(&mut self, _: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            unreachable!()
        }
        fn bind(&mut self, _: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
            unreachable!()
        }
        fn step(&mut self, _: StatementId) -> DbResult<StepOutcome> {
            unreachable!()
        }
        fn column(&self, _: StatementId, _: usize) -> DbResult<&Value> {
            unreachable!()
        }
        fn column_blob(&mut self, _: StatementId, _: usize) -> DbResult<Option<&[u8]>> {
            unreachable!()
        }
        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn finalize(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn changes(&self) -> i64 {
            unreachable!()
        }
        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }
        fn set_last_insert_rowid(&mut self, _: i64) {
            unreachable!()
        }
        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            _: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            unreachable!()
        }
        fn blob_reopen(&mut self, _: BlobId, _: i64) -> DbResult<()> {
            unreachable!()
        }
        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            unreachable!()
        }
        fn blob_read(&mut self, _: BlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            unreachable!()
        }
    }

    #[test]
    fn prefix_instance_returns_original_document_bytes_and_clears_mapping() {
        let mut config = config(Fts5Detail::None);
        config.token_data = true;
        let query = Script {
            mode: Fts5TokenizeMode::QueryPrefix,
            text: b"pre",
            locale: None,
            tokens: &[(b"pre\0query", 0)],
            error: None,
        };
        let phrase =
            Fts5ExprPhrase::parse_term(None, query.text, true, true, None, &query).unwrap();
        let root = Fts5ParseNode::near(Fts5ExprNearset::new(phrase).unwrap(), config.detail, false)
            .unwrap();
        let expr = Arc::new(Fts5Expr::parse_finished(root, &config).unwrap());
        let mut cursor = Fts5ExprCursor::new(Arc::clone(&expr)).unwrap();
        cursor.term_iters(0, 0)[0] = Some(Fts5QueryIter::new(1, None).unwrap());
        let rowid = i64::MIN + 9;
        cursor.set_node_match(expr.root(), Fts5ExprMatch::Match(rowid));
        let mut pops = cursor.clear_poslists(false).unwrap();
        let doc = Script {
            mode: Fts5TokenizeMode::Document,
            text: b"text",
            locale: None,
            tokens: &[(b"skip", 0), (b"prefix\0\xff", 0)],
            error: None,
        };
        cursor
            .populate_poslists(&mut pops, &doc, rowid, 2, Some(doc.text), None)
            .unwrap();
        assert!(cursor.check_poslists(rowid));
        let mut db = Fts5Index::new(&config).unwrap();
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut NoSql,
            config: &mut config,
            encoding: Encoding::Utf8,
        };
        let instance = Fts5ExprInstance {
            rowid,
            phrase: 0,
            column: 2,
            offset: 1,
        };
        assert_eq!(
            cursor.inst_token(&mut index, instance, 0).unwrap(),
            Some(b"prefix\0\xff".as_slice())
        );
        assert_eq!(
            cursor.inst_token(&mut index, instance, 1).unwrap_err().code,
            ResultCode::RANGE
        );
        cursor.clear_tokens();
        assert_eq!(cursor.inst_token(&mut index, instance, 0).unwrap(), None);
    }
}
