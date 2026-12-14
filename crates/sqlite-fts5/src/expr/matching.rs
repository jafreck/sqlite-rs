//! MATCH expression construction and rowid-ordered expression evaluation.

use super::phrases::{
    Fts5Expr, Fts5ExprAccess, Fts5ExprCursor, Fts5ExprIndex, Fts5ExprIteration, Fts5ExprMatch,
    Fts5ExprNode, Fts5ExprNodeId, Fts5ExprOperator, Fts5ExprOrder, Fts5ParseNode,
};
pub use super::phrases::{Fts5ExprTerm, SQLITE_FTS5_MAX_EXPR_DEPTH};
use crate::buffer::{
    fts5_is_bareword, fts5_poslist_reader_next_with_backing, fts5_poslist_writer_append,
    PoslistView,
};
use crate::index::query::{
    sqlite3_fts5_index_query, sqlite3_fts5_iter_close, sqlite3_fts5_iter_next,
    sqlite3_fts5_iter_next_from, sqlite3_fts5_iter_posting, Fts5QueryIter, Fts5QueryOptions,
};
use crate::spine::{Fts5Config, Fts5Detail};
use crate::types::{
    fts5_pos2offset, Fts5Buffer, Fts5Colset, Fts5IndexQueryFlags, Fts5PoslistWriter,
    FTS5INDEX_QUERY_DESC, FTS5INDEX_QUERY_PREFIX,
};
use core::sqliteint::{DbError, DbResult, ResultCode};
use std::{borrow::Cow, ops::Range};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fts5ExprTokenKind {
    Eof,
    LeftParen,
    RightParen,
    LeftBrace,
    RightBrace,
    Colon,
    Comma,
    Plus,
    Star,
    Minus,
    Caret,
    String,
    Or,
    Not,
    And,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fts5ExprLexToken<'a> {
    pub kind: Fts5ExprTokenKind,
    pub text: &'a [u8],
}

/// Feed the grammar one raw lexeme at a time, including the final EOF token.
pub struct Fts5ExprLexer<'a> {
    remaining: Option<&'a [u8]>,
}

fn c_string(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len())]
}

impl<'a> Fts5ExprLexer<'a> {
    pub fn new(text: &'a [u8]) -> Self {
        Self {
            remaining: Some(c_string(text)),
        }
    }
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

impl<'a> Iterator for Fts5ExprLexer<'a> {
    type Item = DbResult<Fts5ExprLexToken<'a>>;

    fn next(&mut self) -> Option<Self::Item> {
        use Fts5ExprTokenKind::*;

        let mut input = self.remaining.take()?;
        while let [b' ' | b'\t' | b'\n' | b'\r', rest @ ..] = input {
            input = rest;
        }
        let Some(&byte) = input.first() else {
            return Some(Ok(Fts5ExprLexToken {
                kind: Eof,
                text: input,
            }));
        };
        let (kind, length) = match byte {
            b'(' => (LeftParen, 1),
            b')' => (RightParen, 1),
            b'{' => (LeftBrace, 1),
            b'}' => (RightBrace, 1),
            b':' => (Colon, 1),
            b',' => (Comma, 1),
            b'+' => (Plus, 1),
            b'*' => (Star, 1),
            b'-' => (Minus, 1),
            b'^' => (Caret, 1),
            b'"' => {
                let mut end = 1;
                loop {
                    let Some(offset) = input[end..].iter().position(|&byte| byte == b'"') else {
                        return Some(Err(DbError::new(ResultCode::ERROR, "unterminated string")));
                    };
                    end += offset + 1;
                    if input.get(end) != Some(&b'"') {
                        break;
                    }
                    end += 1;
                }
                (String, end)
            }
            byte if fts5_is_bareword(byte) => {
                let end = input
                    .iter()
                    .position(|&byte| !fts5_is_bareword(byte))
                    .unwrap_or(input.len());
                let kind = match &input[..end] {
                    b"OR" => Or,
                    b"NOT" => Not,
                    b"AND" => And,
                    _ => String,
                };
                (kind, end)
            }
            _ => return Some(Err(syntax_error(&input[..1]))),
        };
        let (text, rest) = input.split_at(length);
        self.remaining = Some(rest);
        Some(Ok(Fts5ExprLexToken { kind, text }))
    }
}

/// Compile MATCH using the grammar driver. The driver consumes the lexer through EOF
/// or returns its first lexer, grammar or tokenizer error.
pub fn sqlite3_fts5_expr_new(
    config: &Fts5Config,
    phrase_to_and: bool,
    column: Option<usize>,
    text: &[u8],
    parse: impl FnOnce(Fts5ExprLexer<'_>, &Fts5Config, bool) -> DbResult<Fts5ParseNode>,
) -> DbResult<Fts5Expr> {
    let mut root = parse(Fts5ExprLexer::new(text), config, phrase_to_and)?;
    if let Some(column) = column.filter(|&column| column < config.columns.len()) {
        let column = i32::try_from(column)
            .map_err(|_| DbError::new(ResultCode::RANGE, "FTS5 column index out of range"))?;
        let mut columns = Vec::new();
        columns.try_reserve_exact(1)?;
        columns.push(column);
        root.set_colset(&Fts5Colset { columns }, config.detail)?;
    }
    let expr = Fts5Expr::parse_finished(root, config)?;
    debug_assert!(expr_depth(&expr, expr.root()) <= SQLITE_FTS5_MAX_EXPR_DEPTH);
    Ok(expr)
}

fn push_pattern_literal(query: &mut Vec<u8>, literal: &[u8]) -> DbResult<()> {
    if literal
        .iter()
        .filter(|&&byte| byte & 0xc0 != 0x80)
        .take(3)
        .count()
        < 3
    {
        return Ok(());
    }
    let quotes = literal.iter().filter(|&&byte| byte == b'"').count();
    let additional = literal
        .len()
        .checked_add(quotes)
        .and_then(|len| len.checked_add(3))
        .ok_or_else(|| DbError::new(ResultCode::NOMEM, "FTS5 pattern is too large"))?;
    query.try_reserve(additional)?;
    query.push(b'"');
    for &byte in literal {
        query.push(byte);
        if byte == b'"' {
            query.push(byte);
        }
    }
    query.extend_from_slice(b"\" ");
    Ok(())
}

/// Build the conservative MATCH prefilter for a trigram LIKE or GLOB query.
pub fn sqlite3_fts5_expr_pattern(
    config: &Fts5Config,
    glob: bool,
    column: Option<usize>,
    pattern: &[u8],
    parse: impl FnOnce(Fts5ExprLexer<'_>, &Fts5Config, bool) -> DbResult<Fts5ParseNode>,
) -> DbResult<Option<Fts5Expr>> {
    let pattern = c_string(pattern);
    let mut query = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while let Some(&byte) = pattern.get(i) {
        if if glob {
            matches!(byte, b'*' | b'?' | b'[')
        } else {
            matches!(byte, b'_' | b'%')
        } {
            push_pattern_literal(&mut query, &pattern[start..i])?;
            if glob && byte == b'[' {
                // The first member of a bracket expression may itself be ']'.
                i += 1;
                if pattern.get(i) == Some(&b'^') {
                    i += 1;
                }
                if i == pattern.len() {
                    start = i;
                    break;
                }
                i += 1;
                while pattern.get(i).is_some_and(|&byte| byte != b']') {
                    i += 1;
                }
                if i == pattern.len() {
                    start = i;
                    break;
                }
            }
            start = i + 1;
        }
        i += 1;
    }
    push_pattern_literal(&mut query, &pattern[start..])?;
    if query.is_empty() {
        return Ok(None);
    }
    let column = column.filter(|_| config.detail != Fts5Detail::None);
    sqlite3_fts5_expr_new(
        config,
        config.detail != Fts5Detail::Full,
        column,
        &query,
        parse,
    )
    .map(Some)
}

fn expr_depth(expr: &Fts5Expr, node: Fts5ExprNodeId) -> usize {
    match expr.node(node) {
        Fts5ExprNode::Near { .. } => 0,
        Fts5ExprNode::Boolean { children, .. } => {
            1 + children
                .iter()
                .map(|&child| expr_depth(expr, child))
                .max()
                .unwrap_or(0)
        }
    }
}

fn and_children(expr: &mut Fts5Expr) -> DbResult<Vec<Fts5ExprNodeId>> {
    if matches!(
        expr.node(expr.root),
        Fts5ExprNode::Boolean {
            op: Fts5ExprOperator::And,
            ..
        }
    ) {
        debug_assert_eq!(expr.root + 1, expr.nodes.len());
        let Some(Fts5ExprNode::Boolean { children, .. }) = expr.nodes.pop() else {
            unreachable!("AND root")
        };
        Ok(children)
    } else {
        let mut children = Vec::new();
        children.try_reserve_exact(1)?;
        children.push(expr.root);
        Ok(children)
    }
}

/// Conjoin independently compiled expressions, numbering the incoming phrases first.
pub fn sqlite3_fts5_expr_and(
    left: Option<Fts5Expr>,
    right: Option<Fts5Expr>,
) -> DbResult<Option<Fts5Expr>> {
    let (mut left, mut right) = match (left, right) {
        (Some(left), Some(right)) => (left, right),
        (left, right) => return Ok(left.or(right)),
    };
    let mut children = and_children(&mut left)?;
    let incoming = and_children(&mut right)?;
    if children
        .iter()
        .any(|&id| expr_depth(&left, id) >= SQLITE_FTS5_MAX_EXPR_DEPTH)
        || incoming
            .iter()
            .any(|&id| expr_depth(&right, id) >= SQLITE_FTS5_MAX_EXPR_DEPTH)
    {
        return Err(crate::types::standard_error(ResultCode::ERROR));
    }
    children.try_reserve(incoming.len())?;
    left.nodes.try_reserve(right.nodes.len() + 1)?;
    right.phrases.try_reserve(left.phrases.len())?;

    let node_offset = left.nodes.len();
    let phrase_offset = right.phrases.len();
    children.extend(incoming.into_iter().map(|node| node + node_offset));
    for node in &mut left.nodes {
        if let Fts5ExprNode::Near { phrases, .. } = node {
            *phrases = phrases.start + phrase_offset..phrases.end + phrase_offset;
        }
    }
    for node in &mut right.nodes {
        if let Fts5ExprNode::Boolean { children, .. } = node {
            for child in children {
                *child += node_offset;
            }
        }
    }
    for (owner, _) in &mut right.phrases {
        *owner += node_offset;
    }
    left.nodes.append(&mut right.nodes);
    left.root = left.nodes.len();
    left.nodes.push(Fts5ExprNode::Boolean {
        op: Fts5ExprOperator::And,
        children,
    });
    right.phrases.append(&mut left.phrases);
    left.phrases = right.phrases;
    Ok(Some(left))
}

type TermIters = [Option<Fts5QueryIter>];

fn iter_rowid(iter: &Fts5QueryIter) -> Option<i64> {
    iter.output.as_ref().map(|output| output.rowid)
}

fn synonym_rowid(slots: &TermIters, order: Fts5ExprOrder) -> Option<i64> {
    slots
        .iter()
        .flatten()
        .filter_map(iter_rowid)
        .min_by(|&a, &b| order.compare(a, b))
}

fn advance_iter(
    index: &mut Fts5ExprIndex<'_>,
    iter: &mut Fts5QueryIter,
    from: Option<i64>,
) -> DbResult<()> {
    match from {
        Some(rowid) => {
            sqlite3_fts5_iter_next_from(index.index, index.host, index.config, iter, rowid)
        }
        None => sqlite3_fts5_iter_next(index.index, index.host, index.config, iter),
    }
}

fn advance_term(
    index: &mut Fts5ExprIndex<'_>,
    slots: &mut TermIters,
    order: Fts5ExprOrder,
    from: Option<i64>,
    step_current: bool,
) -> DbResult<Option<i64>> {
    let current = synonym_rowid(slots, order);
    for iter in slots.iter_mut().flatten() {
        if let Some(rowid) = iter_rowid(iter) {
            if (step_current && current == Some(rowid))
                || from.is_some_and(|bound| order.compare(rowid, bound).is_lt())
            {
                advance_iter(index, iter, from)?;
            }
        }
    }
    Ok(synonym_rowid(slots, order))
}

pub(super) struct TermPoslist<'a> {
    pub backing: Cow<'a, [u8]>,
    pub len: usize,
}

impl TermPoslist<'_> {
    fn view(&self) -> PoslistView<'_> {
        PoslistView {
            backing: &self.backing,
            logical_len: self.len,
        }
    }

    #[cfg(test)]
    fn bytes(&self) -> &[u8] {
        &self.backing[..self.len]
    }

    fn from_buffer(buffer: Fts5Buffer) -> Self {
        Self {
            len: buffer.bytes.len(),
            backing: Cow::Owned(buffer.bytes),
        }
    }

    fn into_owned(self) -> DbResult<TermPoslist<'static>> {
        let bytes = match self.backing {
            Cow::Owned(bytes) => bytes,
            Cow::Borrowed(bytes) => {
                // A position uses at most three varints, each at most nine bytes.
                let tail = &bytes[..bytes.len().min(self.len.saturating_add(27))];
                let mut bytes = Vec::new();
                bytes.try_reserve_exact(tail.len())?;
                bytes.extend_from_slice(tail);
                bytes
            }
        };
        Ok(TermPoslist {
            backing: Cow::Owned(bytes),
            len: self.len,
        })
    }
}

pub(super) fn term_poslist<'a>(slots: &'a TermIters, rowid: i64) -> DbResult<TermPoslist<'a>> {
    let mut postings = slots.iter().flatten().filter_map(|iter| {
        iter.output
            .as_ref()
            .filter(|out| out.rowid == rowid)
            .map(|out| iter.poslist_view(&out.poslist))
    });
    let Some(first) = postings
        .find_map(|view| match view {
            Ok(view) if view.logical_len == 0 => None,
            other => Some(other),
        })
        .transpose()?
    else {
        return Ok(TermPoslist {
            backing: Cow::Borrowed(&[]),
            len: 0,
        });
    };
    let mut readers = Vec::new();
    for view in postings {
        let view = view?;
        if view.logical_len == 0 {
            continue;
        }
        if readers.is_empty() {
            readers.try_reserve(2)?;
            readers.push((first.reader()?, first.logical_len));
        }
        readers.try_reserve(1)?;
        readers.push((view.reader()?, view.logical_len));
    }
    if readers.is_empty() {
        return Ok(TermPoslist {
            backing: Cow::Borrowed(first.backing),
            len: first.logical_len,
        });
    }
    let mut output = Fts5Buffer::default();
    let mut writer = Fts5PoslistWriter::default();
    let mut previous = -1;
    loop {
        let mut minimum = None;
        for (reader, len) in &mut readers {
            if !reader.eof && reader.position == previous {
                fts5_poslist_reader_next_with_backing(reader, *len)?;
            }
            if !reader.eof {
                minimum =
                    Some(minimum.map_or(reader.position, |pos: i64| pos.min(reader.position)));
            }
        }
        let Some(pos) = minimum else { break };
        fts5_poslist_writer_append(&mut output, &mut writer, pos)?;
        previous = pos;
    }
    Ok(TermPoslist::from_buffer(output))
}

fn phrase_positions(lists: &[TermPoslist<'_>], first: bool) -> DbResult<Fts5Buffer> {
    let mut out = Fts5Buffer::default();
    let mut readers = Vec::new();
    readers.try_reserve_exact(lists.len())?;
    for list in lists {
        let reader = list.view().reader()?;
        if reader.eof {
            return Ok(out);
        }
        readers.push(reader);
    }
    let mut writer = Fts5PoslistWriter::default();
    loop {
        let mut start = readers[0].position;
        loop {
            let mut aligned = true;
            for (i, reader) in readers.iter_mut().enumerate() {
                let target = start + i as i64;
                if reader.position != target {
                    aligned = false;
                    while reader.position < target {
                        if fts5_poslist_reader_next_with_backing(reader, lists[i].len)? {
                            return Ok(out);
                        }
                    }
                    start = reader.position - i as i64;
                }
            }
            if aligned {
                break;
            }
        }
        if !first || fts5_pos2offset(start) == 0 {
            fts5_poslist_writer_append(&mut out, &mut writer, start)?;
        }
        for (reader, list) in readers.iter_mut().zip(lists) {
            if fts5_poslist_reader_next_with_backing(reader, list.len)? {
                return Ok(out);
            }
        }
    }
}

struct NearTrimmer<'a> {
    input: PoslistView<'a>,
    cursor: usize,
    current: Option<i64>,
    lookahead: Option<i64>,
    output: Fts5Buffer,
    writer: Fts5PoslistWriter,
}

impl<'a> NearTrimmer<'a> {
    fn new(input: PoslistView<'a>) -> DbResult<Self> {
        let mut reader = Self {
            input,
            cursor: 0,
            current: None,
            lookahead: Some(0),
            output: Fts5Buffer::default(),
            writer: Fts5PoslistWriter::default(),
        };
        reader.advance()?;
        reader.advance()?;
        Ok(reader)
    }

    fn advance(&mut self) -> DbResult<()> {
        self.current = self.lookahead.take();
        if let Some(mut pos) = self.current {
            if !self.input.next_position(&mut self.cursor, &mut pos)? {
                self.lookahead = Some(pos);
            }
        }
        Ok(())
    }

    fn keep_current(&mut self, pos: i64) -> DbResult<()> {
        if self.output.bytes.is_empty() || self.writer.previous != pos {
            fts5_poslist_writer_append(&mut self.output, &mut self.writer, pos)?;
        }
        Ok(())
    }
}

fn near_positions<'a>(
    lists: impl ExactSizeIterator<Item = PoslistView<'a>>,
    term_counts: impl Iterator<Item = usize> + Clone,
    distance: i32,
) -> DbResult<Vec<Fts5Buffer>> {
    let mut readers = Vec::new();
    readers.try_reserve_exact(lists.len())?;
    for list in lists {
        readers.push(NearTrimmer::new(list)?);
    }
    'window: while let Some(mut max) = readers[0].current {
        loop {
            let mut aligned = true;
            for (reader, terms) in readers.iter_mut().zip(term_counts.clone()) {
                let min = max - terms as i64 - i64::from(distance);
                while reader.current.is_some_and(|pos| pos < min) {
                    reader.advance()?;
                }
                let Some(pos) = reader.current else {
                    break 'window;
                };
                if pos > max {
                    aligned = false;
                    max = pos;
                }
            }
            if aligned {
                break;
            }
        }
        for reader in &mut readers {
            reader.keep_current(reader.current.expect("aligned NEAR reader"))?;
        }
        let next = readers
            .iter()
            .enumerate()
            .filter_map(|(i, reader)| reader.lookahead.map(|pos| (pos, i)))
            .min();
        let Some((_, next)) = next else { break };
        readers[next].advance()?;
    }
    let mut output = Vec::new();
    output.try_reserve_exact(readers.len())?;
    output.extend(readers.into_iter().map(|reader| reader.output));
    Ok(output)
}

fn zero_poslists(
    cursor: &mut Fts5ExprCursor,
    node: Fts5ExprNodeId,
    rowid: Option<i64>,
) -> DbResult<()> {
    if rowid.is_some_and(|rowid| cursor.node_match(node).rowid() != Some(rowid)) {
        return Ok(());
    }
    match cursor.shared_expression().node(node) {
        Fts5ExprNode::Near { phrases, .. } => {
            for phrase in phrases.clone() {
                cursor.set_poslist(phrase, &[])?;
            }
        }
        Fts5ExprNode::Boolean { children, .. } => {
            for &child in children {
                zero_poslists(cursor, child, rowid)?;
            }
        }
    }
    Ok(())
}

fn set_eof(cursor: &mut Fts5ExprCursor, node: Fts5ExprNodeId) {
    cursor.set_node_match(node, Fts5ExprMatch::Eof);
    if let Fts5ExprNode::Boolean { children, .. } = cursor.shared_expression().node(node) {
        for &child in children {
            set_eof(cursor, child);
        }
    }
}

fn near_init(
    index: &mut Fts5ExprIndex<'_>,
    cursor: &mut Fts5ExprCursor,
    phrases: Range<usize>,
    columns: Option<&Fts5Colset>,
) -> DbResult<bool> {
    let order = cursor.order();
    let expr = cursor.shared_expression();
    for phrase in phrases {
        let terms = &expr.phrase(phrase).terms;
        if terms.is_empty() {
            return Ok(false);
        }
        for (t, term) in terms.iter().enumerate() {
            let mut flags = Fts5IndexQueryFlags::default();
            if term.prefix {
                flags = flags | FTS5INDEX_QUERY_PREFIX;
            }
            if order == Fts5ExprOrder::Descending {
                flags = flags | FTS5INDEX_QUERY_DESC;
            }
            let slots = cursor.term_iters(phrase, t);
            for (slot, token) in slots
                .iter_mut()
                .zip(std::iter::once(&term.token).chain(&term.synonyms))
            {
                if let Some(iter) = slot.take() {
                    let _ = sqlite3_fts5_iter_close(index.index, index.host, iter);
                }
                *slot = Some(sqlite3_fts5_index_query(
                    index.index,
                    index.host,
                    index.config,
                    index.encoding,
                    token.query(),
                    Fts5QueryOptions {
                        flags,
                        columns,
                        inst_token_query: false,
                    },
                )?);
            }
            if synonym_rowid(slots, order).is_none() {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn term_test(cursor: &mut Fts5ExprCursor, phrase: usize, rowid: i64) -> DbResult<bool> {
    let detail = cursor.expression().detail;
    let iter = cursor.term_iters(phrase, 0)[0]
        .take()
        .expect("initialized term");
    let result = (|| {
        let posting = sqlite3_fts5_iter_posting(&iter)?.expect("iterator positioned on row");
        debug_assert_eq!(posting.rowid, rowid);
        if detail == Fts5Detail::Full {
            cursor.set_poslist(phrase, posting.poslist)?;
            Ok(!posting.poslist.is_empty())
        } else {
            set_presence(
                cursor,
                phrase,
                detail == Fts5Detail::None || !posting.poslist.is_empty(),
            )
        }
    })();
    cursor.term_iters(phrase, 0)[0] = Some(iter);
    result
}

fn set_presence(cursor: &mut Fts5ExprCursor, phrase: usize, matched: bool) -> DbResult<bool> {
    // Detail=none postings carry only a rowid. Keep a marker until the
    // auxiliary cursor reconstructs positions from the content.
    cursor.set_poslist(phrase, if matched { &[0] } else { &[] })?;
    Ok(matched)
}

fn near_test(
    cursor: &mut Fts5ExprCursor,
    phrases: Range<usize>,
    distance: i32,
    restricted_columns: bool,
    rowid: i64,
) -> DbResult<bool> {
    let expr = cursor.shared_expression();
    if expr.detail != Fts5Detail::Full {
        if expr.detail == Fts5Detail::None {
            return set_presence(cursor, phrases.start, true);
        }
        let mut matched = false;
        for iter in cursor.term_iters(phrases.start, 0).iter().flatten() {
            if iter_rowid(iter) == Some(rowid) {
                let posting = sqlite3_fts5_iter_posting(iter)?.expect("iterator positioned on row");
                matched |= !posting.poslist.is_empty();
            }
        }
        return set_presence(cursor, phrases.start, matched);
    }

    for p in phrases.clone() {
        let terms = &expr.phrase(p).terms;
        if terms.len() == 1
            && terms[0].synonyms.is_empty()
            && !terms[0].first
            && !restricted_columns
        {
            term_test(cursor, p, rowid)?;
        } else {
            let mut inputs = Vec::new();
            inputs.try_reserve_exact(terms.len())?;
            for t in 0..terms.len() {
                inputs.push(term_poslist(cursor.term_iters(p, t), rowid)?.into_owned()?);
            }
            let positions = phrase_positions(&inputs, terms[0].first)?;
            cursor.set_poslist(p, &positions.bytes)?;
        }
        if cursor.poslist_view(p).logical_len == 0 {
            for phrase in phrases {
                cursor.set_poslist(phrase, &[])?;
            }
            return Ok(false);
        }
    }
    if phrases.len() > 1 {
        let trimmed = near_positions(
            phrases.clone().map(|p| cursor.poslist_view(p)),
            phrases.clone().map(|p| expr.phrase(p).terms.len()),
            distance,
        )?;
        let matched = !trimmed[0].bytes.is_empty();
        for (phrase, positions) in phrases.zip(trimmed) {
            cursor.set_poslist(phrase, &positions.bytes)?;
        }
        return Ok(matched);
    }
    Ok(true)
}

fn test_leaf(
    index: &mut Fts5ExprIndex<'_>,
    cursor: &mut Fts5ExprCursor,
    node: Fts5ExprNodeId,
) -> DbResult<()> {
    let expr = cursor.shared_expression();
    let Fts5ExprNode::Near {
        access,
        phrases,
        distance,
        columns,
    } = expr.node(node)
    else {
        unreachable!("position test on a boolean node");
    };
    cursor.set_node_match(node, Fts5ExprMatch::Eof);
    let order = cursor.order();
    let Some(mut target) = synonym_rowid(cursor.term_iters(phrases.start, 0), order) else {
        return Ok(());
    };
    let matched = if *access == Fts5ExprAccess::Term {
        term_test(cursor, phrases.start, target)?
    } else {
        loop {
            let mut aligned = true;
            for phrase in phrases.clone() {
                for t in 0..expr.phrase(phrase).terms.len() {
                    let slots = cursor.term_iters(phrase, t);
                    if synonym_rowid(slots, order) != Some(target) {
                        let Some(rowid) = advance_term(index, slots, order, Some(target), false)?
                        else {
                            return Ok(());
                        };
                        aligned = false;
                        target = rowid;
                    }
                }
            }
            if aligned {
                break;
            }
        }
        near_test(
            cursor,
            phrases.clone(),
            *distance,
            columns.is_some(),
            target,
        )?
    };
    cursor.set_node_match(
        node,
        if matched {
            Fts5ExprMatch::Match(target)
        } else {
            Fts5ExprMatch::Candidate(target)
        },
    );
    Ok(())
}

fn test_or(cursor: &mut Fts5ExprCursor, node: Fts5ExprNodeId, children: &[Fts5ExprNodeId]) {
    let order = cursor.order();
    let mut best = Fts5ExprMatch::Eof;
    for &child in children {
        let state = cursor.node_match(child);
        if let Some(rowid) = state.rowid() {
            if best
                .rowid()
                .is_none_or(|best_rowid| order.compare(rowid, best_rowid).is_lt())
                || (best == Fts5ExprMatch::Candidate(rowid) && state == Fts5ExprMatch::Match(rowid))
            {
                best = state;
            }
        }
    }
    if best == Fts5ExprMatch::Eof {
        cursor.set_node_rowid(node, cursor.node_rowid(children[0]));
    }
    cursor.set_node_match(node, best);
}

fn test_and(
    index: &mut Fts5ExprIndex<'_>,
    cursor: &mut Fts5ExprCursor,
    node: Fts5ExprNodeId,
    children: &[Fts5ExprNodeId],
    mut target: i64,
) -> DbResult<()> {
    let order = cursor.order();
    loop {
        let mut aligned = true;
        let mut matched = true;
        for &child in children {
            if cursor
                .node_match(child)
                .rowid()
                .is_some_and(|rowid| order.compare(rowid, target).is_lt())
            {
                index.next(cursor, child, Some(target))?;
            }
            let state = cursor.node_match(child);
            let Some(rowid) = state.rowid() else {
                // EOF still leaves the last alignment target on the AND node.
                cursor.set_node_rowid(node, target);
                set_eof(cursor, node);
                return Ok(());
            };
            if rowid != target {
                aligned = false;
                target = rowid;
            }
            matched &= matches!(state, Fts5ExprMatch::Match(_));
        }
        if aligned {
            cursor.set_node_match(
                node,
                if matched {
                    Fts5ExprMatch::Match(target)
                } else {
                    Fts5ExprMatch::Candidate(target)
                },
            );
            if !matched && node != cursor.expression().root() {
                zero_poslists(cursor, node, Some(target))?;
            }
            return Ok(());
        }
    }
}

fn test_not(
    index: &mut Fts5ExprIndex<'_>,
    cursor: &mut Fts5ExprCursor,
    node: Fts5ExprNodeId,
    left: Fts5ExprNodeId,
    right: Fts5ExprNodeId,
) -> DbResult<()> {
    let order = cursor.order();
    let state = loop {
        let state = cursor.node_match(left);
        let Some(rowid) = state.rowid() else {
            zero_poslists(cursor, right, None)?;
            break state;
        };
        if cursor
            .node_match(right)
            .rowid()
            .is_some_and(|other| order.compare(other, rowid).is_lt())
        {
            index.next(cursor, right, Some(rowid))?;
        }
        if cursor.node_match(right) != Fts5ExprMatch::Match(rowid) {
            break state;
        }
        index.next(cursor, left, None)?;
    };
    cursor.set_node_match(node, state);
    Ok(())
}

impl Fts5ExprIteration for Fts5ExprIndex<'_> {
    fn first(&mut self, cursor: &mut Fts5ExprCursor, node: Fts5ExprNodeId) -> DbResult<()> {
        cursor.set_node_match(node, Fts5ExprMatch::Eof);
        match cursor.shared_expression().node(node) {
            Fts5ExprNode::Near {
                access,
                phrases,
                columns,
                ..
            } => {
                if *access != Fts5ExprAccess::Eof
                    && near_init(self, cursor, phrases.clone(), columns.as_ref())?
                {
                    test_leaf(self, cursor, node)?;
                }
            }
            Fts5ExprNode::Boolean { op, children } => {
                for &child in children {
                    self.first(cursor, child)?;
                }
                match op {
                    Fts5ExprOperator::And => {
                        if children
                            .iter()
                            .any(|&child| cursor.node_match(child) == Fts5ExprMatch::Eof)
                        {
                            set_eof(cursor, node);
                        } else {
                            let rowid = cursor
                                .node_match(children[0])
                                .rowid()
                                .expect("live AND child");
                            test_and(self, cursor, node, children, rowid)?;
                        }
                    }
                    Fts5ExprOperator::Or => test_or(cursor, node, children),
                    Fts5ExprOperator::Not => {
                        test_not(self, cursor, node, children[0], children[1])?
                    }
                }
            }
        }
        Ok(())
    }

    fn next(
        &mut self,
        cursor: &mut Fts5ExprCursor,
        node: Fts5ExprNodeId,
        from: Option<i64>,
    ) -> DbResult<()> {
        let rowid = cursor
            .node_match(node)
            .rowid()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "FTS5 node is not positioned"))?;
        let order = cursor.order();
        match cursor.shared_expression().node(node) {
            Fts5ExprNode::Near { phrases, .. } => {
                cursor.set_node_match(node, Fts5ExprMatch::Eof);
                let slots = cursor.term_iters(phrases.start, 0);
                if advance_term(self, slots, order, from, true)?.is_some() {
                    test_leaf(self, cursor, node)?;
                }
            }
            Fts5ExprNode::Boolean { op, children } => match op {
                Fts5ExprOperator::And => {
                    self.next(cursor, children[0], from)?;
                    test_and(self, cursor, node, children, rowid)?;
                }
                Fts5ExprOperator::Or => {
                    for &child in children {
                        if cursor.node_match(child).rowid().is_some_and(|child_rowid| {
                            child_rowid == rowid
                                || from
                                    .is_some_and(|bound| order.compare(child_rowid, bound).is_lt())
                        }) {
                            self.next(cursor, child, from)?;
                        }
                    }
                    test_or(cursor, node, children);
                }
                Fts5ExprOperator::Not => {
                    self.next(cursor, children[0], from)?;
                    test_not(self, cursor, node, children[0], children[1])?;
                }
            },
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use super::super::phrases::{Fts5ExprNearset, Fts5ExprPhrase};
    use super::*;
    use crate::index::{
        format::{
            fts5_segment_rowid, Fts5Index, Fts5Structure, Fts5StructureLevel, Fts5StructureSegment,
            FTS5_STRUCTURE_ROWID,
        },
        query::{sqlite3_fts5_index_begin_write, sqlite3_fts5_index_write},
    };
    use crate::spine::{
        Fts5Column, Fts5Token, Fts5TokenCallback, Fts5TokenizeInput, Fts5Tokenizer,
    };
    use core::sqliteint::{
        BlobId, BlobMode, Encoding, PrepareFlags, SqlHost, StatementId, StepOutcome, Value,
        VariableNumber,
    };
    use std::ops::ControlFlow;
    const IOERR_READ: ResultCode = ResultCode(ResultCode::IOERR.0 | (1 << 8));

    struct Tokenizer;

    impl Fts5Tokenizer for Tokenizer {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            if input.text.is_empty() {
                return Ok(ControlFlow::Continue(()));
            }
            let token = Fts5Token {
                text: input.text,
                start: 0,
                end: input.text.len(),
                flags: 0,
            };
            let flow = emit(token)?;
            if input.text == b"red" && flow.is_continue() {
                emit(Fts5Token {
                    text: b"ruby",
                    flags: Fts5Token::COLOCATED,
                    ..token
                })
            } else {
                Ok(flow)
            }
        }
    }

    fn term(phrase: Option<Fts5ExprPhrase>, text: &[u8], prefix: bool) -> Fts5ExprPhrase {
        Fts5ExprPhrase::parse_term(phrase, text, prefix, false, None, &Tokenizer).unwrap()
    }

    fn leaf(phrase: Fts5ExprPhrase, detail: Fts5Detail) -> Fts5ParseNode {
        Fts5ParseNode::near(Fts5ExprNearset::new(phrase).unwrap(), detail, false).unwrap()
    }

    fn boolean(op: Fts5ExprOperator, a: Fts5ParseNode, b: Fts5ParseNode) -> Fts5ParseNode {
        Fts5ParseNode::boolean(op, Some(a), Some(b))
            .unwrap()
            .unwrap()
    }

    fn config(detail: Fts5Detail) -> Fts5Config {
        let mut config = Fts5Config::new(b"main".to_vec(), b"test".to_vec());
        config.detail = detail;
        config.settings.page_size = Some(128);
        config.settings.cookie = 0;
        config.columns = [b"title".as_slice(), b"body"]
            .into_iter()
            .map(|name| Fts5Column {
                name: name.to_vec(),
                unindexed: false,
            })
            .collect();
        config
    }

    #[test]
    fn lexer_preserves_raw_bytes_quoting_and_first_error() {
        use Fts5ExprTokenKind::*;
        let tokens = Fts5ExprLexer::new(b"\t{ \xff\x1a } : ^\"a\"\"b\"* AND or NOT OR\r\0junk")
            .map(|t| {
                let token = t.unwrap();
                (token.kind, token.text)
            })
            .collect::<Vec<_>>();
        assert_eq!(
            tokens,
            [
                (LeftBrace, b"{".as_slice()),
                (String, b"\xff\x1a"),
                (RightBrace, b"}"),
                (Colon, b":"),
                (Caret, b"^"),
                (String, b"\"a\"\"b\""),
                (Star, b"*"),
                (And, b"AND"),
                (String, b"or"),
                (Not, b"NOT"),
                (Or, b"OR"),
                (Eof, b""),
            ]
        );
        for (input, expected) in [
            (b"\"a\"\"\0".as_slice(), b"unterminated string".as_slice()),
            (b"\x0c!", b"fts5: syntax error near \"\x0c\""),
        ] {
            let mut lexer = Fts5ExprLexer::new(input);
            let error = lexer.next().unwrap().unwrap_err();
            assert_eq!(
                error,
                DbError::from_bytes(ResultCode::ERROR, expected.to_vec())
            );
            assert!(lexer.next().is_none());
        }
    }

    #[test]
    fn trigram_prefilter_escapes_literals_and_honors_detail_and_columns() {
        let full = config(Fts5Detail::Full);
        let expr = sqlite3_fts5_expr_pattern(
            &full,
            true,
            Some(1),
            b"\xc3\xa9\xc3\xa9?ab\"c[^]x]xyz[unterminated",
            |mut tokens, config, phrase_to_and| {
                assert!(!phrase_to_and);
                let left = tokens.next().unwrap()?;
                let right = tokens.next().unwrap()?;
                assert_eq!(left.text, b"\"ab\"\"c\"");
                assert_eq!(right.text, b"\"xyz\"");
                assert_eq!(tokens.next().unwrap()?.kind, Fts5ExprTokenKind::Eof);
                Ok(boolean(
                    Fts5ExprOperator::And,
                    leaf(term(None, left.text, false), config.detail),
                    leaf(term(None, right.text, false), config.detail),
                ))
            },
        )
        .unwrap()
        .unwrap();
        assert_eq!(expr.query_token(0, 0).unwrap(), b"ab\"c");
        for (node, _) in &expr.phrases {
            assert!(
                matches!(expr.node(*node), Fts5ExprNode::Near { columns: Some(set), .. }
                                if set.columns == [1])
            );
        }
        assert!(sqlite3_fts5_expr_pattern(
            &full,
            false,
            None,
            b"\xc3\xa9\xc3\xa9_%aa",
            |_, _, _| { panic!("no usable trigram") }
        )
        .unwrap()
        .is_none());

        let none = config(Fts5Detail::None);
        let expr = sqlite3_fts5_expr_pattern(
            &none,
            false,
            Some(0),
            b"%term%",
            |mut lexer, config, and| {
                assert!(and);
                assert_eq!(lexer.next().unwrap()?.text, b"\"term\"");
                assert_eq!(lexer.next().unwrap()?.kind, Fts5ExprTokenKind::Eof);
                Ok(leaf(term(None, b"term", false), config.detail))
            },
        )
        .unwrap()
        .unwrap();
        assert!(matches!(
            expr.node(expr.root()),
            Fts5ExprNode::Near { columns: None, .. }
        ));
        let injected = DbError::new(ResultCode::NOMEM, "tokenizer allocation failed");
        let error = sqlite3_fts5_expr_new(&full, false, None, b"term !", |mut lexer, _, _| {
            assert_eq!(lexer.next().unwrap()?.text, b"term");
            Err(injected.clone())
        })
        .unwrap_err();
        assert_eq!(error, injected);
    }

    #[test]
    fn conjunction_flattens_roots_but_numbers_incoming_phrases_first() {
        let config = config(Fts5Detail::Full);
        let and = |a: &[u8], b: &[u8]| {
            Fts5Expr::parse_finished(
                boolean(
                    Fts5ExprOperator::And,
                    leaf(term(None, a, false), config.detail),
                    leaf(term(None, b, false), config.detail),
                ),
                &config,
            )
            .unwrap()
        };
        let expr = sqlite3_fts5_expr_and(Some(and(b"a", b"b")), Some(and(b"c", b"d")))
            .unwrap()
            .unwrap();
        assert_eq!(
            (0..4)
                .map(|i| expr.query_token(i, 0).unwrap()[0])
                .collect::<Vec<_>>(),
            b"cdab"
        );
        let Fts5ExprNode::Boolean {
            op: Fts5ExprOperator::And,
            children,
        } = expr.node(expr.root())
        else {
            panic!("expected AND root")
        };
        assert_eq!(children.len(), 4);
        for (&node, phrase) in children.iter().zip([2, 3, 0, 1]) {
            assert!(matches!(expr.node(node), Fts5ExprNode::Near { phrases, .. }
                                if *phrases == (phrase..phrase + 1)));
            assert_eq!(expr.phrases[phrase].0, node);
        }

        let term_node = || leaf(term(None, b"x", false), config.detail);
        let depth_limit = (0..SQLITE_FTS5_MAX_EXPR_DEPTH).fold(term_node(), |left, _| {
            boolean(Fts5ExprOperator::Not, left, term_node())
        });
        let depth_limit = Fts5Expr::parse_finished(depth_limit, &config).unwrap();
        assert_eq!(
            sqlite3_fts5_expr_and(Some(expr), Some(depth_limit)).unwrap_err(),
            crate::types::standard_error(ResultCode::ERROR),
        );
    }

    struct Host {
        structure: Vec<u8>,
        leaf: Option<(i64, Vec<u8>)>,
        blob_rowid: i64,
        fail_reads: bool,
        close_error: Option<DbError>,
        closes: usize,
    }

    impl Host {
        fn new() -> Self {
            Self {
                structure: Fts5Structure::default().encode(0).unwrap(),
                leaf: None,
                blob_rowid: FTS5_STRUCTURE_ROWID,
                fail_reads: false,
                close_error: None,
                closes: 0,
            }
        }

        fn blob(&self) -> &[u8] {
            if self.blob_rowid == FTS5_STRUCTURE_ROWID {
                &self.structure
            } else {
                let (rowid, data) = self.leaf.as_ref().unwrap();
                assert_eq!(self.blob_rowid, *rowid);
                data
            }
        }
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            if sql.ends_with(b".data_version") {
                Ok(Some(StatementId(1)))
            } else {
                assert!(sql.starts_with(b"SELECT pgno FROM "));
                Ok(Some(StatementId(2)))
            }
        }
        fn bind(&mut self, stmt: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
            assert_eq!(stmt, StatementId(2));
            Ok(())
        }
        fn step(&mut self, _: StatementId) -> DbResult<StepOutcome> {
            Ok(StepOutcome::Done)
        }
        fn column(&self, _: StatementId, _: usize) -> DbResult<&Value> {
            unreachable!()
        }
        fn column_blob(&mut self, _: StatementId, _: usize) -> DbResult<Option<&[u8]>> {
            unreachable!()
        }
        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            Ok(())
        }
        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn finalize(&mut self, _: StatementId) -> DbResult<()> {
            Ok(())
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
            rowid: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            self.blob_reopen(BlobId(1), rowid)?;
            Ok(BlobId(1))
        }
        fn blob_reopen(&mut self, _: BlobId, rowid: i64) -> DbResult<()> {
            self.blob_rowid = rowid;
            Ok(())
        }
        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(self.blob().len())
        }
        fn blob_read(&mut self, _: BlobId, offset: usize, out: &mut [u8]) -> DbResult<()> {
            if self.fail_reads {
                return Err(DbError::new(IOERR_READ, "injected read failure"));
            }
            out.copy_from_slice(&self.blob()[offset..offset + out.len()]);
            Ok(())
        }
        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            self.closes += 1;
            self.close_error.take().map_or(Ok(()), Err)
        }
    }

    const UTF8: Encoding = Encoding::Utf8;

    #[test]
    fn reseek_and_expression_close_discard_reader_close_errors() {
        let mut config = config(Fts5Detail::Full);
        let expr = Fts5Expr::parse_finished(leaf(term(None, b"a", false), config.detail), &config)
            .unwrap();
        let mut db = Fts5Index::new(&config).unwrap();
        let mut host = Host::new();
        let error = DbError::new(ResultCode::FULL, "injected close error");
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        {
            let mut index = Fts5ExprIndex {
                index: &mut db,
                host: &mut host,
                config: &mut config,
                encoding: UTF8,
            };
            write(&mut index, 7, &[(0, 0, b"a")]);
            cursor
                .first(&mut index, 0, 9, Fts5ExprOrder::Ascending)
                .unwrap();
        }
        host.close_error = Some(error.clone());
        db.invalidate_structure();
        {
            let mut index = Fts5ExprIndex {
                index: &mut db,
                host: &mut host,
                config: &mut config,
                encoding: UTF8,
            };
            cursor
                .first(&mut index, 7, 9, Fts5ExprOrder::Ascending)
                .unwrap();
            assert_eq!(cursor.rowid(), Some(7));
        }
        assert_eq!(host.closes, 1);
        host.close_error = Some(error.clone());
        db.invalidate_structure();
        host.fail_reads = true;
        {
            let mut index = Fts5ExprIndex {
                index: &mut db,
                host: &mut host,
                config: &mut config,
                encoding: UTF8,
            };
            assert_eq!(
                cursor
                    .first(&mut index, 7, 9, Fts5ExprOrder::Ascending)
                    .unwrap_err()
                    .code,
                IOERR_READ
            );
        }
        host.fail_reads = false;
        {
            let mut index = Fts5ExprIndex {
                index: &mut db,
                host: &mut host,
                config: &mut config,
                encoding: UTF8,
            };
            cursor
                .first(&mut index, 7, 9, Fts5ExprOrder::Ascending)
                .unwrap();
        }
        let closes = host.closes;
        host.close_error = Some(error);
        cursor.close(&mut db, &mut host).unwrap();
        assert_eq!(host.closes, closes + 1);
        assert!(db.error.is_none());
    }

    #[test]
    fn synonym_readers_keep_repeated_offsets_and_return_empty_at_eof() {
        use crate::index::format::{Fts5IterOutput, Fts5PoslistSource};
        let posting = |bytes: &[u8]| {
            let mut iter = Fts5QueryIter::new(0, None).unwrap();
            iter.poslist.bytes = bytes.to_vec();
            iter.output = Some(Fts5IterOutput {
                rowid: 7,
                poslist: Fts5PoslistSource::Buffer,
            });
            Some(iter)
        };
        let duplicates = [posting(&[2, 2]), posting(&[3])];
        assert_eq!(term_poslist(&duplicates, 7).unwrap().bytes(), [2, 2, 3]);
        let invalid = [posting(&[1, 1, 1]), posting(&[1, 2, 0])];
        assert!(term_poslist(&invalid, 7).unwrap().bytes().is_empty());
    }

    fn write(index: &mut Fts5ExprIndex<'_>, row: i64, tokens: &[(i32, i32, &[u8])]) {
        sqlite3_fts5_index_begin_write(index.index, index.host, index.config, UTF8, false, row)
            .unwrap();
        for &(column, offset, token) in tokens {
            sqlite3_fts5_index_write(index.index, index.config, column, offset, token).unwrap();
        }
    }

    #[test]
    fn boolean_candidates_seek_in_both_orders_without_leaking_positions() {
        use Fts5ExprOperator::{And, Not, Or};
        let detail = Fts5Detail::Full;
        let mut config = config(detail);
        let pair = |a: &[u8], b: &[u8]| leaf(term(Some(term(None, a, false)), b, false), detail);
        let single = |a: &[u8]| leaf(term(None, a, false), detail);
        let expr = Fts5Expr::parse_finished(
            boolean(
                Or,
                boolean(And, pair(b"a", b"b"), single(b"x")),
                boolean(Not, single(b"c"), pair(b"b", b"c")),
            ),
            &config,
        )
        .unwrap();
        let mut db = Fts5Index::new(&config).unwrap();
        let mut host = Host::new();
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut host,
            config: &mut config,
            encoding: UTF8,
        };
        write(
            &mut index,
            i64::MIN,
            &[(0, 0, b"a"), (0, 2, b"b"), (0, 3, b"x"), (0, 4, b"c")],
        );
        write(
            &mut index,
            -3,
            &[
                (0, 0, b"a"),
                (0, 1, b"b"),
                (0, 2, b"x"),
                (0, 3, b"b"),
                (0, 4, b"c"),
            ],
        );
        write(
            &mut index,
            0,
            &[(0, 0, b"a"), (0, 2, b"x"), (0, 3, b"b"), (0, 4, b"c")],
        );
        write(&mut index, 9, &[(0, 0, b"a"), (0, 1, b"b"), (0, 2, b"x")]);
        write(&mut index, i64::MAX, &[(0, 0, b"c")]);
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        cursor
            .first(&mut index, i64::MIN, i64::MAX, Fts5ExprOrder::Ascending)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(i64::MIN));
        assert_eq!(cursor.poslist(1).unwrap(), Some([].as_slice()));
        assert_eq!(cursor.poslist(2).unwrap(), Some([6].as_slice()));
        for expected in [Some(-3), Some(9), Some(i64::MAX), None] {
            cursor.next(&mut index, i64::MAX).unwrap();
            assert_eq!(cursor.rowid(), expected);
        }

        cursor
            .first(&mut index, 9, -3, Fts5ExprOrder::Descending)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(9));
        cursor.next(&mut index, -3).unwrap();
        assert_eq!(cursor.rowid(), Some(-3));
        cursor.next(&mut index, -3).unwrap();
        assert!(cursor.eof());
        cursor.close(index.index, index.host).unwrap();
    }

    #[test]
    fn near_trims_positions_from_synonym_prefix_and_caret_phrases() {
        let mut config = config(Fts5Detail::Full);
        config.prefix_indexes.push(3);
        let mut first = term(Some(term(None, b"red", false)), b"fox", false);
        first.set_caret();
        let mut near = Fts5ExprNearset::new(first).unwrap();
        near.push_phrase(term(None, b"jum", true)).unwrap();
        near.set_distance(b"1").unwrap();
        let expr = Fts5Expr::parse_finished(
            Fts5ParseNode::near(near, config.detail, false).unwrap(),
            &config,
        )
        .unwrap();
        let mut db = Fts5Index::new(&config).unwrap();
        let mut host = Host::new();
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut host,
            config: &mut config,
            encoding: UTF8,
        };
        write(
            &mut index,
            1,
            &[
                (0, 0, b"red"),
                (0, 0, b"ruby"),
                (0, 1, b"fox"),
                (0, 3, b"jump"),
                (0, 7, b"jump"),
                (1, 0, b"ruby"),
                (1, 1, b"fox"),
                (1, 2, b"jump"),
            ],
        );
        write(
            &mut index,
            2,
            &[(0, 1, b"red"), (0, 2, b"fox"), (1, 0, b"jump")],
        );
        write(
            &mut index,
            3,
            &[(0, 0, b"red"), (0, 1, b"fox"), (1, 0, b"jump")],
        );
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        cursor
            .first(&mut index, i64::MAX, i64::MIN, Fts5ExprOrder::Descending)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(1));
        assert_eq!(cursor.poslist(0).unwrap(), Some([2, 1, 1, 2].as_slice()));
        assert_eq!(cursor.poslist(1).unwrap(), Some([5, 1, 1, 4].as_slice()));
        cursor.next(&mut index, i64::MIN).unwrap();
        assert!(cursor.eof());
        cursor.close(index.index, index.host).unwrap();
    }

    #[test]
    fn near_direct_terms_use_the_previous_phrase_bytes_not_the_leaf_footer() {
        let mut config = config(Fts5Detail::Full);
        let mut near = Fts5ExprNearset::new(term(None, b"a", false)).unwrap();
        near.push_phrase(term(None, b"b", false)).unwrap();
        near.set_distance(b"0").unwrap();
        let expr = Fts5Expr::parse_finished(
            Fts5ParseNode::near(near, config.detail, false).unwrap(),
            &config,
        )
        .unwrap();
        let mut db = Fts5Index::new(&config).unwrap();
        let mut host = Host::new();
        host.structure = Fts5Structure {
            levels: vec![Fts5StructureLevel {
                segments: vec![Fts5StructureSegment {
                    segment_id: 1,
                    first_page: 1,
                    last_page: 1,
                    ..Default::default()
                }],
                ..Default::default()
            }],
            ..Default::default()
        }
        .encode(0)
        .unwrap();
        let mut page = vec![0, 0, 0, 24, 2, b'0', b'a'];
        page.extend([1, 2, 2, 1, 4, 0x81, 5]); // a at offsets 0 and 131 on rows 1 and 2.
        page.extend([1, 1, b'b', 1, 4, 3, 3, 1, 2, 0x81]); // b at 1, 2, then truncated.
        page.extend([4, 10]); // The first footer byte would complete b as offset 130.
        host.leaf = Some((fts5_segment_rowid(1, 1), page));
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut host,
            config: &mut config,
            encoding: UTF8,
        };
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();

        cursor
            .first(&mut index, i64::MIN, i64::MAX, Fts5ExprOrder::Ascending)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(1));
        assert_eq!(cursor.poslist(1).unwrap(), Some([3].as_slice()));
        cursor.next(&mut index, i64::MAX).unwrap();
        assert!(cursor.eof());
        cursor.close(index.index, index.host).unwrap();
    }

    #[test]
    fn column_detail_discards_rows_without_a_hit_in_the_selected_column() {
        let mut config = config(Fts5Detail::Columns);
        let mut root = leaf(term(None, b"red", false), config.detail);
        root.set_colset(&Fts5Colset { columns: vec![0] }, config.detail)
            .unwrap();
        let expr = Fts5Expr::parse_finished(root, &config).unwrap();
        let mut db = Fts5Index::new(&config).unwrap();
        let mut host = Host::new();
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut host,
            config: &mut config,
            encoding: UTF8,
        };
        write(&mut index, 1, &[(1, 0, b"red")]);
        write(&mut index, 2, &[(0, 0, b"ruby"), (1, 0, b"red")]);
        write(&mut index, 3, &[(1, 0, b"ruby")]);
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        cursor
            .first(&mut index, 1, 3, Fts5ExprOrder::Ascending)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(2));
        assert_eq!(cursor.phrase_collist(0).unwrap(), Some([2].as_slice()));
        cursor.next(&mut index, 3).unwrap();
        assert!(cursor.eof());
        cursor.close(index.index, index.host).unwrap();
    }

    #[test]
    fn detail_none_uses_posting_presence_and_propagates_index_errors() {
        let mut config = config(Fts5Detail::None);
        let leaf = |token: &[u8]| leaf(term(None, token, false), Fts5Detail::None);
        let expr = Fts5Expr::parse_finished(
            boolean(Fts5ExprOperator::And, leaf(b"fox"), leaf(b"red")),
            &config,
        )
        .unwrap();
        let mut db = Fts5Index::new(&config).unwrap();
        let mut host = Host::new();
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut host,
            config: &mut config,
            encoding: UTF8,
        };
        write(&mut index, 1, &[(0, 0, b"fox")]);
        write(&mut index, 2, &[(0, 0, b"fox"), (0, 1, b"ruby")]);
        write(&mut index, 3, &[(0, 0, b"red")]);
        let expr = Arc::new(expr);
        let mut cursor = Fts5ExprCursor::new(Arc::clone(&expr)).unwrap();
        cursor
            .first(&mut index, 0, 4, Fts5ExprOrder::Ascending)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(2));
        cursor.next(&mut index, 4).unwrap();
        assert!(cursor.eof());
        cursor.close(index.index, index.host).unwrap();

        let mut db = Fts5Index::new(&config).unwrap();
        host.fail_reads = true;
        let mut index = Fts5ExprIndex {
            index: &mut db,
            host: &mut host,
            config: &mut config,
            encoding: UTF8,
        };
        let mut cursor = Fts5ExprCursor::new(expr).unwrap();
        assert_eq!(
            cursor
                .first(&mut index, 0, 4, Fts5ExprOrder::Ascending)
                .unwrap_err()
                .code,
            IOERR_READ
        );
    }
}
