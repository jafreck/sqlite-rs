//! FTS3/4 MATCH expression parsing and balancing.

use crate::fts3_tokenizer::{
    c_string, copy_bytes, ConfiguredTokenizer, Token, TokenizerCursor, TokenizerCursorLease,
    TokenizerInput,
};
use crate::fts3int::{
    Fts3Expr, Fts3ExprId, Fts3ExprTree, Fts3Phrase, Fts3PhraseToken, Fts3Query,
    SQLITE_FTS3_MAX_EXPR_DEPTH,
};
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::sqlitelimit::{SQLITE_MAX_ALLOCATION_SIZE, SQLITE_MAX_EXPR_DEPTH};
use std::collections::TryReserveError;
use std::ops::Range;
use std::sync::Arc;

const SQLITE_FTS3_DEFAULT_NEAR_PARAM: i32 = 10;
const SQLITE_FTS3_ENABLE_PARENTHESES: bool = false;

struct Fts3Keyword {
    text: &'static [u8],
    query: Fts3Query,
    parentheses_only: bool,
}

const KEYWORDS: [Fts3Keyword; 4] = [
    Fts3Keyword {
        text: b"OR",
        query: Fts3Query::Or,
        parentheses_only: false,
    },
    Fts3Keyword {
        text: b"AND",
        query: Fts3Query::And,
        parentheses_only: true,
    },
    Fts3Keyword {
        text: b"NOT",
        query: Fts3Query::Not,
        parentheses_only: true,
    },
    Fts3Keyword {
        text: b"NEAR",
        query: Fts3Query::Near,
        parentheses_only: false,
    },
];

struct ParseContext<'a> {
    tokenizer: &'a ConfiguredTokenizer,
    language_id: i32,
    columns: &'a [Vec<u8>],
    fts4: bool,
    default_column: i32,
    parentheses: bool,
    query: &'a [u8],
    tokenizer_bytes: Option<Arc<Vec<u8>>>,
    nodes: Vec<Fts3Expr>,
}

#[derive(Default)]
struct ParseFrame {
    root: Option<Fts3ExprId>,
    previous: Option<Fts3ExprId>,
    excluded: Option<Fts3ExprId>,
    has_operand: bool,
}

enum NextNode {
    Operand(Fts3ExprId, bool),
    Operator(Fts3Query, i32),
    Skip,
    Open,
    Close,
    End,
}

fn fts3_is_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t'..=b'\r')
}

fn no_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

pub fn fts3_malloc_zero(size: usize) -> DbResult<Vec<u8>> {
    if size == 0 || size > SQLITE_MAX_ALLOCATION_SIZE {
        return Err(no_memory());
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size)?;
    bytes.resize(size, 0);
    Ok(bytes)
}

pub fn fts3_open_tokenizer(
    tokenizer: &ConfiguredTokenizer,
    language_id: i32,
    input: TokenizerInput,
) -> DbResult<TokenizerCursorLease> {
    let mut cursor = tokenizer.open(input)?;
    if tokenizer.version() >= 1 {
        cursor.set_language_id(language_id)?;
    }
    Ok(cursor)
}

fn find_barred_char(input: &[u8], parentheses: bool) -> Option<usize> {
    input
        .iter()
        .position(|&byte| byte == b'"' || (parentheses && matches!(byte, b'(' | b')')))
}

fn syntax_error() -> DbError {
    DbError::new(ResultCode::ERROR, "malformed MATCH expression")
}

fn depth_error() -> DbError {
    DbError::new(ResultCode::TOOBIG, "FTS expression tree is too large")
}

fn token_offsets(token: &Token<'_>, input_len: usize) -> DbResult<(usize, usize)> {
    if token.start < 0 || token.start > token.end || token.end as usize > input_len {
        return Err(syntax_error());
    }
    Ok((token.start as usize, token.end as usize))
}

fn phrase_token(token: Token<'_>, prefix: bool, first: bool) -> DbResult<Fts3PhraseToken> {
    Ok(Fts3PhraseToken {
        text: copy_bytes(token.text)?,
        prefix,
        first,
        deferred: None,
        segments: None,
    })
}

fn next_token(cursor: &mut TokenizerCursorLease) -> DbResult<Option<Token<'_>>> {
    match cursor.next() {
        Err(error) if error.code == ResultCode::DONE => Ok(None),
        result => result,
    }
}

impl ParseContext<'_> {
    fn new_node(
        &mut self,
        query: Fts3Query,
        near_distance: i32,
        phrase: Option<Fts3Phrase>,
    ) -> DbResult<Fts3ExprId> {
        let id = Fts3ExprId(self.nodes.len());
        self.nodes.try_reserve(1)?;
        self.nodes.push(Fts3Expr {
            query,
            near_distance,
            parent: None,
            left: None,
            right: None,
            phrase,
            docid: 0,
            eof: false,
            started: false,
            entirely_deferred: false,
            phrase_index: None,
            matchinfo: Vec::new(),
        });
        Ok(id)
    }

    fn new_phrase(&mut self, column: i32, tokens: Vec<Fts3PhraseToken>) -> DbResult<Fts3ExprId> {
        self.new_node(
            Fts3Query::Phrase,
            0,
            Some(Fts3Phrase {
                column,
                tokens,
                ..Fts3Phrase::default()
            }),
        )
    }

    fn open_unquoted(&mut self, range: Range<usize>) -> DbResult<TokenizerCursorLease> {
        let bytes = match &self.tokenizer_bytes {
            Some(bytes) => Arc::clone(bytes),
            None => {
                let bytes = Arc::new(copy_bytes(self.query)?);
                self.tokenizer_bytes = Some(Arc::clone(&bytes));
                bytes
            }
        };
        fts3_open_tokenizer(
            self.tokenizer,
            self.language_id,
            TokenizerInput::from_shared_range(bytes, range)?,
        )
    }

    fn get_next_token(
        &mut self,
        mut range: Range<usize>,
        column: i32,
    ) -> DbResult<(NextNode, usize)> {
        loop {
            let input = &self.query[range.clone()];
            let mut cursor = match self.open_unquoted(range.clone()) {
                Err(error) if error.code == ResultCode::DONE => {
                    return Ok((NextNode::End, input.len()));
                }
                result => result?,
            };
            let Some(token) = next_token(&mut cursor)? else {
                if input.is_empty() {
                    return Ok((NextNode::End, 0));
                }
                let consumed = find_barred_char(input, self.parentheses).unwrap_or(input.len());
                return Ok((NextNode::Skip, consumed));
            };
            let (mut start, end) = token_offsets(&token, input.len())?;
            if let Some(barred) = find_barred_char(&input[..end], self.parentheses) {
                // Close and retry with an input that cannot consume the delimiter.
                range.end = range.start + barred;
                continue;
            }

            let prefix = input.get(end) == Some(&b'*');
            let mut excluded = false;
            let mut first = false;
            while start > 0 {
                match input[start - 1] {
                    b'-' if !self.parentheses => excluded = true,
                    b'^' if self.fts4 => first = true,
                    _ => break,
                }
                start -= 1;
            }
            let mut tokens = Vec::new();
            tokens.try_reserve_exact(1)?;
            tokens.push(phrase_token(token, prefix, first)?);
            let id = self.new_phrase(column, tokens)?;
            return Ok((NextNode::Operand(id, excluded), end + usize::from(prefix)));
        }
    }

    fn get_next_string(&mut self, range: Range<usize>) -> DbResult<Fts3ExprId> {
        let input = &self.query[range.clone()];
        // A quoted phrase need not copy the rest of the query.
        let phrase_input = match &self.tokenizer_bytes {
            Some(bytes) => TokenizerInput::from_shared_range(Arc::clone(bytes), range),
            None => TokenizerInput::from_bytes(Some(input)),
        }?;
        let mut cursor = match fts3_open_tokenizer(self.tokenizer, self.language_id, phrase_input) {
            Err(error) if error.code == ResultCode::DONE => {
                return self.new_phrase(self.default_column, Vec::new());
            }
            result => result?,
        };
        let mut tokens = Vec::new();
        while let Some(token) = next_token(&mut cursor)? {
            let (start, end) = token_offsets(&token, input.len())?;
            let prefix = input.get(end) == Some(&b'*');
            // Unlike the unquoted case, the original parser sets this in FTS3 too.
            let first = start > 0 && input[start - 1] == b'^';
            if tokens.is_empty() && token.text.is_empty() {
                // The quoted-token buffer is initially null; realloc(null, 0) fails.
                return Err(no_memory());
            }
            tokens.try_reserve(1)?;
            tokens.push(phrase_token(token, prefix, first)?);
        }
        self.new_phrase(self.default_column, tokens)
    }

    fn get_next_node(&mut self, position: usize) -> DbResult<(NextNode, usize)> {
        let input = &self.query[position..];
        let leading = input
            .iter()
            .take_while(|&&byte| fts3_is_space(byte))
            .count();
        let trimmed = &input[leading..];
        let Some(&first) = trimmed.first() else {
            return Ok((NextNode::End, 0));
        };

        for key in KEYWORDS {
            if (key.parentheses_only && !self.parentheses) || !trimmed.starts_with(key.text) {
                continue;
            }
            let mut len = key.text.len();
            let mut distance = SQLITE_FTS3_DEFAULT_NEAR_PARAM;
            if key.query == Fts3Query::Near {
                if let Some(suffix) = trimmed[len..].strip_prefix(b"/") {
                    let mut digits = suffix.iter().take_while(|byte| byte.is_ascii_digit());
                    let parsed = digits.try_fold((0i32, 0usize), |(value, count), &byte| {
                        Some((
                            value.checked_mul(10)?.checked_add(i32::from(byte - b'0'))?,
                            count + 1,
                        ))
                    });
                    // Overflow leaves NEAR followed by '/', so it is not a keyword.
                    if let Some((value, count)) = parsed {
                        if count != 0 {
                            len += 1 + count;
                            distance = value.min(1_000_000_000);
                        }
                    }
                }
            }
            let next = trimmed.get(len).copied().unwrap_or(0);
            if fts3_is_space(next) || matches!(next, b'"' | b'(' | b')' | 0) {
                return Ok((NextNode::Operator(key.query, distance), leading + len));
            }
        }

        match first {
            b'"' => {
                let quoted = &trimmed[1..];
                let end = quoted
                    .iter()
                    .position(|&byte| byte == b'"')
                    .ok_or_else(syntax_error)?;
                let start = position + leading + 1;
                let id = self.get_next_string(start..start + end)?;
                return Ok((NextNode::Operand(id, false), leading + end + 2));
            }
            b'(' if self.parentheses => return Ok((NextNode::Open, leading + 1)),
            b')' if self.parentheses => return Ok((NextNode::Close, leading + 1)),
            _ => {}
        }

        let mut column = self.default_column;
        let mut offset = 0;
        for (index, name) in self.columns.iter().enumerate() {
            let name = c_string(name);
            if trimmed.get(name.len()) == Some(&b':')
                && trimmed[..name.len()].eq_ignore_ascii_case(name)
            {
                column = i32::try_from(index).map_err(|_| syntax_error())?;
                offset = leading + name.len() + 1;
                break;
            }
        }
        let (node, consumed) = self.get_next_token(position + offset..self.query.len(), column)?;
        Ok((node, offset + consumed))
    }

    fn insert_binary_operator(&mut self, frame: &mut ParseFrame, operator: Fts3ExprId) {
        let precedence = op_precedence(self.nodes[operator.0].query, self.parentheses);
        let mut split = frame.previous.expect("operator follows an operand");
        while let Some(parent) = self.nodes[split.0].parent {
            if op_precedence(self.nodes[parent.0].query, self.parentheses) > precedence {
                break;
            }
            split = parent;
        }
        if let Some(parent) = self.nodes[split.0].parent {
            set_right(&mut self.nodes, parent, operator);
        } else {
            frame.root = Some(operator);
        }
        set_left(&mut self.nodes, operator, split);
        frame.previous = Some(operator);
        frame.has_operand = false;
    }

    fn insert_operand(
        &mut self,
        frame: &mut ParseFrame,
        operand: Fts3ExprId,
        excluded: bool,
    ) -> DbResult<()> {
        if excluded {
            let operator = self.new_node(Fts3Query::Not, 0, None)?;
            set_right(&mut self.nodes, operator, operand);
            if let Some(left) = frame.excluded.replace(operator) {
                set_left(&mut self.nodes, operator, left);
            }
            return Ok(());
        }
        if frame.has_operand {
            let and = self.new_node(Fts3Query::And, 0, None)?;
            self.insert_binary_operator(frame, and);
        }
        if let Some(operator) = frame.previous {
            if self.nodes[operator.0].query == Fts3Query::Near
                && self.nodes[operand.0].query != Fts3Query::Phrase
            {
                return Err(syntax_error());
            }
            set_right(&mut self.nodes, operator, operand);
        } else {
            frame.root = Some(operand);
        }
        frame.previous = Some(operand);
        frame.has_operand = true;
        Ok(())
    }

    fn finish_frame(&mut self, frame: ParseFrame) -> DbResult<Option<Fts3ExprId>> {
        if frame.root.is_some() && !frame.has_operand {
            return Err(syntax_error());
        }
        if let Some(not) = frame.excluded {
            let root = frame.root.ok_or_else(syntax_error)?;
            let mut first = not;
            while let Some(left) = self.nodes[first.0].left {
                first = left;
            }
            set_left(&mut self.nodes, first, root);
            Ok(Some(not))
        } else {
            Ok(frame.root)
        }
    }

    fn parse(&mut self) -> DbResult<Option<Fts3ExprId>> {
        let mut frame = ParseFrame::default();
        let mut saved = Vec::new();
        let mut nesting = 0i32;
        let mut position = 0;
        loop {
            let (node, consumed) = self.get_next_node(position)?;
            match node {
                NextNode::End | NextNode::Close => {
                    if matches!(node, NextNode::Close) {
                        nesting = nesting.checked_sub(1).ok_or_else(syntax_error)?;
                    }
                    let group = self.finish_frame(frame)?;
                    if let Some(parent) = saved.pop() {
                        frame = parent;
                        if let Some(operand) = group {
                            self.insert_operand(&mut frame, operand, false)?;
                        }
                    } else if nesting == 0 {
                        return Ok(group);
                    } else {
                        return Err(syntax_error());
                    }
                }
                NextNode::Open => {
                    if nesting == SQLITE_MAX_EXPR_DEPTH {
                        return Err(syntax_error());
                    }
                    nesting += 1;
                    saved.try_reserve(1)?;
                    saved.push(std::mem::take(&mut frame));
                }
                NextNode::Skip => {}
                NextNode::Operand(operand, excluded) => {
                    self.insert_operand(&mut frame, operand, excluded)?;
                }
                NextNode::Operator(query, distance) => {
                    let previous = frame
                        .previous
                        .filter(|_| frame.has_operand)
                        .ok_or_else(syntax_error)?;
                    if query == Fts3Query::Near && self.nodes[previous.0].query != Fts3Query::Phrase
                    {
                        return Err(syntax_error());
                    }
                    let operator = self.new_node(query, distance, None)?;
                    self.insert_binary_operator(&mut frame, operator);
                }
            }
            if consumed == 0 && !matches!(node, NextNode::End) {
                return Err(syntax_error());
            }
            position += consumed;
        }
    }
}

fn op_precedence(query: Fts3Query, parentheses: bool) -> i32 {
    if !parentheses && query == Fts3Query::Or {
        2
    } else {
        query as i32
    }
}

fn set_left(nodes: &mut [Fts3Expr], parent: Fts3ExprId, child: Fts3ExprId) {
    nodes[parent.0].left = Some(child);
    nodes[child.0].parent = Some(parent);
}

fn set_right(nodes: &mut [Fts3Expr], parent: Fts3ExprId, child: Fts3ExprId) {
    nodes[parent.0].right = Some(child);
    nodes[child.0].parent = Some(parent);
}

fn leftmost_leaf(nodes: &[Fts3Expr], mut node: Fts3ExprId, query: Fts3Query) -> Fts3ExprId {
    while nodes[node.0].query == query {
        node = nodes[node.0].left.expect("binary node has a left child");
    }
    node
}

fn reuse_operator(
    nodes: &mut [Fts3Expr],
    free: &mut Option<Fts3ExprId>,
    left: Fts3ExprId,
    right: Fts3ExprId,
) -> Fts3ExprId {
    let operator = free.expect("one recycled operator per pair");
    *free = nodes[operator.0].parent.take();
    set_left(nodes, operator, left);
    set_right(nodes, operator, right);
    operator
}

fn fts3_expr_balance(
    nodes: &mut [Fts3Expr],
    root: Fts3ExprId,
    depth: usize,
) -> DbResult<Fts3ExprId> {
    if depth == 0 {
        return Err(syntax_error());
    }
    let query = nodes[root.0].query;
    match query {
        Fts3Query::And | Fts3Query::Or => {
            let mut buckets = [None; SQLITE_FTS3_MAX_EXPR_DEPTH];
            let buckets = &mut buckets[..depth];
            let mut free = None;
            let mut leaf = leftmost_leaf(nodes, root, query);
            loop {
                let parent = nodes[leaf.0].parent.take();
                let mut subtree = fts3_expr_balance(nodes, leaf, depth - 1)?;
                // Merge consecutive runs of equal size, preserving phrase order.
                let mut slots = buckets.iter_mut();
                loop {
                    let bucket = slots.next().ok_or_else(depth_error)?;
                    if let Some(left) = bucket.take() {
                        subtree = reuse_operator(nodes, &mut free, left, subtree);
                    } else {
                        *bucket = Some(subtree);
                        break;
                    }
                }
                let Some(parent) = parent else {
                    break;
                };
                let right = nodes[parent.0]
                    .right
                    .expect("binary node has a right child");
                leaf = leftmost_leaf(nodes, right, query);
                // Splice out the consumed operator and reuse its arena slot.
                if let Some(grandparent) = nodes[parent.0].parent {
                    set_left(nodes, grandparent, right);
                } else {
                    nodes[right.0].parent = None;
                }
                nodes[parent.0].parent = free;
                free = Some(parent);
            }

            let mut result = None;
            for left in buckets.iter().copied().flatten() {
                result = Some(match result {
                    Some(right) => reuse_operator(nodes, &mut free, left, right),
                    None => left,
                });
            }
            debug_assert!(free.is_none());
            Ok(result.expect("associative expression has leaves"))
        }
        Fts3Query::Not => {
            let left = nodes[root.0].left.expect("NOT has a left child");
            let right = nodes[root.0].right.expect("NOT has a right child");
            nodes[left.0].parent = None;
            nodes[right.0].parent = None;
            let left = fts3_expr_balance(nodes, left, depth - 1)?;
            let right = fts3_expr_balance(nodes, right, depth - 1)?;
            set_left(nodes, root, left);
            set_right(nodes, root, right);
            Ok(root)
        }
        Fts3Query::Near | Fts3Query::Phrase => Ok(root),
    }
}

fn fts3_expr_check_depth(nodes: &[Fts3Expr], root: Fts3ExprId, depth: usize) -> DbResult<()> {
    for child in [nodes[root.0].left, nodes[root.0].right]
        .into_iter()
        .flatten()
    {
        let child_depth = depth.checked_sub(1).ok_or_else(depth_error)?;
        fts3_expr_check_depth(nodes, child, child_depth)?;
    }
    Ok(())
}

fn fts3_expr_parse_unbalanced(
    tokenizer: &ConfiguredTokenizer,
    language_id: i32,
    columns: &[Vec<u8>],
    fts4: bool,
    default_column: i32,
    query: &[u8],
    parentheses: bool,
) -> DbResult<Option<Fts3ExprTree>> {
    let mut context = ParseContext {
        tokenizer,
        language_id,
        columns,
        fts4,
        default_column,
        parentheses,
        query,
        tokenizer_bytes: None,
        nodes: Vec::new(),
    };
    let root = context.parse()?;
    Ok(root.map(|root| Fts3ExprTree {
        root,
        nodes: context.nodes,
    }))
}

/// Parse MATCH using the legacy syntax of the default build profile.
pub fn fts3_expr_parse(
    tokenizer: &ConfiguredTokenizer,
    language_id: i32,
    columns: &[Vec<u8>],
    fts4: bool,
    default_column: i32,
    query: &[u8],
) -> DbResult<Option<Fts3ExprTree>> {
    fts3_expr_parse_with_syntax(
        tokenizer,
        language_id,
        columns,
        fts4,
        default_column,
        query,
        SQLITE_FTS3_ENABLE_PARENTHESES,
    )
}

/// Select the parenthesized grammar per call rather than mutating a process global.
pub fn fts3_expr_parse_with_syntax(
    tokenizer: &ConfiguredTokenizer,
    language_id: i32,
    columns: &[Vec<u8>],
    fts4: bool,
    default_column: i32,
    query: &[u8],
    parentheses: bool,
) -> DbResult<Option<Fts3ExprTree>> {
    let result: DbResult<_> = (|| {
        let Some(mut tree) = fts3_expr_parse_unbalanced(
            tokenizer,
            language_id,
            columns,
            fts4,
            default_column,
            query,
            parentheses,
        )?
        else {
            return Ok(None);
        };
        let depth = SQLITE_FTS3_MAX_EXPR_DEPTH;
        tree.root = fts3_expr_balance(&mut tree.nodes, tree.root, depth)?;
        fts3_expr_check_depth(&tree.nodes, tree.root, depth)?;
        Ok(Some(tree))
    })();
    match result {
        Err(error) if error.code == ResultCode::ERROR => {
            Err(malformed_match(query, Vec::try_reserve_exact))
        }
        Err(error) if error.code == ResultCode::TOOBIG => Err(DbError::new(
            ResultCode::ERROR,
            format!(
                "FTS expression tree is too large (maximum depth {SQLITE_FTS3_MAX_EXPR_DEPTH})"
            ),
        )),
        result => result,
    }
}

fn malformed_match(
    query: &[u8],
    reserve: impl FnOnce(&mut Vec<u8>, usize) -> Result<(), TryReserveError>,
) -> DbError {
    let query = c_string(query);
    let prefix = b"malformed MATCH expression: [";
    let Some(len) = query.len().checked_add(prefix.len() + 1) else {
        return syntax_error();
    };
    let mut message = Vec::new();
    if reserve(&mut message, len).is_err() {
        // The detailed diagnostic is optional; it must not change the parse result code.
        return syntax_error();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(query);
    message.push(b']');
    DbError::from_bytes(ResultCode::ERROR, message)
}

pub fn fts3_expr_free(tree: Fts3ExprTree) {
    // Arena links are IDs, so dropping the owned phrase/evaluation state does not recurse.
    drop(tree);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_tokenizer::{Tokenizer, TokenizerInstance, TokenizerModule};
    use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
    use std::sync::{Arc, Mutex};

    fn simple() -> ConfiguredTokenizer {
        ConfiguredTokenizer::create(fts3_simple_tokenizer_module(), &[]).unwrap()
    }

    fn parse(query: &[u8], parentheses: bool) -> DbResult<Option<Fts3ExprTree>> {
        fts3_expr_parse_with_syntax(&simple(), 0, &[], false, -1, query, parentheses)
    }

    fn shape(tree: &Fts3ExprTree) -> String {
        fn visit(tree: &Fts3ExprTree, id: Fts3ExprId, parent: Option<Fts3ExprId>) -> String {
            let node = &tree.nodes[id.0];
            assert_eq!(node.parent, parent);
            if let Some(phrase) = &node.phrase {
                assert_eq!(node.query, Fts3Query::Phrase);
                assert!(node.left.is_none() && node.right.is_none());
                return phrase
                    .tokens
                    .iter()
                    .map(|token| String::from_utf8_lossy(&token.text))
                    .collect::<Vec<_>>()
                    .join(" ");
            }
            let left = visit(tree, node.left.unwrap(), Some(id));
            let right = visit(tree, node.right.unwrap(), Some(id));
            if node.query == Fts3Query::Near {
                format!("Near/{}({left},{right})", node.near_distance)
            } else {
                format!("{:?}({left},{right})", node.query)
            }
        }
        visit(tree, tree.root, None)
    }

    #[test]
    fn legacy_precedence_and_exclusions() {
        let tree = fts3_expr_parse(&simple(), 0, &[], false, -1, b"a b OR c -d -e")
            .unwrap()
            .unwrap();
        assert_eq!(shape(&tree), "Not(Not(And(a,Or(b,c)),d),e)");
        assert_eq!(
            shape(&parse(b"a OR -x b", false).unwrap().unwrap()),
            "Not(Or(a,b),x)"
        );
        assert_eq!(
            shape(&parse(b"a AND NOT ORacle", false).unwrap().unwrap()),
            "And(And(a,and),And(not,oracle))"
        );
        assert!(parse(b"-a -b", false).is_err());
        assert!(parse(b"a OR -x", false).is_err());
        fts3_expr_free(tree);
    }

    #[test]
    fn parenthesized_precedence_and_near_operands() {
        assert_eq!(
            shape(
                &parse(b"a OR b AND (c NOT d NEAR/2 e)", true)
                    .unwrap()
                    .unwrap()
            ),
            "Or(a,And(b,Not(c,Near/2(d,e))))"
        );
        assert_eq!(
            shape(&parse(b"(((a))) NEAR (b)", true).unwrap().unwrap()),
            "Near/10(a,b)"
        );
        assert_eq!(
            shape(&parse(b"a () -b", true).unwrap().unwrap()),
            "And(a,b)"
        );
        assert!(parse(b" ( () ) ", true).unwrap().is_none());
        for query in [
            &b"a NEAR (b OR c)"[..],
            b"(a OR b) NEAR c",
            b"a OR ()",
            b"a)",
            b"((a)",
            b"(a AND)",
        ] {
            let error = parse(query, true).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert!(error
                .message_bytes()
                .starts_with(b"malformed MATCH expression: ["));
        }
    }

    #[test]
    fn near_distance_checks_delimiters_overflow_and_clamping() {
        for (query, expected) in [
            (&b"a NEAR/0 b"[..], "Near/0(a,b)"),
            (b"a NEAR/2147483647 b", "Near/1000000000(a,b)"),
            (b"a NEAR/2147483648 b", "And(And(a,near),And(2147483648,b))"),
            (b"a NEAR/1x b", "And(And(a,near),And(1x,b))"),
            (b"a NEAR\"b c\"", "Near/10(a,b c)"),
            (b"a OR,b", "And(And(a,or),b)"),
        ] {
            assert_eq!(shape(&parse(query, false).unwrap().unwrap()), expected);
        }
    }

    #[test]
    fn phrases_preserve_columns_flags_and_raw_bytes() {
        let columns = [b"title".to_vec(), b"body".to_vec()];
        let parse = |query: &[u8], fts4, parentheses| {
            fts3_expr_parse_with_syntax(&simple(), 0, &columns, fts4, 7, query, parentheses)
                .unwrap()
        };
        let tree = parse(b" \x0bTiTlE:^^Al* \"foO* ^b\xff\" body:beta", true, false).unwrap();
        let phrases = tree
            .nodes
            .iter()
            .filter_map(|node| node.phrase.as_ref())
            .map(|phrase| {
                (
                    phrase.column,
                    phrase
                        .tokens
                        .iter()
                        .map(|token| (token.text.as_slice(), token.prefix, token.first))
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            phrases,
            [
                (0, vec![(&b"al"[..], true, true)]),
                (
                    7,
                    vec![(&b"foo"[..], true, false), (&b"b\xff"[..], false, true)]
                ),
                (1, vec![(&b"beta"[..], false, false)])
            ]
        );
        let fts3 = parse(b"^x \"^y\"", false, false).unwrap();
        let first = fts3
            .nodes
            .iter()
            .filter_map(|node| node.phrase.as_ref().map(|phrase| phrase.tokens[0].first))
            .collect::<Vec<_>>();
        assert_eq!(first, [false, true]);
        assert!(parse(b"title:\"foo\"", false, false).is_none());
        let quoted = parse(b"(title:\"foo\") ignored", false, true).unwrap();
        assert_eq!(shape(&quoted), "foo");
        assert_eq!(
            quoted.nodes[quoted.root.0].phrase.as_ref().unwrap().column,
            7
        );
        let empty = parse(b"\"\"", false, false).unwrap();
        assert!(empty.nodes[empty.root.0]
            .phrase
            .as_ref()
            .unwrap()
            .tokens
            .is_empty());
        let nul = parse(b"a\0b", false, false).unwrap();
        assert_eq!(shape(&nul).as_bytes(), b"a\0b");
    }

    #[test]
    fn balancing_preserves_order_shape_and_distinct_depth_errors() {
        let tree = parse(b"a OR (b OR c) OR (d OR e OR f) OR g", true)
            .unwrap()
            .unwrap();
        assert_eq!(shape(&tree), "Or(Or(Or(a,b),Or(c,d)),Or(Or(e,f),g))");
        assert_eq!(tree.nodes.len(), 13);

        let cap = (1 << SQLITE_FTS3_MAX_EXPR_DEPTH) - 1;
        let terms = b"x ".repeat(cap);
        assert_eq!(
            parse(&terms, false).unwrap().unwrap().nodes.len(),
            2 * cap - 1
        );
        let too_large = b"x ".repeat(cap + 1);
        let error = parse(&too_large, false).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"FTS expression tree is too large (maximum depth 12)"
        );

        let near = "a NEAR ".repeat(SQLITE_FTS3_MAX_EXPR_DEPTH) + "b";
        assert!(parse(near.as_bytes(), false).is_ok());
        let error = parse((near + " NEAR c").as_bytes(), false).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"FTS expression tree is too large (maximum depth 12)"
        );
        let not = "a ".to_owned() + &"-b ".repeat(SQLITE_FTS3_MAX_EXPR_DEPTH);
        let error = parse(not.as_bytes(), false).unwrap_err();
        assert!(error
            .message_bytes()
            .starts_with(b"malformed MATCH expression: ["));
    }

    #[test]
    fn blank_input_and_error_diagnostics_follow_sqlite_byte_rules() {
        assert!(parse(b"\t\x0b\x0c\r\n!?", false).unwrap().is_none());
        let allowed = "(".repeat(SQLITE_MAX_EXPR_DEPTH as usize)
            + "x"
            + &")".repeat(SQLITE_MAX_EXPR_DEPTH as usize);
        assert_eq!(
            shape(&parse(allowed.as_bytes(), true).unwrap().unwrap()),
            "x"
        );
        assert!(parse(format!("({allowed})").as_bytes(), true).is_err());
        let error = parse(b"\"\xff\0suffix", false).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"malformed MATCH expression: [\"\xff]"
        );
        assert_eq!(fts3_malloc_zero(4).unwrap(), [0; 4]);
        assert_eq!(fts3_malloc_zero(0).unwrap_err().code, ResultCode::NOMEM);
        assert_eq!(
            fts3_malloc_zero(usize::MAX).unwrap_err().code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn malformed_match_preserves_error_if_diagnostic_allocation_fails() {
        let error = malformed_match(b"\"", |message, _| message.try_reserve_exact(usize::MAX));
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"malformed MATCH expression");
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Open(Vec<u8>),
        Language(i32),
        Next,
        Close,
    }

    #[derive(Clone)]
    struct RecordingTokenizer {
        events: Arc<Mutex<Vec<Event>>>,
        version: i32,
        language_error: Option<ResultCode>,
        zero_width: bool,
    }

    impl TokenizerModule for RecordingTokenizer {
        fn version(&self) -> i32 {
            self.version
        }

        fn create(&self, _: &[&[u8]]) -> DbResult<TokenizerInstance> {
            Ok(Box::new(self.clone()))
        }
    }

    impl Tokenizer for RecordingTokenizer {
        fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
            let bytes = input.bytes().unwrap().to_vec();
            self.events.lock().unwrap().push(Event::Open(bytes));
            Ok(Box::new(RecordingCursor {
                config: self.clone(),
                input,
                seen: false,
            }))
        }
    }

    struct RecordingCursor {
        config: RecordingTokenizer,
        input: TokenizerInput,
        seen: bool,
    }

    impl TokenizerCursor for RecordingCursor {
        fn set_language_id(&mut self, language_id: i32) -> DbResult<()> {
            self.config
                .events
                .lock()
                .unwrap()
                .push(Event::Language(language_id));
            if let Some(code) = self.config.language_error {
                return Err(DbError::new(code, "language rejected"));
            }
            Ok(())
        }

        fn next(&mut self) -> DbResult<Option<Token<'_>>> {
            self.config.events.lock().unwrap().push(Event::Next);
            if std::mem::replace(&mut self.seen, true) {
                return Ok(None);
            }
            if self.config.zero_width {
                return Ok(Some(Token {
                    text: b"normalized",
                    start: 0,
                    end: 0,
                    position: 0,
                }));
            }
            let text = self.input.bytes().unwrap();
            if text.is_empty() {
                return Ok(None);
            }
            Ok(Some(Token {
                text,
                start: 0,
                end: i32::try_from(text.len()).unwrap(),
                position: 0,
            }))
        }
    }

    #[test]
    fn zero_width_tokens_can_consume_a_prefix_marker_or_column_qualifier() {
        let tokenizer = ConfiguredTokenizer::create(
            Arc::new(RecordingTokenizer {
                events: Arc::default(),
                version: 0,
                language_error: None,
                zero_width: true,
            }),
            &[],
        )
        .unwrap();
        let columns = [b"tag".to_vec()];
        let parse = |query: &[u8]| fts3_expr_parse(&tokenizer, 0, &columns, false, -1, query);
        for (query, column, prefix) in [(&b"*"[..], -1, true), (b"TaG:", 0, false)] {
            let tree = parse(query).unwrap().unwrap();
            let phrase = tree.nodes[tree.root.0].phrase.as_ref().unwrap();
            assert_eq!(phrase.column, column);
            assert_eq!(phrase.tokens.len(), 1);
            assert_eq!(phrase.tokens[0].text, b"normalized");
            assert_eq!(phrase.tokens[0].prefix, prefix);
        }
        assert_eq!(parse(b"x").unwrap_err().code, ResultCode::ERROR);
    }

    impl Drop for RecordingCursor {
        fn drop(&mut self) {
            self.config.events.lock().unwrap().push(Event::Close);
        }
    }

    #[test]
    fn quoted_phrase_with_trailing_whitespace_needs_no_shared_query_copy() {
        let events = Arc::new(Mutex::new(Vec::new()));
        let tokenizer = ConfiguredTokenizer::create(
            Arc::new(RecordingTokenizer {
                events: Arc::clone(&events),
                version: 0,
                language_error: None,
                zero_width: false,
            }),
            &[],
        )
        .unwrap();
        let mut query = b"\"x\"".to_vec();
        query.resize(64 * 1024, b' ');
        let mut context = ParseContext {
            tokenizer: &tokenizer,
            language_id: 0,
            columns: &[],
            fts4: false,
            default_column: -1,
            parentheses: false,
            query: &query,
            tokenizer_bytes: None,
            nodes: Vec::new(),
        };
        assert!(context.parse().unwrap().is_some());
        assert!(context.tokenizer_bytes.is_none());
        assert_eq!(
            *events.lock().unwrap(),
            [
                Event::Open(b"x".to_vec()),
                Event::Next,
                Event::Next,
                Event::Close
            ]
        );
    }

    #[test]
    fn tokenizer_closes_before_retry_and_on_language_error() {
        let events = Arc::new(Mutex::new(Vec::new()));
        let tokenizer = |version, language_error| {
            ConfiguredTokenizer::create(
                Arc::new(RecordingTokenizer {
                    events: Arc::clone(&events),
                    version,
                    language_error,
                    zero_width: false,
                }),
                &[],
            )
            .unwrap()
        };
        let parse = |tokenizer: &ConfiguredTokenizer, query: &[u8]| {
            fts3_expr_parse(tokenizer, 17, &[], false, -1, query)
        };
        let tree = parse(&tokenizer(1, None), b"a\"b\"c").unwrap().unwrap();
        assert_eq!(shape(&tree), "And(And(a,b),c)");
        assert_eq!(
            std::mem::take(&mut *events.lock().unwrap()),
            [
                Event::Open(b"a\"b\"c".to_vec()),
                Event::Language(17),
                Event::Next,
                Event::Close,
                Event::Open(b"a".to_vec()),
                Event::Language(17),
                Event::Next,
                Event::Close,
                Event::Open(b"b".to_vec()),
                Event::Language(17),
                Event::Next,
                Event::Next,
                Event::Close,
                Event::Open(b"c".to_vec()),
                Event::Language(17),
                Event::Next,
                Event::Close,
            ]
        );
        let error = parse(&tokenizer(1, Some(ResultCode::IOERR_NOMEM)), b"x").unwrap_err();
        assert_eq!(error.code, ResultCode::IOERR_NOMEM);
        assert_eq!(error.message_bytes(), b"language rejected");
        assert_eq!(
            std::mem::take(&mut *events.lock().unwrap()),
            [
                Event::Open(b"x".to_vec()),
                Event::Language(17),
                Event::Close
            ]
        );
        assert!(parse(&tokenizer(0, Some(ResultCode::ERROR)), b"x").is_ok());
        assert_eq!(
            *events.lock().unwrap(),
            [Event::Open(b"x".to_vec()), Event::Next, Event::Close]
        );
    }
}
