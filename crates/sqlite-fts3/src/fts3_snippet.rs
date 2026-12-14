//! FTS3/4 snippet, offsets and matchinfo auxiliary functions.

use crate::fts3_tokenizer::{c_string, copy_bytes, TokenizerCursor, TokenizerInput};
use crate::fts3int::{
    fts3_get_varint32, peer_signatures, Fts3Cursor, Fts3Expr, Fts3ExprId, Fts3ExprTree, Fts3Query,
    Fts3SnippetOptions, Fts3SqlHost, Fts3Table, MatchinfoBuffer, PositionSnapshot,
    FTS_CORRUPT_VTAB, POS_COLUMN, POS_END,
};
use crate::{fts3_open_tokenizer, fts3_segments_close, fts3_select_docsize, fts3_select_doctotal};
use core::printf::{sqlite3_snprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    DbError, DbResult, Encoding, FunctionContext, ResultCode, StatementId, Value,
};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use std::ops::Range;

const FTS3_MATCHINFO_DEFAULT: &[u8] = b"pcx";

/// Query operations supplied by the module that owns `fts3.c` evaluation.
pub struct Fts3SnippetEvaluator {
    pub decode_varint32: peer_signatures::GetVarint32,
    pub get_varint: peer_signatures::GetVarint,
    pub get_varint_bounded: peer_signatures::GetVarintBounded,
    pub phrase_positions: peer_signatures::EvalPhrasePoslist,
    pub phrase_position_snapshot: peer_signatures::EvalPhrasePositionSnapshot,
    pub phrase_stats: peer_signatures::EvalPhraseStats,
    pub test_deferred: peer_signatures::EvalTestDeferred,
    pub cancel_msr: peer_signatures::MsrCancel,
}

/// Bind the auxiliary callbacks to the `fts3.c` evaluator in the crate root.
///
/// The supplied module must export the original evaluator operations, including
/// `fts3_get_varint32` under its original name (not the crate-root decode alias).
/// It also supplies `fts3_eval_phrase_position_snapshot` for streaming matchinfo.
#[macro_export]
macro_rules! fts3_snippet_bind_evaluator {
    ($module:path) => {
        use $module as fts3_snippet_eval_owner;
        const FTS3_SNIPPET_EVALUATOR: $crate::fts3_snippet::Fts3SnippetEvaluator =
            $crate::fts3_snippet::Fts3SnippetEvaluator {
                decode_varint32: fts3_snippet_eval_owner::fts3_get_varint32,
                get_varint: fts3_snippet_eval_owner::fts3_get_varint,
                get_varint_bounded: fts3_snippet_eval_owner::fts3_get_varint_bounded,
                phrase_positions: fts3_snippet_eval_owner::fts3_eval_phrase_poslist,
                phrase_position_snapshot:
                    fts3_snippet_eval_owner::fts3_eval_phrase_position_snapshot,
                phrase_stats: fts3_snippet_eval_owner::fts3_eval_phrase_stats,
                test_deferred: fts3_snippet_eval_owner::fts3_eval_test_deferred,
                cancel_msr: fts3_snippet_eval_owner::fts3_msr_cancel,
            };

        pub fn fts3_snippet(
            ctx: &mut dyn ::core::sqliteint::FunctionContext,
            host: &mut dyn $crate::fts3int::Fts3SqlHost,
            table: &mut $crate::fts3int::Fts3Table,
            cursor: &mut $crate::fts3int::Fts3Cursor,
            options: $crate::fts3int::Fts3SnippetOptions<'_>,
        ) {
            $crate::fts3_snippet::fts3_snippet(
                &FTS3_SNIPPET_EVALUATOR,
                ctx,
                host,
                table,
                cursor,
                options,
            );
        }

        pub fn fts3_offsets(
            ctx: &mut dyn ::core::sqliteint::FunctionContext,
            host: &mut dyn $crate::fts3int::Fts3SqlHost,
            table: &mut $crate::fts3int::Fts3Table,
            cursor: &mut $crate::fts3int::Fts3Cursor,
        ) {
            $crate::fts3_snippet::fts3_offsets(&FTS3_SNIPPET_EVALUATOR, ctx, host, table, cursor);
        }

        pub fn fts3_matchinfo(
            ctx: &mut dyn ::core::sqliteint::FunctionContext,
            host: &mut dyn $crate::fts3int::Fts3SqlHost,
            table: &mut $crate::fts3int::Fts3Table,
            cursor: &mut $crate::fts3int::Fts3Cursor,
            format: Option<&[u8]>,
        ) {
            $crate::fts3_snippet::fts3_matchinfo(
                &FTS3_SNIPPET_EVALUATOR,
                ctx,
                host,
                table,
                cursor,
                format,
            );
        }

        const _: $crate::fts3int::peer_signatures::Snippet = fts3_snippet;
        const _: $crate::fts3int::peer_signatures::Offsets = fts3_offsets;
        const _: $crate::fts3int::peer_signatures::Matchinfo = fts3_matchinfo;
    };
}

const _: peer_signatures::ExprIterate = fts3_expr_iterate;
const _: peer_signatures::MIBufferFree = fts3_mi_buffer_free;

fn corrupt(message: &'static str) -> DbError {
    DbError::new(FTS_CORRUPT_VTAB, message)
}

fn oom() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn reserve<T>(output: &mut Vec<T>, count: usize) -> DbResult<()> {
    let bytes = output
        .len()
        .checked_add(count)
        .and_then(|len| len.checked_mul(size_of::<T>()))
        .ok_or_else(oom)?;
    if bytes > SQLITE_MAX_ALLOCATION_SIZE {
        return Err(oom());
    }
    output.try_reserve(count)?;
    Ok(())
}

pub(crate) fn set_result_error_code(ctx: &mut dyn FunctionContext, code: ResultCode) {
    ctx.set_error(result_code_error(code));
}

pub(crate) fn result_code_error(code: ResultCode) -> DbError {
    const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));
    let message = match code {
        ABORT_ROLLBACK => "abort due to ROLLBACK",
        ResultCode::ROW => "another row available",
        ResultCode::DONE => "no more rows available",
        _ => match code.primary() {
            ResultCode::OK => "not an error",
            ResultCode::ERROR => "SQL logic error",
            ResultCode::PERM => "access permission denied",
            ResultCode::ABORT => "query aborted",
            ResultCode::BUSY => "database is locked",
            ResultCode::LOCKED => "database table is locked",
            ResultCode::NOMEM => "out of memory",
            ResultCode::READONLY => "attempt to write a readonly database",
            ResultCode::INTERRUPT => "interrupted",
            ResultCode::IOERR => "disk I/O error",
            ResultCode::CORRUPT => "database disk image is malformed",
            ResultCode::NOTFOUND => "unknown operation",
            ResultCode::FULL => "database or disk is full",
            ResultCode::CANTOPEN => "unable to open database file",
            ResultCode::PROTOCOL => "locking protocol",
            ResultCode::SCHEMA => "database schema has changed",
            ResultCode::TOOBIG => "string or blob too big",
            ResultCode::CONSTRAINT => "constraint failed",
            ResultCode::MISMATCH => "datatype mismatch",
            ResultCode::MISUSE => "bad parameter or other API misuse",
            ResultCode::AUTH => "authorization denied",
            ResultCode::RANGE => "column index out of range",
            ResultCode::NOTADB => "file is not a database",
            ResultCode::NOTICE => "notification message",
            ResultCode::WARNING => "warning message",
            _ => "unknown error",
        },
    };
    DbError::new(code, message)
}

fn fts3_expr_iterate2(
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    index: &mut usize,
    visit: &mut impl FnMut(Fts3ExprId, &mut Fts3Expr, usize) -> DbResult<()>,
) -> DbResult<()> {
    let node = tree
        .nodes
        .get_mut(id.0)
        .ok_or_else(|| corrupt("invalid FTS3 expression node"))?;
    if node.query == Fts3Query::Phrase {
        visit(id, node, *index)?;
        *index += 1;
    } else {
        let left = node.left.ok_or_else(|| corrupt("missing FTS3 operand"))?;
        let right = node.right.ok_or_else(|| corrupt("missing FTS3 operand"))?;
        let visit_right = node.query != Fts3Query::Not;
        fts3_expr_iterate2(tree, left, index, visit)?;
        if visit_right {
            fts3_expr_iterate2(tree, right, index, visit)?;
        }
    }
    Ok(())
}

/// Visit positive phrases, left-to-right, omitting every right operand of NOT.
pub fn fts3_expr_iterate(
    tree: &mut Fts3ExprTree,
    root: Fts3ExprId,
    visit: &mut dyn FnMut(&mut Fts3Expr, usize) -> DbResult<()>,
) -> DbResult<()> {
    fts3_expr_iterate2(tree, root, &mut 0, &mut |_, node, index| visit(node, index))
}

#[derive(Clone, Copy)]
struct Phrase {
    id: Fts3ExprId,
    tokens: usize,
}

struct LoadDoclistCtx {
    phrases: Vec<Phrase>,
    tokens: usize,
}

fn fts3_expr_load_doclists(
    tree: &mut Fts3ExprTree,
    number_phrases: bool,
) -> DbResult<LoadDoclistCtx> {
    // The evaluator loads doclists on demand. Here we retain stable phrase IDs,
    // not borrows into the evaluator state, which may change on restart.
    let mut list = LoadDoclistCtx {
        phrases: Vec::new(),
        tokens: 0,
    };
    fts3_expr_iterate2(tree, tree.root, &mut 0, &mut |id, node, index| {
        let tokens = node
            .phrase
            .as_ref()
            .ok_or_else(|| corrupt("missing FTS3 phrase"))?
            .tokens
            .len();
        if number_phrases {
            node.phrase_index = Some(index);
        }
        list.tokens = list.tokens.checked_add(tokens).ok_or_else(oom)?;
        reserve(&mut list.phrases, 1)?;
        list.phrases.push(Phrase { id, tokens });
        Ok(())
    })?;
    Ok(list)
}

fn fts3_get_delta_position(
    evaluator: &Fts3SnippetEvaluator,
    input: &mut &[u8],
    position: i64,
) -> DbResult<i64> {
    let (delta, len) = fts3_get_varint32(input, evaluator.decode_varint32)?;
    *input = &input[len..];
    position
        .checked_add(i64::from(delta) - 2)
        .ok_or_else(|| corrupt("FTS3 position overflow"))
}

fn fts3_columnlist_count(input: &mut &[u8]) -> DbResult<u32> {
    let mut continuation = false;
    let mut count = 0u32;
    for (offset, &byte) in input.iter().enumerate() {
        if !continuation && byte <= POS_COLUMN {
            *input = &input[offset..];
            return Ok(count);
        }
        continuation = byte >= 0x80;
        if !continuation {
            count = count.wrapping_add(1);
        }
    }
    Err(corrupt("unterminated FTS3 position list"))
}

#[derive(Default)]
struct StrBuffer(Option<Vec<u8>>);

impl StrBuffer {
    fn append(&mut self, bytes: &[u8]) -> DbResult<()> {
        let output = self.0.get_or_insert_with(Vec::new);
        reserve(output, bytes.len())?;
        output.extend_from_slice(bytes);
        Ok(())
    }

    fn result(self, nul_terminated: bool) -> Value {
        match self.0 {
            None => Value::Null,
            Some(mut bytes) => {
                if nul_terminated {
                    bytes.truncate(c_string(&bytes).len());
                }
                Value::Text {
                    bytes,
                    encoding: Encoding::Utf8,
                }
            }
        }
    }
}

fn token_range(start: i32, end: i32, len: usize) -> DbResult<Range<usize>> {
    if start < 0 || end < start || end as usize > len {
        Err(corrupt("invalid FTS3 tokenizer byte offsets"))
    } else {
        Ok(start as usize..end as usize)
    }
}

#[derive(Clone, Copy, Default)]
struct SnippetFragment {
    column: usize,
    position: i64,
    covered: u64,
    highlight: u64,
}

struct SnippetPhrase {
    tokens: usize,
    encoded: Vec<u8>,
    head: Option<PositionIter>,
    tail: Option<PositionIter>,
}

impl SnippetPhrase {
    fn new(evaluator: &Fts3SnippetEvaluator, tokens: usize, list: Option<&[u8]>) -> DbResult<Self> {
        let mut encoded = Vec::new();
        let first = if let Some(list) = list {
            let first = snippet_first_position(evaluator, list)?;
            let mut input = &list[first.next..];
            fts3_columnlist_count(&mut input)?;
            // Snapshot only this column, including its terminating marker.
            let len = list.len() - input.len() + 1;
            reserve(&mut encoded, len)?;
            encoded.extend_from_slice(&list[..len]);
            Some(first)
        } else {
            None
        };
        Ok(Self {
            tokens,
            encoded,
            head: first,
            tail: first,
        })
    }
}

#[derive(Clone, Copy)]
struct PositionIter {
    position: i64,
    next: usize,
}

impl PositionIter {
    fn first(evaluator: &Fts3SnippetEvaluator, list: &[u8]) -> DbResult<Self> {
        let mut input = list;
        let position = fts3_get_delta_position(evaluator, &mut input, 0)?;
        Ok(Self {
            position,
            next: list.len() - input.len(),
        })
    }

    fn next(self, evaluator: &Fts3SnippetEvaluator, list: &[u8]) -> DbResult<Option<Self>> {
        let mut input = &list[self.next..];
        if input.first().is_some_and(|&byte| byte <= POS_COLUMN) {
            return Ok(None);
        }
        let position = fts3_get_delta_position(evaluator, &mut input, self.position)?;
        Ok(Some(Self {
            position,
            next: list.len() - input.len(),
        }))
    }

    fn advance(
        evaluator: &Fts3SnippetEvaluator,
        iter: &mut Option<Self>,
        list: &[u8],
        target: i64,
    ) -> DbResult<()> {
        while let Some(current) = iter.filter(|current| current.position < target) {
            *iter = current.next(evaluator, list)?;
        }
        Ok(())
    }
}

fn snippet_first_position(evaluator: &Fts3SnippetEvaluator, list: &[u8]) -> DbResult<PositionIter> {
    let first = PositionIter::first(evaluator, list)?;
    if first.position < 0 {
        return Err(corrupt("negative first FTS3 position"));
    }
    Ok(first)
}

fn fts3_best_snippet(
    evaluator: &Fts3SnippetEvaluator,
    width: usize,
    column: usize,
    phrases: &mut [SnippetPhrase],
    covered: u64,
    seen: &mut u64,
) -> DbResult<(SnippetFragment, u64)> {
    for (index, phrase) in phrases.iter().enumerate() {
        if phrase.head.is_some() {
            *seen |= 1 << (index % 64);
        }
    }

    let mut start = 0;
    let mut best = (SnippetFragment::default(), 0);
    loop {
        let end = start + width as i64;
        let mut fragment = SnippetFragment {
            column,
            position: start,
            ..Default::default()
        };
        let mut score = 0;
        for (index, phrase) in phrases.iter_mut().enumerate() {
            PositionIter::advance(evaluator, &mut phrase.head, &phrase.encoded, end)?;
            PositionIter::advance(evaluator, &mut phrase.tail, &phrase.encoded, start)?;
            let bit = 1 << (index % 64);
            let mut hit = phrase.tail;
            while let Some(current) = hit.filter(|current| (start..end).contains(&current.position))
            {
                score += if (covered | fragment.covered) & bit == 0 {
                    1000
                } else {
                    1
                };
                fragment.covered |= bit;
                let last = (current.position - start) as u32;
                let first = (last + 1).saturating_sub(phrase.tokens.min(width) as u32);
                if first <= last {
                    // This spelling also covers a phrase spanning all 64 bits.
                    fragment.highlight |= (u64::MAX >> (63 - last)) & (u64::MAX << first);
                }
                hit = current.next(evaluator, &phrase.encoded)?;
            }
        }
        if start == 0 || score > best.1 {
            best = (fragment, score);
        }
        let next = phrases
            .iter()
            .filter_map(|phrase| phrase.head.map(|head| head.position))
            .min();
        match next {
            Some(position) if position < i64::from(i32::MAX) => {
                start = position - width as i64 + 1;
            }
            _ => return Ok(best),
        }
    }
}

fn fts3_snippet_find_positions(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrases: &[Phrase],
    column: usize,
) -> DbResult<Vec<SnippetPhrase>> {
    for phrase in phrases {
        // The first pass may restart another phrase's evaluator, invalidating
        // its earlier position list. Use only the lists from the second pass.
        if let Some(list) =
            (evaluator.phrase_positions)(host, table, cursor, phrase.id, column as i32)?
        {
            snippet_first_position(evaluator, list)?;
        }
    }
    let mut result = Vec::new();
    reserve(&mut result, phrases.len())?;
    for phrase in phrases {
        result.push(SnippetPhrase::new(
            evaluator,
            phrase.tokens,
            (evaluator.phrase_positions)(host, table, cursor, phrase.id, column as i32)?,
        )?);
    }
    Ok(result)
}

fn fts3_snippet_shift(
    table: &Fts3Table,
    language: i32,
    width: usize,
    tail: &[u8],
    fragment: &mut SnippetFragment,
) -> DbResult<()> {
    let mask = fragment.highlight;
    if mask == 0 {
        return Ok(());
    }
    let left = mask.trailing_zeros() as i64;
    let right = width as i64 - (64 - i64::from(mask.leading_zeros()));
    let desired = (left - right) / 2;
    if desired > 0 {
        let mut tokens = fts3_open_tokenizer(
            &table.tokenizer,
            language,
            TokenizerInput::from_bytes(Some(tail))?,
        )?;
        let target = width as i64 + desired;
        let mut position = 0;
        while position < target {
            match tokens.next()? {
                Some(token) => position = i64::from(token.position),
                None => {
                    position += 1;
                    break;
                }
            }
        }
        let shift = (position - width as i64).clamp(0, desired);
        fragment.position += shift;
        fragment.highlight >>= shift as u32;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct SnippetMarkers<'a> {
    start: &'a [u8],
    end: &'a [u8],
    ellipsis: &'a [u8],
}

struct SnippetRenderContext<'a> {
    table: &'a Fts3Table,
    language: i32,
    width: usize,
}

fn fts3_snippet_text(
    render: &SnippetRenderContext<'_>,
    doc: &[u8],
    mut fragment: SnippetFragment,
    markers: SnippetMarkers<'_>,
    first_fragment: bool,
    last_fragment: bool,
    output: &mut StrBuffer,
) -> DbResult<()> {
    let &SnippetRenderContext {
        table,
        language,
        width,
    } = render;
    let mut tokens = fts3_open_tokenizer(
        &table.tokenizer,
        language,
        TokenizerInput::from_bytes(Some(doc))?,
    )?;
    let mut last_end = 0;
    let mut shifted = false;
    while let Some(token) = tokens.next_for_snippet()? {
        let position = i64::from(token.position);
        if position < fragment.position {
            continue;
        }
        let span = token_range(token.start, token.end, doc.len())?;
        if !shifted {
            fts3_snippet_shift(table, language, width, &doc[span.start..], &mut fragment)?;
            shifted = true;
            if fragment.position > 0 || !first_fragment {
                output.append(markers.ellipsis)?;
            } else if span.start > 0 {
                output.append(&doc[..span.start])?;
            }
            if position < fragment.position {
                continue;
            }
        }
        let offset = position - fragment.position;
        if offset >= width as i64 {
            if last_fragment {
                output.append(markers.ellipsis)?;
            }
            return Ok(());
        }
        if position > fragment.position {
            let gap = if span.start < last_end {
                // A negative append length means a NUL-terminated suffix in FTS3.
                c_string(&doc[last_end..])
            } else {
                &doc[last_end..span.start]
            };
            output.append(gap)?;
        }
        let highlighted = fragment.highlight & (1 << offset) != 0;
        if highlighted {
            output.append(markers.start)?;
        }
        last_end = span.end;
        output.append(&doc[span])?;
        if highlighted {
            output.append(markers.end)?;
        }
    }
    output.append(c_string(&doc[last_end..]))
}

fn snippet(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    column: i32,
    token_count: i32,
    markers: SnippetMarkers<'_>,
) -> DbResult<Value> {
    let Some(tree) = cursor.expression.as_mut() else {
        return Ok(empty_text());
    };
    let phrases = fts3_expr_load_doclists(tree, false)?.phrases;
    let mut fragments = [SnippetFragment::default(); 4];
    let mut count = 1;
    let width = loop {
        let width = if token_count < 0 {
            token_count.unsigned_abs() as usize
        } else {
            (token_count as usize).div_ceil(count)
        };
        let mut covered = 0;
        let mut seen = 0;
        for fragment in &mut fragments[..count] {
            let mut best = None;
            for col in 0..table.columns.len() {
                if column >= 0 && col != column as usize {
                    continue;
                }
                let mut positions =
                    fts3_snippet_find_positions(evaluator, host, table, cursor, &phrases, col)?;
                let (candidate, score) =
                    fts3_best_snippet(evaluator, width, col, &mut positions, covered, &mut seen)?;
                if best.is_none_or(|previous| score > previous) {
                    best = Some(score);
                    *fragment = candidate;
                }
            }
            covered |= fragment.covered;
        }
        if seen == covered || count == fragments.len() {
            break width;
        }
        count += 1;
    };
    let Some(statement) = content_statement(cursor)? else {
        return Ok(Value::Null);
    };
    let mut output = StrBuffer::default();
    let render = SnippetRenderContext {
        table,
        language: cursor.language_id,
        width,
    };
    for (index, fragment) in fragments[..count].iter().copied().enumerate() {
        let mut cell = host
            .column(statement, fragment.column as i32 + 1)?
            .copy_cell()?;
        if let Some(doc) = cell.value_text(Encoding::Utf8)? {
            fts3_snippet_text(
                &render,
                doc,
                fragment,
                markers,
                index == 0,
                index + 1 == count,
                &mut output,
            )?;
        }
    }
    Ok(output.result(true))
}

fn empty_text() -> Value {
    Value::Text {
        bytes: Vec::new(),
        encoding: Encoding::Utf8,
    }
}

fn content_statement(cursor: &Fts3Cursor) -> DbResult<Option<StatementId>> {
    cursor
        .statement
        .filter(|_| !cursor.require_seek)
        // A successful seek can leave a reset statement with SQL NULL columns.
        .map(|statement| cursor.content_row.then_some(statement))
        .ok_or_else(|| {
            DbError::new(
                ResultCode::MISUSE,
                "FTS3 content cursor has not been positioned",
            )
        })
}

/// Render highlighted fragments from the current row of a positioned cursor.
pub fn fts3_snippet(
    evaluator: &Fts3SnippetEvaluator,
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    options: Fts3SnippetOptions<'_>,
) {
    let Fts3SnippetOptions {
        start,
        end,
        ellipsis,
        column,
        token_count,
    } = options;
    if cursor.expression.is_none()
        || token_count == 0
        || (column >= 0 && column as usize >= table.columns.len())
    {
        ctx.set_result(empty_text());
        return;
    }
    let result = snippet(
        evaluator,
        host,
        table,
        cursor,
        column,
        token_count.clamp(-64, 64),
        SnippetMarkers {
            start: c_string(start),
            end: c_string(end),
            ellipsis: c_string(ellipsis),
        },
    );
    fts3_segments_close(host, table);
    match result {
        Ok(value) => ctx.set_result(value),
        Err(error) => set_result_error_code(ctx, error.code),
    }
}

struct TermOffset<'a> {
    position: Option<PositionIter>,
    encoded: &'a [u8],
    offset: i64,
}

fn fts3_expr_term_offset_init<'a>(
    terms: &mut Vec<TermOffset<'a>>,
    list: Option<(PositionIter, &'a [u8])>,
    tokens: usize,
) {
    let (position, encoded) = list.map_or((None, &[][..]), |(first, list)| (Some(first), list));
    for offset in (0..tokens as i64).rev() {
        terms.push(TermOffset {
            position,
            encoded,
            offset,
        });
    }
}

fn fts3_expr_restart_if(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrase: Fts3ExprId,
) -> DbResult<()> {
    fn phrase_mut(
        cursor: &mut Fts3Cursor,
        id: Fts3ExprId,
    ) -> DbResult<&mut crate::fts3int::Fts3Phrase> {
        cursor
            .expression
            .as_mut()
            .and_then(|tree| tree.nodes.get_mut(id.0))
            .and_then(|node| node.phrase.as_mut())
            .ok_or_else(|| corrupt("missing FTS3 phrase"))
    }

    if phrase_mut(cursor, phrase)?.incremental {
        let result = (evaluator.cancel_msr)(host, table, cursor, phrase);
        let reset = phrase_mut(cursor, phrase).map(|phrase| phrase.incremental = false);
        result?;
        reset?;
    }
    Ok(())
}

fn offsets_column(
    evaluator: &Fts3SnippetEvaluator,
    table: &Fts3Table,
    cursor: &Fts3Cursor,
    column: usize,
    doc: &[u8],
    terms: &mut [TermOffset<'_>],
    output: &mut StrBuffer,
) -> DbResult<()> {
    let mut tokens = fts3_open_tokenizer(
        &table.tokenizer,
        cursor.language_id,
        TokenizerInput::from_bytes(Some(doc))?,
    )?;
    let Some(mut token) = tokens.next()? else {
        return Ok(());
    };
    loop {
        let next = terms
            .iter_mut()
            .enumerate()
            .filter_map(|(index, term)| {
                let current = term.position?;
                let position = current.position - term.offset;
                (position < i64::from(i32::MAX)).then_some((position, index, term, current))
            })
            .min_by_key(|&(position, ..)| position);
        let Some((position, index, term, current)) = next else {
            return Ok(());
        };
        term.position = current.next(evaluator, term.encoded)?;
        while i64::from(token.position) < position {
            token = match tokens.next()? {
                Some(token) => token,
                None if table.content_table.is_some()
                    || cursor.writes_at_filter != table.writes =>
                {
                    return Ok(());
                }
                None => return Err(corrupt("FTS3 content is shorter than its position list")),
            };
        }
        let span = token_range(token.start, token.end, doc.len())?;
        let mut buf = [0; 64];
        let length = sqlite3_snprintf(
            &mut buf,
            b"%d %d %d %d ",
            &[
                PrintfArg::Integer(column as i64),
                PrintfArg::Integer(index as i64),
                PrintfArg::Integer(span.start as i64),
                PrintfArg::Integer(span.len() as i64),
            ],
            &mut PrintfContext::default(),
        )?;
        output.append(&buf[..length])?;
    }
}

fn offsets(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<Value> {
    let Some(tree) = cursor.expression.as_mut() else {
        return Ok(empty_text());
    };
    let list = fts3_expr_load_doclists(tree, false)?;
    let statement = content_statement(cursor)?;
    for phrase in &list.phrases {
        fts3_expr_restart_if(evaluator, host, table, cursor, phrase.id)?;
    }

    let mut output = StrBuffer::default();
    let mut positions = Vec::new();
    if statement.is_some() {
        reserve(&mut positions, list.phrases.len())?;
    }
    for column in 0..table.columns.len() {
        positions.clear();
        for phrase in &list.phrases {
            let encoded =
                (evaluator.phrase_positions)(host, table, cursor, phrase.id, column as i32)?;
            // Lookup and the first decode precede the NULL-content check.
            let first = encoded
                .map(|bytes| PositionIter::first(evaluator, bytes).map(|first| (first, bytes)))
                .transpose()?;
            if statement.is_some() {
                positions.push(
                    first
                        .map(|(first, bytes)| copy_bytes(bytes).map(|bytes| (first, bytes)))
                        .transpose()?,
                );
            }
        }
        let Some(statement) = statement else {
            continue;
        };
        let mut cell = host.column(statement, column as i32 + 1)?.copy_cell()?;
        if let Some(doc) = cell.value_text(Encoding::Utf8)? {
            let mut terms = Vec::new();
            reserve(&mut terms, list.tokens)?;
            for (positions, phrase) in positions.iter().zip(&list.phrases) {
                let list = positions
                    .as_ref()
                    .map(|(first, bytes)| (*first, bytes.as_slice()));
                fts3_expr_term_offset_init(&mut terms, list, phrase.tokens);
            }
            offsets_column(
                evaluator,
                table,
                cursor,
                column,
                doc,
                &mut terms,
                &mut output,
            )?;
        }
    }
    if let Some(bytes) = &mut output.0 {
        bytes.pop(); // The final tuple's trailing space.
    }
    Ok(output.result(false))
}

/// Report column, query term, byte offset and byte length for each hit.
pub fn fts3_offsets(
    evaluator: &Fts3SnippetEvaluator,
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) {
    if cursor.expression.is_none() {
        ctx.set_result(empty_text());
        return;
    }
    let result = offsets(evaluator, host, table, cursor);
    fts3_segments_close(host, table);
    match result {
        Ok(value) => ctx.set_result(value),
        Err(error) => set_result_error_code(ctx, error.code),
    }
}

#[derive(Debug)]
enum MatchinfoError {
    InvalidDirective(DbError),
    Runtime(DbError),
}

impl From<DbError> for MatchinfoError {
    fn from(error: DbError) -> Self {
        Self::Runtime(error)
    }
}

#[derive(Clone, Copy)]
enum MatchinfoFlag {
    Phrases,
    Columns,
    Documents,
    AverageLength,
    Length,
    Lcs,
    Hits,
    LocalHits,
    LocalHitMask,
}

impl MatchinfoFlag {
    fn check(byte: u8, table: &Fts3Table) -> Result<Self, MatchinfoError> {
        Ok(match byte {
            b'p' => Self::Phrases,
            b'c' => Self::Columns,
            b'n' if table.fts4 => Self::Documents,
            b'a' if table.fts4 => Self::AverageLength,
            b'l' if table.has_docsize => Self::Length,
            b's' => Self::Lcs,
            b'x' => Self::Hits,
            b'y' => Self::LocalHits,
            b'b' => Self::LocalHitMask,
            _ => {
                let mut buf = [0; 64];
                let len = sqlite3_snprintf(
                    &mut buf,
                    b"unrecognized matchinfo request: %c",
                    &[PrintfArg::Integer(i64::from(byte as i8))],
                    &mut PrintfContext::default(),
                )?;
                let mut message = Vec::new();
                reserve(&mut message, len)?;
                message.extend_from_slice(&buf[..len]);
                return Err(MatchinfoError::InvalidDirective(DbError::from_bytes(
                    ResultCode::ERROR,
                    message,
                )));
            }
        })
    }

    fn size(self, columns: usize, phrases: usize) -> DbResult<usize> {
        match self {
            Self::Documents | Self::Phrases | Self::Columns => Some(1),
            Self::AverageLength | Self::Length | Self::Lcs => Some(columns),
            Self::LocalHits => columns.checked_mul(phrases),
            Self::LocalHitMask => columns.div_ceil(32).checked_mul(phrases),
            Self::Hits => columns.checked_mul(phrases).and_then(|n| n.checked_mul(3)),
        }
        .ok_or_else(oom)
    }
}

struct MatchInfo {
    format: Vec<u8>,
    fields: Vec<(MatchinfoFlag, Range<usize>)>,
    values: Vec<u32>,
}

impl MatchInfo {
    fn new(format: &[u8], table: &Fts3Table, phrases: usize) -> Result<Self, MatchinfoError> {
        let mut fields = Vec::new();
        reserve(&mut fields, format.len())?;
        let mut size = 0usize;
        for &byte in format {
            let flag = MatchinfoFlag::check(byte, table)?;
            let next = size
                .checked_add(flag.size(table.columns.len(), phrases)?)
                .ok_or_else(oom)?;
            fields.push((flag, size..next));
            size = next;
        }
        let mut values = Vec::new();
        reserve(&mut values, size)?;
        values.resize(size, 0);
        let mut format_copy = Vec::new();
        reserve(&mut format_copy, format.len())?;
        format_copy.extend_from_slice(format);
        Ok(Self {
            format: format_copy,
            fields,
            values,
        })
    }
}

/// Release the cursor's matchinfo cache. SQL results own a separate byte buffer.
pub fn fts3_mi_buffer_free(buffer: MatchinfoBuffer) {
    drop(buffer);
}

fn size_blob(host: &dyn Fts3SqlHost, statement: StatementId) -> DbResult<Vec<u8>> {
    let mut cell = host.column(statement, 0)?.copy_cell()?;
    cell.expand_blob()?;
    match cell.into_value()? {
        Value::Blob(blob) => Ok(blob),
        _ => Err(corrupt("invalid FTS3 size record")),
    }
}

fn size_varint(evaluator: &Fts3SnippetEvaluator, input: &mut &[u8]) -> DbResult<i64> {
    let (count, len) = (evaluator.get_varint)(input)?;
    *input = &input[len..];
    Ok(count)
}

fn bounded_size_varint(evaluator: &Fts3SnippetEvaluator, input: &mut &[u8]) -> DbResult<i64> {
    let (count, len) = (evaluator.get_varint_bounded)(input);
    *input = input
        .get(len..)
        .filter(|_| len != 0)
        .ok_or_else(|| corrupt("truncated FTS3 size record"))?;
    Ok(count)
}

fn fts3_matchinfo_select_doctotal(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    statement: &mut Option<StatementId>,
    totals: &mut Vec<u8>,
) -> DbResult<i64> {
    if statement.is_none() {
        let selected = fts3_select_doctotal(host, table)?;
        *statement = Some(selected);
        *totals = size_blob(host, selected)?;
    }
    let count = bounded_size_varint(evaluator, &mut totals.as_slice())?;
    if count <= 0 {
        return Err(corrupt("invalid FTS3 document count"));
    }
    Ok(count)
}

fn average_lengths(
    evaluator: &Fts3SnippetEvaluator,
    totals: &[u8],
    docs: i64,
    output: &mut [u32],
) -> DbResult<()> {
    let mut lengths = totals;
    bounded_size_varint(evaluator, &mut lengths)?;
    for value in output {
        let count = size_varint(evaluator, &mut lengths)? as u32;
        *value = ((i64::from(count) + docs / 2) / docs) as u32;
    }
    Ok(())
}

fn fts3_expr_lhits(
    evaluator: &Fts3SnippetEvaluator,
    node: &Fts3Expr,
    columns: usize,
    mask: bool,
    output: &mut [u32],
) -> DbResult<()> {
    let phrase = node
        .phrase
        .as_ref()
        .ok_or_else(|| corrupt("missing FTS3 phrase"))?;
    let Some(mut input) = phrase.doclist.positions()? else {
        return Ok(());
    };
    // A NOT operand is not numbered by the positive-phrase traversal.
    let index = node.phrase_index.unwrap_or(0);
    let stride = if mask { columns.div_ceil(32) } else { columns };
    let start = index
        .checked_mul(stride)
        .ok_or_else(|| corrupt("invalid FTS3 phrase index"))?;
    let output = output
        .get_mut(start..)
        .and_then(|remaining| remaining.get_mut(..stride))
        .ok_or_else(|| corrupt("invalid FTS3 phrase index"))?;
    let mut column = 0;
    loop {
        let hits = fts3_columnlist_count(&mut input)?;
        if column >= columns {
            return Err(corrupt("invalid FTS3 position-list column"));
        }
        if phrase.column >= columns as i32 || phrase.column == column as i32 {
            if !mask {
                output[column] = hits;
            } else if hits != 0 {
                output[column / 32] |= 1 << (column % 32);
            }
        }
        if input[0] == POS_END {
            return Ok(());
        }
        let (next, len) = fts3_get_varint32(&input[1..], evaluator.decode_varint32)?;
        column = next as usize;
        input = &input[len + 1..];
    }
}

fn fts3_expr_lhit_gather(
    evaluator: &Fts3SnippetEvaluator,
    tree: &Fts3ExprTree,
    id: Fts3ExprId,
    docid: i64,
    columns: usize,
    mask: bool,
    output: &mut [u32],
) -> DbResult<()> {
    let node = tree
        .nodes
        .get(id.0)
        .ok_or_else(|| corrupt("invalid FTS3 expression node"))?;
    if node.eof || node.docid != docid {
        return Ok(());
    }
    if node.query == Fts3Query::Phrase {
        fts3_expr_lhits(evaluator, node, columns, mask, output)
    } else {
        for child in [node.left, node.right] {
            let child = child.ok_or_else(|| corrupt("missing FTS3 operand"))?;
            fts3_expr_lhit_gather(evaluator, tree, child, docid, columns, mask, output)?;
        }
        Ok(())
    }
}

struct LcsIterator {
    encoded: Option<PositionSnapshot>,
    position: i32,
}

impl LcsIterator {
    fn new(
        evaluator: &Fts3SnippetEvaluator,
        encoded: Option<PositionSnapshot>,
        position: i32,
    ) -> DbResult<Self> {
        let mut iter = Self { encoded, position };
        if iter.encoded.is_some() {
            iter.advance(evaluator)?;
            if iter.encoded.is_none() {
                return Err(corrupt("empty FTS3 phrase position list"));
            }
        }
        Ok(iter)
    }

    fn advance(&mut self, evaluator: &Fts3SnippetEvaluator) -> DbResult<()> {
        let encoded = self
            .encoded
            .as_mut()
            .expect("advance a live FTS3 position iterator");
        let (delta, len) = (evaluator.get_varint)(encoded.remaining())?;
        if delta == i64::from(POS_END) || delta == i64::from(POS_COLUMN) {
            self.encoded = None;
        } else {
            self.position = self.position.wrapping_add(delta.wrapping_sub(2) as i32);
            encoded.advance(len);
        }
        Ok(())
    }
}

fn longest_common_sequence(
    evaluator: &Fts3SnippetEvaluator,
    iterators: &mut [LcsIterator],
) -> DbResult<u32> {
    let mut longest = 0;
    loop {
        let mut min = None;
        let mut previous = None;
        let mut length = 0;
        for (index, it) in iterators.iter().enumerate() {
            let current = it.encoded.as_ref().map(|_| it.position);
            if let Some(position) = current {
                if min.is_none_or(|(earliest, _)| position < earliest) {
                    min = Some((position, index));
                }
                length = if current == previous { length + 1 } else { 1 };
                longest = longest.max(length);
            } else {
                length = 0;
            }
            previous = current;
        }
        if let Some((_, index)) = min {
            iterators[index].advance(evaluator)?;
        } else {
            return Ok(longest);
        }
    }
}

fn fts3_matchinfo_lcs(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrases: &[Phrase],
    output: &mut [u32],
) -> DbResult<()> {
    let mut iterators = Vec::new();
    reserve(&mut iterators, phrases.len())?;
    for (column, value) in output.iter_mut().enumerate() {
        iterators.clear();
        let mut offset = 0i32;
        for phrase in phrases {
            offset = offset.wrapping_sub(phrase.tokens as i32);
            let positions = (evaluator.phrase_position_snapshot)(
                host,
                table,
                cursor,
                phrase.id,
                column as i32,
            )?;
            iterators.push(LcsIterator::new(evaluator, positions, offset)?);
        }
        *value = longest_common_sequence(evaluator, &mut iterators)?;
    }
    Ok(())
}

fn fts3_matchinfo_values(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrases: &[Phrase],
    info: &mut MatchInfo,
    global: bool,
) -> DbResult<()> {
    let columns = table.columns.len();
    let mut stat = None;
    let mut totals = Vec::new();
    let result = (|| {
        for (flag, range) in &info.fields {
            let values = &mut info.values[range.clone()];
            match flag {
                MatchinfoFlag::Phrases if global => values[0] = phrases.len() as u32,
                MatchinfoFlag::Columns if global => values[0] = columns as u32,
                MatchinfoFlag::Documents if global => {
                    values[0] = fts3_matchinfo_select_doctotal(
                        evaluator,
                        host,
                        table,
                        &mut stat,
                        &mut totals,
                    )? as u32;
                }
                MatchinfoFlag::AverageLength if global => {
                    let docs = fts3_matchinfo_select_doctotal(
                        evaluator,
                        host,
                        table,
                        &mut stat,
                        &mut totals,
                    )?;
                    average_lengths(evaluator, &totals, docs, values)?;
                }
                MatchinfoFlag::Length => {
                    let statement = fts3_select_docsize(host, table, cursor.previous_id)?;
                    let decoded: DbResult<()> = (|| {
                        let lengths = size_blob(host, statement)?;
                        let mut input = lengths.as_slice();
                        for value in values {
                            *value = bounded_size_varint(evaluator, &mut input)? as u32;
                        }
                        Ok(())
                    })();
                    // This reset releases the selected row; it does not determine the result.
                    let _ = host.reset(statement);
                    decoded?;
                }
                MatchinfoFlag::Lcs => {
                    fts3_matchinfo_lcs(evaluator, host, table, cursor, phrases, values)?;
                }
                MatchinfoFlag::LocalHits | MatchinfoFlag::LocalHitMask => {
                    let tree = cursor
                        .expression
                        .as_ref()
                        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
                    values.fill(0);
                    fts3_expr_lhit_gather(
                        evaluator,
                        tree,
                        tree.root,
                        cursor.previous_id,
                        columns,
                        matches!(flag, MatchinfoFlag::LocalHitMask),
                        values,
                    )?;
                }
                MatchinfoFlag::Hits => {
                    if global {
                        if !cursor.deferred.is_empty() {
                            fts3_matchinfo_select_doctotal(
                                evaluator,
                                host,
                                table,
                                &mut stat,
                                &mut totals,
                            )?;
                        }
                        for (index, phrase) in phrases.iter().enumerate() {
                            let start = 3 * index * columns;
                            (evaluator.phrase_stats)(
                                host,
                                table,
                                cursor,
                                phrase.id,
                                &mut values[start..start + 3 * columns],
                            )?;
                        }
                        (evaluator.test_deferred)(host, table, cursor)?;
                    }
                    'local_hits: for (index, phrase) in phrases.iter().enumerate() {
                        for column in 0..columns {
                            let local_hits = &mut values[3 * (index * columns + column)];
                            match (evaluator.phrase_positions)(
                                host,
                                table,
                                cursor,
                                phrase.id,
                                column as i32,
                            ) {
                                Ok(Some(mut input)) => {
                                    *local_hits = fts3_columnlist_count(&mut input)?
                                }
                                Ok(None) => *local_hits = 0,
                                Err(_) => {
                                    // FTS3 clears this slot, then ignores the walk's status.
                                    *local_hits = 0;
                                    break 'local_hits;
                                }
                            }
                        }
                    }
                }
                MatchinfoFlag::Phrases
                | MatchinfoFlag::Columns
                | MatchinfoFlag::Documents
                | MatchinfoFlag::AverageLength => {}
            }
        }
        Ok(())
    })();
    if let Some(statement) = stat {
        let _ = host.reset(statement);
    }
    result
}

fn matchinfo_blob(values: &[u32]) -> DbResult<Vec<u8>> {
    let mut blob = Vec::new();
    reserve(&mut blob, std::mem::size_of_val(values))?;
    for value in values {
        blob.extend_from_slice(&value.to_ne_bytes());
    }
    Ok(blob)
}

fn fts3_get_matchinfo(
    evaluator: &Fts3SnippetEvaluator,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    format: &[u8],
) -> Result<Vec<u8>, MatchinfoError> {
    let mut cached = cursor.matchinfo.take();
    let cached_info = match &mut cached {
        Some(buffer) => Some(
            buffer
                .state_mut::<MatchInfo>()
                .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid FTS3 matchinfo cache"))?,
        ),
        None => None,
    };
    let cached_info = cached_info.filter(|info| info.format == format);
    let tree = cursor
        .expression
        .as_mut()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    let phrases = fts3_expr_load_doclists(tree, cached_info.is_none())?.phrases;
    if let Some(info) = cached_info {
        let result = fts3_matchinfo_values(evaluator, host, table, cursor, &phrases, info, false)
            .and_then(|()| matchinfo_blob(&info.values));
        cursor.matchinfo = cached;
        result.map_err(Into::into)
    } else {
        cursor.phrase_count = phrases.len();
        let mut info = MatchInfo::new(format, table, phrases.len())?;
        cursor.matchinfo_needed = true;
        let result =
            fts3_matchinfo_values(evaluator, host, table, cursor, &phrases, &mut info, true)
                .and_then(|()| matchinfo_blob(&info.values));
        cursor.matchinfo = Some(MatchinfoBuffer::new(info));
        result.map_err(Into::into)
    }
}

/// Return matchinfo fields as native-endian, unsigned 32-bit SQLite blob words.
pub fn fts3_matchinfo(
    evaluator: &Fts3SnippetEvaluator,
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    format: Option<&[u8]>,
) {
    if cursor.expression.is_none() {
        ctx.set_result(Value::Blob(Vec::new()));
        return;
    }
    let result = fts3_get_matchinfo(
        evaluator,
        host,
        table,
        cursor,
        format.map_or(FTS3_MATCHINFO_DEFAULT, c_string),
    );
    fts3_segments_close(host, table);
    match result {
        Ok(blob) => ctx.set_result(Value::Blob(blob)),
        Err(MatchinfoError::InvalidDirective(error)) => ctx.set_error(error),
        Err(MatchinfoError::Runtime(error)) => set_result_error_code(ctx, error.code),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_expr::fts3_expr_parse_with_syntax;
    use crate::fts3_tokenizer::{
        ConfiguredTokenizer, Token, Tokenizer, TokenizerInstance, TokenizerModule,
    };
    use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
    use crate::fts3int::{
        Fts3Step, PositionList, PrepareLifetime, PrepareVtabs, SegmentBlobId, StatTable,
    };
    use core::sqliteint::{
        ConnectionId, FuncDef, FunctionImplementation, FunctionValue, VirtualTableId,
    };
    use core::vdbemem::Mem;
    use std::cell::RefCell;
    use std::sync::{Arc, Mutex};

    crate::fts3_snippet_bind_evaluator!(self::evaluator_fixture);

    #[derive(Debug, PartialEq, Eq)]
    enum DeferredEvent {
        Doctotal,
        GlobalHits,
        TestDeferred,
        LocalPositions,
        ResetDoctotal,
    }

    thread_local! {
        static DEFERRED_TRACE: RefCell<Option<Vec<DeferredEvent>>> = const { RefCell::new(None) };
    }

    fn trace(event: DeferredEvent) {
        DEFERRED_TRACE.with(|trace| {
            if let Some(trace) = trace.borrow_mut().as_mut() {
                trace.push(event);
            }
        });
    }

    mod evaluator_fixture {
        use super::*;
        pub(super) use crate::fts3_eval::fts3_eval_phrase_position_snapshot;

        pub(super) fn fts3_get_varint_bounded(input: &[u8]) -> (i64, usize) {
            let mut result = 0u64;
            for index in 0..10 {
                let byte = input.get(index).copied().unwrap_or(0);
                result |= u64::from(byte & 0x7f) << (7 * index);
                if byte < 0x80 {
                    return (result as i64, index + 1);
                }
            }
            (result as i64, 10)
        }

        pub(super) fn fts3_get_varint(input: &[u8]) -> DbResult<(i64, usize)> {
            let (value, len) = fts3_get_varint_bounded(input);
            if len > input.len() {
                return Err(corrupt("truncated fixture varint"));
            }
            Ok((value, len))
        }

        pub(super) fn fts3_get_varint32(input: &[u8]) -> DbResult<(i32, usize)> {
            let (value, len) = fts3_get_varint(input)?;
            Ok(((value & i64::from(i32::MAX)) as i32, len))
        }

        pub(super) fn fts3_eval_phrase_poslist<'a>(
            _host: &mut dyn Fts3SqlHost,
            table: &mut Fts3Table,
            cursor: &'a mut Fts3Cursor,
            phrase: Fts3ExprId,
            column: i32,
        ) -> DbResult<Option<&'a [u8]>> {
            trace(DeferredEvent::LocalPositions);
            let node = &cursor.expression.as_ref().unwrap().nodes[phrase.0];
            let phrase = node.phrase.as_ref().unwrap();
            if node.eof
                || node.docid != cursor.previous_id
                || (phrase.column < table.columns.len() as i32 && phrase.column != column)
            {
                return Ok(None);
            }
            let Some(mut input) = phrase.doclist.positions()? else {
                return Ok(None);
            };
            let mut current_column = 0;
            loop {
                let positions = input;
                while input.first().is_some_and(|&byte| byte > POS_COLUMN) {
                    input = &input[fts3_get_varint(input)?.1..];
                }
                if current_column == column {
                    return Ok((input.len() < positions.len()).then_some(positions));
                }
                if input.first() != Some(&POS_COLUMN) || current_column > column {
                    return Ok(None);
                }
                let (next, len) = fts3_get_varint32(&input[1..])?;
                current_column = next;
                input = &input[len + 1..];
            }
        }

        pub(super) fn fts3_eval_phrase_stats(
            _host: &mut dyn Fts3SqlHost,
            _table: &mut Fts3Table,
            cursor: &mut Fts3Cursor,
            phrase: Fts3ExprId,
            stats: &mut [u32],
        ) -> DbResult<()> {
            trace(DeferredEvent::GlobalHits);
            stats.copy_from_slice(&cursor.expression.as_ref().unwrap().nodes[phrase.0].matchinfo);
            Ok(())
        }

        pub(super) fn fts3_eval_test_deferred(
            _host: &mut dyn Fts3SqlHost,
            _table: &mut Fts3Table,
            cursor: &mut Fts3Cursor,
        ) -> DbResult<bool> {
            assert!(cursor.deferred.is_empty());
            Ok(false)
        }

        pub(super) fn fts3_msr_cancel(
            _host: &mut dyn Fts3SqlHost,
            _table: &mut Fts3Table,
            _cursor: &mut Fts3Cursor,
            _phrase: Fts3ExprId,
        ) -> DbResult<()> {
            panic!("unexpected incremental query in evaluator fixture");
        }
    }

    fn table(columns: usize) -> Fts3Table {
        Fts3Table {
            connection: ConnectionId(0),
            handle: VirtualTableId(0),
            database: b"main".to_vec(),
            name: b"docs".to_vec(),
            columns: (0..columns).map(|i| format!("c{i}").into_bytes()).collect(),
            not_indexed: vec![false; columns],
            tokenizer: ConfiguredTokenizer::create(fts3_simple_tokenizer_module(), &[]).unwrap(),
            content_table: None,
            language_id_column: None,
            auto_incremental_merge: 0,
            leaf_blocks_added: 0,
            content_lock_depth: 0,
            writes: 0,
            statements: [None; 40],
            seek_statement: None,
            read_expr_list: Vec::new(),
            write_expr_list: Vec::new(),
            node_size: 1000,
            fts4: true,
            stat_table: StatTable::Present,
            has_docsize: true,
            descending_index: false,
            ignore_savepoint: false,
            page_size: 4096,
            segments_table: Vec::new(),
            open_segments_blob: None,
            savepoint: -1,
            indexes: Vec::new(),
            max_pending_data: 0,
            pending_data: 0,
            previous_docid: 0,
            previous_language_id: 0,
            previous_delete: false,
        }
    }

    fn cursor(table: &Fts3Table, query: &[u8], doclists: &[&[u8]]) -> Fts3Cursor {
        let mut cursor = Fts3Cursor::new(table.handle);
        let mut tree = fts3_expr_parse_with_syntax(
            &table.tokenizer,
            0,
            &table.columns,
            table.fts4,
            table.columns.len() as i32,
            query,
            true,
        )
        .unwrap()
        .unwrap();
        for node in &mut tree.nodes {
            node.started = true;
            node.docid = 7;
        }
        let root = tree.root;
        fts3_expr_iterate(&mut tree, root, &mut |node, i| {
            if let Some(list) = doclists.get(i) {
                let phrase = node.phrase.as_mut().unwrap();
                phrase.doclist.docid = 7;
                phrase.doclist.positions = Some(PositionList::Owned(Arc::new(list.to_vec())));
            }
            Ok(())
        })
        .unwrap();
        cursor.expression = Some(tree);
        cursor.previous_id = 7;
        cursor.statement = Some(StatementId(0));
        cursor.content_row = true;
        cursor
    }

    struct Host {
        content: Vec<Mem<'static>>,
        doctotal: Mem<'static>,
        docsize: Mem<'static>,
        steps: Vec<StatementId>,
        resets: Vec<StatementId>,
        fail_reset: bool,
    }

    impl Host {
        fn new(columns: &[&[u8]], doctotal: &[u8], docsize: &[u8]) -> Self {
            Self {
                content: columns
                    .iter()
                    .map(|&bytes| {
                        Mem::from_value(
                            Value::Text {
                                bytes: bytes.to_vec(),
                                encoding: Encoding::Utf8,
                            },
                            Default::default(),
                        )
                    })
                    .collect(),
                doctotal: Mem::from_value(Value::Blob(doctotal.to_vec()), Default::default()),
                docsize: Mem::from_value(Value::Blob(docsize.to_vec()), Default::default()),
                steps: Vec::new(),
                resets: Vec::new(),
                fail_reset: false,
            }
        }
    }

    impl Fts3SqlHost for Host {
        fn prepare_from_ddl(
            &mut self,
            sql: &[u8],
            _: PrepareLifetime,
            _: PrepareVtabs,
        ) -> DbResult<StatementId> {
            if sql.starts_with(b"SELECT value FROM") {
                Ok(StatementId(1))
            } else if sql.starts_with(b"SELECT size FROM") {
                Ok(StatementId(2))
            } else {
                panic!("unexpected auxiliary SQL: {sql:?}");
            }
        }

        fn bind(&mut self, stmt: StatementId, index: i32, value: Value) -> DbResult<()> {
            let key = if stmt == StatementId(1) { 0 } else { 7 };
            assert_eq!(index, 1);
            assert_eq!(value, Value::Integer(key));
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<Fts3Step> {
            if stmt == StatementId(1) {
                trace(DeferredEvent::Doctotal);
            }
            self.steps.push(stmt);
            Ok(Fts3Step::Row)
        }

        fn column(&self, stmt: StatementId, index: i32) -> DbResult<FunctionValue<'_>> {
            Ok(match stmt.0 {
                0 => self.content[(index - 1) as usize].callback_value(),
                1 => self.doctotal.callback_value(),
                2 => self.docsize.callback_value(),
                _ => panic!("unexpected statement"),
            })
        }

        fn reset(&mut self, stmt: StatementId) -> DbResult<()> {
            if stmt == StatementId(1) {
                trace(DeferredEvent::ResetDoctotal);
            }
            self.resets.push(stmt);
            if self.fail_reset {
                Err(DbError::new(ResultCode::BUSY, "shadow reset failed"))
            } else {
                Ok(())
            }
        }

        fn finalize(&mut self, _: StatementId) -> DbResult<()> {
            panic!("auxiliary functions reset cached statements, not finalize them")
        }

        fn last_insert_rowid(&self) -> i64 {
            panic!("unexpected write")
        }

        fn open_read_blob(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            _: i64,
        ) -> DbResult<SegmentBlobId> {
            panic!("unexpected segment read")
        }

        fn reopen_blob(&mut self, _: SegmentBlobId, _: i64) -> DbResult<()> {
            panic!("unexpected segment read")
        }

        fn blob_len(&self, _: SegmentBlobId) -> DbResult<usize> {
            panic!("unexpected segment read")
        }

        fn read_blob(&mut self, _: SegmentBlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
            panic!("unexpected segment read")
        }

        fn close_read_blob(&mut self, _: SegmentBlobId) {
            panic!("unexpected segment blob")
        }
    }

    const MARKERS: SnippetMarkers<'_> = SnippetMarkers {
        start: b"[",
        end: b"]",
        ellipsis: b" / ",
    };

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn words(bytes: &[u8]) -> Vec<u32> {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_ne_bytes)
            .collect()
    }

    #[test]
    fn phrase_walk_skips_not_operands_and_stops_on_callback_error() {
        let table = table(1);
        let mut cursor = cursor(&table, b"(a NOT (b OR c)) OR d OR e", &[]);
        let tree = cursor.expression.as_mut().unwrap();
        let mut visited = Vec::new();
        let err = fts3_expr_iterate(tree, tree.root, &mut |node, index| {
            visited.push((index, node.phrase.as_ref().unwrap().tokens[0].text[0]));
            if index == 1 {
                return Err(DbError::new(ResultCode::ABORT, "stop"));
            }
            Ok(())
        })
        .unwrap_err();
        assert_eq!(err.code, ResultCode::ABORT);
        assert_eq!(visited, [(0, b'a'), (1, b'd')]);
    }

    #[test]
    fn snippet_selects_two_columns_and_offsets_number_terms_in_query_order() {
        let mut result = Mem::from_value(Value::Null, Default::default());
        let callback = FuncDef {
            name: Arc::from(&b"test_fts3_auxiliary"[..]),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new(|ctx, args| {
                let mut table = table(2);
                let mut cursor = cursor(&table, b"foo OR bar", &[&[2, 0], &[1, 1, 2, 0]]);
                let mut host = Host::new(&[b"foo!", b"bar?"], &[], &[]);
                match args[0].copy_cell().unwrap().into_value().unwrap() {
                    Value::Integer(0) => fts3_snippet(
                        ctx,
                        &mut host,
                        &mut table,
                        &mut cursor,
                        Fts3SnippetOptions {
                            start: MARKERS.start,
                            end: MARKERS.end,
                            ellipsis: MARKERS.ellipsis,
                            column: -1,
                            token_count: 2,
                        },
                    ),
                    Value::Integer(1) => fts3_offsets(ctx, &mut host, &mut table, &mut cursor),
                    Value::Integer(2) => {
                        fts3_matchinfo(ctx, &mut host, &mut table, &mut cursor, Some(b"pc"))
                    }
                    arg => panic!("unexpected test argument: {arg:?}"),
                }
            })),
            destructor: None,
        };
        for (arg, expected) in [
            text(b"[foo]! / [bar]?"),
            text(b"0 0 0 3 1 1 0 3"),
            Value::Blob(2u32.to_ne_bytes().repeat(2)),
        ]
        .into_iter()
        .enumerate()
        {
            let arg = Mem::from_value(Value::Integer(arg as i64), Default::default());
            result
                .call_scalar(&callback, &[arg.callback_value()], None)
                .unwrap();
            assert_eq!(
                result
                    .callback_value()
                    .copy_cell()
                    .unwrap()
                    .into_value()
                    .unwrap(),
                expected
            );
        }
    }

    #[test]
    fn snippet_centers_a_hit_and_can_highlight_all_64_tokens() {
        let table = table(1);
        let mut output = StrBuffer::default();
        let mut seen = 0;
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let (fragment, _) = fts3_best_snippet(
            eval,
            5,
            0,
            &mut [SnippetPhrase::new(eval, 1, Some(&[7, 0])).unwrap()],
            0,
            &mut seen,
        )
        .unwrap();
        fts3_snippet_text(
            &SnippetRenderContext {
                table: &table,
                language: 0,
                width: 5,
            },
            b"zero one two three four five six seven!",
            fragment,
            MARKERS,
            true,
            true,
            &mut output,
        )
        .unwrap();
        assert_eq!(
            output.result(true),
            text(b" / three four [five] six seven!")
        );

        let (fragment, _) = fts3_best_snippet(
            eval,
            64,
            0,
            &mut [SnippetPhrase::new(eval, 64, Some(&[65, 0])).unwrap()],
            0,
            &mut seen,
        )
        .unwrap();
        assert_eq!(fragment.highlight, u64::MAX);
    }

    #[test]
    fn snippet_scores_late_multibyte_hits_and_stops_at_column_boundary() {
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let mut seen = 0;
        let mut phrases = [
            SnippetPhrase::new(eval, 1, Some(&[2, 0x82, 1, POS_COLUMN, 1, 2, 0])).unwrap(),
            SnippetPhrase::new(eval, 2, Some(&[0x83, 1, 0])).unwrap(),
        ];
        let (fragment, score) = fts3_best_snippet(eval, 3, 0, &mut phrases, 0, &mut seen).unwrap();
        assert_eq!((fragment.position, fragment.highlight), (127, 0b110));
        assert_eq!((fragment.covered, seen, score), (3, 3, 2000));
    }

    #[test]
    fn snippet_stops_scoring_when_a_position_falls_below_the_candidate() {
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let mut seen = 0;
        let mut phrases = [SnippetPhrase::new(eval, 1, Some(&[5, 0x81, 0, 4, 0])).unwrap()];
        let (fragment, score) = fts3_best_snippet(eval, 1, 0, &mut phrases, 0, &mut seen).unwrap();
        assert_eq!((fragment.position, fragment.highlight, score), (3, 1, 1000));
    }

    #[test]
    fn snippet_renders_overlapping_spans_and_probes_in_ordinary_mode() {
        #[derive(Clone)]
        struct ModeSensitive(Arc<Mutex<Vec<bool>>>);
        struct Cursor {
            mode_sensitive: ModeSensitive,
            input: TokenizerInput,
            offset: usize,
        }
        impl TokenizerModule for ModeSensitive {
            fn create(&self, _: &[&[u8]]) -> DbResult<TokenizerInstance> {
                Ok(Box::new(self.clone()))
            }
        }
        impl Tokenizer for ModeSensitive {
            fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
                Ok(Box::new(Cursor {
                    mode_sensitive: self.clone(),
                    input,
                    offset: 0,
                }))
            }
        }
        impl Cursor {
            fn next_mode(&mut self, rendering: bool) -> DbResult<Option<Token<'_>>> {
                self.mode_sensitive.0.lock().unwrap().push(rendering);
                let start = self.offset;
                let end = start + 1 + usize::from(rendering);
                let Some(text) = self.input.bytes().unwrap()[start..].get(..end - start) else {
                    return Ok(None);
                };
                self.offset += 1;
                Ok(Some(Token {
                    text,
                    start: start as i32,
                    end: end as i32,
                    position: start as i32,
                }))
            }
        }
        impl TokenizerCursor for Cursor {
            fn next(&mut self) -> DbResult<Option<Token<'_>>> {
                self.next_mode(false)
            }

            fn next_for_snippet(&mut self) -> DbResult<Option<Token<'_>>> {
                self.next_mode(true)
            }
        }

        let mut table = table(1);
        let modes = Arc::new(Mutex::new(Vec::new()));
        table.tokenizer =
            ConfiguredTokenizer::create(Arc::new(ModeSensitive(Arc::clone(&modes))), &[]).unwrap();
        let cases = [
            (
                b"abc\0d".as_slice(),
                0,
                2,
                0b11,
                b"[ab]c[bc] / ".as_slice(),
                [true; 3].as_slice(),
            ),
            (
                b"abcdef".as_slice(),
                1,
                3,
                0b100,
                b" / cdef[de]fef".as_slice(),
                [
                    true, true, false, false, false, false, false, true, true, true, true,
                ]
                .as_slice(),
            ),
        ];
        for (doc, position, width, highlight, expected, calls) in cases {
            let mut output = StrBuffer::default();
            fts3_snippet_text(
                &SnippetRenderContext {
                    table: &table,
                    language: 0,
                    width,
                },
                doc,
                SnippetFragment {
                    position,
                    highlight,
                    ..Default::default()
                },
                MARKERS,
                true,
                true,
                &mut output,
            )
            .unwrap();
            assert_eq!(output.result(true), text(expected));
            assert_eq!(std::mem::take(&mut *modes.lock().unwrap()), calls);
        }
    }

    #[test]
    fn offsets_preserve_utf8_bytes_and_handle_stale_or_corrupt_content() {
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let table = table(1);
        let mut cursor = Fts3Cursor::new(table.handle);
        let mut output = StrBuffer::default();
        let mut terms = Vec::new();
        let encoded = [3, 5, POS_END];
        let list = Some((PositionIter::first(eval, &encoded).unwrap(), &encoded[..]));
        fts3_expr_term_offset_init(&mut terms, list, 2);
        let document = b"\xc3\xa9 beta";
        assert_eq!(
            offsets_column(eval, &table, &cursor, 0, document, &mut terms, &mut output)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        cursor.writes_at_filter = table.writes + 1;
        let mut output = StrBuffer::default();
        terms.clear();
        fts3_expr_term_offset_init(&mut terms, list, 2);
        offsets_column(eval, &table, &cursor, 0, document, &mut terms, &mut output).unwrap();
        assert_eq!(output.result(false), text(b"0 0 0 2 0 1 3 4 "));
    }

    #[test]
    fn offsets_read_positions_after_restarting_an_incremental_phrase() {
        let mut table = table(1);
        let mut cursor = cursor(&table, b"term", &[]);
        let tree = cursor.expression.as_mut().unwrap();
        tree.nodes[tree.root.0].phrase.as_mut().unwrap().incremental = true;
        let evaluator = Fts3SnippetEvaluator {
            cancel_msr: |_, _, cursor, id| {
                let phrase = cursor.expression.as_mut().unwrap().nodes[id.0]
                    .phrase
                    .as_mut()
                    .unwrap();
                assert!(phrase.incremental);
                phrase.doclist.positions = Some(PositionList::Owned(Arc::new(vec![3, 0])));
                Ok(())
            },
            ..FTS3_SNIPPET_EVALUATOR
        };
        let mut host = Host::new(&[b"a term"], &[], &[]);
        assert_eq!(
            offsets(&evaluator, &mut host, &mut table, &mut cursor).unwrap(),
            text(b"0 0 2 4"),
        );
        let tree = cursor.expression.as_ref().unwrap();
        assert!(!tree.nodes[tree.root.0].phrase.as_ref().unwrap().incremental);
    }

    #[test]
    fn offsets_only_decodes_later_positions_when_content_has_tokens() {
        let mut table = table(1);
        let mut cursor = cursor(&table, b"term", &[&[3, 0x82, 0, POS_END]]);
        let evaluator = Fts3SnippetEvaluator {
            decode_varint32: |_| Err(corrupt("unexpected later position decode")),
            ..FTS3_SNIPPET_EVALUATOR
        };
        let mut host = Host::new(&[b""], &[], &[]);
        cursor.content_row = false;
        assert_eq!(
            offsets(&evaluator, &mut host, &mut table, &mut cursor),
            Ok(Value::Null)
        );
        cursor.content_row = true;
        assert_eq!(
            offsets(&evaluator, &mut host, &mut table, &mut cursor),
            Ok(Value::Null)
        );
        host.content[0] = Mem::from_value(text(b"a term"), Default::default());
        assert_eq!(
            offsets(&evaluator, &mut host, &mut table, &mut cursor),
            Err(corrupt("unexpected later position decode"))
        );
    }

    #[test]
    fn matchinfo_caches_query_stats_but_reads_lengths_per_row() {
        let mut table = table(2);
        let mut cursor = cursor(&table, b"term", &[]);
        let mut host = Host::new(&[], &[3, 5, 7], &[10, 4]);
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let first = fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"npcal").unwrap();
        assert_eq!(words(&first), [3, 1, 2, 2, 2, 10, 4]);
        assert_eq!(host.steps, [StatementId(1), StatementId(2)]);
        assert_eq!(host.resets, [StatementId(2), StatementId(1)]);

        host.docsize = Mem::from_value(Value::Blob(vec![8, 2]), Default::default());
        let second =
            fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"npcal").unwrap();
        assert_eq!(words(&second), [3, 1, 2, 2, 2, 8, 2]);
        assert_eq!(words(&first), [3, 1, 2, 2, 2, 10, 4]);
        assert_eq!(host.steps, [StatementId(1), StatementId(2), StatementId(2)]);

        table.has_docsize = false;
        let err = fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"l").unwrap_err();
        assert!(matches!(err, MatchinfoError::InvalidDirective(error)
            if error.message_bytes() == b"unrecognized matchinfo request: l"));

        host.doctotal = Mem::from_value(Value::Blob(vec![3, 5, 0x80]), Default::default());
        let err = fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"a").unwrap_err();
        assert!(matches!(err, MatchinfoError::Runtime(error) if error.code == FTS_CORRUPT_VTAB));
        assert_eq!(host.resets.last(), Some(&StatementId(1)));
    }

    #[test]
    fn matchinfo_cleanup_resets_keep_calculation_status() {
        for (format, stmt, word) in [(b"n", StatementId(1), 3), (b"l", StatementId(2), 8)] {
            for malformed in [false, true] {
                let mut table = table(1);
                let mut cursor = cursor(&table, b"term", &[]);
                let invalid = &[0x80][..];
                let mut host = Host::new(
                    &[],
                    if malformed { invalid } else { &[3] },
                    if malformed { invalid } else { &[8] },
                );
                host.fail_reset = true;
                let result = fts3_get_matchinfo(
                    &FTS3_SNIPPET_EVALUATOR,
                    &mut host,
                    &mut table,
                    &mut cursor,
                    format,
                );
                if malformed {
                    assert!(
                        matches!(result, Err(MatchinfoError::Runtime(error)) if error.code == FTS_CORRUPT_VTAB)
                    );
                } else {
                    assert_eq!(words(&result.unwrap()), [word]);
                }
                assert_eq!(host.resets, [stmt]);
            }
        }
    }

    #[test]
    fn matchinfo_callback_retains_partial_global_cache_on_failure() {
        let callback = FuncDef {
            name: Arc::from(&b"test_matchinfo_cache"[..]),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new({
                let table = table(2);
                let cursor = cursor(&table, b"term", &[]);
                let host = Host::new(&[], &[3, 5, 0x80], &[8, 2]);
                let state = Mutex::new((host, table, cursor, false));
                move |ctx, _| {
                    let (host, table, cursor, repeated) = &mut *state.lock().unwrap();
                    fts3_matchinfo(ctx, host, table, cursor, Some(b"nal"));
                    assert_eq!(
                        host.steps.as_slice(),
                        if *repeated {
                            &[StatementId(1), StatementId(2)][..]
                        } else {
                            &[StatementId(1)][..]
                        }
                    );
                    assert_eq!(host.resets, host.steps);
                    *repeated = true;
                }
            })),
            destructor: None,
        };
        let mut result = Mem::default();
        assert_eq!(
            result.call_scalar(&callback, &[], None).unwrap_err().code,
            FTS_CORRUPT_VTAB,
        );
        result.call_scalar(&callback, &[], None).unwrap();
        let Value::Blob(blob) = result.into_value().unwrap() else {
            panic!("expected blob")
        };
        assert_eq!(words(&blob), [3, 2, 0, 8, 2]);
    }

    #[test]
    fn matchinfo_callback_distinguishes_result_codes_from_format_diagnostics() {
        let callback = FuncDef {
            name: Arc::from(&b"test_fts3_matchinfo"[..]),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new(|ctx, args| {
                let mut table = table(2);
                let mut cursor = cursor(&table, b"term", &[]);
                let mut host = Host::new(&[], &[], &[8, 0x80]);
                let Value::Blob(format) = args[0].copy_cell().unwrap().into_value().unwrap() else {
                    panic!("expected format bytes");
                };
                fts3_matchinfo(ctx, &mut host, &mut table, &mut cursor, Some(&format));
                if format == b"l" {
                    assert_eq!(host.resets, [StatementId(2)]);
                }
            })),
            destructor: None,
        };
        let mut result = Mem::from_value(Value::Null, Default::default());
        for (format, code, message) in [
            (
                b'l',
                FTS_CORRUPT_VTAB,
                b"database disk image is malformed".as_slice(),
            ),
            (
                b'z',
                ResultCode::ERROR,
                b"unrecognized matchinfo request: z".as_slice(),
            ),
            (
                0xff,
                ResultCode::ERROR,
                b"unrecognized matchinfo request: \xf7\xbf\xbf\xbf".as_slice(),
            ),
        ] {
            let arg = Mem::from_value(Value::Blob(vec![format]), Default::default());
            let error = result
                .call_scalar(&callback, &[arg.callback_value()], None)
                .unwrap_err();
            assert_eq!(error.code, code);
            assert_eq!(error.message_bytes(), message);
        }
    }

    #[test]
    fn matchinfo_hits_interleaves_current_row_and_global_counts() {
        let mut table = table(2);
        let mut host = Host::new(&[], &[], &[]);
        let mut cursor = cursor(&table, b"term", &[&[2, 4, 1, 1, 3, 0]]);
        let tree = cursor.expression.as_mut().unwrap();
        tree.nodes[tree.root.0].matchinfo = vec![0, 7, 4, 0, 3, 2];
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let first = fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"pcxs").unwrap();
        assert_eq!(words(&first), [1, 2, 2, 7, 4, 1, 3, 2, 1, 1]);

        let tree = cursor.expression.as_mut().unwrap();
        let node = &mut tree.nodes[tree.root.0];
        node.matchinfo.fill(0);
        node.phrase.as_mut().unwrap().doclist.positions =
            Some(PositionList::Owned(Arc::new(vec![4, 0])));
        let second = fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"pcxs").unwrap();
        assert_eq!(words(&second), [1, 2, 1, 7, 4, 0, 3, 2, 1, 0]);
    }

    #[test]
    fn cached_matchinfo_x_zeros_a_failing_slot_and_leaves_later_slots_untouched() {
        let mut table = table(3);
        let mut host = Host::new(&[], &[], &[]);
        let mut cursor = cursor(
            &table,
            b"term OR another",
            &[&[2, 1, 1, 2, 1, 2, 2, 0], &[2, 0]],
        );
        let tree = cursor.expression.as_mut().unwrap();
        fts3_expr_iterate(tree, tree.root, &mut |node, _| {
            node.matchinfo = vec![0, 7, 4, 0, 6, 3, 0, 5, 2];
            Ok(())
        })
        .unwrap();
        let eval = &FTS3_SNIPPET_EVALUATOR;
        fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"x").unwrap();

        let tree = cursor.expression.as_mut().unwrap();
        let first = tree.nodes[tree.root.0].left.unwrap();
        let phrase = tree.nodes[first.0].phrase.as_mut().unwrap();
        phrase.doclist.positions = Some(PositionList::Owned(Arc::new(vec![
            2, 3, 1, 1, 2, 1, 2, 2, 4, 0,
        ])));
        fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"x").unwrap();

        let phrase = cursor.expression.as_mut().unwrap().nodes[first.0]
            .phrase
            .as_mut()
            .unwrap();
        phrase.doclist.positions = Some(PositionList::Owned(Arc::new(vec![2, 3, 4, 0])));
        let eval = Fts3SnippetEvaluator {
            phrase_positions: |host, table, cursor, id, col| {
                let tree = cursor.expression.as_ref().unwrap();
                assert_eq!(Some(id), tree.nodes[tree.root.0].left);
                match col {
                    0 => evaluator_fixture::fts3_eval_phrase_poslist(host, table, cursor, id, col),
                    1 => Err(corrupt("fixture OR descendant restart failed")),
                    _ => panic!("read past failed local slot"),
                }
            },
            ..FTS3_SNIPPET_EVALUATOR
        };
        let blob = fts3_get_matchinfo(&eval, &mut host, &mut table, &mut cursor, b"x").unwrap();
        assert_eq!(
            words(&blob),
            [3, 7, 4, 0, 6, 3, 2, 5, 2, 1, 7, 4, 0, 6, 3, 0, 5, 2]
        );
    }

    #[test]
    fn matchinfo_x_loads_doctotal_and_refreshes_deferred_positions_before_local_hits() {
        use DeferredEvent::*;

        for failing_callback in [None, Some(GlobalHits), Some(TestDeferred)] {
            let mut table = table(1);
            let mut host = Host::new(&[], &[3, 8], &[]);
            let mut cursor = cursor(&table, b"term", &[&[2, 0]]);
            let tree = cursor.expression.as_mut().unwrap();
            let phrase = tree.root;
            tree.nodes[phrase.0].matchinfo = vec![0, 8, 3];
            crate::fts3_defer_token(&mut cursor, phrase, 0, 1).unwrap();
            let eval = Fts3SnippetEvaluator {
                phrase_stats: if failing_callback == Some(GlobalHits) {
                    |_, _, _, _, _| {
                        trace(GlobalHits);
                        Err(corrupt("fixture global statistics failure"))
                    }
                } else {
                    evaluator_fixture::fts3_eval_phrase_stats
                },
                test_deferred: if failing_callback == Some(TestDeferred) {
                    |_, _, cursor| {
                        assert_eq!(cursor.deferred.len(), 1);
                        trace(TestDeferred);
                        Err(DbError::new(
                            ResultCode::IOERR_NOMEM,
                            "fixture deferred failure",
                        ))
                    }
                } else {
                    |_, _, cursor| {
                        assert_eq!(cursor.deferred.len(), 1);
                        trace(TestDeferred);
                        let tree = cursor.expression.as_mut().unwrap();
                        let phrase = tree.nodes[tree.root.0].phrase.as_mut().unwrap();
                        phrase.doclist.positions =
                            Some(PositionList::Owned(Arc::new(vec![3, 4, 0])));
                        Ok(false)
                    }
                },
                ..FTS3_SNIPPET_EVALUATOR
            };

            DEFERRED_TRACE.with(|trace| *trace.borrow_mut() = Some(Vec::new()));
            let result = fts3_get_matchinfo(&eval, &mut host, &mut table, &mut cursor, b"x");
            let events = DEFERRED_TRACE.with(|trace| trace.borrow_mut().take().unwrap());
            match failing_callback {
                None => {
                    assert_eq!(words(&result.unwrap()), [2, 8, 3]);
                    assert_eq!(
                        events,
                        [
                            Doctotal,
                            GlobalHits,
                            TestDeferred,
                            LocalPositions,
                            ResetDoctotal
                        ]
                    );
                }
                Some(GlobalHits) => {
                    assert!(matches!(result, Err(MatchinfoError::Runtime(error))
                        if error.code == FTS_CORRUPT_VTAB));
                    assert_eq!(events, [Doctotal, GlobalHits, ResetDoctotal]);
                }
                Some(TestDeferred) => {
                    assert!(matches!(result, Err(MatchinfoError::Runtime(error))
                        if error.code == ResultCode::IOERR_NOMEM
                        && error.message_bytes() == b"fixture deferred failure"));
                    assert_eq!(events, [Doctotal, GlobalHits, TestDeferred, ResetDoctotal]);
                }
                Some(other) => panic!("unexpected failing callback: {other:?}"),
            }
        }
    }

    #[test]
    fn matchinfo_local_masks_cross_word_boundaries_and_lcs_aligns_phrase_ends() {
        let mut table = table(33);
        let mut host = Host::new(&[], &[], &[]);
        let mut csr = cursor(&table, b"term", &[&[2, 3, 1, 32, 0x80, 1, 0]]);
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let blob = fts3_get_matchinfo(eval, &mut host, &mut table, &mut csr, b"by").unwrap();
        let values = words(&blob);
        assert_eq!(&values[..3], &[1, 1, 2]);
        assert!(values[3..34].iter().all(|&hits| hits == 0));
        assert_eq!(values[34], 1);
        csr.previous_id += 1;
        let blob = fts3_get_matchinfo(eval, &mut host, &mut table, &mut csr, b"by").unwrap();
        assert_eq!(words(&blob), vec![0; 35]);

        let iter = |bytes: Option<Vec<u8>>, offset| {
            let snapshot = bytes.map(|bytes: Vec<u8>| {
                let len = bytes.len();
                PositionSnapshot::new(&Arc::new(bytes), 0..len)
            });
            LcsIterator::new(eval, snapshot, offset).unwrap()
        };
        let mut iterators = [
            iter(Some(vec![5, 0]), -1),
            iter(Some(vec![7, 0]), -3),
            iter(None, -4),
            iter(Some(vec![9, 0]), -5),
        ];
        assert_eq!(longest_common_sequence(eval, &mut iterators).unwrap(), 2);
    }

    #[test]
    fn matchinfo_lcs_streams_long_shared_position_lists() {
        let mut table = table(1);
        let mut host = Host::new(&[], &[], &[]);
        let mut hits = vec![3; 256 * 1024];
        hits[0] = 2;
        hits.push(POS_END);
        let mut cursor = cursor(&table, b"a AND b", &[&hits, &[3, 0]]);
        let eval = &FTS3_SNIPPET_EVALUATOR;
        let tree = cursor.expression.as_ref().unwrap();
        let first = tree.nodes[tree.root.0].left.unwrap();
        let phrase = tree.nodes[first.0].phrase.as_ref().unwrap();
        let Some(PositionList::Owned(original)) = &phrase.doclist.positions else {
            panic!("expected an owned position list");
        };
        let original = Arc::clone(original);
        let snapshot =
            (eval.phrase_position_snapshot)(&mut host, &mut table, &mut cursor, first, 0)
                .unwrap()
                .unwrap();
        assert_eq!(Arc::strong_count(&original), 3);
        let first_only = Fts3SnippetEvaluator {
            get_varint: |bytes| {
                assert_eq!(bytes.first(), Some(&2), "eagerly decoded a later hit");
                Ok((2, 1))
            },
            ..FTS3_SNIPPET_EVALUATOR
        };
        let iter = LcsIterator::new(&first_only, Some(snapshot), -1).unwrap();
        assert_eq!(iter.encoded.unwrap().remaining().len(), hits.len() - 1);
        let blob = fts3_get_matchinfo(eval, &mut host, &mut table, &mut cursor, b"s").unwrap();
        assert_eq!(words(&blob), [2]);
    }
}
