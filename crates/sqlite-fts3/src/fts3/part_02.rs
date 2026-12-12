//! FTS3/4 extension registration and MATCH evaluation.

use super::part_01::{
    fts3_cursor_seek, fts3_doclist_phrase_merge, fts3_poslist_near_merge, fts3_term_select,
    phrase_positions, term_seg_reader_cursor_with,
};
use crate::fts3_aux::fts3_init_aux;
use crate::fts3_tokenize_vtab::fts3_init_tok;
use crate::fts3_tokenizer::{
    copy_bytes, fts3_init_hash_table, Fts3Registry, TokenizerRegistry, TokenizerSqlHost,
};
use crate::fts3_unicode::fts3_unicode_tokenizer;
use crate::fts3_write::{
    fts3_msr_incr_next_with_source, fts3_msr_trim_posting, fts3_select_doctotal,
};
use crate::fts3int::{
    peer_signatures, Fts3AuxRegistry, Fts3Cursor, Fts3DeferredToken, Fts3Doclist, Fts3ExprId,
    Fts3ExprTree, Fts3HashWrapper, Fts3MultiSegReader, Fts3Phrase, Fts3Query, Fts3SegReaderRequest,
    Fts3SharedRegistry, Fts3SqlHost, Fts3Table, PositionBacking, PositionList, PositionSnapshot,
    SegmentPosition, FTS3_SEGCURSOR_ALL, FTS_CORRUPT_VTAB, POS_COLUMN, POS_END,
};
use crate::{
    fts3_cache_deferred_doclists, fts3_defer_token, fts3_deferred_token_list,
    fts3_free_deferred_doclists, fts3_msr_incr_restart, fts3_msr_incr_start, fts3_msr_ovfl,
    fts3_seg_reader_finish,
};
use core::sqliteint::{DbError, DbResult, ResultCode, StatementId, Value};
use std::cmp::Ordering;
use std::ops::Range;
use std::sync::{Arc, RwLock};

const _: peer_signatures::DoclistPrev = fts3_doclist_prev;
const _: peer_signatures::EvalPhraseCleanup = fts3_eval_phrase_cleanup;
const _: peer_signatures::EvalPhrasePoslist = fts3_eval_phrase_poslist;
const _: peer_signatures::EvalPhraseStats = fts3_eval_phrase_stats;
const _: peer_signatures::EvalTestDeferred = fts3_eval_test_deferred;
const _: peer_signatures::MsrCancel = fts3_msr_cancel;

const MAX_INCR_PHRASE_TOKENS: usize = 4;

pub trait Fts3ModuleRegistry: Fts3Registry + Fts3AuxRegistry {
    fn overload_function(&mut self, name: &[u8], arity: i16) -> DbResult<()>;
    fn register_fts_module(&mut self, name: &[u8], wrapper: Fts3SharedRegistry) -> DbResult<()>;
    fn unregister_module(&mut self, name: &[u8]);
    fn unregister_scalar(&mut self, name: &[u8], arity: i16);
}

pub fn fts3_init(
    registry: &mut impl Fts3ModuleRegistry,
    tokenizer_host: Arc<dyn TokenizerSqlHost>,
) -> DbResult<()> {
    let result = (|| {
        let tokenizers = Arc::new(TokenizerRegistry::with_simple_and_porter()?);
        tokenizers.replace(b"unicode61", Some(fts3_unicode_tokenizer()))?;
        let wrapper = Arc::new(RwLock::new(Fts3HashWrapper::new(Arc::clone(&tokenizers))));
        fts3_init_hash_table(
            registry,
            Arc::clone(&tokenizers),
            tokenizer_host,
            b"fts3_tokenizer",
        )?;
        for (name, arity) in [
            (b"snippet".as_slice(), -1),
            (b"offsets", 1),
            (b"matchinfo", 1),
            (b"matchinfo", 2),
            (b"optimize", 1),
        ] {
            registry.overload_function(name, arity)?;
        }
        registry.register_fts_module(b"fts3", Arc::clone(&wrapper))?;
        registry.register_fts_module(b"fts4", Arc::clone(&wrapper))?;
        fts3_init_tok(registry, tokenizers)?;
        fts3_init_aux(registry, wrapper)
    })();
    if result.is_err() {
        for name in [b"fts3".as_slice(), b"fts4", b"fts3tokenize", b"fts4aux"] {
            registry.unregister_module(name);
        }
        for arity in [1, 2] {
            registry.unregister_scalar(b"fts3_tokenizer", arity);
        }
    }
    result
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(FTS_CORRUPT_VTAB, message)
}

pub(crate) fn new_reader() -> Fts3MultiSegReader {
    Fts3MultiSegReader {
        segments: Vec::new(),
        advance_count: 0,
        filter: None,
        buffer: Vec::new(),
        column_filter: 0,
        restart: false,
        cost: 0,
        lookup: false,
        term: Vec::new(),
        doclist: Vec::new(),
    }
}

pub(crate) fn doclist_varint(input: &mut &[u8]) -> DbResult<i64> {
    let mut value = 0u64;
    for (i, &byte) in input.iter().take(10).enumerate() {
        value |= u64::from(byte & 0x7f) << (7 * i);
        if byte & 0x80 == 0 || i == 9 {
            *input = &input[i + 1..];
            return Ok(value as i64);
        }
    }
    Err(corrupt("truncated FTS3 doclist varint"))
}

fn bounded_varint(input: &mut &[u8]) -> i64 {
    let mut value = 0u64;
    for i in 0..10 {
        let Some((&byte, rest)) = input.split_first() else {
            break;
        };
        *input = rest;
        value |= u64::from(byte & 0x7f) << (7 * i);
        if byte & 0x80 == 0 {
            break;
        }
    }
    value as i64
}

#[cfg(test)]
fn append_varint(output: &mut Vec<u8>, mut value: u64) -> DbResult<()> {
    output.try_reserve((64 - value.leading_zeros()).div_ceil(7).max(1) as usize)?;
    while value >= 0x80 {
        output.push(value as u8 | 0x80);
        value >>= 7;
    }
    output.push(value as u8);
    Ok(())
}

fn poslist_len(input: &[u8]) -> DbResult<usize> {
    let mut continuation = false;
    for (offset, &byte) in input.iter().enumerate() {
        if byte == POS_END && !continuation {
            return Ok(offset + 1);
        }
        continuation = byte & 0x80 != 0;
    }
    Err(corrupt("unterminated FTS3 position list"))
}

fn next_doc(
    bytes: &[u8],
    offset: Option<usize>,
    docid: i64,
    reverse: bool,
) -> DbResult<Option<(i64, Range<usize>, usize)>> {
    let start = offset.unwrap_or_default();
    let mut tail = bytes
        .get(start..)
        .ok_or_else(|| corrupt("invalid FTS3 doclist offset"))?;
    if tail.is_empty() {
        return Ok(None);
    }
    let delta = doclist_varint(&mut tail)?;
    let docid = if offset.is_none() {
        delta
    } else if reverse {
        docid.wrapping_sub(delta)
    } else {
        docid.wrapping_add(delta)
    };
    let at = bytes.len() - tail.len();
    let end = at + poslist_len(tail)?;
    let mut next = end;
    while bytes.get(next) == Some(&POS_END) {
        next += 1;
    }
    Ok(Some((docid, at..end, next)))
}

pub fn fts3_doclist_next(
    descending: bool,
    bytes: &[u8],
    offset: &mut Option<usize>,
    docid: &mut i64,
) -> DbResult<Option<usize>> {
    let start = match *offset {
        Some(at) if at == bytes.len() => return Ok(None),
        Some(at) => {
            let tail = bytes
                .get(at..)
                .ok_or_else(|| corrupt("invalid FTS3 position offset"))?;
            let mut end = at + poslist_len(tail)?;
            while bytes.get(end) == Some(&POS_END) {
                end += 1;
            }
            Some(end)
        }
        None => None,
    };
    match next_doc(bytes, start, *docid, descending)? {
        Some((id, range, _)) => {
            *docid = id;
            *offset = Some(range.start);
            Ok(Some(range.len()))
        }
        None => {
            *offset = Some(bytes.len());
            Ok(None)
        }
    }
}

pub fn fts3_doclist_prev(
    descending: bool,
    bytes: &[u8],
    offset: &mut Option<usize>,
    docid: &mut i64,
) -> DbResult<Option<usize>> {
    let (at, id, len) = match *offset {
        None => {
            let (mut current, mut last) = (None, None);
            let mut id = 0;
            while let Some((next_id, range, next)) = next_doc(bytes, current, id, descending)? {
                last = Some((range.start, next_id, next - range.start));
                current = Some(next);
                id = next_id;
            }
            match last {
                Some(entry) => entry,
                None => return Ok(None),
            }
        }
        Some(0) => return Ok(None),
        Some(at) => {
            if at >= bytes.len() {
                return Err(corrupt("invalid FTS3 reverse doclist offset"));
            }
            let mut boundary = at - 1;
            while boundary > 0 && bytes[boundary - 1] & 0x80 != 0 {
                boundary -= 1;
            }
            let delta = doclist_varint(&mut &bytes[boundary..at])?;
            if boundary == 0 {
                *offset = Some(0);
                return Ok(None);
            }
            // Find the previous standalone zero, skipping padding and varint continuations.
            let mut p = boundary
                .checked_sub(2)
                .ok_or_else(|| corrupt("invalid FTS3 docid boundary"))?;
            let mut c = 0;
            while p > 0 {
                c = bytes[p];
                p -= 1;
                if c != 0 {
                    break;
                }
            }
            while p > 0 && (bytes[p] & 0x80 | c) != 0 {
                c = bytes[p];
                p -= 1;
            }
            if p > 0 || (c == 0 && boundary > 2) {
                p += 2;
            }
            let mut tail = &bytes[p..boundary];
            doclist_varint(&mut tail)?;
            poslist_len(tail)?;
            (
                boundary - tail.len(),
                if descending {
                    docid.wrapping_add(delta)
                } else {
                    docid.wrapping_sub(delta)
                },
                tail.len(),
            )
        }
    };
    *offset = Some(at);
    *docid = id;
    Ok(Some(len))
}

type Position = (i32, i64);

fn decode_positions(mut bytes: &[u8]) -> DbResult<Vec<Position>> {
    let mut positions = Vec::new();
    let (mut column, mut pos) = (0, 0i64);
    while let Some((&byte, tail)) = bytes.split_first() {
        match byte {
            POS_END => break,
            POS_COLUMN => {
                bytes = tail;
                let next_col = (doclist_varint(&mut bytes)? & 0x7fff_ffff) as i32;
                if next_col <= column {
                    return Err(corrupt("invalid FTS3 position list column"));
                }
                column = next_col;
                pos = 0;
            }
            _ => {
                let delta = doclist_varint(&mut bytes)?
                    .checked_sub(2)
                    .ok_or_else(|| corrupt("invalid FTS3 token position delta"))?;
                pos = pos
                    .checked_add(delta)
                    .filter(|&p| delta >= 0 && p <= i64::from(i32::MAX))
                    .ok_or_else(|| corrupt("invalid FTS3 token position"))?;
                positions.try_reserve(1)?;
                positions.push((column, pos));
            }
        }
    }
    Ok(positions)
}

fn order(descending: bool, lhs: i64, rhs: i64) -> Ordering {
    if descending {
        rhs.cmp(&lhs)
    } else {
        lhs.cmp(&rhs)
    }
}

#[cfg(test)]
fn append_doc(
    output: &mut Vec<u8>,
    previous: &mut i64,
    id: i64,
    descending: bool,
    positions: &[u8],
) -> DbResult<()> {
    let delta = if descending && !output.is_empty() {
        previous.wrapping_sub(id)
    } else {
        id.wrapping_sub(*previous)
    };
    append_varint(output, delta as u64)?;
    output.try_reserve(positions.len())?;
    output.extend_from_slice(positions);
    *previous = id;
    Ok(())
}

fn node_phrase(tree: &mut Fts3ExprTree, id: Fts3ExprId) -> DbResult<&mut Fts3Phrase> {
    tree.nodes
        .get_mut(id.0)
        .and_then(|node| node.phrase.as_mut())
        .ok_or_else(|| corrupt("invalid FTS3 phrase node"))
}

fn children(tree: &Fts3ExprTree, id: Fts3ExprId) -> DbResult<(Fts3ExprId, Fts3ExprId)> {
    tree.nodes[id.0]
        .left
        .zip(tree.nodes[id.0].right)
        .ok_or_else(|| corrupt("missing FTS3 expression child"))
}

type OpenTermReader<'a> = dyn FnMut(&mut dyn Fts3SqlHost, &mut Fts3Table, i32, &[u8], bool) -> DbResult<Fts3MultiSegReader>
    + 'a;

fn allocate_readers(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    language: i32,
    open: &mut OpenTermReader<'_>,
) -> DbResult<usize> {
    if let Some(phrase) = tree.nodes[id.0].phrase.as_mut() {
        phrase.doclist_token = None;
        for token in &mut phrase.tokens {
            token.segments = Some(open(host, table, language, &token.text, token.prefix)?);
        }
        Ok(phrase.tokens.len())
    } else {
        let (left, right) = children(tree, id)?;
        Ok(allocate_readers(host, table, tree, left, language, open)?
            + allocate_readers(host, table, tree, right, language, open)?)
    }
}

fn phrase_merge_token(
    phrase: &mut Fts3Phrase,
    descending: bool,
    token: usize,
    mut list: Vec<u8>,
) -> DbResult<()> {
    if let Some(previous) = phrase.doclist_token {
        let distance = i32::try_from(token.abs_diff(previous))
            .map_err(|_| corrupt("FTS3 phrase distance out of range"))?;
        if list.is_empty() || phrase.doclist.bytes.is_empty() {
            phrase.doclist.bytes = Arc::default();
        } else if previous < token {
            fts3_doclist_phrase_merge(descending, distance, &phrase.doclist.bytes, &mut list)?;
            phrase.doclist.bytes = Arc::new(list);
        } else {
            fts3_doclist_phrase_merge(
                descending,
                distance,
                &list,
                Arc::make_mut(&mut phrase.doclist.bytes),
            )?;
        }
    } else {
        phrase.doclist.bytes = Arc::new(list);
    }
    phrase.doclist_token = Some(phrase.doclist_token.map_or(token, |prev| prev.max(token)));
    Ok(())
}

fn phrase_load(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    phrase: &mut Fts3Phrase,
) -> DbResult<()> {
    for i in 0..phrase.tokens.len() {
        if phrase.tokens[i].segments.is_some() {
            let list = fts3_term_select(host, table, &mut phrase.tokens[i], phrase.column)?;
            phrase_merge_token(phrase, table.descending_index, i, list)?;
        }
    }
    Ok(())
}

fn phrase_start(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    phrase: &mut Fts3Phrase,
    descending: bool,
    allow_incremental: bool,
) -> DbResult<()> {
    phrase.incremental = allow_incremental
        && descending == table.descending_index
        && (1..=MAX_INCR_PHRASE_TOKENS).contains(&phrase.tokens.len())
        && phrase.tokens.iter().any(|token| token.segments.is_some())
        && phrase.tokens.iter().all(|token| {
            !token.first
                && token.deferred.is_none()
                && token.segments.as_ref().is_none_or(|reader| reader.lookup)
        });
    if !phrase.incremental {
        return phrase_load(host, table, phrase);
    }
    let column = if phrase.column >= table.columns.len() as i32 {
        -1
    } else {
        phrase.column
    };
    for token in &mut phrase.tokens {
        if let Some(reader) = &mut token.segments {
            fts3_msr_incr_start(host, table, reader, column, &token.text)?;
        }
    }
    Ok(())
}

fn start_readers(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    descending: bool,
) -> DbResult<bool> {
    let deferred = if let Some(phrase) = tree.nodes[id.0].phrase.as_mut() {
        phrase_start(host, table, phrase, descending, true)?;
        !phrase.tokens.is_empty() && phrase.tokens.iter().all(|token| token.deferred.is_some())
    } else {
        let (left, right) = children(tree, id)?;
        let left = start_readers(host, table, tree, left, descending)?;
        let right = start_readers(host, table, tree, right, descending)?;
        left && right
    };
    tree.nodes[id.0].entirely_deferred = deferred;
    Ok(deferred)
}

#[derive(Clone, Copy)]
struct Fts3TokenAndCost {
    cluster: Option<Fts3ExprId>,
    phrase: Fts3ExprId,
    token: usize,
    overflow: i32,
    order: usize,
}

#[derive(Default)]
struct TokenCostPlan {
    costs: Vec<Fts3TokenAndCost>,
    clusters: Vec<Option<Fts3ExprId>>,
}

fn token_costs(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    cluster: Option<Fts3ExprId>,
    plan: &mut TokenCostPlan,
) -> DbResult<()> {
    match tree.nodes[id.0].query {
        Fts3Query::Phrase => {
            for (token_index, token) in node_phrase(tree, id)?.tokens.iter_mut().enumerate() {
                let reader = token
                    .segments
                    .as_mut()
                    .ok_or_else(|| corrupt("missing FTS3 token reader"))?;
                let overflow = fts3_msr_ovfl(host, table, cursor, reader)?;
                plan.costs.push(Fts3TokenAndCost {
                    cluster,
                    phrase: id,
                    token: token_index,
                    overflow,
                    order: plan.costs.len(),
                });
            }
        }
        Fts3Query::Not => {}
        op => {
            let (left, right) = children(tree, id)?;
            for child in [left, right] {
                let cluster = if op == Fts3Query::Or {
                    plan.clusters.try_reserve(1)?;
                    plan.clusters.push(Some(child));
                    Some(child)
                } else {
                    cluster
                };
                token_costs(host, table, cursor, tree, child, cluster, plan)?;
            }
        }
    }
    Ok(())
}

fn stmt_reset<T>(
    host: &mut dyn Fts3SqlHost,
    statement: StatementId,
    result: DbResult<T>,
) -> DbResult<T> {
    let reset = host.reset(statement);
    result.and_then(|value| reset.map(|()| value))
}

fn average_docsize(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<i32> {
    if cursor.average_row_pages == 0 {
        let statement = fts3_select_doctotal(host, table)?;
        let result = (|| {
            let mut value = host.column(statement, 0)?.copy_cell()?;
            value.expand_blob()?;
            let Value::Blob(blob) = value.into_value()? else {
                return Err(corrupt("invalid FTS4 doctotal record"));
            };
            let mut bytes = blob.as_slice();
            let docs = bounded_varint(&mut bytes);
            let mut total = 0;
            while !bytes.is_empty() {
                total = bounded_varint(&mut bytes);
            }
            if docs <= 0 || total <= 0 || table.page_size <= 0 {
                return Err(corrupt("invalid FTS4 doctotal counts"));
            }
            let page_size = table.page_size as u64;
            cursor.document_count = docs;
            cursor.average_row_pages =
                ((total as u64 / docs as u64 + page_size) / page_size) as i32;
            if cursor.average_row_pages <= 0 {
                return Err(corrupt("invalid FTS4 average document size"));
            }
            Ok(())
        })();
        stmt_reset(host, statement, result)?;
    }
    Ok(cursor.average_row_pages)
}

fn select_deferred(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    cluster: Option<Fts3ExprId>,
    costs: &[Fts3TokenAndCost],
) -> DbResult<()> {
    if table.content_table.is_some() {
        return Ok(());
    }
    let mut tokens = Vec::new();
    for cost in costs.iter().filter(|cost| cost.cluster == cluster) {
        tokens.try_reserve(1)?;
        tokens.push(*cost);
    }
    let total_overflow = tokens
        .iter()
        .fold(0i32, |sum, cost| sum.wrapping_add(cost.overflow));
    if tokens.len() <= 1 || total_overflow == 0 {
        return Ok(());
    }
    let average = i64::from(average_docsize(host, table, cursor)?);
    // Break ties in original expression order without requiring a sort buffer.
    tokens.sort_unstable_by_key(|cost| (cost.overflow, cost.order));
    let mut minimum = 0i64;
    let mut load4 = 1i64;
    let total = tokens.len();
    for (i, cost) in tokens.into_iter().enumerate() {
        let divisor = (load4 / 4).max(1);
        let tree = cursor
            .expression
            .as_mut()
            .ok_or_else(|| corrupt("missing FTS3 expression"))?;
        let phrase = node_phrase(tree, cost.phrase)?;
        let column = phrase.column;
        if i != 0 && i64::from(cost.overflow) >= ((minimum + divisor - 1) / divisor) * average {
            fts3_defer_token(cursor, cost.phrase, cost.token, column)?;
            let tree = cursor
                .expression
                .as_mut()
                .ok_or_else(|| corrupt("missing FTS3 expression"))?;
            node_phrase(tree, cost.phrase)?.tokens[cost.token].segments = None;
        } else {
            if i < 12 {
                load4 *= 4;
            }
            if i == 0 || (phrase.tokens.len() > 1 && i + 1 < total) {
                let list = fts3_term_select(host, table, &mut phrase.tokens[cost.token], column)?;
                phrase_merge_token(phrase, table.descending_index, cost.token, list)?;
                let mut count = 0;
                let (mut offset, mut docid) = (None, 0);
                while fts3_doclist_next(
                    table.descending_index,
                    &phrase.doclist.bytes,
                    &mut offset,
                    &mut docid,
                )?
                .is_some()
                {
                    count += 1;
                }
                minimum = if i == 0 { count } else { minimum.min(count) };
            }
        }
    }
    Ok(())
}

pub fn fts3_eval_start(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    open_segments: peer_signatures::SegReaderCursor,
) -> DbResult<()> {
    eval_start_with_term_reader(
        host,
        table,
        cursor,
        &mut |host, table, lang, term, prefix| {
            term_seg_reader_cursor_with(
                host,
                table,
                lang,
                term,
                prefix,
                open_segments,
                |host, table, lang, term, reader| {
                    let mut exact = new_reader();
                    open_segments(
                        host,
                        table,
                        Fts3SegReaderRequest {
                            language_id: lang,
                            index: 0,
                            level: FTS3_SEGCURSOR_ALL,
                            term: Some(term),
                            prefix: false,
                            scan: false,
                        },
                        &mut exact,
                    )?;
                    reader.segments.try_reserve(exact.segments.len())?;
                    reader.segments.append(&mut exact.segments);
                    Ok(())
                },
            )
        },
    )
}

pub(super) fn eval_start_with_term_reader(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    open_term: &mut OpenTermReader<'_>,
) -> DbResult<()> {
    let Some(mut tree) = cursor.expression.take() else {
        return Ok(());
    };
    let root = tree.root;
    let plan: DbResult<_> = (|| {
        let count = allocate_readers(host, table, &mut tree, root, cursor.language_id, open_term)?;
        let mut plan = TokenCostPlan::default();
        if count > 1 && table.fts4 {
            plan.costs.try_reserve_exact(count)?;
            plan.clusters.try_reserve(1)?;
            plan.clusters.push(None);
            token_costs(host, table, cursor, &mut tree, root, None, &mut plan)?;
        }
        Ok(plan)
    })();
    cursor.expression = Some(tree);
    let TokenCostPlan { costs, clusters } = plan?;
    for cluster in clusters {
        select_deferred(host, table, cursor, cluster, &costs)?;
    }
    let tree = cursor
        .expression
        .as_mut()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    start_readers(host, table, tree, root, cursor.descending)?;
    Ok(())
}

fn dl_phrase_next(doclist: &mut Fts3Doclist, descending: bool) -> DbResult<bool> {
    let Some((id, positions, next)) = next_doc(
        &doclist.bytes,
        doclist.next_docid,
        doclist.docid,
        descending,
    )?
    else {
        return Ok(false);
    };
    doclist.docid = id;
    doclist.next_docid = Some(next);
    doclist.positions = Some(PositionList::InDoclist(positions));
    Ok(true)
}

struct TokenDoclist {
    docid: i64,
    positions: Vec<u8>,
    source: Option<SegmentPosition>,
}

fn incr_phrase_token_next(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    phrase: &mut Fts3Phrase,
    token: usize,
) -> DbResult<Option<TokenDoclist>> {
    if Some(token) == phrase.doclist_token {
        if !dl_phrase_next(&mut phrase.doclist, table.descending_index)? {
            return Ok(None);
        }
        let positions = phrase
            .doclist
            .positions()?
            .ok_or_else(|| corrupt("missing FTS3 poslist"))?;
        return Ok(Some(TokenDoclist {
            docid: phrase.doclist.docid,
            positions: copy_bytes(positions)?,
            source: None,
        }));
    }
    let reader = phrase.tokens[token]
        .segments
        .as_mut()
        .ok_or_else(|| corrupt("missing incremental FTS3 reader"))?;
    let Some((docid, bytes, source)) = fts3_msr_incr_next_with_source(host, table, reader)? else {
        return Ok(None);
    };
    let mut positions = copy_bytes(bytes)?;
    positions.try_reserve(1)?;
    positions.push(POS_END);
    Ok(Some(TokenDoclist {
        docid,
        positions,
        source,
    }))
}

fn incr_phrase_next(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    phrase: &mut Fts3Phrase,
) -> DbResult<bool> {
    let descending = table.descending_index;
    loop {
        let mut tokens: [Option<TokenDoclist>; MAX_INCR_PHRASE_TOKENS] =
            std::array::from_fn(|_| None);
        let count = phrase.tokens.len();
        let mut target = None;
        for (i, out) in tokens[..count].iter_mut().enumerate() {
            if phrase.tokens[i].segments.is_none() && Some(i) != phrase.doclist_token {
                continue;
            }
            let Some(token) = incr_phrase_token_next(host, table, phrase, i)? else {
                return Ok(false);
            };
            if target.is_none_or(|id| order(descending, id, token.docid).is_lt()) {
                target = Some(token.docid);
            }
            *out = Some(token);
        }
        let mut docid = target.ok_or_else(|| corrupt("missing incremental FTS3 tokens"))?;
        'align: loop {
            for (i, token) in tokens[..count].iter_mut().enumerate() {
                while token
                    .as_ref()
                    .is_some_and(|t| order(descending, t.docid, docid).is_lt())
                {
                    *token = incr_phrase_token_next(host, table, phrase, i)?;
                    let Some(t) = token else { return Ok(false) };
                    if order(descending, t.docid, docid).is_gt() {
                        docid = t.docid;
                        continue 'align;
                    }
                }
            }
            break;
        }
        let last = count - 1;
        let TokenDoclist {
            mut positions,
            source,
            ..
        } = tokens[last]
            .take()
            .ok_or_else(|| corrupt("missing last incremental FTS3 token"))?;
        for (i, token) in tokens[..last].iter().enumerate() {
            if let Some(token) = token {
                positions = phrase_positions(&token.positions, &positions, last - i)?;
                if positions.is_empty() {
                    break;
                }
            }
        }
        if !positions.is_empty() {
            phrase.doclist.docid = docid;
            let bytes = Arc::new(positions);
            phrase.doclist.positions = Some(match source.filter(|_| count == 1) {
                Some(source) => PositionList::InSegment { bytes, source },
                None => PositionList::Owned(bytes),
            });
            return Ok(true);
        }
    }
}

fn phrase_next(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    phrase: &mut Fts3Phrase,
    descending: bool,
) -> DbResult<bool> {
    phrase.doclist.positions = None;
    if phrase.incremental {
        return incr_phrase_next(host, table, phrase);
    }
    let dl = &mut phrase.doclist;
    if descending == table.descending_index {
        return dl_phrase_next(dl, descending);
    }
    if let Some(len) = fts3_doclist_prev(
        table.descending_index,
        &dl.bytes,
        &mut dl.next_docid,
        &mut dl.docid,
    )? {
        let at = dl
            .next_docid
            .ok_or_else(|| corrupt("missing FTS3 reverse doclist offset"))?;
        dl.positions = Some(PositionList::InDoclist(at..at + len));
        Ok(true)
    } else {
        Ok(false)
    }
}

fn erase_current_positions(phrase: &mut Fts3Phrase) {
    if let Some(PositionList::InDoclist(range)) = phrase.doclist.positions.take() {
        Arc::make_mut(&mut phrase.doclist.bytes)[range].fill(POS_END);
    }
}

fn next_row(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    desc: bool,
) -> DbResult<()> {
    if tree.nodes[id.0].eof {
        return Ok(());
    }
    tree.nodes[id.0].started = true;
    let query = tree.nodes[id.0].query;
    let (docid, eof) = if query == Fts3Query::Phrase {
        let phrase = node_phrase(tree, id)?;
        let eof = !phrase_next(host, table, phrase, desc)?;
        (phrase.doclist.docid, eof)
    } else {
        let (left, right) = children(tree, id)?;
        match query {
            Fts3Query::And | Fts3Query::Near => {
                if tree.nodes[left.0].entirely_deferred || tree.nodes[right.0].entirely_deferred {
                    let driver = if tree.nodes[left.0].entirely_deferred {
                        right
                    } else {
                        left
                    };
                    next_row(host, table, tree, driver, desc)?;
                    (tree.nodes[driver.0].docid, tree.nodes[driver.0].eof)
                } else {
                    next_row(host, table, tree, left, desc)?;
                    next_row(host, table, tree, right, desc)?;
                    while !tree.nodes[left.0].eof && !tree.nodes[right.0].eof {
                        let advance = match order(
                            desc,
                            tree.nodes[left.0].docid,
                            tree.nodes[right.0].docid,
                        ) {
                            Ordering::Less => left,
                            Ordering::Greater => right,
                            Ordering::Equal => break,
                        };
                        next_row(host, table, tree, advance, desc)?;
                    }
                    let eof = tree.nodes[left.0].eof || tree.nodes[right.0].eof;
                    if eof && query == Fts3Query::Near {
                        for child in [right, left] {
                            while !tree.nodes[child.0].eof {
                                let Some(phrase) = tree.nodes[child.0].phrase.as_mut() else {
                                    break;
                                };
                                if phrase.doclist.bytes.is_empty() {
                                    break;
                                }
                                erase_current_positions(phrase);
                                next_row(host, table, tree, child, desc)?;
                            }
                            tree.nodes[child.0].eof = true;
                        }
                    }
                    (tree.nodes[left.0].docid, eof)
                }
            }
            Fts3Query::Or => {
                let l = &tree.nodes[left.0];
                let r = &tree.nodes[right.0];
                let cmp = order(desc, l.docid, r.docid);
                let advance_left = r.eof || (!l.eof && cmp.is_le());
                let advance_right = !r.eof && (l.eof || cmp.is_ge());
                if advance_left {
                    next_row(host, table, tree, left, desc)?;
                }
                if advance_right {
                    next_row(host, table, tree, right, desc)?;
                }
                let l = &tree.nodes[left.0];
                let r = &tree.nodes[right.0];
                let docid = if r.eof || (!l.eof && order(desc, l.docid, r.docid).is_lt()) {
                    l.docid
                } else {
                    r.docid
                };
                (docid, l.eof && r.eof)
            }
            Fts3Query::Not => {
                if !tree.nodes[right.0].started {
                    next_row(host, table, tree, right, desc)?;
                }
                next_row(host, table, tree, left, desc)?;
                while !tree.nodes[left.0].eof
                    && !tree.nodes[right.0].eof
                    && order(desc, tree.nodes[left.0].docid, tree.nodes[right.0].docid).is_gt()
                {
                    next_row(host, table, tree, right, desc)?;
                }
                (tree.nodes[left.0].docid, tree.nodes[left.0].eof)
            }
            Fts3Query::Phrase => unreachable!(),
        }
    };
    tree.nodes[id.0].docid = docid;
    tree.nodes[id.0].eof = eof;
    Ok(())
}

fn deferred_phrase(
    phrase: &mut Fts3Phrase,
    deferred: &[Fts3DeferredToken],
    docid: i64,
) -> DbResult<()> {
    let mut pending: Option<(usize, Vec<u8>)> = None;
    for (i, token) in phrase.tokens.iter().enumerate() {
        let Some(index) = token.deferred else {
            continue;
        };
        let token = deferred
            .get(index)
            .ok_or_else(|| corrupt("invalid FTS3 deferred token id"))?;
        let Some(mut list) = fts3_deferred_token_list(token)? else {
            phrase.doclist.positions = None;
            return Ok(());
        };
        if let Some((previous, positions)) = pending {
            list = phrase_positions(&positions, &list, i - previous)?;
            if list.is_empty() {
                phrase.doclist.positions = None;
                return Ok(());
            }
        }
        pending = Some((i, list));
    }
    let Some((last, list)) = pending else {
        return Ok(());
    };
    let output = if let Some(indexed) = phrase.doclist_token {
        let Some(indexed_list) = phrase.doclist.positions()? else {
            return Ok(());
        };
        if indexed > last {
            phrase_positions(&list, indexed_list, indexed - last)?
        } else {
            phrase_positions(indexed_list, &list, last - indexed)?
        }
    } else {
        phrase.doclist.docid = docid;
        list
    };
    phrase.doclist.positions = (!output.is_empty()).then(|| PositionList::Owned(Arc::new(output)));
    Ok(())
}

fn near_chain(tree: &Fts3ExprTree, mut id: Fts3ExprId) -> DbResult<Vec<(Fts3ExprId, i32)>> {
    let mut chain = Vec::new();
    while tree.nodes[id.0].query == Fts3Query::Near {
        let (lhs, rhs) = children(tree, id)?;
        chain.try_reserve(1)?;
        chain.push((rhs, tree.nodes[id.0].near_distance));
        id = lhs;
    }
    chain.try_reserve(1)?;
    chain.push((id, 0));
    chain.reverse();
    Ok(chain)
}

fn near_trim(
    tree: &mut Fts3ExprTree,
    left: Fts3ExprId,
    right: Fts3ExprId,
    distance: i32,
) -> DbResult<bool> {
    let lhs = tree.nodes[left.0]
        .phrase
        .as_ref()
        .ok_or_else(|| corrupt("invalid FTS3 phrase node"))?;
    let Some(positions) = lhs.doclist.positions()? else {
        return Ok(false);
    };
    let rhs = tree.nodes[right.0]
        .phrase
        .as_ref()
        .ok_or_else(|| corrupt("invalid FTS3 phrase node"))?;
    let Some(rhs_bytes) = rhs.doclist.positions()? else {
        return Ok(false);
    };
    let selected = fts3_poslist_near_merge(
        positions,
        rhs_bytes,
        distance.saturating_add(rhs.tokens.len() as i32),
        distance.saturating_add(lhs.tokens.len() as i32),
    )?;
    if selected.is_empty() {
        return Ok(false);
    }
    let rhs = node_phrase(tree, right)?;
    match &mut rhs.doclist.positions {
        Some(PositionList::InDoclist(range)) => {
            let old = &mut Arc::make_mut(&mut rhs.doclist.bytes)[range.clone()];
            if selected.len() > old.len() {
                return Err(corrupt("FTS3 NEAR poslist expanded during trimming"));
            }
            old[..selected.len()].copy_from_slice(&selected);
            old[selected.len()..].fill(POS_END);
            range.end = range.start + selected.len();
        }
        Some(PositionList::Owned(bytes)) => *bytes = Arc::new(selected),
        Some(PositionList::InSegment { bytes, source }) => {
            let reader = rhs.tokens[0]
                .segments
                .as_mut()
                .ok_or_else(|| corrupt("missing FTS3 segment posting reader"))?;
            fts3_msr_trim_posting(reader, source, &selected)?;
            *bytes = Arc::new(selected);
        }
        None => return Ok(false),
    }
    Ok(true)
}

fn near_test(tree: &mut Fts3ExprTree, chain: &[(Fts3ExprId, i32)]) -> DbResult<bool> {
    for pair in chain.windows(2) {
        if !near_trim(tree, pair[0].0, pair[1].0, pair[1].1)? {
            return Ok(false);
        }
    }
    for pair in chain.windows(2).rev() {
        if !near_trim(tree, pair[1].0, pair[0].0, pair[1].1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn test_expr(
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    docid: i64,
    deferred: &[Fts3DeferredToken],
) -> DbResult<bool> {
    let node = &tree.nodes[id.0];
    match node.query {
        Fts3Query::Phrase => {
            let (same, eof, entirely) = (node.docid == docid, node.eof, node.entirely_deferred);
            let phrase = node_phrase(tree, id)?;
            if !deferred.is_empty() && (entirely || (same && phrase.doclist.positions.is_some())) {
                if entirely {
                    phrase.doclist.positions = None;
                }
                deferred_phrase(phrase, deferred, docid)?;
                let matches = phrase.doclist.positions.is_some();
                tree.nodes[id.0].docid = docid;
                Ok(matches)
            } else {
                Ok(!eof
                    && same
                    && phrase
                        .doclist
                        .positions()?
                        .is_some_and(|p| p.first().is_some_and(|&b| b != POS_END)))
            }
        }
        op => {
            let near_root = op == Fts3Query::Near
                && node
                    .parent
                    .is_none_or(|parent| tree.nodes[parent.0].query != Fts3Query::Near);
            let (left, right) = children(tree, id)?;
            let lhs = test_expr(tree, left, docid, deferred)?;
            if op == Fts3Query::Or {
                return Ok(test_expr(tree, right, docid, deferred)? || lhs);
            }
            let hit = lhs && (test_expr(tree, right, docid, deferred)? != (op == Fts3Query::Not));
            if !near_root {
                return Ok(hit);
            }
            let chain = near_chain(tree, id)?;
            if hit && near_test(tree, &chain)? {
                return Ok(true);
            }
            for (phrase, _) in chain {
                if tree.nodes[phrase.0].docid == docid {
                    node_phrase(tree, phrase)?.doclist.positions = None;
                }
            }
            Ok(false)
        }
    }
}

pub fn fts3_eval_test_deferred(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<bool> {
    let result = (|| {
        if !cursor.deferred.is_empty() {
            fts3_cursor_seek(host, table, cursor)?;
            fts3_cache_deferred_doclists(host, table, cursor)?;
        }
        let tree = cursor
            .expression
            .as_mut()
            .ok_or_else(|| corrupt("missing FTS3 expression"))?;
        Ok(!test_expr(
            tree,
            tree.root,
            cursor.previous_id,
            &cursor.deferred,
        )?)
    })();
    fts3_free_deferred_doclists(cursor);
    result
}

fn reset_content(host: &mut dyn Fts3SqlHost, cursor: &mut Fts3Cursor) {
    cursor.content_row = false;
    if let Some(stmt) = cursor.statement.filter(|_| !cursor.require_seek) {
        // The content statement is only being released before advancing MATCH.
        let _ = host.reset(stmt);
    }
}

pub fn fts3_eval_next(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<()> {
    if cursor.eof || cursor.expression.is_none() {
        cursor.eof = true;
        return Ok(());
    }
    loop {
        reset_content(host, cursor);
        let tree = cursor
            .expression
            .as_mut()
            .ok_or_else(|| corrupt("missing FTS3 expression"))?;
        next_row(host, table, tree, tree.root, cursor.descending)?;
        cursor.eof = tree.nodes[tree.root.0].eof;
        cursor.previous_id = tree.nodes[tree.root.0].docid;
        cursor.require_seek = true;
        cursor.matchinfo_needed = true;
        if cursor.eof || !fts3_eval_test_deferred(host, table, cursor)? {
            break;
        }
    }
    cursor.eof |= if cursor.descending {
        cursor.previous_id < cursor.min_docid
    } else {
        cursor.previous_id > cursor.max_docid
    };
    Ok(())
}

fn restart(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    descending: bool,
) -> DbResult<()> {
    let node = &mut tree.nodes[id.0];
    if let Some(phrase) = &mut node.phrase {
        phrase.doclist.positions = None;
        if phrase.incremental {
            for reader in phrase
                .tokens
                .iter_mut()
                .filter_map(|token| token.segments.as_mut())
            {
                fts3_msr_incr_restart(reader)?;
            }
            phrase_start(host, table, phrase, descending, false)?;
        }
        phrase.doclist.next_docid = None;
        phrase.doclist.docid = 0;
        phrase.or_docid = 0;
        phrase.or_positions = None;
    }
    node.docid = 0;
    node.eof = false;
    node.started = false;
    for child in [node.left, node.right].into_iter().flatten() {
        restart(host, table, tree, child, descending)?;
    }
    Ok(())
}

fn advance_to(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    descending: bool,
    docid: i64,
) -> DbResult<()> {
    loop {
        next_row(host, table, tree, id, descending)?;
        if tree.nodes[id.0].eof {
            return Err(corrupt("could not restore FTS3 phrase cursor"));
        }
        if tree.nodes[id.0].docid == docid {
            return Ok(());
        }
    }
}

pub fn fts3_msr_cancel(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrase: Fts3ExprId,
) -> DbResult<()> {
    let tree = cursor
        .expression
        .as_mut()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    if !tree.nodes[phrase.0].eof {
        let docid = tree.nodes[phrase.0].docid;
        restart(host, table, tree, phrase, cursor.descending)?;
        advance_to(host, table, tree, phrase, cursor.descending, docid)?;
    }
    Ok(())
}

fn update_counts(tree: &mut Fts3ExprTree, id: Fts3ExprId) -> DbResult<()> {
    let node = &mut tree.nodes[id.0];
    if let Some(phrase) = &node.phrase {
        if let Some(positions) = phrase.doclist.positions()? {
            let mut last = -1;
            for (column, _) in decode_positions(positions)? {
                let i = column as usize * 3;
                if i + 2 >= node.matchinfo.len() {
                    break;
                }
                node.matchinfo[i + 1] = node.matchinfo[i + 1].wrapping_add(1);
                if column != last {
                    node.matchinfo[i + 2] = node.matchinfo[i + 2].wrapping_add(1);
                    last = column;
                }
            }
        }
    }
    for child in [node.left, node.right].into_iter().flatten() {
        update_counts(tree, child)?;
    }
    Ok(())
}

fn gather_stats(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrase: Fts3ExprId,
) -> DbResult<()> {
    let tree = cursor
        .expression
        .as_mut()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    let mut root = phrase;
    while let Some(parent) = tree.nodes[root.0].parent.filter(|parent| {
        tree.nodes[parent.0].query == Fts3Query::Near || tree.nodes[root.0].entirely_deferred
    }) {
        root = parent;
    }
    let (docid, was_eof, near) = {
        let node = &tree.nodes[root.0];
        (node.docid, node.eof, node.query == Fts3Query::Near)
    };
    crate::fts3_expr_iterate(tree, root, &mut |node, _| {
        let count = table.columns.len() * 3;
        node.matchinfo
            .try_reserve(count.saturating_sub(node.matchinfo.len()))?;
        node.matchinfo.resize(count, 0);
        node.matchinfo.fill(0);
        Ok(())
    })?;
    let (previous, cursor_eof) = (cursor.previous_id, cursor.eof);
    let run: DbResult<()> = (|| {
        let tree = cursor
            .expression
            .as_mut()
            .ok_or_else(|| corrupt("missing FTS3 expression"))?;
        restart(host, table, tree, root, cursor.descending)?;
        loop {
            reset_content(host, cursor);
            let tree = cursor
                .expression
                .as_mut()
                .ok_or_else(|| corrupt("missing FTS3 expression"))?;
            next_row(host, table, tree, root, cursor.descending)?;
            cursor.eof = tree.nodes[root.0].eof;
            cursor.previous_id = tree.nodes[root.0].docid;
            cursor.require_seek = true;
            cursor.matchinfo_needed = true;
            if cursor.eof {
                break;
            }
            if !near || !fts3_eval_test_deferred(host, table, cursor)? {
                let tree = cursor
                    .expression
                    .as_mut()
                    .ok_or_else(|| corrupt("missing FTS3 expression"))?;
                update_counts(tree, root)?;
            }
        }
        Ok(())
    })();
    cursor.previous_id = previous;
    cursor.eof = cursor_eof;
    run?;
    if !was_eof {
        let tree = cursor
            .expression
            .as_mut()
            .ok_or_else(|| corrupt("missing FTS3 expression"))?;
        restart(host, table, tree, root, cursor.descending)?;
        advance_to(host, table, tree, root, cursor.descending, docid)?;
    }
    Ok(())
}

pub fn fts3_eval_phrase_stats(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    phrase: Fts3ExprId,
    output: &mut [u32],
) -> DbResult<()> {
    let tree = cursor
        .expression
        .as_ref()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    let node = &tree.nodes[phrase.0];
    let count = table.columns.len() * 3;
    let output = output
        .get_mut(..count)
        .ok_or_else(|| DbError::new(ResultCode::RANGE, "short FTS3 phrase stats array"))?;
    if node.entirely_deferred
        && node
            .parent
            .is_none_or(|p| tree.nodes[p.0].query != Fts3Query::Near)
    {
        for column in output.as_chunks_mut::<3>().0 {
            column[1..].fill(cursor.document_count as u32);
        }
        return Ok(());
    }
    if node.matchinfo.is_empty() {
        gather_stats(host, table, cursor, phrase)?;
    }
    let tree = cursor
        .expression
        .as_ref()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    let (columns, _) = output.as_chunks_mut::<3>();
    let (matchinfo, _) = tree.nodes[phrase.0].matchinfo.as_chunks::<3>();
    for (out, col) in columns.iter_mut().zip(matchinfo) {
        out[1..].copy_from_slice(&col[1..]);
    }
    Ok(())
}

pub(crate) fn column_position_range(input: &[u8], wanted: i32) -> DbResult<Option<Range<usize>>> {
    let mut column = 0;
    let mut tail = input;
    loop {
        if let Some(POS_COLUMN) = tail.first().copied() {
            tail = &tail[1..];
            column = (doclist_varint(&mut tail)? & 0x7fff_ffff) as i32;
        }
        let start = input.len() - tail.len();
        while tail.first().is_some_and(|&byte| byte > POS_COLUMN) {
            doclist_varint(&mut tail)?;
        }
        if column >= wanted {
            let end = input.len() - tail.len();
            return Ok((column == wanted && end > start)
                .then(|| start..end + usize::from(!tail.is_empty())));
        }
        if tail.first() != Some(&POS_COLUMN) {
            return Ok(None);
        }
    }
}

fn find_or_positions(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &mut Fts3ExprTree,
    id: Fts3ExprId,
    target: i64,
    descending: bool,
) -> DbResult<bool> {
    let (mut current, mut near, mut has_or, mut tree_eof) =
        (tree.nodes[id.0].parent, id, false, false);
    while let Some(parent) = current {
        let node = &tree.nodes[parent.0];
        has_or |= node.query == Fts3Query::Or;
        tree_eof |= node.eof;
        if node.query == Fts3Query::Near {
            near = parent;
        }
        current = node.parent;
    }
    if !has_or {
        return Ok(false);
    }
    let mut driver = near;
    while tree.nodes[driver.0].entirely_deferred {
        driver = tree.nodes[driver.0]
            .parent
            .ok_or_else(|| corrupt("missing FTS3 deferred driver"))?;
    }
    if node_phrase(tree, id)?.incremental {
        let saved_eof = tree.nodes[driver.0].eof;
        let saved_id = tree.nodes[id.0].docid;
        restart(host, table, tree, driver, descending)?;
        if !saved_eof {
            advance_to(host, table, tree, driver, descending, saved_id)?;
        } else {
            while !tree.nodes[driver.0].eof {
                next_row(host, table, tree, driver, descending)?;
            }
        }
    }
    if tree_eof {
        while !tree.nodes[driver.0].eof {
            next_row(host, table, tree, driver, descending)?;
        }
    }
    let mut matched = true;
    for (id, _) in near_chain(tree, near)? {
        let phrase = node_phrase(tree, id)?;
        let mut offset = match &phrase.or_positions {
            Some(PositionList::InDoclist(range)) => Some(range.start),
            _ => None,
        };
        let forward = descending == table.descending_index;
        let bytes = &phrase.doclist.bytes;
        let mut len = match &phrase.or_positions {
            Some(PositionList::InDoclist(range)) => Some(range.len()),
            _ => None,
        };
        while offset.is_none() || order(descending, phrase.or_docid, target).is_lt() {
            if forward {
                len = fts3_doclist_next(
                    table.descending_index,
                    bytes,
                    &mut offset,
                    &mut phrase.or_docid,
                )?;
            } else {
                len = fts3_doclist_prev(
                    table.descending_index,
                    bytes,
                    &mut offset,
                    &mut phrase.or_docid,
                )?;
            }
            if len.is_none() {
                break;
            }
        }
        phrase.or_positions =
            offset.map(|at| PositionList::InDoclist(at..at + len.unwrap_or_default()));
        matched &= len.is_some_and(|len| len > 0) && phrase.or_docid == target;
    }
    Ok(matched)
}

pub fn fts3_eval_phrase_poslist<'a>(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &'a mut Fts3Cursor,
    id: Fts3ExprId,
    column: i32,
) -> DbResult<Option<&'a [u8]>> {
    Ok(phrase_column_backing(host, table, cursor, id, column)?.map(|(bytes, range)| &bytes[range]))
}

#[doc(hidden)]
pub fn fts3_eval_phrase_position_snapshot(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    id: Fts3ExprId,
    column: i32,
) -> DbResult<Option<PositionSnapshot>> {
    Ok(phrase_column_backing(host, table, cursor, id, column)?
        .map(|(bytes, range)| PositionSnapshot::new(bytes, range)))
}

fn phrase_column_backing<'a>(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &'a mut Fts3Cursor,
    id: Fts3ExprId,
    column: i32,
) -> DbResult<Option<PositionBacking<'a>>> {
    let tree = cursor
        .expression
        .as_mut()
        .ok_or_else(|| corrupt("missing FTS3 expression"))?;
    let phrase_column = node_phrase(tree, id)?.column;
    if phrase_column < table.columns.len() as i32 && phrase_column != column {
        return Ok(None);
    }
    let current = tree.nodes[id.0].docid == cursor.previous_id && !tree.nodes[id.0].eof;
    if !current && !find_or_positions(host, table, tree, id, cursor.previous_id, cursor.descending)?
    {
        return Ok(None);
    }
    let phrase = node_phrase(tree, id)?;
    let positions = if current {
        phrase.doclist.positions.as_ref()
    } else {
        phrase.or_positions.as_ref()
    };
    let Some((bytes, range)) = phrase.doclist.position_backing(positions)? else {
        return Ok(None);
    };
    Ok(column_position_range(&bytes[range.clone()], column)?
        .map(|col| (bytes, range.start + col.start..range.start + col.end)))
}

pub fn fts3_eval_phrase_cleanup(phrase: &mut Fts3Phrase) {
    phrase.doclist = Fts3Doclist::default();
    phrase.or_positions = None;
    phrase.doclist_token = None;
    phrase.incremental = false;
    for token in &mut phrase.tokens {
        if let Some(mut reader) = token.segments.take() {
            fts3_seg_reader_finish(&mut reader);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_expr_parse;
    use crate::fts3_seg_reader_new;
    use crate::fts3_tokenize_vtab::Fts3TokenizeModule;
    use crate::fts3_tokenizer::{
        ConfiguredTokenizer, Token, Tokenizer, TokenizerCursor, TokenizerInput, TokenizerInstance,
        TokenizerModule, TokenizerModuleRef,
    };
    use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
    use crate::fts3int::{
        Fts3Index, Fts3Step, PrepareLifetime, PrepareVtabs, SegmentBlobId, StatTable,
    };
    use core::sqliteint::{ConnectionId, Encoding, FuncDef, FunctionValue, VirtualTableId};
    use core::vdbemem::Mem;

    fn table() -> Fts3Table {
        Fts3Table {
            connection: ConnectionId(0),
            handle: VirtualTableId(0),
            database: b"main".to_vec(),
            name: b"terms".to_vec(),
            columns: vec![b"body".to_vec()],
            not_indexed: vec![false],
            tokenizer: ConfiguredTokenizer::create(fts3_simple_tokenizer_module(), &[]).unwrap(),
            content_table: None,
            language_id_column: None,
            auto_incremental_merge: 0,
            leaf_blocks_added: 0,
            content_lock_depth: 0,
            writes: 0,
            statements: [None; 40],
            seek_statement: None,
            read_expr_list: b"docid, body FROM terms_content".to_vec(),
            write_expr_list: Vec::new(),
            node_size: 4061,
            fts4: true,
            stat_table: StatTable::Present,
            has_docsize: true,
            descending_index: false,
            ignore_savepoint: false,
            page_size: 4096,
            segments_table: Vec::new(),
            open_segments_blob: None,
            savepoint: -1,
            indexes: vec![Fts3Index::new(0)],
            max_pending_data: 0,
            pending_data: 0,
            previous_docid: 0,
            previous_language_id: 0,
            previous_delete: false,
        }
    }

    fn leaf(term: &[u8], doclist: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0, term.len() as u8];
        bytes.extend_from_slice(term);
        append_varint(&mut bytes, doclist.len() as u64).unwrap();
        bytes.extend_from_slice(doclist);
        bytes
    }

    struct MatchHost {
        total: Mem<'static>,
        missing_total: bool,
        fail_total: bool,
        fail_total_reset: bool,
        stat_resets: usize,
        current_docid: Mem<'static>,
        selected: usize,
        content: [Mem<'static>; 3],
        block: Vec<u8>,
        blob_reads: usize,
        missing_content: bool,
        fail_content_step: bool,
        fail_content_reset: bool,
        content_resets: usize,
    }

    impl MatchHost {
        fn new(total: Value) -> Self {
            let mut large_doclist = vec![1, 3, 0, 3];
            large_doclist.extend(std::iter::repeat_n(2, 16_384));
            large_doclist.push(0);
            Self {
                total: Mem::from_value(total, Default::default()),
                missing_total: false,
                fail_total: false,
                fail_total_reset: false,
                stat_resets: 0,
                current_docid: Mem::default(),
                selected: 0,
                content: [
                    b"rare costly".as_slice(),
                    b"rare other",
                    b"rare other costly",
                ]
                .map(|text| {
                    Mem::from_value(
                        Value::Text {
                            bytes: text.to_vec(),
                            encoding: Encoding::Utf8,
                        },
                        Default::default(),
                    )
                }),
                block: leaf(b"costly", &large_doclist),
                blob_reads: 0,
                missing_content: false,
                fail_content_step: false,
                fail_content_reset: false,
                content_resets: 0,
            }
        }
    }

    impl Fts3SqlHost for MatchHost {
        fn prepare_from_ddl(
            &mut self,
            sql: &[u8],
            _: PrepareLifetime,
            _: PrepareVtabs,
        ) -> DbResult<StatementId> {
            if sql.windows(5).any(|s| s == b"_stat") {
                Ok(StatementId(1))
            } else {
                assert_eq!(
                    sql,
                    b"SELECT docid, body FROM terms_content WHERE rowid = ?"
                );
                Ok(StatementId(2))
            }
        }

        fn bind(&mut self, statement: StatementId, parameter: i32, value: Value) -> DbResult<()> {
            assert_eq!(parameter, 1);
            if statement == StatementId(1) {
                assert_eq!(value, Value::Integer(0));
            } else {
                let Value::Integer(docid) = value else {
                    panic!("expected content docid")
                };
                self.selected = match docid {
                    1 => 0,
                    2 => 1,
                    4 => 2,
                    _ => panic!("unexpected content row"),
                };
                self.current_docid.set_int64(docid);
            }
            Ok(())
        }

        fn step(&mut self, statement: StatementId) -> DbResult<Fts3Step> {
            if statement == StatementId(2) && self.fail_content_step {
                Err(DbError::new(ResultCode::IOERR, "content step failed"))
            } else if (statement == StatementId(1) && self.missing_total)
                || (statement == StatementId(2) && self.missing_content)
            {
                Ok(Fts3Step::Done)
            } else {
                Ok(Fts3Step::Row)
            }
        }

        fn column(&self, statement: StatementId, column: i32) -> DbResult<FunctionValue<'_>> {
            assert!(statement != StatementId(2) || !self.missing_content);
            match (statement.0, column) {
                (1, 0) if self.fail_total => Err(DbError::new(
                    ResultCode::IOERR,
                    "doctotal column read failed",
                )),
                (1, 0) => Ok(self.total.callback_value()),
                (2, 0) => Ok(self.current_docid.callback_value()),
                (2, 1) => Ok(self.content[self.selected].callback_value()),
                _ => panic!("unexpected column request"),
            }
        }

        fn reset(&mut self, statement: StatementId) -> DbResult<()> {
            if statement == StatementId(1) {
                self.stat_resets += 1;
                if self.fail_total_reset {
                    return Err(DbError::new(ResultCode::BUSY, "doctotal reset failed"));
                }
            } else {
                self.content_resets += 1;
                if self.fail_content_reset {
                    return Err(DbError::new(ResultCode::BUSY, "content reset failed"));
                }
            }
            Ok(())
        }

        fn finalize(&mut self, _: StatementId) -> DbResult<()> {
            Ok(())
        }

        fn last_insert_rowid(&self) -> i64 {
            0
        }

        fn open_read_blob(
            &mut self,
            _: &[u8],
            _: &[u8],
            column: &[u8],
            rowid: i64,
        ) -> DbResult<SegmentBlobId> {
            assert_eq!((column, rowid), (b"block".as_slice(), 1));
            Ok(SegmentBlobId(1))
        }

        fn reopen_blob(&mut self, _: SegmentBlobId, rowid: i64) -> DbResult<()> {
            assert_eq!(rowid, 1);
            Ok(())
        }

        fn blob_len(&self, _: SegmentBlobId) -> DbResult<usize> {
            Ok(self.block.len())
        }

        fn read_blob(
            &mut self,
            _: SegmentBlobId,
            offset: usize,
            output: &mut [u8],
        ) -> DbResult<()> {
            self.blob_reads += 1;
            output.copy_from_slice(&self.block[offset..offset + output.len()]);
            Ok(())
        }

        fn close_read_blob(&mut self, _: SegmentBlobId) {}
    }

    fn open_readers(
        _: &mut dyn Fts3SqlHost,
        _: &mut Fts3Table,
        request: Fts3SegReaderRequest<'_>,
        result: &mut Fts3MultiSegReader,
    ) -> DbResult<()> {
        let Fts3SegReaderRequest {
            language_id,
            index,
            level,
            term,
            prefix,
            scan,
        } = request;
        assert_eq!(
            (language_id, index, level, prefix, scan),
            (0, 0, FTS3_SEGCURSOR_ALL, false, false)
        );
        let reader = match term {
            Some(b"rare") => fts3_seg_reader_new(
                1,
                true,
                0,
                0,
                0,
                &leaf(b"rare", &[1, 2, 0, 1, 2, 0, 2, 2, 0]),
            )?,
            Some(b"costly") => fts3_seg_reader_new(1, true, 1, 1, 1, &[1, 1])?,
            _ => panic!("unexpected MATCH term"),
        };
        result.segments.push(reader);
        Ok(())
    }

    fn match_cursor(table: &Fts3Table) -> Fts3Cursor {
        let mut cursor = Fts3Cursor::new(table.handle);
        cursor.expression = fts3_expr_parse(
            &table.tokenizer,
            0,
            &table.columns,
            true,
            1,
            b"\"rare costly\"",
        )
        .unwrap();
        cursor.min_docid = i64::MIN;
        cursor.max_docid = i64::MAX;
        cursor.require_seek = true;
        cursor
    }

    #[test]
    fn match_planner_defers_the_high_overflow_token_and_checks_content() {
        let mut table = table();
        let mut cursor = match_cursor(&table);
        let mut host = MatchHost::new(Value::Blob(vec![3, 32]));
        fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers).unwrap();
        let tree = cursor.expression.as_ref().unwrap();
        let phrase = tree.nodes[tree.root.0].phrase.as_ref().unwrap();
        assert_eq!(
            (phrase.tokens[0].deferred, phrase.tokens[1].deferred),
            (None, Some(0))
        );
        assert_eq!(host.stat_resets, 1);
        fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
        assert_eq!((cursor.eof, cursor.previous_id), (false, 1));
        let root = cursor.expression.as_ref().unwrap().root;
        assert_eq!(
            fts3_eval_phrase_poslist(&mut host, &mut table, &mut cursor, root, 0).unwrap(),
            Some([3, 0].as_slice())
        );
        fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
        assert!(cursor.eof);
        assert_eq!(host.blob_reads, 0);
    }

    #[test]
    fn evaluator_ignores_content_reset_status_when_advancing_and_gathering() {
        let mut table = table();
        let mut host = MatchHost::new(Value::Blob(vec![3, 32]));
        let mut cursor = match_cursor(&table);
        fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers).unwrap();
        fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
        assert_eq!(cursor.previous_id, 1);
        host.fail_content_reset = true;
        let root = cursor.expression.as_ref().unwrap().root;
        let mut stats = [0; 3];
        fts3_eval_phrase_stats(&mut host, &mut table, &mut cursor, root, &mut stats).unwrap();
        assert_eq!(host.content_resets, 1);
        assert_eq!(cursor.previous_id, 1);
        let mut cursor = match_cursor(&table);
        fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers).unwrap();
        fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
        assert_eq!(cursor.previous_id, 1);
        fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
        assert!(cursor.eof);
        assert!(host.content_resets > 1);
    }

    #[test]
    fn doclist_navigation_skips_the_entire_position_continuation_run() {
        let mut doclist = vec![3];
        doclist.extend([0x80; 10]);
        doclist.extend([0, 2, 0, 4, 2, 0]);
        type Navigate = fn(bool, &[u8], &mut Option<usize>, &mut i64) -> DbResult<Option<usize>>;
        for descending in [false, true] {
            let last = if descending { -1 } else { 7 };
            for (navigate, expected) in [
                (fts3_doclist_next as Navigate, [(3, 13), (last, 2)]),
                (fts3_doclist_prev as Navigate, [(last, 2), (3, 13)]),
            ] {
                let mut offset = None;
                let mut docid = 0;
                for (id, len) in expected {
                    assert_eq!(
                        navigate(descending, &doclist, &mut offset, &mut docid).unwrap(),
                        Some(len)
                    );
                    assert_eq!(docid, id);
                }
                assert_eq!(
                    navigate(descending, &doclist, &mut offset, &mut docid).unwrap(),
                    None
                );
            }
        }
    }

    #[derive(Clone)]
    struct NullTokenizer(Arc<std::sync::Mutex<Vec<&'static str>>>, bool);

    impl TokenizerModule for NullTokenizer {
        fn create(&self, _: &[&[u8]]) -> DbResult<TokenizerInstance> {
            Ok(Box::new(self.clone()))
        }
    }

    impl Tokenizer for NullTokenizer {
        fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
            assert_eq!(input.bytes(), None);
            assert_eq!(input.legacy_len(), -1);
            let mut calls = self.0.lock().unwrap();
            let first = calls.is_empty();
            calls.push("open");
            if self.1 && !first {
                return Err(DbError::new(ResultCode::ABORT, "NULL tokenizer failed"));
            }
            Ok(Box::new(NullTokens(self.0.clone(), !first)))
        }
    }

    struct NullTokens(Arc<std::sync::Mutex<Vec<&'static str>>>, bool);

    impl TokenizerCursor for NullTokens {
        fn next(&mut self) -> DbResult<Option<Token<'_>>> {
            Ok((!std::mem::replace(&mut self.1, true)).then_some(Token {
                text: b"token",
                start: 0,
                end: 0,
                position: 0,
            }))
        }
    }

    impl Drop for NullTokens {
        fn drop(&mut self) {
            self.0.lock().unwrap().push("close");
        }
    }

    #[test]
    fn deferred_matching_tokenizes_nulls_after_a_successful_empty_seek() {
        for (step_error, tokenizer_error) in [(false, false), (false, true), (true, false)] {
            let mut table = table();
            table
                .columns
                .extend([b"excluded".to_vec(), b"last".to_vec()]);
            table.not_indexed.extend([true, false]);
            table.writes = 1;
            let mut cursor = match_cursor(&table);
            cursor.expression =
                fts3_expr_parse(&table.tokenizer, 0, &table.columns, true, 3, b"token").unwrap();
            let root = cursor.expression.as_ref().unwrap().root;
            fts3_defer_token(&mut cursor, root, 0, 3).unwrap();
            cursor.expression.as_mut().unwrap().nodes[root.0].entirely_deferred = true;
            cursor.previous_id = 1;
            let calls = Arc::new(std::sync::Mutex::new(Vec::new()));
            table.tokenizer = ConfiguredTokenizer::create(
                Arc::new(NullTokenizer(calls.clone(), tokenizer_error)),
                &[],
            )
            .unwrap();
            let mut host = MatchHost::new(Value::Null);
            host.missing_content = true;
            host.fail_content_step = step_error;
            let result = fts3_eval_test_deferred(&mut host, &mut table, &mut cursor);
            if step_error {
                assert_eq!(result.unwrap_err().code, ResultCode::IOERR);
                assert!(calls.lock().unwrap().is_empty());
            } else if tokenizer_error {
                assert_eq!(result.unwrap_err().code, ResultCode::ABORT);
                assert_eq!(*calls.lock().unwrap(), ["open", "close", "open"]);
            } else {
                assert!(!result.unwrap());
                assert_eq!(*calls.lock().unwrap(), ["open", "close", "open", "close"]);
            }
            assert_eq!(fts3_deferred_token_list(&cursor.deferred[0]).unwrap(), None);
        }
    }

    #[test]
    fn near_trims_poslists_in_both_incremental_and_reverse_scans() {
        for descending in [false, true] {
            let mut table = table();
            table.fts4 = false;
            let mut cursor = match_cursor(&table);
            cursor.expression = fts3_expr_parse(
                &table.tokenizer,
                0,
                &table.columns,
                false,
                1,
                b"rare NEAR/0 costly",
            )
            .unwrap();
            cursor.descending = descending;
            let mut host = MatchHost::new(Value::Null);
            host.block = leaf(b"costly", &[1, 3, 5, 0, 1, 7, 0, 1, 2, 0, 1, 4, 0]);
            fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers).unwrap();
            let tree = cursor.expression.as_ref().unwrap();
            let right = tree.nodes[tree.root.0].right.unwrap();
            assert_ne!(
                tree.nodes[right.0].phrase.as_ref().unwrap().incremental,
                descending
            );
            fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
            assert_eq!((cursor.eof, cursor.previous_id), (false, 1));
            assert_eq!(
                fts3_eval_phrase_poslist(&mut host, &mut table, &mut cursor, right, 0).unwrap(),
                Some([3, 0].as_slice()),
            );
            fts3_eval_next(&mut host, &mut table, &mut cursor).unwrap();
            assert!(cursor.eof);
        }
    }

    #[test]
    fn doctotal_requires_blob_and_decodes_bounded_counts() {
        let mut valid_table = table();
        let mut cursor = match_cursor(&valid_table);
        let mut host = MatchHost::new(Value::Blob(vec![1, 0x81]));
        fts3_eval_start(&mut host, &mut valid_table, &mut cursor, open_readers).unwrap();
        assert_eq!(
            (
                cursor.document_count,
                cursor.average_row_pages,
                host.stat_resets
            ),
            (1, 1, 1)
        );

        for total in [
            Value::Text {
                bytes: vec![1, 2],
                encoding: Encoding::Utf8,
            },
            Value::Integer(12),
            Value::Null,
            Value::Blob(vec![]),
            Value::Blob(vec![0, 2]),
            Value::Blob(vec![1, 0x80]),
            Value::Blob(vec![1]),
        ] {
            let mut table = table();
            let mut cursor = match_cursor(&table);
            let mut host = MatchHost::new(total);
            assert_eq!(
                fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers)
                    .unwrap_err()
                    .code,
                FTS_CORRUPT_VTAB
            );
            assert_eq!(host.stat_resets, 1);
        }
    }

    #[test]
    fn doctotal_missing_or_wrong_type_propagates_reset_error() {
        for (missing, fail_reset, expected) in [
            (true, false, FTS_CORRUPT_VTAB),
            (true, true, ResultCode::BUSY),
            (false, true, ResultCode::BUSY),
        ] {
            let mut table = table();
            let mut cursor = match_cursor(&table);
            let mut host = MatchHost::new(Value::Integer(12));
            host.missing_total = missing;
            host.fail_total = missing;
            host.fail_total_reset = fail_reset;
            assert_eq!(
                fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers)
                    .unwrap_err()
                    .code,
                expected
            );
            assert_eq!(host.stat_resets, 1);
        }
    }

    #[test]
    fn doctotal_statement_is_reset_and_first_error_wins() {
        let mut table = table();
        let mut cursor = match_cursor(&table);
        let mut host = MatchHost::new(Value::Blob(vec![1, 2]));
        host.fail_total = true;
        host.fail_total_reset = true;
        assert_eq!(
            fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers)
                .unwrap_err()
                .code,
            ResultCode::IOERR
        );
        assert_eq!(host.stat_resets, 1);
        host.fail_total = false;
        cursor = match_cursor(&table);
        assert_eq!(
            fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        assert_eq!(host.stat_resets, 2);
        host.total = Mem::from_value(Value::Blob(vec![1, 0x80]), Default::default());
        cursor = match_cursor(&table);
        assert_eq!(
            fts3_eval_start(&mut host, &mut table, &mut cursor, open_readers)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        assert_eq!(host.stat_resets, 3);
    }

    #[test]
    fn doclist_iteration_handles_signed_extremes_and_near_padding() {
        let desc = true;
        let mut bytes = Vec::new();
        let mut previous = 0;
        append_doc(&mut bytes, &mut previous, i64::MAX, desc, &[0x82, 0x01, 0]).unwrap();
        bytes.extend([0, 0]);
        append_doc(&mut bytes, &mut previous, 0, desc, &[2, 0]).unwrap();
        append_doc(&mut bytes, &mut previous, i64::MIN, desc, &[3, 0]).unwrap();
        for (step, want) in [
            (
                fts3_doclist_next as peer_signatures::DoclistPrev,
                [i64::MAX, 0, i64::MIN],
            ),
            (
                fts3_doclist_prev as peer_signatures::DoclistPrev,
                [i64::MIN, 0, i64::MAX],
            ),
        ] {
            let (mut offset, mut docid) = (None, 0);
            for expected in want {
                assert!(step(desc, &bytes, &mut offset, &mut docid)
                    .unwrap()
                    .is_some());
                assert_eq!(docid, expected);
            }
            assert_eq!(step(desc, &bytes, &mut offset, &mut docid).unwrap(), None);
        }
    }

    #[derive(Default)]
    struct Registry(Option<Fts3SharedRegistry>);

    impl Fts3Registry for Registry {
        fn register_scalar(&mut self, _: FuncDef) -> DbResult<()> {
            Ok(())
        }
        fn register_tokenize_module(&mut self, _: Fts3TokenizeModule) -> DbResult<()> {
            Ok(())
        }
    }

    impl Fts3AuxRegistry for Registry {
        fn register_aux_module(&mut self, wrapper: Fts3SharedRegistry) -> DbResult<()> {
            self.0 = Some(wrapper);
            Ok(())
        }
    }

    impl Fts3ModuleRegistry for Registry {
        fn overload_function(&mut self, _: &[u8], _: i16) -> DbResult<()> {
            Ok(())
        }
        fn register_fts_module(&mut self, _: &[u8], _: Fts3SharedRegistry) -> DbResult<()> {
            Ok(())
        }
        fn unregister_module(&mut self, _: &[u8]) {}
        fn unregister_scalar(&mut self, _: &[u8], _: i16) {}
    }

    struct TokenHost;

    impl TokenizerSqlHost for TokenHost {
        fn tokenizer_enabled(&self) -> bool {
            false
        }
        fn pointer_blob_size(&self) -> usize {
            size_of::<usize>()
        }
        fn decode_pointer_blob(&self, _: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
            unreachable!()
        }
        fn encode_pointer_blob(&self, _: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
            unreachable!()
        }
    }

    #[test]
    fn unicode_module_identity_is_shared_across_independent_registrations() {
        let mut first = Registry::default();
        let mut second = Registry::default();
        fts3_init(&mut first, Arc::new(TokenHost)).unwrap();
        fts3_init(&mut second, Arc::new(TokenHost)).unwrap();
        let first = first.0.unwrap();
        let second = second.0.unwrap();
        let first = first.read().unwrap();
        let second = second.read().unwrap();
        assert!(!Arc::ptr_eq(&first.tokenizers, &second.tokenizers));
        let one = first.tokenizers.query(b"unicode61").unwrap();
        let two = second.tokenizers.query(b"unicode61").unwrap();
        assert!(Arc::ptr_eq(&one, &two));
    }
}
