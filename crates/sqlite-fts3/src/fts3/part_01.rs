//! FTS3/4 virtual-table callbacks and segment/doclist formats.

use crate::fts3_eval::{eval_start_with_term_reader, fts3_eval_next, new_reader};
use crate::fts3_expr::fts3_expr_parse;
use crate::fts3_snippet::{result_code_error, set_result_error_code};
use crate::fts3_tokenizer::{
    c_string, copy_bytes, fts3_init_tokenizer, fts3_is_id_char, fts3_next_token, Fts3Registry,
};
use crate::fts3_write as write;
use crate::fts3int::*;
use core::printf::{sqlite3_mprintf, FormattedString, PrintfArg};
use core::sqliteint::{
    ConflictAction, ConnectionId, DbError, DbResult, Encoding, FuncDef, FuncDestructor,
    FunctionContext, FunctionImplementation, FunctionStep, FunctionValue, IntegerParse, ResultCode,
    StatementId, Value, VirtualTableId,
};
use std::cmp::Ordering;
use std::sync::Arc;

pub use crate::fts3_eval::{
    fts3_doclist_prev, fts3_eval_phrase_cleanup, fts3_eval_phrase_poslist, fts3_eval_phrase_stats,
    fts3_eval_test_deferred, fts3_msr_cancel,
};

const FTS3_MAX_BTREE_HEIGHT: i32 = 48;
const POSITION_LIST_END: i64 = i64::MAX;

fn corrupt(message: &'static str) -> DbError {
    DbError::new(FTS_CORRUPT_VTAB, message)
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

pub fn fts3_varint_len(value: u64) -> usize {
    (64 - value.leading_zeros()).div_ceil(7).max(1) as usize
}

pub fn fts3_put_varint(output: &mut [u8], value: i64) -> DbResult<usize> {
    let mut value = value as u64;
    let size = fts3_varint_len(value);
    let bytes = output
        .get_mut(..size)
        .ok_or_else(|| misuse("FTS3 varint output is too short"))?;
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = (value as u8 & 0x7f) | if index + 1 == size { 0 } else { 0x80 };
        value >>= 7;
    }
    Ok(size)
}

fn decode_varint(
    bytes: &[u8],
    max: usize,
    last_mask: u8,
    zero_pad: bool,
) -> DbResult<(u64, usize)> {
    let mut value = 0;
    for i in 0..max {
        let byte = match bytes.get(i) {
            Some(&byte) => byte,
            None if zero_pad => return Ok((value, i + 1)),
            None => return Err(corrupt("truncated FTS3 varint")),
        };
        let last = i + 1 == max;
        value |= u64::from(byte & if last { last_mask } else { 0x7f }) << (7 * i);
        if byte < 0x80 || last {
            return Ok((value, i + 1));
        }
    }
    unreachable!("FTS3 formats have at least one varint byte")
}

pub fn fts3_get_varint_u(bytes: &[u8]) -> DbResult<(u64, usize)> {
    decode_varint(bytes, FTS3_VARINT_MAX, 1, false)
}

pub fn fts3_get_varint(bytes: &[u8]) -> DbResult<(i64, usize)> {
    let (value, used) = fts3_get_varint_u(bytes)?;
    Ok((value as i64, used))
}

pub fn fts3_get_varint_bounded(bytes: &[u8]) -> (i64, usize) {
    // The C bounded decoder consumes one virtual zero byte at the boundary.
    let (value, used) = decode_varint(bytes, FTS3_VARINT_MAX, 1, true)
        .expect("zero-padded FTS3 decoding cannot fail");
    (value as i64, used)
}

pub fn fts3_get_varint32(bytes: &[u8]) -> DbResult<(i32, usize)> {
    let (value, used) = decode_varint(bytes, 5, 7, false)?;
    Ok((value as i32, used))
}

fn take_varint(input: &mut &[u8]) -> DbResult<i64> {
    let (value, used) = fts3_get_varint(input)?;
    *input = &input[used..];
    Ok(value)
}

fn take_varint32(input: &mut &[u8]) -> DbResult<i32> {
    let (value, used) = fts3_get_varint32(input)?;
    *input = &input[used..];
    Ok(value)
}

fn append_bytes(out: &mut Vec<u8>, bytes: &[u8]) -> DbResult<()> {
    out.try_reserve(bytes.len())?;
    out.extend_from_slice(bytes);
    Ok(())
}

fn append_varint(out: &mut Vec<u8>, value: i64) -> DbResult<()> {
    let mut bytes = [0; FTS3_VARINT_MAX];
    let size = fts3_put_varint(&mut bytes, value)?;
    append_bytes(out, &bytes[..size])
}

pub fn fts3_dequote(bytes: &mut Vec<u8>) {
    let quote = match bytes.first() {
        Some(b'[') => b']',
        Some(&quote @ (b'\'' | b'"' | b'`')) => quote,
        _ => return,
    };
    let (mut read, mut write) = (1, 0);
    while let Some(&byte) = bytes.get(read).filter(|&&b| b != 0) {
        read += 1;
        if byte == quote {
            if bytes.get(read) != Some(&quote) {
                break;
            }
            read += 1;
        }
        bytes[write] = byte;
        write += 1;
    }
    bytes.truncate(write);
}

pub fn fts3_read_int(bytes: &[u8]) -> Option<(i32, usize)> {
    let mut value = 0i32;
    let mut used = 0;
    for &byte in bytes.iter().take_while(|byte| byte.is_ascii_digit()) {
        value = value.checked_mul(10)?.checked_add(i32::from(byte - b'0'))?;
        used += 1;
    }
    Some((value, used))
}

fn gobble_int(input: &mut &[u8]) -> DbResult<Option<usize>> {
    let Some((value, used)) = fts3_read_int(input) else {
        return Ok(None);
    };
    if used == 0 {
        return Err(DbError::new(
            ResultCode::ERROR,
            "invalid FTS4 prefix length",
        ));
    }
    *input = &input[used..];
    Ok(Some(if value > 10_000_000 {
        0
    } else {
        value as usize
    }))
}

fn prefix_parameter(parameter: &[u8]) -> DbResult<Vec<Fts3Index>> {
    let mut indexes = Vec::new();
    let mut rest = c_string(parameter);
    let count = usize::from(!rest.is_empty()) + rest.iter().filter(|&&b| b == b',').count();
    indexes.try_reserve_exact(count + 1)?;
    indexes.push(Fts3Index::new(0));
    for _ in 0..count {
        let Some(prefix) = gobble_int(&mut rest)? else {
            // SQLite discards the remaining slots without advancing past an overflow.
            break;
        };
        if prefix != 0 {
            indexes.push(Fts3Index::new(prefix));
        }
        rest = rest.get(1..).unwrap_or_default();
    }
    Ok(indexes)
}

fn get_delta_varint(input: &mut &[u8], previous: i64) -> DbResult<i64> {
    Ok(previous.wrapping_add(take_varint(input)?))
}

pub fn fts3_get_reverse_varint(bytes: &[u8], offset: &mut usize) -> DbResult<i64> {
    let end = *offset;
    if end == 0 || end > bytes.len() || bytes[end - 1] >= 0x80 {
        return Err(corrupt("invalid FTS3 reverse varint boundary"));
    }
    let mut start = end - 1;
    while start > 0 && bytes[start - 1] >= 0x80 {
        start -= 1;
    }
    let (value, used) = fts3_get_varint(&bytes[start..end])?;
    if start + used != end {
        return Err(corrupt("invalid FTS3 reverse varint length"));
    }
    *offset = start;
    Ok(value)
}

pub fn fts3_reverse_poslist(bytes: &[u8], end: usize) -> DbResult<usize> {
    if end < 2 || end > bytes.len() || bytes[end - 1] != POS_END {
        return Err(corrupt("invalid FTS3 reverse position-list boundary"));
    }
    let mut index = end - 2;
    let mut byte = 0;
    while index > 0 {
        byte = bytes[index];
        index -= 1;
        if byte != POS_END {
            break;
        }
    }
    while index > 0 && (bytes[index] >= 0x80 || byte != POS_END) {
        byte = bytes[index];
        index -= 1;
    }
    if index > 0 || (byte == POS_END && end > 2) {
        index += 2;
    }
    let (_, used) = fts3_get_varint(&bytes[index..end])?;
    Ok(index + used)
}

fn put_delta_varint(out: &mut Vec<u8>, previous: &mut i64, value: i64) -> DbResult<()> {
    let delta = value.wrapping_sub(*previous);
    if delta >= 0 {
        append_varint(out, delta)?;
        *previous = value;
    }
    Ok(())
}

fn columnlist_copy<'a>(input: &mut &'a [u8]) -> DbResult<&'a [u8]> {
    let start = *input;
    let mut continuation = false;
    for (index, &byte) in start.iter().enumerate() {
        if !continuation && byte <= POS_COLUMN {
            *input = &start[index..];
            return Ok(&start[..index]);
        }
        continuation = byte >= 0x80;
    }
    if continuation {
        return Err(corrupt("truncated FTS3 column position"));
    }
    *input = &[];
    Ok(start)
}

fn poslist_copy<'a>(input: &mut &'a [u8]) -> DbResult<&'a [u8]> {
    let start = *input;
    let mut continuation = false;
    for (index, &byte) in start.iter().enumerate() {
        if !continuation && byte == POS_END {
            let (list, next) = start.split_at(index + 1);
            *input = next;
            return Ok(list);
        }
        continuation = byte >= 0x80;
    }
    Err(corrupt("unterminated FTS3 position list"))
}

fn read_next_pos(input: &mut &[u8], previous: i64) -> DbResult<i64> {
    if input.is_empty() {
        return Ok(POSITION_LIST_END);
    }
    let value = previous
        .wrapping_add(i64::from(take_varint32(input)?))
        .wrapping_sub(2);
    if value <= previous {
        return Err(corrupt("non-increasing FTS3 position list"));
    }
    Ok(value)
}

fn put_col_number(out: &mut Vec<u8>, column: i32) -> DbResult<()> {
    if column != 0 {
        append_bytes(out, &[POS_COLUMN])?;
        append_varint(out, i64::from(column))?;
    }
    Ok(())
}

fn next_column<'a>(input: &mut &'a [u8], previous: i32) -> DbResult<Option<(i32, &'a [u8])>> {
    let column = match input.split_first() {
        Some((&POS_END, tail)) => {
            *input = tail;
            return Ok(None);
        }
        Some((&POS_COLUMN, tail)) => {
            *input = tail;
            let column = take_varint32(input)?;
            if column <= previous.max(0) || column == i32::MAX {
                return Err(corrupt("non-increasing FTS3 column list"));
            }
            column
        }
        Some(_) if previous < 0 => 0,
        _ => return Err(corrupt("unterminated FTS3 column list")),
    };
    Ok(Some((column, columnlist_copy(input)?)))
}

fn poslist_merge(left: &[u8], right: &[u8], out: &mut Vec<u8>) -> DbResult<()> {
    let (mut left, mut right) = (left, right);
    let (mut a, mut b) = (next_column(&mut left, -1)?, next_column(&mut right, -1)?);
    while a.is_some() || b.is_some() {
        match (a, b) {
            (Some((col, mut x)), Some((other, mut y))) if col == other => {
                put_col_number(out, col)?;
                let (mut p, mut q) = (take_varint(&mut x)?, take_varint(&mut y)?);
                if p < 2 || q < 2 || p == POSITION_LIST_END || q == POSITION_LIST_END {
                    return Err(corrupt("invalid FTS3 starting position"));
                }
                let mut previous = 0;
                while p != POSITION_LIST_END || q != POSITION_LIST_END {
                    let position = p.min(q);
                    put_delta_varint(out, &mut previous, position)?;
                    previous -= 2;
                    if p == position {
                        p = read_next_pos(&mut x, p)?;
                    }
                    if q == position {
                        q = read_next_pos(&mut y, q)?;
                    }
                }
                a = next_column(&mut left, col)?;
                b = next_column(&mut right, col)?;
            }
            (Some((col, positions)), other) if other.is_none_or(|(c, _)| col < c) => {
                put_col_number(out, col)?;
                append_bytes(out, positions)?;
                a = next_column(&mut left, col)?;
            }
            (_, Some((col, positions))) => {
                put_col_number(out, col)?;
                append_bytes(out, positions)?;
                b = next_column(&mut right, col)?;
            }
            (None, None) => break,
            (Some(_), None) => unreachable!("left column sorts before end-of-list"),
        }
    }
    append_bytes(out, &[POS_END])
}

fn phrase_pos(input: &mut &[u8], previous: i64) -> DbResult<Option<i64>> {
    if input.is_empty() {
        return Ok(None);
    }
    let position = get_delta_varint(input, previous)?;
    Ok((2..=i64::from(i32::MAX) + 2)
        .contains(&position)
        .then(|| position - 2))
}

fn poslist_phrase_merge(
    mut left: &[u8],
    mut right: &[u8],
    distance: i32,
    save_left: bool,
    exact: bool,
    out: &mut Vec<u8>,
) -> DbResult<bool> {
    let start = out.len();
    let (mut a, mut b) = (next_column(&mut left, -1)?, next_column(&mut right, -1)?);
    let distance = i64::from(distance);
    while let (Some((col, mut x)), Some((other, mut y))) = (a, b) {
        match col.cmp(&other) {
            Ordering::Less => a = next_column(&mut left, col)?,
            Ordering::Greater => b = next_column(&mut right, other)?,
            Ordering::Equal => {
                let mut p = phrase_pos(&mut x, 0)?;
                let mut q = phrase_pos(&mut y, 0)?;
                let column_start = out.len();
                put_col_number(out, col)?;
                // An invalid first position ends the merge without rewinding the
                // column header. Later invalid positions only end this column.
                if p.is_none() || q.is_none() {
                    break;
                }
                let (mut emitted, mut previous) = (false, 0);
                while let (Some(l), Some(r)) = (p, q) {
                    if r == l + distance || (!exact && r > l && r <= l + distance) {
                        emitted = true;
                        put_delta_varint(out, &mut previous, if save_left { l } else { r } + 2)?;
                        previous -= 2;
                    }
                    if (!save_left && r <= l + distance) || r <= l {
                        q = phrase_pos(&mut y, r)?;
                    } else {
                        p = phrase_pos(&mut x, l)?;
                    }
                }
                if !emitted {
                    out.truncate(column_start);
                }
                a = next_column(&mut left, col)?;
                b = next_column(&mut right, other)?;
            }
        }
    }
    let matched = start != out.len();
    if matched {
        append_bytes(out, &[POS_END])?;
    }
    Ok(matched)
}

pub(super) fn phrase_positions(left: &[u8], right: &[u8], distance: usize) -> DbResult<Vec<u8>> {
    let distance =
        i32::try_from(distance).map_err(|_| corrupt("FTS3 phrase distance out of range"))?;
    let mut out = Vec::new();
    poslist_phrase_merge(left, right, distance, false, true, &mut out)?;
    Ok(out)
}

pub fn fts3_poslist_near_merge(
    left: &[u8],
    right: &[u8],
    right_distance: i32,
    left_distance: i32,
) -> DbResult<Vec<u8>> {
    let (mut forward, mut reverse) = (Vec::new(), Vec::new());
    poslist_phrase_merge(left, right, right_distance, false, false, &mut forward)?;
    poslist_phrase_merge(right, left, left_distance, true, false, &mut reverse)?;
    if forward.is_empty() {
        return Ok(reverse);
    }
    if reverse.is_empty() {
        return Ok(forward);
    }
    let mut out = Vec::new();
    poslist_merge(&forward, &reverse, &mut out)?;
    Ok(out)
}

struct Doclist<'a> {
    remaining: &'a [u8],
    previous: Option<i64>,
    descending: bool,
}

impl<'a> Doclist<'a> {
    fn new(remaining: &'a [u8], descending: bool) -> Self {
        Self {
            remaining,
            previous: None,
            descending,
        }
    }

    fn next(&mut self) -> DbResult<Option<(i64, &'a [u8])>> {
        if self.remaining.is_empty() {
            return Ok(None);
        }
        let delta = take_varint(&mut self.remaining)?;
        let id = match self.previous {
            Some(prev) if self.descending => prev.wrapping_sub(delta),
            Some(prev) => prev.wrapping_add(delta),
            None => delta,
        };
        self.previous = Some(id);
        Ok(Some((id, poslist_copy(&mut self.remaining)?)))
    }
}

fn put_docid(out: &mut Vec<u8>, previous: &mut Option<i64>, id: i64, desc: bool) -> DbResult<()> {
    let delta = match *previous {
        Some(prev) if desc => prev.wrapping_sub(id),
        Some(prev) => id.wrapping_sub(prev),
        None => id,
    };
    append_varint(out, delta)?;
    *previous = Some(id);
    Ok(())
}

fn docid_cmp(desc: bool, a: i64, b: i64) -> Ordering {
    if desc {
        b.cmp(&a)
    } else {
        a.cmp(&b)
    }
}

fn doclist_or_merge(desc: bool, left: &[u8], right: &[u8]) -> DbResult<Vec<u8>> {
    let mut out = Vec::new();
    let (mut left, mut right) = (Doclist::new(left, desc), Doclist::new(right, desc));
    let (mut a, mut b, mut previous) = (left.next()?, right.next()?, None);
    loop {
        match (a, b) {
            (Some((id, x)), Some((other, y))) if id == other => {
                put_docid(&mut out, &mut previous, id, desc)?;
                poslist_merge(x, y, &mut out)?;
                a = left.next()?;
                b = right.next()?;
            }
            (Some((id, x)), other)
                if other.is_none_or(|(other, _)| docid_cmp(desc, id, other).is_lt()) =>
            {
                put_docid(&mut out, &mut previous, id, desc)?;
                append_bytes(&mut out, x)?;
                a = left.next()?;
            }
            (_, Some((id, y))) => {
                put_docid(&mut out, &mut previous, id, desc)?;
                append_bytes(&mut out, y)?;
                b = right.next()?;
            }
            (None, None) => return Ok(out),
            (Some(_), None) => unreachable!("left docid sorts before end-of-list"),
        }
    }
}

pub fn fts3_doclist_phrase_merge(
    desc: bool,
    distance: i32,
    left: &[u8],
    right: &mut Vec<u8>,
) -> DbResult<()> {
    let (mut a, mut b) = (Doclist::new(left, desc), Doclist::new(right, desc));
    let (mut x, mut y, mut previous) = (a.next()?, b.next()?, None);
    let mut positions = Vec::new();
    let mut out = Vec::new();
    while let (Some((id, l)), Some((other, r))) = (x, y) {
        match docid_cmp(desc, id, other) {
            Ordering::Less => x = a.next()?,
            Ordering::Greater => y = b.next()?,
            Ordering::Equal => {
                positions.clear();
                if poslist_phrase_merge(l, r, distance, false, true, &mut positions)? {
                    put_docid(&mut out, &mut previous, id, desc)?;
                    append_bytes(&mut out, &positions)?;
                }
                x = a.next()?;
                y = b.next()?;
            }
        }
    }
    *right = out;
    Ok(())
}

pub fn fts3_doclist_count_docids(bytes: &[u8]) -> DbResult<usize> {
    let mut list = Doclist::new(bytes, false);
    let mut count = 0;
    while list.next()?.is_some() {
        count += 1;
    }
    Ok(count)
}

pub fn fts3_first_filter(delta: i64, mut positions: &[u8], output: &mut [u8]) -> DbResult<usize> {
    fn write_tail(out: &mut &mut [u8], bytes: &[u8]) -> DbResult<()> {
        let (part, rest) = std::mem::take(out)
            .split_at_mut_checked(bytes.len())
            .ok_or_else(|| misuse("FTS3 first-filter output is too short"))?;
        part.copy_from_slice(bytes);
        *out = rest;
        Ok(())
    }

    let capacity = output.len();
    let mut out = output;
    let mut column = None;
    while !positions.is_empty() && positions[0] != POS_END {
        if positions[0] == POS_COLUMN {
            positions = &positions[1..];
            column = Some(take_varint(&mut positions)?);
        }
        let list = columnlist_copy(&mut positions)?;
        if list.first() == Some(&2) {
            let mut varint = [0; FTS3_VARINT_MAX];
            if capacity == out.len() {
                let used = fts3_put_varint(&mut varint, delta)?;
                write_tail(&mut out, &varint[..used])?;
            }
            if let Some(column) = column {
                write_tail(&mut out, &[POS_COLUMN])?;
                let used = fts3_put_varint(&mut varint, column)?;
                write_tail(&mut out, &varint[..used])?;
            }
            write_tail(&mut out, &[2])?;
        }
    }
    if capacity != out.len() {
        write_tail(&mut out, &[POS_END])?;
    }
    Ok(capacity - out.len())
}

#[derive(Default)]
struct TermSelect {
    levels: [Option<Vec<u8>>; 16],
}

impl TermSelect {
    fn merge(&mut self, desc: bool, doclist: &[u8]) -> DbResult<()> {
        if self.levels[0].is_none() {
            self.levels[0] = Some(copy_bytes(doclist)?);
            return Ok(());
        }
        let mut carry = None;
        for level in &mut self.levels {
            if let Some(current) = level.take() {
                carry = Some(doclist_or_merge(
                    desc,
                    carry.as_deref().unwrap_or(doclist),
                    &current,
                )?);
            } else {
                *level = carry;
                return Ok(());
            }
        }
        self.levels[15] = carry;
        Ok(())
    }

    fn finish(self, desc: bool) -> DbResult<Vec<u8>> {
        let mut out: Option<Vec<u8>> = None;
        for level in self.levels.into_iter().flatten() {
            out = Some(match out {
                None => level,
                Some(previous) => doclist_or_merge(desc, &level, &previous)?,
            });
        }
        Ok(out.unwrap_or_default())
    }
}

fn scan_interior_node(
    term: &[u8],
    mut node: &[u8],
    first: bool,
    last: bool,
) -> DbResult<(i64, Option<i64>, Option<i64>)> {
    let height = take_varint(&mut node)?;
    let mut child = take_varint(&mut node)?;
    let mut separator = Vec::new();
    let (mut lower, mut upper) = (None, None);
    let mut first_term = true;
    while !node.is_empty() && ((first && lower.is_none()) || (last && upper.is_none())) {
        let prefix = if first_term {
            0
        } else {
            take_varint32(&mut node)? as usize
        };
        first_term = false;
        let suffix = take_varint32(&mut node)? as usize;
        if prefix > separator.len() || suffix == 0 || suffix > node.len() {
            return Err(corrupt("invalid FTS3 interior term"));
        }
        separator.truncate(prefix);
        append_bytes(&mut separator, &node[..suffix])?;
        node = &node[suffix..];
        let shared_cmp = term[..term.len().min(separator.len())]
            .cmp(&separator[..term.len().min(separator.len())]);
        if first && lower.is_none() && term < separator.as_slice() {
            lower = Some(child);
        }
        if last && upper.is_none() && shared_cmp.is_lt() {
            upper = Some(child);
        }
        child = child.wrapping_add(1);
    }
    Ok((
        height,
        first.then(|| lower.unwrap_or(child)),
        last.then(|| upper.unwrap_or(child)),
    ))
}

fn select_leaf(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    term: &[u8],
    node: &[u8],
    first: bool,
    last: bool,
    parent_height: i32,
) -> DbResult<(Option<i64>, Option<i64>)> {
    let height = fts3_get_varint32(node)?.0;
    if height > FTS3_MAX_BTREE_HEIGHT || height >= parent_height {
        return Err(corrupt("invalid FTS3 segment height"));
    }
    let (_, mut low, mut high) = scan_interior_node(term, node, first, last)?;
    if height > 1 {
        if let (Some(left), Some(right)) = (low, high) {
            if left != right {
                low = select_leaf_block(host, table, term, left, true, false, height)?.0;
                high = select_leaf_block(host, table, term, right, false, true, height)?.1;
                return Ok((low, high));
            }
        }
        let child = low
            .or(high)
            .ok_or_else(|| corrupt("missing FTS3 segment child"))?;
        return select_leaf_block(host, table, term, child, first, last, height);
    }
    Ok((low, high))
}

fn select_leaf_block(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    term: &[u8],
    blockid: i64,
    first: bool,
    last: bool,
    height: i32,
) -> DbResult<(Option<i64>, Option<i64>)> {
    let block = write::fts3_read_block(host, table, blockid, Fts3BlockRead::Full)?;
    let node = block
        .bytes
        .as_deref()
        .and_then(|bytes| bytes.get(..block.len))
        .ok_or_else(|| corrupt("missing FTS3 interior block"))?;
    select_leaf(host, table, term, node, first, last, height)
}

fn seg_reader_cursor_append(
    reader: &mut Fts3MultiSegReader,
    segment: Fts3SegReader,
) -> DbResult<()> {
    if reader.segments.len().is_multiple_of(16) {
        reader.segments.try_reserve_exact(16)?;
    }
    reader.segments.push(segment);
    Ok(())
}

fn seg_reader_cursor(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    request: Fts3SegReaderRequest<'_>,
    reader: &mut Fts3MultiSegReader,
) -> DbResult<()> {
    let Fts3SegReaderRequest {
        language_id: language,
        index,
        level,
        term,
        prefix,
        scan,
    } = request;
    if level < 0 && !table.indexes.is_empty() && table.previous_language_id == language {
        if let Some(pending) =
            write::fts3_seg_reader_pending(table, index, term.unwrap_or_default(), prefix || scan)?
        {
            seg_reader_cursor_append(reader, pending)?;
        }
    }
    if level == FTS3_SEGCURSOR_PENDING {
        return Ok(());
    }
    let stmt = write::fts3_all_segdirs(host, table, language, index, level)?;
    let result = (|| {
        while host.step(stmt)? == Fts3Step::Row {
            let mut first = host.column(stmt, 1)?.int_value();
            let mut last = host.column(stmt, 2)?.int_value();
            let end = host.column(stmt, 3)?.int_value();
            let value = host.column(stmt, 4)?;
            let mut cell = value.copy_cell()?;
            if value.is_text() {
                cell.value_bytes(Encoding::Utf8)?;
            }
            cell.expand_blob()?;
            let root = match cell.into_value()? {
                Value::Blob(bytes) | Value::Text { bytes, .. } => bytes,
                Value::Null | Value::NoChange => Vec::new(),
                _ => copy_bytes(
                    value
                        .copy_cell()?
                        .value_text(Encoding::Utf8)?
                        .unwrap_or_default(),
                )?,
            };
            if let Some(term) = term.filter(|_| first != 0 && !root.is_empty()) {
                let (low, high) = select_leaf(
                    host,
                    table,
                    term,
                    &root,
                    true,
                    prefix,
                    FTS3_MAX_BTREE_HEIGHT + 1,
                )?;
                first = low.ok_or_else(|| corrupt("missing FTS3 left leaf"))?;
                if let Some(high) = high {
                    last = high;
                } else if !scan {
                    last = first;
                }
            }
            append_disk_segment(reader, first, last, end, &root, !prefix && !scan)?;
        }
        Ok(())
    })();
    result.and(host.reset(stmt))
}

fn append_disk_segment(
    reader: &mut Fts3MultiSegReader,
    first: i64,
    last: i64,
    end: i64,
    root: &[u8],
    lookup: bool,
) -> DbResult<()> {
    let age = i32::try_from(reader.segments.len() + 1)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many FTS3 segments"))?;
    let segment = write::fts3_seg_reader_new(age, lookup, first, last, end, root)?;
    seg_reader_cursor_append(reader, segment)
}

pub fn fts3_seg_reader_cursor(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    request: Fts3SegReaderRequest<'_>,
    reader: &mut Fts3MultiSegReader,
) -> DbResult<()> {
    if usize::try_from(request.index).map_or(true, |index| index >= table.indexes.len())
        || !(FTS3_SEGCURSOR_ALL..FTS3_SEGDIR_MAXLEVEL).contains(&request.level)
        || (request.prefix && request.scan)
    {
        return Err(misuse("invalid FTS3 segment reader configuration"));
    }
    *reader = new_reader();
    seg_reader_cursor(host, table, request, reader)
}

fn seg_reader_cursor_add_zero(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    term: &[u8],
    reader: &mut Fts3MultiSegReader,
) -> DbResult<()> {
    seg_reader_cursor(
        host,
        table,
        Fts3SegReaderRequest {
            language_id: language,
            index: 0,
            level: FTS3_SEGCURSOR_ALL,
            term: Some(term),
            prefix: false,
            scan: false,
        },
        reader,
    )
}

pub fn fts3_term_seg_reader_cursor(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    term: &[u8],
    is_prefix: bool,
) -> DbResult<Fts3MultiSegReader> {
    term_seg_reader_cursor_with(
        host,
        table,
        language,
        term,
        is_prefix,
        fts3_seg_reader_cursor,
        seg_reader_cursor_add_zero,
    )
}

pub(super) fn term_seg_reader_cursor_with(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    term: &[u8],
    is_prefix: bool,
    open: peer_signatures::SegReaderCursor,
    append_exact: impl FnOnce(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        i32,
        &[u8],
        &mut Fts3MultiSegReader,
    ) -> DbResult<()>,
) -> DbResult<Fts3MultiSegReader> {
    let mut reader = new_reader();
    let prefix_index = |len| {
        table
            .indexes
            .iter()
            .enumerate()
            .skip(1)
            .find(|(_, index)| index.prefix_len == len)
            .map(|(i, _)| i)
    };
    let exact = is_prefix.then(|| prefix_index(term.len())).flatten();
    let longer = (is_prefix && exact.is_none())
        .then(|| prefix_index(term.len() + 1))
        .flatten();
    let index = i32::try_from(exact.or(longer).unwrap_or(0))
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many FTS3 prefix indexes"))?;
    let prefix = is_prefix && exact.is_none();
    open(
        host,
        table,
        Fts3SegReaderRequest {
            language_id: language,
            index,
            level: FTS3_SEGCURSOR_ALL,
            term: Some(term),
            prefix,
            scan: false,
        },
        &mut reader,
    )?;
    if longer.is_some() {
        append_exact(host, table, language, term, &mut reader)?;
    }
    reader.lookup = !prefix;
    Ok(reader)
}

fn seg_reader_cursor_free(mut reader: Fts3MultiSegReader) {
    write::fts3_seg_reader_finish(&mut reader);
}

pub fn fts3_term_select(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    token: &mut Fts3PhraseToken,
    column: i32,
) -> DbResult<Vec<u8>> {
    let mut reader = token
        .segments
        .take()
        .ok_or_else(|| corrupt("missing FTS3 term reader"))?;
    let result = (|| {
        let filter = Fts3SegFilter {
            term: Some(copy_bytes(&token.text)?),
            column,
            flags: FTS3_SEGMENT_IGNORE_EMPTY
                | FTS3_SEGMENT_REQUIRE_POS
                | if token.prefix { FTS3_SEGMENT_PREFIX } else { 0 }
                | if token.first { FTS3_SEGMENT_FIRST } else { 0 }
                | if column < table.columns.len() as i32 {
                    FTS3_SEGMENT_COLUMN_FILTER
                } else {
                    0
                },
        };
        write::fts3_seg_reader_start(host, table, &mut reader, filter)?;
        let mut terms = TermSelect::default();
        while write::fts3_seg_reader_step(host, table, &mut reader)? == Fts3Step::Row {
            terms.merge(table.descending_index, &reader.doclist)?;
        }
        terms.finish(table.descending_index)
    })();
    seg_reader_cursor_free(reader);
    result
}

fn text(value: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(value))
}

fn format_sql(format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<FormattedString> {
    sqlite3_mprintf(format, args, &mut Default::default())
}

pub fn fts3_err_msg(
    error: &mut Option<Vec<u8>>,
    format: &[u8],
    args: &[PrintfArg<'_>],
) -> DbResult<()> {
    *error = None;
    *error = Some(copy_bytes(&format_sql(format, args)?)?);
    Ok(())
}

fn option_error(format: &[u8], arg: &[u8]) -> DbError {
    match format_sql(format, &[text(arg)]).and_then(|message| copy_bytes(&message)) {
        Ok(bytes) => DbError::from_bytes(ResultCode::ERROR, bytes),
        Err(error) => error,
    }
}

fn appendf(out: &mut Vec<u8>, format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<()> {
    append_bytes(out, &format_sql(format, args)?)
}

fn quote_id(id: &[u8]) -> DbResult<FormattedString> {
    format_sql(b"\"%w\"", &[text(id)])
}

fn db_exec(host: &mut dyn Fts3SqlHost, format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<()> {
    let sql = format_sql(format, args)?;
    let stmt = host.prepare_from_ddl(&sql, PrepareLifetime::Transient, PrepareVtabs::Allow)?;
    exec_prepared(host, stmt)
}

fn exec_prepared(host: &mut dyn Fts3SqlHost, stmt: StatementId) -> DbResult<()> {
    let result = (|| {
        while host.step(stmt)? == Fts3Step::Row {}
        Ok(())
    })();
    result.and(host.finalize(stmt))
}

/// Extra capabilities needed only by the FTS3/4 table callbacks, not segment readers.
pub trait Fts3VtabHost: Fts3SqlHost {
    /// Prepare on the caller connection with its authorizer and no FROM_DDL flag.
    fn prepare_plain(&mut self, sql: &[u8]) -> DbResult<StatementId>;
    fn declare_fts3_vtab(
        &mut self,
        sql: &[u8],
        constraint_support: bool,
        innocuous: bool,
    ) -> DbResult<()>;
    fn statement_column_names(&self, statement: StatementId) -> DbResult<Vec<Vec<u8>>>;
    fn table_exists(&mut self, database: &[u8], table: &[u8]) -> DbResult<bool>;
    fn set_last_insert_rowid(&mut self, rowid: i64);
}

fn declare_vtab(host: &mut dyn Fts3VtabHost, table: &Fts3Table) -> DbResult<()> {
    let mut schema = copy_bytes(b"CREATE TABLE x(")?;
    for column in &table.columns {
        appendf(&mut schema, b"%Q, ", &[text(column)])?;
    }
    appendf(
        &mut schema,
        b" %Q HIDDEN, docid HIDDEN, %Q HIDDEN)",
        &[
            text(&table.name),
            text(table.language_id_column.as_deref().unwrap_or(b"__langid")),
        ],
    )?;
    host.declare_fts3_vtab(&schema, true, true)
}

pub fn fts3_create_stat_table(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    db_exec(
        host,
        b"CREATE TABLE IF NOT EXISTS %Q.'%q_stat'(id INTEGER PRIMARY KEY, value BLOB);",
        &[text(&table.database), text(&table.name)],
    )?;
    table.stat_table = StatTable::Present;
    Ok(())
}

fn create_tables(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    let names = [text(&table.database), text(&table.name)];
    if table.content_table.is_none() {
        let mut columns = copy_bytes(b"docid INTEGER PRIMARY KEY")?;
        for (index, column) in table.columns.iter().enumerate() {
            appendf(
                &mut columns,
                b", 'c%d%q'",
                &[PrintfArg::Integer(index as i64), text(column)],
            )?;
        }
        if table.language_id_column.is_some() {
            append_bytes(&mut columns, b", langid")?;
        }
        db_exec(
            host,
            b"CREATE TABLE %Q.'%q_content'(%s)",
            &[text(&table.database), text(&table.name), text(&columns)],
        )?;
    }
    db_exec(
        host,
        b"CREATE TABLE %Q.'%q_segments'(blockid INTEGER PRIMARY KEY, block BLOB);",
        &names,
    )?;
    db_exec(host, b"CREATE TABLE %Q.'%q_segdir'(level INTEGER,idx INTEGER,start_block INTEGER,leaves_end_block INTEGER,end_block INTEGER,root BLOB,PRIMARY KEY(level, idx));", &names)?;
    if table.has_docsize {
        db_exec(
            host,
            b"CREATE TABLE %Q.'%q_docsize'(docid INTEGER PRIMARY KEY, size BLOB);",
            &names,
        )?;
    }
    if table.stat_table == StatTable::Present {
        fts3_create_stat_table(host, table)?;
    }
    Ok(())
}

fn database_page_size(host: &mut dyn Fts3SqlHost, database: &[u8]) -> DbResult<i32> {
    let sql = format_sql(b"PRAGMA %Q.page_size", &[text(database)])?;
    let stmt = match host.prepare_from_ddl(&sql, PrepareLifetime::Transient, PrepareVtabs::Allow) {
        Err(error) if error.code == ResultCode::AUTH => return Ok(1024),
        result => result?,
    };
    let page_size = (|| {
        if host.step(stmt)? != Fts3Step::Row {
            return Err(corrupt("FTS3 database page size not returned"));
        }
        Ok(host.column(stmt, 0)?.int_value() as i32)
    })();
    let finalize = host.finalize(stmt);
    let page_size = page_size?;
    finalize?;
    if page_size <= 0 {
        return Err(corrupt("invalid FTS3 database page size"));
    }
    Ok(page_size)
}

fn is_special_column(arg: &[u8]) -> DbResult<Option<(&[u8], Vec<u8>)>> {
    if let Some(index) = arg.iter().position(|&b| b == b'=') {
        let mut value = copy_bytes(&arg[index + 1..])?;
        fts3_dequote(&mut value);
        Ok(Some((&arg[..index], value)))
    } else {
        Ok(None)
    }
}

fn read_expr_list(table: &Fts3Table, uncompress: Option<&[u8]>) -> DbResult<Vec<u8>> {
    let external = table.content_table.as_deref();
    let function = uncompress.map(quote_id).transpose()?;
    let mut out = copy_bytes(if external.is_some() {
        b"rowid"
    } else {
        b"docid"
    })?;
    for (index, column) in table.columns.iter().enumerate() {
        if external.is_some() {
            appendf(&mut out, b", x.'%q'", &[text(column)])?;
        } else {
            appendf(
                &mut out,
                b",%s(x.'c%d%q')",
                &[
                    text(function.as_deref().unwrap_or_default()),
                    PrintfArg::Integer(index as i64),
                    text(column),
                ],
            )?;
        }
    }
    if let Some(language) = table.language_id_column.as_deref() {
        appendf(
            &mut out,
            b", x.%Q",
            &[text(if external.is_some() {
                language
            } else {
                b"langid"
            })],
        )?;
    }
    appendf(
        &mut out,
        b" FROM '%q'.'%q%s' AS x",
        &[
            text(&table.database),
            text(external.unwrap_or(&table.name)),
            text(if external.is_some() { b"" } else { b"_content" }),
        ],
    )?;
    Ok(out)
}

fn write_expr_list(table: &Fts3Table, compress: Option<&[u8]>) -> DbResult<Vec<u8>> {
    let function = compress.map(quote_id).transpose()?;
    let mut out = copy_bytes(b"?")?;
    for _ in &table.columns {
        appendf(
            &mut out,
            b",%s(?)",
            &[text(function.as_deref().unwrap_or_default())],
        )?;
    }
    if table.language_id_column.is_some() {
        append_bytes(&mut out, b", ?")?;
    }
    Ok(out)
}

fn content_columns(
    host: &mut dyn Fts3VtabHost,
    database: &[u8],
    table: &[u8],
) -> DbResult<Vec<Vec<u8>>> {
    let sql = format_sql(b"SELECT * FROM %Q.%Q", &[text(database), text(table)])?;
    let stmt = host.prepare_plain(&sql)?;
    let columns = host.statement_column_names(stmt);
    let finalize = host.finalize(stmt);
    let columns = columns?;
    finalize?;
    Ok(columns)
}

#[derive(Clone, Copy)]
pub struct Fts3ConnectArgs<'a> {
    pub connection: ConnectionId,
    pub handle: VirtualTableId,
    pub argv: &'a [&'a [u8]],
}

fn init_vtab(
    host: &mut dyn Fts3VtabHost,
    registry: &Fts3SharedRegistry,
    args: Fts3ConnectArgs<'_>,
    create: bool,
) -> DbResult<Fts3Table> {
    let [module, database, name, args_tail @ ..] = args.argv else {
        return Err(misuse("missing FTS3 constructor arguments"));
    };
    let (database, name) = (c_string(database), c_string(name));
    let fts4 = module.eq_ignore_ascii_case(b"fts4");
    if !fts4 && !module.eq_ignore_ascii_case(b"fts3") {
        return Err(misuse("invalid FTS3 module name"));
    }
    let tokenizers = Arc::clone(&registry.read().map_err(|_| registry_poisoned())?.tokenizers);
    let mut tokenizer = None;
    let mut columns = Vec::new();
    let mut notindexed = Vec::new();
    columns.try_reserve_exact(args_tail.len().max(1))?;
    notindexed.try_reserve_exact(args_tail.len())?;
    let (mut prefix, mut content, mut language, mut compress, mut uncompress) =
        (None, None, None, None, None);
    let (mut descending, mut no_docsize) = (false, false);
    for arg in args_tail {
        let arg = c_string(arg);
        if tokenizer.is_none()
            && arg.len() > 8
            && arg[..8].eq_ignore_ascii_case(b"tokenize")
            && !fts3_is_id_char(arg[8])
        {
            tokenizer = Some(fts3_init_tokenizer(&tokenizers, &arg[9..])?);
        } else if let Some((key, value)) = if fts4 { is_special_column(arg)? } else { None } {
            if key.eq_ignore_ascii_case(b"matchinfo") {
                if !value.eq_ignore_ascii_case(b"fts3") {
                    return Err(option_error(b"unrecognized matchinfo: %s", &value));
                }
                no_docsize = true;
            } else if key.eq_ignore_ascii_case(b"prefix") {
                prefix = Some(value);
            } else if key.eq_ignore_ascii_case(b"compress") {
                compress = Some(value);
            } else if key.eq_ignore_ascii_case(b"uncompress") {
                uncompress = Some(value);
            } else if key.eq_ignore_ascii_case(b"order") {
                descending = value.eq_ignore_ascii_case(b"desc");
                if !descending && !value.eq_ignore_ascii_case(b"asc") {
                    return Err(option_error(b"unrecognized order: %s", &value));
                }
            } else if key.eq_ignore_ascii_case(b"content") {
                content = Some(value);
            } else if key.eq_ignore_ascii_case(b"languageid") {
                language = Some(value);
            } else if key.eq_ignore_ascii_case(b"notindexed") {
                notindexed.push(value);
            } else {
                return Err(option_error(b"unrecognized parameter: %s", arg));
            }
        } else {
            columns.push(copy_bytes(arg)?);
        }
    }
    if let Some(content) = content.as_deref() {
        compress = None;
        uncompress = None;
        if columns.is_empty() {
            columns = content_columns(host, database, content)?;
            if let Some(language) = language.as_deref() {
                if let Some(index) = columns
                    .iter()
                    .position(|name| name.eq_ignore_ascii_case(language))
                {
                    columns.remove(index);
                }
            }
        }
    }
    if columns.is_empty() {
        columns.try_reserve(1)?;
        columns.push(copy_bytes(b"content")?);
    }
    let tokenizer = match tokenizer {
        Some(tokenizer) => tokenizer,
        None => fts3_init_tokenizer(&tokenizers, b"simple")?,
    };
    let prefix = prefix.as_deref().unwrap_or_default();
    let indexes = prefix_parameter(prefix).map_err(|error| {
        if error.code == ResultCode::ERROR {
            option_error(b"error parsing prefix parameter: %s", prefix)
        } else {
            error
        }
    })?;
    for column in &mut columns {
        if let Some(token) = fts3_next_token(column) {
            column.copy_within(token.clone(), 0);
            column.truncate(token.len());
        } else {
            column.clear();
        }
        fts3_dequote(column);
    }
    let mut not_indexed = Vec::new();
    not_indexed.try_reserve_exact(columns.len())?;
    for column in &columns {
        let remaining = notindexed.len();
        notindexed.retain(|name| !name.eq_ignore_ascii_case(column));
        not_indexed.push(remaining != notindexed.len());
    }
    if let Some(missing) = notindexed.last() {
        return Err(option_error(b"no such column: %s", missing));
    }
    if compress.is_some() != uncompress.is_some() {
        let missing: &[u8] = if compress.is_none() {
            b"compress"
        } else {
            b"uncompress"
        };
        return Err(option_error(
            b"missing %s parameter in fts4 constructor",
            missing,
        ));
    }
    let mut table = Fts3Table {
        connection: args.connection,
        handle: args.handle,
        database: copy_bytes(database)?,
        name: copy_bytes(name)?,
        columns,
        not_indexed,
        tokenizer,
        content_table: content,
        language_id_column: language,
        auto_incremental_merge: 0xff,
        leaf_blocks_added: 0,
        content_lock_depth: 0,
        writes: 0,
        statements: [None; 40],
        seek_statement: None,
        read_expr_list: Vec::new(),
        write_expr_list: Vec::new(),
        node_size: 0,
        fts4,
        stat_table: if fts4 {
            StatTable::Present
        } else if create {
            StatTable::Absent
        } else {
            StatTable::Unknown
        },
        has_docsize: fts4 && !no_docsize,
        descending_index: descending,
        ignore_savepoint: false,
        page_size: 0,
        segments_table: Vec::new(),
        open_segments_blob: None,
        savepoint: 0,
        indexes,
        max_pending_data: FTS3_MAX_PENDING_DATA,
        pending_data: 0,
        previous_docid: 0,
        previous_language_id: 0,
        previous_delete: false,
    };
    table.read_expr_list = read_expr_list(&table, uncompress.as_deref())?;
    table.write_expr_list = write_expr_list(&table, compress.as_deref())?;
    if create {
        create_tables(host, &mut table)?;
    }
    table.page_size = database_page_size(host, database)?;
    table.node_size = table.page_size - 35;
    declare_vtab(host, &table)?;
    registry
        .write()
        .map_err(|_| registry_poisoned())?
        .connect_table(table.handle)?;
    Ok(table)
}

fn registry_poisoned() -> DbError {
    DbError::new(ResultCode::INTERNAL, "FTS3 table registry lock poisoned")
}

pub fn fts3_connect_method(
    host: &mut dyn Fts3VtabHost,
    registry: &Fts3SharedRegistry,
    args: Fts3ConnectArgs<'_>,
) -> DbResult<Fts3Table> {
    init_vtab(host, registry, args, false)
}

pub fn fts3_create_method(
    host: &mut dyn Fts3VtabHost,
    registry: &Fts3SharedRegistry,
    args: Fts3ConnectArgs<'_>,
) -> DbResult<Fts3Table> {
    init_vtab(host, registry, args, true)
}

pub fn fts3_disconnect_method(
    host: &mut dyn Fts3SqlHost,
    registry: &Fts3SharedRegistry,
    table: &mut Fts3Table,
) -> DbResult<()> {
    registry
        .write()
        .map_err(|_| registry_poisoned())?
        .disconnect_table(table.handle);
    let mut result = Ok(());
    for stmt in std::iter::once(table.seek_statement.take())
        .chain(table.statements.iter_mut().map(Option::take))
        .flatten()
    {
        result = result.and(host.finalize(stmt));
    }
    write::fts3_segments_close(host, table);
    result
}

pub fn fts3_destroy_method(
    host: &mut dyn Fts3SqlHost,
    registry: &Fts3SharedRegistry,
    table: &mut Fts3Table,
) -> DbResult<()> {
    fts3_drop_shadow_tables(
        host,
        &table.database,
        &table.name,
        table.content_table.is_none(),
    )?;
    fts3_disconnect_method(host, registry, table)
}

pub fn fts3_drop_shadow_tables(
    host: &mut dyn Fts3SqlHost,
    database: &[u8],
    name: &[u8],
    owns_content: bool,
) -> DbResult<()> {
    for suffix in [
        b"segments".as_slice(),
        b"segdir",
        b"docsize",
        b"stat",
        b"content",
    ] {
        if suffix != b"content" || owns_content {
            db_exec(
                host,
                b"DROP TABLE IF EXISTS %Q.'%q_%s';",
                &[text(database), text(name), text(suffix)],
            )?;
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Fts3ConstraintOp {
    Eq = 2,
    Gt = 4,
    Le = 8,
    Lt = 16,
    Ge = 32,
    Match = 64,
    Other = 0,
}

#[derive(Clone, Copy, Debug)]
pub struct Fts3Constraint {
    pub column: i32,
    pub op: Fts3ConstraintOp,
    pub usable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fts3ConstraintArg {
    pub constraint: usize,
    pub omit: bool,
}

#[derive(Debug)]
pub struct Fts3Plan {
    pub index: i32,
    /// Argument positions are one-based; the array is in argument order.
    pub arguments: [Option<Fts3ConstraintArg>; 4],
    pub estimated_cost: f64,
    pub estimated_rows: Option<i64>,
    pub unique: bool,
    /// `Some` indicates rowid ordering is consumed and specifies descending.
    pub order: Option<bool>,
}

fn check_content_lock(table: &Fts3Table) -> DbResult<()> {
    if table.content_lock_depth != 0 {
        return Err(DbError::new(ResultCode::ERROR, "FTS3 content is locked"));
    }
    Ok(())
}

fn with_content_lock<T>(
    table: &mut Fts3Table,
    run: impl FnOnce(&mut Fts3Table) -> DbResult<T>,
) -> DbResult<T> {
    table.content_lock_depth += 1;
    let result = run(table);
    table.content_lock_depth -= 1;
    result
}

pub fn fts3_best_index_method(
    table: &Fts3Table,
    constraints: &[Fts3Constraint],
    order_by: &[(i32, bool)],
) -> DbResult<Fts3Plan> {
    check_content_lock(table)?;
    let ncol = table.columns.len() as i32;
    let is_docid = |column| column < 0 || column == ncol + 1;
    let mut plan = Fts3Plan {
        index: i32::from(FTS3_FULLSCAN_SEARCH),
        arguments: [None; 4],
        estimated_cost: 5_000_000.0,
        estimated_rows: None,
        unique: false,
        order: None,
    };
    let (mut primary, mut language, mut lower, mut upper) = (None, None, None, None);
    for (i, c) in constraints.iter().enumerate() {
        if !c.usable {
            if c.op == Fts3ConstraintOp::Match {
                plan.index = i32::from(FTS3_FULLSCAN_SEARCH);
                plan.estimated_cost = 1e50;
                plan.estimated_rows = Some(1 << 50);
                return Ok(plan);
            }
            continue;
        }
        match c.op {
            Fts3ConstraintOp::Eq if is_docid(c.column) && primary.is_none() => {
                plan.index = i32::from(FTS3_DOCID_SEARCH);
                plan.estimated_cost = 1.0;
                primary = Some(i);
            }
            Fts3ConstraintOp::Match if (0..=ncol).contains(&c.column) => {
                plan.index = i32::from(FTS3_FULLTEXT_SEARCH) + c.column;
                plan.estimated_cost = 2.0;
                primary = Some(i);
            }
            Fts3ConstraintOp::Eq if c.column == ncol + 2 => language = Some(i),
            Fts3ConstraintOp::Ge | Fts3ConstraintOp::Gt if is_docid(c.column) => lower = Some(i),
            Fts3ConstraintOp::Le | Fts3ConstraintOp::Lt if is_docid(c.column) => upper = Some(i),
            _ => {}
        }
    }
    plan.unique = plan.index == i32::from(FTS3_DOCID_SEARCH);
    let arguments = [
        (primary, 0, true),
        (language, FTS3_HAVE_LANGID, false),
        (lower, FTS3_HAVE_DOCID_GE, false),
        (upper, FTS3_HAVE_DOCID_LE, false),
    ];
    let active = arguments
        .into_iter()
        .filter_map(|(constraint, flag, omit)| {
            constraint.map(|constraint| (constraint, flag, omit))
        });
    for (slot, (constraint, flag, omit)) in plan.arguments.iter_mut().zip(active) {
        plan.index |= flag;
        *slot = Some(Fts3ConstraintArg { constraint, omit });
    }
    if let [(column, desc)] = order_by {
        if is_docid(*column) {
            plan.order = Some(*desc);
        }
    }
    Ok(plan)
}

pub fn fts3_open_method(table: &Fts3Table) -> Fts3Cursor {
    Fts3Cursor::new(table.handle)
}

fn cursor_finalize_stmt(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<()> {
    let seek = std::mem::take(&mut cursor.using_seek_statement);
    if let Some(stmt) = cursor.statement.take() {
        if seek && table.seek_statement.is_none() {
            let result = host.reset(stmt);
            table.seek_statement = Some(stmt);
            result
        } else {
            host.finalize(stmt)
        }
    } else {
        Ok(())
    }
}

fn clear_cursor(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<()> {
    let result = cursor_finalize_stmt(host, table, cursor);
    write::fts3_free_deferred_tokens(cursor);
    *cursor = Fts3Cursor::new(cursor.table);
    result
}

pub fn fts3_close_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    mut cursor: Fts3Cursor,
) -> DbResult<()> {
    clear_cursor(host, table, &mut cursor)
}

fn cursor_seek_stmt(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<StatementId> {
    if let Some(stmt) = cursor.statement {
        return Ok(stmt);
    }
    let stmt = if let Some(stmt) = table.seek_statement.take() {
        stmt
    } else {
        let sql = format_sql(b"SELECT %s WHERE rowid = ?", &[text(&table.read_expr_list)])?;
        with_content_lock(table, |table| {
            write::fts3_prepare_stmt(
                host,
                table,
                &sql,
                PrepareLifetime::Persistent,
                PrepareVtabs::Allow,
            )
        })?
    };
    cursor.using_seek_statement = true;
    cursor.statement = Some(stmt);
    Ok(stmt)
}

pub fn fts3_cursor_seek(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<bool> {
    if !cursor.require_seek {
        return Ok(cursor.content_row);
    }
    cursor.content_row = false;
    let stmt = cursor_seek_stmt(host, table, cursor)?;
    let step = with_content_lock(table, |_| {
        host.bind(stmt, 1, Value::Integer(cursor.previous_id))?;
        cursor.require_seek = false;
        host.step(stmt)
    });
    if matches!(step, Ok(Fts3Step::Row)) {
        cursor.content_row = true;
        return Ok(true);
    }
    step.and(host.reset(stmt))?;
    if table.content_table.is_none() && cursor.writes_at_filter == table.writes {
        cursor.eof = true;
        return Err(corrupt("FTS3 content row is missing"));
    }
    Ok(false)
}

pub fn fts3_next_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<()> {
    if cursor.search >= FTS3_FULLTEXT_SEARCH {
        let result = fts3_eval_next(host, table, cursor);
        write::fts3_segments_close(host, table);
        return result.map_err(|error| result_code_error(error.code));
    }
    let stmt = cursor
        .statement
        .ok_or_else(|| misuse("FTS3 scan has no statement"))?;
    cursor.content_row = false;
    with_content_lock(table, |_| match host.step(stmt) {
        Ok(Fts3Step::Row) => {
            cursor.previous_id = host.column(stmt, 0)?.int_value();
            cursor.content_row = true;
            Ok(())
        }
        result => {
            cursor.eof = true;
            result.and(host.reset(stmt))
        }
    })
    .map_err(|error| result_code_error(error.code))
}

fn docid_range(value: Option<FunctionValue<'_>>, default: i64) -> DbResult<i64> {
    let Some(value) = value else {
        return Ok(default);
    };
    let mut cell = value.copy_cell()?;
    if value.is_text() {
        // sqlite3_value_numeric_type does not coerce decimal or exponential text to integers.
        let (real, flags) = cell.real_value_rc()?;
        if flags <= 0 || flags & (0x10 | 2) != 0 {
            return Ok(default);
        }
        let integer = core::vdbemem::real_to_i64(real);
        if core::vdbemem::real_same_as_int(real, integer) {
            return Ok(integer);
        }
    }
    Ok(match cell.into_value()? {
        Value::Integer(integer) => integer,
        Value::Text { bytes, encoding } => match core::util::atoi64(&bytes, encoding) {
            IntegerParse::Exact(integer) => integer,
            _ => default,
        },
        _ => default,
    })
}

pub fn fts3_filter_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    index: i32,
    order: Option<bool>,
    args: &[FunctionValue<'_>],
) -> DbResult<()> {
    check_content_lock(table)?;
    let mode = index & 0xffff;
    if mode > i32::from(FTS3_FULLTEXT_SEARCH) + table.columns.len() as i32
        || i16::try_from(mode).is_err()
    {
        return Err(misuse("invalid FTS3 search strategy"));
    }
    let has_primary = mode != i32::from(FTS3_FULLSCAN_SEARCH);
    let bits = index & (FTS3_HAVE_LANGID | FTS3_HAVE_DOCID_GE | FTS3_HAVE_DOCID_LE);
    if args.len() != bits.count_ones() as usize + usize::from(has_primary) {
        return Err(misuse("invalid FTS3 filter argument count"));
    }
    let mut args = args.iter().copied();
    let primary = has_primary.then(|| args.next()).flatten();
    let lang = (bits & FTS3_HAVE_LANGID != 0)
        .then(|| args.next())
        .flatten();
    let lower = (bits & FTS3_HAVE_DOCID_GE != 0)
        .then(|| args.next())
        .flatten();
    let upper = (bits & FTS3_HAVE_DOCID_LE != 0)
        .then(|| args.next())
        .flatten();
    clear_cursor(host, table, cursor)?;
    cursor.writes_at_filter = table.writes;
    cursor.min_docid = docid_range(lower, i64::MIN)?;
    cursor.max_docid = docid_range(upper, i64::MAX)?;
    cursor.descending = order.unwrap_or(table.descending_index);
    cursor.search = mode as i16;
    match cursor.search {
        FTS3_FULLSCAN_SEARCH => {
            let direction = if cursor.descending {
                b"DESC".as_slice()
            } else {
                b"ASC"
            };
            let sql = if lower.is_some() || upper.is_some() {
                format_sql(
                    b"SELECT %s WHERE rowid BETWEEN %lld AND %lld ORDER BY rowid %s",
                    &[
                        text(&table.read_expr_list),
                        PrintfArg::Integer(cursor.min_docid),
                        PrintfArg::Integer(cursor.max_docid),
                        text(direction),
                    ],
                )?
            } else {
                format_sql(
                    b"SELECT %s ORDER BY rowid %s",
                    &[text(&table.read_expr_list), text(direction)],
                )?
            };
            cursor.statement = Some(
                with_content_lock(table, |table| {
                    write::fts3_prepare_stmt(
                        host,
                        table,
                        &sql,
                        PrepareLifetime::Persistent,
                        PrepareVtabs::Allow,
                    )
                })
                .map_err(|error| result_code_error(error.code))?,
            );
        }
        FTS3_DOCID_SEARCH => {
            let value = primary
                .ok_or_else(|| misuse("missing FTS3 rowid constraint"))?
                .copy_cell()?
                .into_value()?;
            let stmt = cursor_seek_stmt(host, table, cursor)
                .map_err(|error| result_code_error(error.code))?;
            host.bind(stmt, 1, value)
                .map_err(|error| result_code_error(error.code))?;
        }
        _ => {
            let column = i32::from(cursor.search - FTS3_FULLTEXT_SEARCH);
            cursor.language_id = lang.map_or(0, |value| value.int_value() as i32);
            let mut query = primary
                .ok_or_else(|| misuse("missing FTS3 MATCH constraint"))?
                .copy_cell()?;
            let query = query
                .value_text(Encoding::Utf8)?
                .map_or(&[] as &[u8], c_string);
            cursor.expression = fts3_expr_parse(
                &table.tokenizer,
                cursor.language_id,
                &table.columns,
                table.fts4,
                column,
                query,
            )?;
            let result = with_content_lock(table, |table| {
                eval_start_with_term_reader(host, table, cursor, &mut fts3_term_seg_reader_cursor)
            });
            write::fts3_segments_close(host, table);
            // Only parsing MATCH supplies a diagnostic to xFilter's caller.
            result.map_err(|error| result_code_error(error.code))?;
        }
    }
    fts3_next_method(host, table, cursor)
}

pub fn fts3_eof_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<bool> {
    if cursor.eof {
        let result = clear_cursor(host, table, cursor);
        cursor.eof = true;
        result?;
    }
    Ok(cursor.eof)
}

pub fn fts3_rowid_method(cursor: &Fts3Cursor) -> i64 {
    cursor.previous_id
}

/// An engine-allocated cursor ID, not an address or serialized pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fts3CursorId(pub u64);

const CURSOR_TAG: &[u8] = b"fts3cursor";

pub fn fts3_column_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    id: Fts3CursorId,
    ctx: &mut dyn FunctionContext,
    column: i32,
) -> DbResult<()> {
    let ncol = table.columns.len() as i32;
    if !(0..=ncol + 2).contains(&column) {
        return Err(misuse("invalid FTS3 column"));
    }
    match column - ncol {
        0 => ctx.set_result_pointer(Box::new(id), CURSOR_TAG, None),
        1 => ctx.set_result(Value::Integer(cursor.previous_id)),
        2 if cursor.expression.is_some() || table.language_id_column.is_none() => {
            ctx.set_result(Value::Integer(i64::from(cursor.language_id)));
        }
        _ => {
            let column = if column == ncol + 2 { ncol } else { column };
            if fts3_cursor_seek(host, table, cursor)
                .map_err(|error| result_code_error(error.code))?
            {
                let stmt = cursor
                    .statement
                    .ok_or_else(|| misuse("missing FTS3 content statement"))?;
                match host.column(stmt, column + 1) {
                    Ok(value) => ctx.set_result(value.copy_cell()?.into_value()?),
                    Err(error) if error.code == ResultCode::RANGE => {
                        ctx.set_result(Value::Null);
                    }
                    Err(error) => return Err(error),
                }
            } else {
                ctx.set_result(Value::Null);
            }
        }
    }
    Ok(())
}

pub fn fts3_update_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    conflict: ConflictAction,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<i64>> {
    write::fts3_update_method(host, table, conflict, args)
}

pub fn fts3_sync_method(host: &mut dyn Fts3VtabHost, table: &mut Fts3Table) -> DbResult<()> {
    const MIN_MERGE: i32 = 64;
    let rowid = host.last_insert_rowid();
    let result = (|| {
        write::fts3_pending_terms_flush(host, table)?;
        if table.leaf_blocks_added > (MIN_MERGE / 16) as u32
            && table.auto_incremental_merge != 0
            && table.auto_incremental_merge != 0xff
        {
            let level = write::fts3_max_level(host, table)?;
            let budget = table.leaf_blocks_added.wrapping_mul(level as u32) as i32;
            let budget = budget.wrapping_add(budget / 2);
            if budget > MIN_MERGE {
                write::fts3_incrmerge(host, table, budget, table.auto_incremental_merge)?;
            }
        }
        Ok(())
    })();
    write::fts3_segments_close(host, table);
    host.set_last_insert_rowid(rowid);
    result
}

fn set_has_stat(host: &mut dyn Fts3VtabHost, table: &mut Fts3Table) -> DbResult<()> {
    if table.stat_table == StatTable::Unknown {
        let name = format_sql(b"%s_stat", &[text(&table.name)])?;
        table.stat_table = if host.table_exists(&table.database, &name)? {
            StatTable::Present
        } else {
            StatTable::Absent
        };
    }
    Ok(())
}

pub fn fts3_begin_method(host: &mut dyn Fts3VtabHost, table: &mut Fts3Table) -> DbResult<()> {
    table.leaf_blocks_added = 0;
    set_has_stat(host, table)
}

pub fn fts3_commit_method() {
    // xSync has already flushed the pending terms.
}

pub fn fts3_rollback_method(table: &mut Fts3Table) {
    write::fts3_pending_terms_clear(table);
}

/// Shadow DDL must run with the table available for reentrant savepoint callbacks.
pub struct Fts3Rename {
    statements: Vec<FormattedString>,
    previous_ignore_savepoint: bool,
}

impl Fts3Rename {
    pub fn execute(&self, host: &mut dyn Fts3VtabHost) -> DbResult<()> {
        for sql in &self.statements {
            // Like upstream fts3DbExec, this is direct SQL, not stored schema SQL.
            let stmt = host.prepare_plain(sql)?;
            exec_prepared(host, stmt)?;
        }
        Ok(())
    }

    pub fn finish(self, table: &mut Fts3Table) {
        table.ignore_savepoint = self.previous_ignore_savepoint;
    }
}

pub fn fts3_prepare_rename(
    host: &mut dyn Fts3VtabHost,
    table: &mut Fts3Table,
    name: &[u8],
) -> DbResult<Fts3Rename> {
    set_has_stat(host, table)?;
    write::fts3_pending_terms_flush(host, table)?;
    let shadows = [
        (table.content_table.is_none(), b"content".as_slice()),
        (table.has_docsize, b"docsize"),
        (table.stat_table == StatTable::Present, b"stat"),
        (true, b"segments"),
        (true, b"segdir"),
    ];
    let mut statements = Vec::new();
    statements.try_reserve_exact(shadows.len())?;
    for (rename, suffix) in shadows {
        if rename {
            statements.push(format_sql(
                b"ALTER TABLE %Q.'%q_%s' RENAME TO '%q_%s';",
                &[
                    text(&table.database),
                    text(&table.name),
                    text(suffix),
                    text(name),
                    text(suffix),
                ],
            )?);
        }
    }
    Ok(Fts3Rename {
        statements,
        previous_ignore_savepoint: std::mem::replace(&mut table.ignore_savepoint, true),
    })
}

/// If pending terms must be flushed, return the SQL to run with the table
/// available for its reentrant xUpdate and xSavepoint callbacks.
pub fn fts3_prepare_savepoint(
    table: &mut Fts3Table,
    savepoint: i32,
) -> DbResult<Option<FormattedString>> {
    if table.ignore_savepoint {
        return Ok(None);
    }
    if table
        .indexes
        .first()
        .is_some_and(|index| !index.pending.is_empty())
    {
        let sql = format_sql(
            b"INSERT INTO %Q.%Q(%Q) VALUES('flush')",
            &[text(&table.database), text(&table.name), text(&table.name)],
        )?;
        table.ignore_savepoint = true;
        return Ok(Some(sql));
    }
    fts3_finish_savepoint(table, savepoint, Ok(()))?;
    Ok(None)
}

pub fn fts3_finish_savepoint(
    table: &mut Fts3Table,
    savepoint: i32,
    flush: DbResult<()>,
) -> DbResult<()> {
    table.ignore_savepoint = false;
    flush?;
    table.savepoint = savepoint
        .checked_add(1)
        .ok_or_else(|| misuse("invalid FTS3 savepoint"))?;
    Ok(())
}

pub fn fts3_release_method(table: &mut Fts3Table, savepoint: i32) {
    table.savepoint = savepoint;
}

pub fn fts3_rollback_to_method(table: &mut Fts3Table, savepoint: i32) {
    if savepoint < table.savepoint {
        write::fts3_pending_terms_clear(table);
    }
}

pub fn fts3_shadow_name(name: &[u8]) -> bool {
    [
        b"content".as_slice(),
        b"docsize",
        b"segdir",
        b"segments",
        b"stat",
    ]
    .iter()
    .any(|suffix| suffix.eq_ignore_ascii_case(name))
}

pub fn fts3_integrity_method(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    schema: &[u8],
    name: &[u8],
    _quick: bool,
) -> DbResult<Option<Vec<u8>>> {
    let result = write::fts3_integrity_check(host, table);
    write::fts3_segments_close(host, table);
    let args = [
        PrintfArg::Integer(if table.fts4 { 4 } else { 3 }),
        text(schema),
        text(name),
    ];
    let message = match result {
        Ok(true) => return Ok(None),
        Ok(false) => format_sql(b"malformed inverted index for FTS%d table %s.%s", &args)?,
        Err(error)
            if error.code == ResultCode::ERROR || error.code.primary() == ResultCode::CORRUPT =>
        {
            let detail = if error.code.primary() == ResultCode::CORRUPT {
                b"database disk image is malformed".as_slice()
            } else {
                b"SQL logic error"
            };
            let [version, schema, name] = args;
            return format_sql(
                b"unable to validate the inverted index for FTS%d table %s.%s: %s",
                &[version, schema, name, text(detail)],
            )
            .and_then(|message| copy_bytes(&message))
            .map(Some)
            .map_err(|_| error);
        }
        Err(error) => return Err(error),
    };
    Ok(Some(copy_bytes(&message)?))
}

const SNIPPET_EVALUATOR: crate::fts3_snippet::Fts3SnippetEvaluator =
    crate::fts3_snippet::Fts3SnippetEvaluator {
        decode_varint32: fts3_get_varint32,
        get_varint: fts3_get_varint,
        get_varint_bounded: fts3_get_varint_bounded,
        phrase_positions: fts3_eval_phrase_poslist,
        phrase_position_snapshot: super::part_02::fts3_eval_phrase_position_snapshot,
        phrase_stats: fts3_eval_phrase_stats,
        test_deferred: fts3_eval_test_deferred,
        cancel_msr: fts3_msr_cancel,
    };

/// Validate the token before resolving it in the connection's live cursor arena.
pub fn fts3_function_arg(name: &[u8], value: Option<FunctionValue<'_>>) -> DbResult<Fts3CursorId> {
    value
        .and_then(|v| v.with_pointer(CURSOR_TAG, |id: &Fts3CursorId| *id))
        .ok_or_else(|| option_error(b"illegal first argument to %s", name))
}

fn function_arg(
    name: &[u8],
    value: Option<FunctionValue<'_>>,
    expected: Fts3CursorId,
) -> DbResult<()> {
    if fts3_function_arg(name, value)? != expected {
        return Err(option_error(b"illegal first argument to %s", name));
    }
    Ok(())
}

fn report_function_error(ctx: &mut dyn FunctionContext, error: DbError) {
    if error.code == ResultCode::NOMEM {
        ctx.set_error_nomem();
    } else {
        ctx.set_error(error);
    }
}

fn with_text_arg<T>(
    arg: Option<FunctionValue<'_>>,
    default: Option<&[u8]>,
    run: impl FnOnce(Option<&[u8]>) -> DbResult<T>,
) -> DbResult<T> {
    if let Some(value) = arg {
        let mut cell = value.copy_cell()?;
        run(cell.value_text(Encoding::Utf8)?.map(c_string))
    } else {
        run(default)
    }
}

pub type Fts3Function = fn(
    &mut dyn FunctionContext,
    &mut dyn Fts3SqlHost,
    &mut Fts3Table,
    &mut Fts3Cursor,
    Fts3CursorId,
    &[FunctionValue<'_>],
);

fn snippet_func(
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    id: Fts3CursorId,
    args: &[FunctionValue<'_>],
) {
    let result = (|| {
        if args.len() > 6 {
            return Err(DbError::new(
                ResultCode::ERROR,
                "wrong number of arguments to function snippet()",
            ));
        }
        function_arg(b"snippet", args.first().copied(), id)?;
        let column = args.get(4).map_or(-1, |value| value.int_value());
        let count = args.get(5).map_or(15, |value| value.int_value());
        with_text_arg(args.get(1).copied(), Some(b"<b>"), |start| {
            with_text_arg(args.get(2).copied(), Some(b"</b>"), |end| {
                with_text_arg(args.get(3).copied(), Some(b"<b>...</b>"), |ellipsis| {
                    let (Some(start), Some(end), Some(ellipsis)) = (start, end, ellipsis) else {
                        return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
                    };
                    if count == 0 || column >= table.columns.len() as i64 {
                        ctx.set_result_transient(b"", Some(Encoding::Utf8));
                    } else {
                        match fts3_cursor_seek(host, table, cursor) {
                            Ok(_) => crate::fts3_snippet::fts3_snippet(
                                &SNIPPET_EVALUATOR,
                                ctx,
                                host,
                                table,
                                cursor,
                                Fts3SnippetOptions {
                                    start,
                                    end,
                                    ellipsis,
                                    column: column.max(-1) as i32,
                                    token_count: count.clamp(-64, 64) as i32,
                                },
                            ),
                            Err(error) => set_result_error_code(ctx, error.code),
                        }
                    }
                    Ok(())
                })
            })
        })
    })();
    if let Err(error) = result {
        report_function_error(ctx, error);
    }
}

fn offsets_func(
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    id: Fts3CursorId,
    args: &[FunctionValue<'_>],
) {
    if let Err(error) = function_arg(b"offsets", args.first().copied(), id) {
        report_function_error(ctx, error);
        return;
    }
    match fts3_cursor_seek(host, table, cursor) {
        Ok(_) => crate::fts3_snippet::fts3_offsets(&SNIPPET_EVALUATOR, ctx, host, table, cursor),
        Err(error) => set_result_error_code(ctx, error.code),
    }
}

fn optimize_func(
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    _: &mut Fts3Cursor,
    id: Fts3CursorId,
    args: &[FunctionValue<'_>],
) {
    if let Err(error) = function_arg(b"optimize", args.first().copied(), id) {
        report_function_error(ctx, error);
        return;
    }
    fts3_optimize_result(ctx, write::fts3_optimize(host, table));
}

pub fn fts3_optimize_result(ctx: &mut dyn FunctionContext, result: DbResult<Fts3OptimizeOutcome>) {
    match result {
        Ok(Fts3OptimizeOutcome::Optimized) => {
            ctx.set_result_transient(b"Index optimized", Some(Encoding::Utf8))
        }
        Ok(Fts3OptimizeOutcome::AlreadyOptimal) => {
            ctx.set_result_transient(b"Index already optimal", Some(Encoding::Utf8))
        }
        Err(error) => set_result_error_code(ctx, error.code),
    }
}

fn matchinfo_func(
    ctx: &mut dyn FunctionContext,
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3Cursor,
    id: Fts3CursorId,
    args: &[FunctionValue<'_>],
) {
    let result = function_arg(b"matchinfo", args.first().copied(), id).and_then(|()| {
        with_text_arg(args.get(1).copied(), None, |format| {
            crate::fts3_snippet::fts3_matchinfo(
                &SNIPPET_EVALUATOR,
                ctx,
                host,
                table,
                cursor,
                format,
            );
            Ok(())
        })
    });
    if let Err(error) = result {
        report_function_error(ctx, error);
    }
}

pub fn fts3_find_function_method(name: &[u8]) -> Option<Fts3Function> {
    match name {
        b"snippet" => Some(snippet_func),
        b"offsets" => Some(offsets_func),
        b"optimize" => Some(optimize_func),
        b"matchinfo" => Some(matchinfo_func),
        _ => None,
    }
}

pub fn fts3_create_hash_function(
    registry: &mut dyn Fts3Registry,
    name: &[u8],
    arity: i16,
    encoding: Encoding,
    flags: u32,
    wrapper: Fts3SharedRegistry,
    callback: FunctionStep,
) -> DbResult<()> {
    registry.register_scalar(FuncDef {
        name: Arc::from(c_string(name)),
        arity,
        encoding,
        flags: flags | encoding as u32,
        implementation: FunctionImplementation::Scalar(callback),
        destructor: Some(Arc::new(FuncDestructor::new(move || drop(wrapper)))),
    })
}

type ConnectCallback =
    fn(&mut dyn Fts3VtabHost, &Fts3SharedRegistry, Fts3ConnectArgs<'_>) -> DbResult<Fts3Table>;
type TableCallback = fn(&mut dyn Fts3SqlHost, &Fts3SharedRegistry, &mut Fts3Table) -> DbResult<()>;
type CursorCallback<T> = fn(&mut dyn Fts3SqlHost, &mut Fts3Table, &mut Fts3Cursor) -> DbResult<T>;
type BestIndexCallback = fn(&Fts3Table, &[Fts3Constraint], &[(i32, bool)]) -> DbResult<Fts3Plan>;
type FilterCallback = fn(
    &mut dyn Fts3SqlHost,
    &mut Fts3Table,
    &mut Fts3Cursor,
    i32,
    Option<bool>,
    &[FunctionValue<'_>],
) -> DbResult<()>;
type ColumnCallback = fn(
    &mut dyn Fts3SqlHost,
    &mut Fts3Table,
    &mut Fts3Cursor,
    Fts3CursorId,
    &mut dyn FunctionContext,
    i32,
) -> DbResult<()>;
type IntegrityCallback =
    fn(&mut dyn Fts3SqlHost, &mut Fts3Table, &[u8], &[u8], bool) -> DbResult<Option<Vec<u8>>>;

pub struct Fts3Module {
    pub version: u8,
    pub create: ConnectCallback,
    pub connect: ConnectCallback,
    pub best_index: BestIndexCallback,
    pub disconnect: TableCallback,
    pub destroy: TableCallback,
    pub open: fn(&Fts3Table) -> Fts3Cursor,
    pub close: fn(&mut dyn Fts3SqlHost, &mut Fts3Table, Fts3Cursor) -> DbResult<()>,
    pub filter: FilterCallback,
    pub next: CursorCallback<()>,
    pub eof: CursorCallback<bool>,
    pub column: ColumnCallback,
    pub rowid: fn(&Fts3Cursor) -> i64,
    pub update: peer_signatures::UpdateMethod,
    pub begin: fn(&mut dyn Fts3VtabHost, &mut Fts3Table) -> DbResult<()>,
    pub sync: fn(&mut dyn Fts3VtabHost, &mut Fts3Table) -> DbResult<()>,
    pub commit: fn(),
    pub rollback: fn(&mut Fts3Table),
    pub find_function: fn(&[u8]) -> Option<Fts3Function>,
    pub prepare_rename: fn(&mut dyn Fts3VtabHost, &mut Fts3Table, &[u8]) -> DbResult<Fts3Rename>,
    pub prepare_savepoint: fn(&mut Fts3Table, i32) -> DbResult<Option<FormattedString>>,
    pub finish_savepoint: fn(&mut Fts3Table, i32, DbResult<()>) -> DbResult<()>,
    pub release: fn(&mut Fts3Table, i32),
    pub rollback_to: fn(&mut Fts3Table, i32),
    pub shadow_name: fn(&[u8]) -> bool,
    pub integrity: IntegrityCallback,
}

pub const FTS3_MODULE: Fts3Module = Fts3Module {
    version: 4,
    create: fts3_create_method,
    connect: fts3_connect_method,
    best_index: fts3_best_index_method,
    disconnect: fts3_disconnect_method,
    destroy: fts3_destroy_method,
    open: fts3_open_method,
    close: fts3_close_method,
    filter: fts3_filter_method,
    next: fts3_next_method,
    eof: fts3_eof_method,
    column: fts3_column_method,
    rowid: fts3_rowid_method,
    update: fts3_update_method,
    begin: fts3_begin_method,
    sync: fts3_sync_method,
    commit: fts3_commit_method,
    rollback: fts3_rollback_method,
    find_function: fts3_find_function_method,
    prepare_rename: fts3_prepare_rename,
    prepare_savepoint: fts3_prepare_savepoint,
    finish_savepoint: fts3_finish_savepoint,
    release: fts3_release_method,
    rollback_to: fts3_rollback_to_method,
    shadow_name: fts3_shadow_name,
    integrity: fts3_integrity_method,
};

const _: peer_signatures::SegReaderCursor = fts3_seg_reader_cursor;
const _: peer_signatures::CreateHashFunction = fts3_create_hash_function;
const _: peer_signatures::ErrMsg = fts3_err_msg;
const _: peer_signatures::PutVarint = fts3_put_varint;
const _: peer_signatures::GetVarint = fts3_get_varint;
const _: peer_signatures::GetVarintU = fts3_get_varint_u;
const _: peer_signatures::GetVarint32 = fts3_get_varint32;
const _: peer_signatures::GetVarintBounded = fts3_get_varint_bounded;
const _: peer_signatures::VarintLen = fts3_varint_len;
const _: peer_signatures::FirstFilter = fts3_first_filter;
const _: peer_signatures::Dequote = fts3_dequote;
const _: peer_signatures::ReadInt = fts3_read_int;
const _: peer_signatures::CreateStatTable = fts3_create_stat_table;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_tokenizer::TokenizerRegistry;
    use core::sqliteint::ResolvedCollation;
    use core::vdbemem::Mem;
    use std::any::Any;
    use std::cell::Cell;
    use std::collections::BTreeMap;
    use std::sync::RwLock;

    #[test]
    fn evaluator_paths_share_the_registration_trait() {
        use crate::{fts3::part_02, fts3_eval};
        use std::any::TypeId;

        assert_eq!(
            TypeId::of::<dyn part_02::Fts3ModuleRegistry>(),
            TypeId::of::<dyn fts3_eval::Fts3ModuleRegistry>()
        );
    }

    #[test]
    fn varint_formats_distinguish_truncation_from_implicit_zero_padding() {
        let mut bytes = [0; FTS3_VARINT_MAX];
        for (value, repr) in [
            (0, &[0][..]),
            (127, &[127]),
            (128, &[0x80, 1]),
            (
                i64::MIN,
                &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 1],
            ),
            (
                -1,
                &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1],
            ),
        ] {
            let n = fts3_put_varint(&mut bytes, value).unwrap();
            assert_eq!(&bytes[..n], repr);
            assert_eq!(n, fts3_varint_len(value as u64));
            assert_eq!(fts3_get_varint(repr).unwrap(), (value, n));
        }
        assert_eq!(fts3_get_varint(&[0x82]).unwrap_err().code, FTS_CORRUPT_VTAB);
        assert_eq!(fts3_get_varint_bounded(&[0x82]), (2, 2));
        assert_eq!(fts3_get_varint_bounded(&[]), (0, 1));
        assert_eq!(fts3_get_varint32(&[0xff; 10]).unwrap(), (i32::MAX, 5));
        assert_eq!(
            fts3_put_varint(&mut bytes[..1], 128).unwrap_err().code,
            ResultCode::MISUSE
        );
        let mut end = 3;
        assert_eq!(
            fts3_get_reverse_varint(&[7, 0x80, 1], &mut end).unwrap(),
            128
        );
        assert_eq!(end, 1);
    }

    #[test]
    fn encoded_phrase_near_and_first_filters_preserve_column_boundaries() {
        // Left hits at 0 and 5 in column 0, and 2 in column 2.
        // Right hits at 1 and 4 in column 0, and 3 in column 2.
        let left = [2, 7, 1, 2, 4, 0];
        let right = [3, 5, 1, 2, 5, 0];
        assert_eq!(fts3_poslist_near_merge(&left, &right, 1, 1).unwrap(), right);
        assert_eq!(
            fts3_poslist_near_merge(&right, &left, 0, 1).unwrap(),
            [2, 1, 2, 4, 0]
        );

        let mut left_doc = vec![3];
        left_doc.extend_from_slice(&left);
        let mut right_doc = vec![3];
        right_doc.extend_from_slice(&right);
        right_doc.extend_from_slice(&[4, 2, 0]);
        fts3_doclist_phrase_merge(false, 1, &left_doc, &mut right_doc).unwrap();
        assert_eq!(right_doc, [3, 3, 1, 2, 5, 0]);

        let mut first = [0; 16];
        let len = fts3_first_filter(128, &[2, 0x82, 1, 1, 2, 3, 1, 5, 2], &mut first).unwrap();
        assert_eq!(&first[..len], [0x80, 1, 2, 1, 5, 2, 0]);
        assert_eq!(fts3_first_filter(5, &[4, 1, 2, 3], &mut first).unwrap(), 0);
        assert_eq!(
            fts3_first_filter(5, &[1, 0x80], &mut first)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        assert_eq!(
            fts3_reverse_poslist(&[3, 0x83, 1, 0, 0, 4, 7, 0], 8).unwrap(),
            6
        );
    }

    #[test]
    fn phrase_merge_stops_on_out_of_range_positions_without_losing_prior_hits() {
        let mut out_of_range = Vec::new();
        append_varint(&mut out_of_range, i64::from(i32::MAX) + 3).unwrap();
        out_of_range.push(POS_END);
        assert!(phrase_positions(&[2, 0], &out_of_range, 1)
            .unwrap()
            .is_empty());

        out_of_range.insert(0, 3);
        assert_eq!(phrase_positions(&[2, 0], &out_of_range, 1).unwrap(), [3, 0]);
        assert_eq!(
            phrase_positions(&[2, 0], &[3, 0x80], 1).unwrap_err().code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn prefix_accumulator_merges_descending_docids_without_signed_overflow() {
        let mut low = [0; FTS3_VARINT_MAX];
        let n = fts3_put_varint(&mut low, -1).unwrap();
        let low_doc = [&low[..n], &[3, 0]].concat();
        let mut terms = TermSelect::default();
        for doc in [&[1, 2, 0, 2, 2, 0][..], &low_doc, &[1, 3, 0]] {
            terms.merge(true, doc).unwrap();
        }
        let output = terms.finish(true).unwrap();
        assert_eq!(output, [1, 2, 3, 0, 2, 2, 3, 0]);
        assert_eq!(fts3_doclist_count_docids(&output).unwrap(), 2);
        assert_eq!(
            fts3_doclist_count_docids(&[1, 2]).unwrap_err().code,
            FTS_CORRUPT_VTAB
        );
        assert_eq!(
            doclist_or_merge(false, &[1, 2, 2, 0], &[1, 3, 0])
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn scan_bounds_use_numeric_type_without_coercing_real_syntax() {
        for (text, expected) in [
            (b"7".as_slice(), 7),
            (b"7.0", -1),
            (b"7e0", -1),
            (b"9223372036854775807", i64::MAX),
            (b"9223372036854775808", -1),
        ] {
            let cell = Mem::from_value(
                Value::Text {
                    bytes: text.to_vec(),
                    encoding: Encoding::Utf8,
                },
                Default::default(),
            );
            assert_eq!(
                docid_range(Some(cell.callback_value()), -1).unwrap(),
                expected
            );
        }
    }

    #[test]
    fn prefix_overflow_keeps_the_indexes_parsed_before_it() {
        let registry = registry();
        let mut host = TestHost::default();
        let table = fts3_connect_method(
            &mut host,
            &registry,
            args(&[b"fts4", b"main", b"terms", b"prefix='2,2147483648,4'"]),
        )
        .unwrap();
        assert_eq!(
            table
                .indexes
                .iter()
                .map(|index| index.prefix_len)
                .collect::<Vec<_>>(),
            [0, 2]
        );
        assert_eq!(
            prefix_parameter(b"2,,4").err().unwrap().code,
            ResultCode::ERROR
        );
    }

    type TestCell = Mem<'static>;
    #[derive(Default)]
    struct TestStatement {
        next: usize,
        row: Option<usize>,
        rows: Vec<Vec<TestCell>>,
        bound: Vec<(i32, Value)>,
    }

    #[derive(Default)]
    struct TestHost {
        sql: Vec<Vec<u8>>,
        plain_sql: Vec<Vec<u8>>,
        declarations: Vec<Vec<u8>>,
        finalized: Vec<StatementId>,
        statements: BTreeMap<u32, TestStatement>,
        content_columns: Vec<Vec<u8>>,
        segdirs: Vec<Vec<Value>>,
        indexed_segdirs: BTreeMap<i64, Vec<Value>>,
        blocks: BTreeMap<i64, Vec<u8>>,
        block: i64,
        blob_reads: Vec<i64>,
        denied_pragma: bool,
        denied_schema_source: bool,
        denied_flush: bool,
        fail: Option<(&'static [u8], ResultCode)>,
        content: Option<(i64, Vec<u8>)>,
        column_without_row: Cell<usize>,
        rowid: i64,
        checked_stat: Vec<Vec<u8>>,
    }

    fn test_row(values: Vec<Value>) -> Vec<TestCell> {
        values
            .into_iter()
            .map(|value| Mem::from_value(value, Default::default()))
            .collect()
    }

    impl TestHost {
        fn prepare(&mut self, sql: &[u8], from_ddl: bool) -> DbResult<StatementId> {
            self.sql.push(sql.to_vec());
            if self.denied_schema_source
                && from_ddl
                && sql.windows(b"'source'".len()).any(|w| w == b"'source'")
            {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "unsafe use of virtual table \"source\"",
                ));
            }
            if self.denied_flush && sql == b"INSERT INTO 'main'.'terms'('terms') VALUES('flush')" {
                return Err(DbError::new(ResultCode::AUTH, "not authorized"));
            }
            if let Some((prefix, code)) = self.fail {
                if sql.starts_with(prefix) {
                    return Err(DbError::new(code, "test prepare failed"));
                }
            }
            let rows = if sql.starts_with(b"PRAGMA") {
                if self.denied_pragma {
                    return Err(DbError::new(ResultCode::AUTH, "test pragma denied"));
                }
                vec![vec![Value::Integer(4096)]]
            } else if sql.starts_with(b"SELECT idx, start_block") {
                self.segdirs.clone()
            } else if sql.starts_with(b"SELECT (SELECT max(idx)") {
                vec![vec![Value::Null]]
            } else if sql.starts_with(b"SELECT coalesce((SELECT max(blockid)") {
                vec![vec![Value::Integer(1)]]
            } else if sql.starts_with(b"SELECT docid") || sql.starts_with(b"SELECT rowid") {
                self.content
                    .iter()
                    .map(|(id, body)| {
                        vec![
                            Value::Integer(*id),
                            Value::Text {
                                bytes: body.clone(),
                                encoding: Encoding::Utf8,
                            },
                        ]
                    })
                    .collect()
            } else {
                Vec::new()
            };
            let id = self.sql.len() as u32;
            self.statements.insert(
                id,
                TestStatement {
                    rows: rows.into_iter().map(test_row).collect(),
                    ..Default::default()
                },
            );
            Ok(StatementId(id))
        }
    }

    impl Fts3SqlHost for TestHost {
        fn prepare_from_ddl(
            &mut self,
            sql: &[u8],
            _: PrepareLifetime,
            _: PrepareVtabs,
        ) -> DbResult<StatementId> {
            self.prepare(sql, true)
        }

        fn bind(&mut self, statement: StatementId, index: i32, value: Value) -> DbResult<()> {
            self.statements
                .get_mut(&statement.0)
                .unwrap()
                .bound
                .push((index, value));
            Ok(())
        }

        fn step(&mut self, statement: StatementId) -> DbResult<Fts3Step> {
            let stmt = self.statements.get_mut(&statement.0).unwrap();
            if stmt.next == 0
                && !self.indexed_segdirs.is_empty()
                && self.sql[statement.0 as usize - 1].starts_with(b"SELECT idx, start_block")
            {
                let bound = |n| match stmt.bound.iter().rev().find(|(index, _)| *index == n) {
                    Some((_, Value::Integer(level))) => *level,
                    _ => panic!("missing segdir level"),
                };
                stmt.rows = self
                    .indexed_segdirs
                    .range(bound(1)..=bound(2))
                    .rev()
                    .map(|(_, row)| test_row(row.clone()))
                    .collect();
            }
            if stmt.next < stmt.rows.len() {
                stmt.row = Some(stmt.next);
                stmt.next += 1;
                Ok(Fts3Step::Row)
            } else {
                stmt.row = None;
                Ok(Fts3Step::Done)
            }
        }

        fn column(&self, statement: StatementId, column: i32) -> DbResult<FunctionValue<'_>> {
            let stmt = &self.statements[&statement.0];
            if stmt.row.is_none() {
                self.column_without_row
                    .set(self.column_without_row.get() + 1);
            }
            stmt.row
                .and_then(|row| stmt.rows[row].get(column as usize))
                .map(Mem::callback_value)
                .ok_or_else(|| DbError::new(ResultCode::RANGE, "no data in test column"))
        }

        fn reset(&mut self, statement: StatementId) -> DbResult<()> {
            let stmt = self.statements.get_mut(&statement.0).unwrap();
            stmt.next = 0;
            stmt.row = None;
            Ok(())
        }

        fn finalize(&mut self, statement: StatementId) -> DbResult<()> {
            self.finalized.push(statement);
            self.statements.remove(&statement.0).unwrap();
            Ok(())
        }

        fn last_insert_rowid(&self) -> i64 {
            self.rowid
        }

        fn open_read_blob(
            &mut self,
            _: &[u8],
            _: &[u8],
            column: &[u8],
            rowid: i64,
        ) -> DbResult<SegmentBlobId> {
            assert_eq!(column, b"block");
            let blob = SegmentBlobId(1);
            self.reopen_blob(blob, rowid)?;
            Ok(blob)
        }

        fn reopen_blob(&mut self, _: SegmentBlobId, rowid: i64) -> DbResult<()> {
            if !self.blocks.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "missing test blob"));
            }
            self.block = rowid;
            Ok(())
        }

        fn blob_len(&self, _: SegmentBlobId) -> DbResult<usize> {
            Ok(self.blocks[&self.block].len())
        }

        fn read_blob(
            &mut self,
            _: SegmentBlobId,
            offset: usize,
            output: &mut [u8],
        ) -> DbResult<()> {
            self.blob_reads.push(self.block);
            output.copy_from_slice(&self.blocks[&self.block][offset..offset + output.len()]);
            Ok(())
        }

        fn close_read_blob(&mut self, _: SegmentBlobId) {
            self.block = 0;
        }
    }

    impl Fts3VtabHost for TestHost {
        fn prepare_plain(&mut self, sql: &[u8]) -> DbResult<StatementId> {
            self.plain_sql.push(sql.to_vec());
            self.prepare(sql, false)
        }

        fn declare_fts3_vtab(
            &mut self,
            sql: &[u8],
            constraint_support: bool,
            innocuous: bool,
        ) -> DbResult<()> {
            assert!(constraint_support && innocuous);
            self.declarations.push(sql.to_vec());
            Ok(())
        }

        fn statement_column_names(&self, statement: StatementId) -> DbResult<Vec<Vec<u8>>> {
            assert!(self.statements.contains_key(&statement.0));
            Ok(self.content_columns.clone())
        }

        fn table_exists(&mut self, database: &[u8], table: &[u8]) -> DbResult<bool> {
            assert_eq!(database, b"main");
            self.checked_stat.push(table.to_vec());
            Ok(true)
        }

        fn set_last_insert_rowid(&mut self, rowid: i64) {
            self.rowid = rowid;
        }
    }

    fn savepoint(host: &mut TestHost, table: &mut Fts3Table, index: i32) -> DbResult<()> {
        let Some(sql) = (FTS3_MODULE.prepare_savepoint)(table, index)? else {
            return Ok(());
        };
        let result = (|| {
            let statement = host.prepare_plain(&sql)?;
            let update = (|| {
                assert_eq!(
                    &host.sql[statement.0 as usize - 1],
                    b"INSERT INTO 'main'.'terms'('terms') VALUES('flush')"
                );
                assert!(table.ignore_savepoint);
                assert!((FTS3_MODULE.prepare_savepoint)(table, 99)?.is_none());
                let mut args: Vec<_> = (0..table.columns.len() + 5)
                    .map(|_| Mem::default())
                    .collect();
                args[table.columns.len() + 2] = text_cell(b"flush");
                let args: Vec<_> = args.iter().map(Mem::callback_value).collect();
                (FTS3_MODULE.update)(host, table, ConflictAction::Abort, &args)?;
                Ok(())
            })();
            update.and(host.finalize(statement))
        })();
        (FTS3_MODULE.finish_savepoint)(table, index, result)
    }

    fn registry() -> Fts3SharedRegistry {
        Arc::new(RwLock::new(Fts3HashWrapper::new(Arc::new(
            TokenizerRegistry::with_simple_and_porter().unwrap(),
        ))))
    }

    fn text_cell(bytes: &[u8]) -> TestCell {
        Mem::from_value(
            Value::Text {
                bytes: bytes.to_vec(),
                encoding: Encoding::Utf8,
            },
            Default::default(),
        )
    }

    #[derive(Default)]
    struct TestResult {
        value: Option<Value>,
        error: Option<DbError>,
        aggregate: Option<Box<dyn Any + Send>>,
    }

    impl FunctionContext for TestResult {
        fn set_result(&mut self, value: Value) {
            self.value = Some(value);
        }

        fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>) {
            self.set_result(match encoding {
                Some(encoding) => Value::Text {
                    bytes: bytes.to_vec(),
                    encoding,
                },
                None => Value::Blob(bytes.to_vec()),
            });
        }

        fn set_result_pointer(
            &mut self,
            _: Box<dyn Any + Send + Sync>,
            _: &[u8],
            _: Option<FuncDestructor>,
        ) {
            unreachable!()
        }

        fn set_result_subtype(&mut self, _: u8) {}

        fn argument_subtype(&self, _: usize) -> Option<u8> {
            None
        }

        fn set_error(&mut self, error: DbError) {
            self.error = Some(error);
        }

        fn set_error_nomem(&mut self) {
            self.set_error(DbError::new(ResultCode::NOMEM, "out of memory"));
        }

        fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
            &mut self.aggregate
        }

        fn collation(&self) -> Option<ResolvedCollation<'_>> {
            None
        }
    }

    fn args<'a>(argv: &'a [&'a [u8]]) -> Fts3ConnectArgs<'a> {
        Fts3ConnectArgs {
            connection: ConnectionId(1),
            handle: VirtualTableId(2),
            argv,
        }
    }

    fn segdir(first: i64, last: i64, end: i64, root: Value) -> Vec<Value> {
        vec![
            Value::Integer(0),
            Value::Integer(first),
            Value::Integer(last),
            Value::Integer(end),
            root,
        ]
    }

    fn leaf(terms: &[(&[u8], &[u8])]) -> Vec<u8> {
        let mut bytes = vec![0];
        for (index, &(term, doclist)) in terms.iter().enumerate() {
            if index > 0 {
                bytes.push(0);
            }
            append_varint(&mut bytes, term.len() as i64).unwrap();
            bytes.extend_from_slice(term);
            append_varint(&mut bytes, doclist.len() as i64).unwrap();
            bytes.extend_from_slice(doclist);
        }
        bytes
    }

    fn match_cursor(
        host: &mut TestHost,
        table: &mut Fts3Table,
        query: &[u8],
        order: Option<bool>,
    ) -> Fts3Cursor {
        let mut cursor = (FTS3_MODULE.open)(table);
        (FTS3_MODULE.filter)(
            host,
            table,
            &mut cursor,
            i32::from(FTS3_FULLTEXT_SEARCH) + table.columns.len() as i32,
            order,
            &[text_cell(query).callback_value()],
        )
        .unwrap();
        cursor
    }

    fn match_rows(
        host: &mut TestHost,
        table: &mut Fts3Table,
        query: &[u8],
        order: Option<bool>,
    ) -> Vec<i64> {
        let mut cursor = match_cursor(host, table, query, order);
        let mut rows = Vec::new();
        while !(FTS3_MODULE.eof)(host, table, &mut cursor).unwrap() {
            rows.push((FTS3_MODULE.rowid)(&cursor));
            (FTS3_MODULE.next)(host, table, &mut cursor).unwrap();
        }
        rows
    }

    #[test]
    fn constructor_uses_native_shadow_schema_and_ignores_external_compression() {
        let registry = registry();
        let mut host = TestHost::default();
        let argv = [
            b"fts4".as_slice(),
            b"main",
            b"it'sfts",
            b"\"na\"\"me\" TEXT",
            b"languageid=lc",
            b"prefix='0,2,10000001,4'",
            b"notindexed='na\"me'",
            b"order=DESC",
            b"compress=zip",
            b"uncompress='un\"zip'",
            b"matchinfo=fts3",
        ];
        let mut table = (FTS3_MODULE.create)(&mut host, &registry, args(&argv)).unwrap();
        assert_eq!(host.sql[0], b"CREATE TABLE 'main'.'it''sfts_content'(docid INTEGER PRIMARY KEY, 'c0na\"me', langid)");
        assert!(host
            .sql
            .iter()
            .any(|sql| sql.starts_with(b"CREATE TABLE IF NOT EXISTS 'main'.'it''sfts_stat'")));
        assert!(!host
            .sql
            .iter()
            .any(|sql| sql.windows(8).any(|s| s == b"_docsize")));
        assert_eq!(
            host.declarations[0],
            b"CREATE TABLE x('na\"me',  'it''sfts' HIDDEN, docid HIDDEN, 'lc' HIDDEN)"
        );
        assert_eq!(
            table.read_expr_list,
            b"docid,\"un\"\"zip\"(x.'c0na\"me'), x.'langid' FROM 'main'.'it''sfts_content' AS x"
        );
        assert_eq!(table.write_expr_list, b"?,\"zip\"(?), ?");
        assert_eq!(table.node_size, 4096 - 35);
        assert_eq!(table.not_indexed, [true]);
        assert!(table.descending_index);
        assert_eq!(
            table
                .indexes
                .iter()
                .map(|index| index.prefix_len)
                .collect::<Vec<_>>(),
            [0, 2, 4]
        );
        assert_eq!(
            registry.read().unwrap().connected_tables().next(),
            Some(table.handle)
        );
        (FTS3_MODULE.disconnect)(&mut host, &registry, &mut table).unwrap();
        assert_eq!(registry.read().unwrap().connected_tables().next(), None);

        let mut host = TestHost {
            denied_pragma: true,
            content_columns: vec![b"body".to_vec(), b"lang".to_vec()],
            ..Default::default()
        };
        let argv = [
            b"fts4".as_slice(),
            b"main",
            b"terms",
            b"content=source",
            b"languageid=LANG",
            b"compress=ignored",
        ];
        let mut table = (FTS3_MODULE.create)(&mut host, &registry, args(&argv)).unwrap();
        assert_eq!(host.sql[0], b"SELECT * FROM 'main'.'source'");
        assert_eq!(table.columns, [b"body"]);
        assert_eq!(
            table.read_expr_list,
            b"rowid, x.'body', x.'LANG' FROM 'main'.'source' AS x"
        );
        assert_eq!(table.page_size, 1024);
        (FTS3_MODULE.destroy)(&mut host, &registry, &mut table).unwrap();
        assert!(!host.sql.iter().any(|sql| sql.ends_with(b"_content';")));
    }

    #[test]
    fn external_content_metadata_uses_plain_prepare_but_reads_apply_schema_security() {
        for init in [FTS3_MODULE.create, FTS3_MODULE.connect] {
            let mut host = TestHost {
                denied_schema_source: true,
                content_columns: vec![b"body".to_vec()],
                ..Default::default()
            };
            let argv: &[&[u8]] = &[b"fts4", b"main", b"terms", b"content=source"];
            let mut table = init(&mut host, &registry(), args(argv)).unwrap();
            assert_eq!(host.plain_sql, [b"SELECT * FROM 'main'.'source'"]);
            assert_eq!(table.columns, [b"body"]);
            let mut cursor = (FTS3_MODULE.open)(&table);
            let error = (FTS3_MODULE.filter)(
                &mut host,
                &mut table,
                &mut cursor,
                i32::from(FTS3_FULLSCAN_SEARCH),
                None,
                &[],
            )
            .unwrap_err();
            assert_eq!(error, DbError::new(ResultCode::ERROR, "SQL logic error"));
            assert_eq!(host.plain_sql, [b"SELECT * FROM 'main'.'source'"]);
            assert!(cursor.statement.is_none());
        }
    }

    #[test]
    fn planner_indexes_arguments_and_declines_unusable_match() {
        use Fts3ConstraintOp::{Eq, Gt, Le, Match};
        let mut host = TestHost::default();
        let registry = registry();
        let table =
            fts3_connect_method(&mut host, &registry, args(&[b"fts3", b"main", b"terms"])).unwrap();
        let constraints = [
            Fts3Constraint {
                column: 3,
                op: Eq,
                usable: true,
            },
            Fts3Constraint {
                column: -1,
                op: Gt,
                usable: true,
            },
            Fts3Constraint {
                column: 2,
                op: Le,
                usable: true,
            },
            Fts3Constraint {
                column: 2,
                op: Eq,
                usable: true,
            },
            Fts3Constraint {
                column: 0,
                op: Match,
                usable: true,
            },
        ];
        let plan = fts3_best_index_method(&table, &constraints, &[(2, true)]).unwrap();
        assert_eq!(
            plan.index,
            i32::from(FTS3_FULLTEXT_SEARCH)
                | FTS3_HAVE_LANGID
                | FTS3_HAVE_DOCID_GE
                | FTS3_HAVE_DOCID_LE
        );
        assert_eq!(
            plan.arguments
                .map(|arg| arg.map(|a| (a.constraint, a.omit))),
            [
                Some((4, true)),
                Some((0, false)),
                Some((1, false)),
                Some((2, false))
            ]
        );
        assert_eq!(plan.order, Some(true));
        assert!(
            fts3_best_index_method(&table, &constraints[3..4], &[])
                .unwrap()
                .unique
        );
        let mut constraints = constraints;
        constraints[4].usable = false;
        let plan = fts3_best_index_method(&table, &constraints, &[(2, true)]).unwrap();
        assert_eq!(plan.estimated_rows, Some(1 << 50));
        assert_eq!(plan.arguments, [None; 4]);
        assert_eq!(plan.order, None);
    }

    #[test]
    fn match_filter_walks_segments_then_lazily_seeks_and_caches_content() {
        let mut host = TestHost {
            content: Some((7, b"cat".to_vec())),
            segdirs: vec![vec![
                Value::Integer(0),
                Value::Integer(12),
                Value::Integer(13),
                Value::Integer(15),
                Value::Blob(b"\x02\x0e\x01d".to_vec()),
            ]],
            blocks: [
                (14, b"\x01\x0c".to_vec()),
                (12, b"\0\x03cat\x03\x07\x02\0".to_vec()),
            ]
            .into(),
            ..Default::default()
        };
        let registry = registry();
        let mut table =
            fts3_connect_method(&mut host, &registry, args(&[b"fts3", b"main", b"terms"])).unwrap();
        let mut cursor = fts3_open_method(&table);
        let query = Mem::from_value(
            Value::Text {
                bytes: b"cat".to_vec(),
                encoding: Encoding::Utf8,
            },
            Default::default(),
        );
        fts3_filter_method(
            &mut host,
            &mut table,
            &mut cursor,
            i32::from(FTS3_FULLTEXT_SEARCH),
            None,
            &[query.callback_value()],
        )
        .unwrap();
        assert_eq!(host.blob_reads, [14, 12]);
        assert_eq!(fts3_rowid_method(&cursor), 7);
        assert!(cursor.require_seek);
        assert!(fts3_cursor_seek(&mut host, &mut table, &mut cursor).unwrap());
        let stmt = cursor.statement.unwrap();
        assert_eq!(host.statements[&stmt.0].bound, [(1, Value::Integer(7))]);
        fts3_next_method(&mut host, &mut table, &mut cursor).unwrap();
        assert!(fts3_eof_method(&mut host, &mut table, &mut cursor).unwrap());
        assert_eq!(table.seek_statement, Some(stmt));
        assert!(cursor.statement.is_none());

        assert_eq!(
            scan_interior_node(b"ca", b"\x01\x0c\x03cat\x02\x01r\x00\x01d", true, true).unwrap(),
            (1, Some(12), Some(14))
        );
        assert_eq!(
            scan_interior_node(b"cz", b"\x01\x0c\x01b\x02\x01z", true, true)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        assert_eq!(
            select_leaf(&mut host, &mut table, b"a", b"\x31\x01", true, false, 50)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn segment_root_text_is_transcoded_before_the_match_reader_uses_it() {
        let root = b"\x02\x0e\x01d";
        let mut host = TestHost {
            segdirs: vec![segdir(
                12,
                13,
                15,
                Value::Text {
                    bytes: root.iter().flat_map(|&byte| [0, byte]).collect(),
                    encoding: Encoding::Utf16Be,
                },
            )],
            blocks: [
                (14, b"\x01\x0c".to_vec()),
                (12, leaf(&[(b"cat", &[7, 2, 0])])),
            ]
            .into(),
            ..Default::default()
        };
        let mut table =
            (FTS3_MODULE.connect)(&mut host, &registry(), args(&[b"fts3", b"main", b"terms"]))
                .unwrap();
        assert_eq!(match_rows(&mut host, &mut table, b"cat", None), [7]);
        assert_eq!(host.blob_reads, [14, 12]);
    }

    #[test]
    fn match_callbacks_combine_longer_prefix_index_with_exact_main_index() {
        let mut exact = leaf(&[(b"alpha", &[1, 2, 0])]);
        assert_eq!(exact.pop(), Some(0));
        let mut host = TestHost {
            indexed_segdirs: [
                (
                    0,
                    segdir(
                        0,
                        0,
                        0,
                        Value::BlobWithZeros {
                            prefix: exact,
                            tail: 1,
                        },
                    ),
                ),
                (
                    1024,
                    segdir(
                        0,
                        0,
                        0,
                        Value::Blob(leaf(&[(b"alphab", &[2, 2, 0, 1, 2, 0])])),
                    ),
                ),
                (
                    1025,
                    segdir(0, 0, 0, Value::Blob(leaf(&[(b"alphac", &[3, 4, 0])]))),
                ),
            ]
            .into(),
            ..Default::default()
        };
        let mut table = (FTS3_MODULE.connect)(
            &mut host,
            &registry(),
            args(&[b"fts4", b"main", b"terms", b"prefix=6"]),
        )
        .unwrap();
        assert_eq!(
            match_rows(&mut host, &mut table, b"alpha*", None),
            [1, 2, 3]
        );
        assert_eq!(match_rows(&mut host, &mut table, b"alpha", None), [1]);
    }

    #[test]
    fn match_callbacks_merge_phrases_and_near_in_both_scan_orders() {
        let invalid = i64::from(i32::MAX) + 3;
        let mut left = vec![1, 2, 0, 1, 2, 0, 1, 6, 0, 1];
        append_varint(&mut left, invalid).unwrap();
        left.push(0);
        let mut right = vec![1, 3];
        append_varint(&mut right, invalid).unwrap();
        right.extend_from_slice(&[0, 1, 5, 0, 1, 5, 0, 1, 3, 0]);
        let mut host = TestHost {
            segdirs: vec![segdir(
                0,
                0,
                0,
                Value::Blob(leaf(&[(b"a", &left), (b"b", &right)])),
            )],
            ..Default::default()
        };
        let mut table =
            (FTS3_MODULE.connect)(&mut host, &registry(), args(&[b"fts3", b"main", b"terms"]))
                .unwrap();
        for (order, near_rows) in [(false, [1, 3]), (true, [3, 1])] {
            assert_eq!(
                match_rows(&mut host, &mut table, b"\"a b\"", Some(order)),
                [1]
            );
            assert_eq!(
                match_rows(&mut host, &mut table, b"a NEAR/0 b", Some(order)),
                near_rows
            );
        }
    }

    #[test]
    fn committed_near_offsets_and_or_matchinfo_preserve_the_live_cursor() {
        let mut host = TestHost {
            segdirs: vec![segdir(
                0,
                0,
                0,
                Value::Blob(leaf(&[
                    (b"a", &[1, 2, 0, 2, 2, 0]),
                    (b"b", &[1, 3, 5, 0, 2, 3, 0]),
                    (b"c", &[2, 2, 0, 2, 2, 0]),
                ])),
            )],
            ..Default::default()
        };
        let mut table = (FTS3_MODULE.connect)(
            &mut host,
            &registry(),
            args(&[b"fts3", b"main", b"terms", b"body"]),
        )
        .unwrap();
        let id = Fts3CursorId(1);
        let mut arg = Mem::default();
        arg.set_pointer(id, CURSOR_TAG, None).unwrap();
        let xy = text_cell(b"xy");
        for (descending, rows) in [(false, [1, 2, 3, 4]), (true, [4, 3, 2, 1])] {
            let mut cursor =
                match_cursor(&mut host, &mut table, b"a NEAR/0 b OR c", Some(descending));
            for row in rows {
                assert!(!cursor.eof);
                assert_eq!(cursor.previous_id, row);
                let (content, offsets, stats) = match row {
                    1 => (
                        b"a b x x b".as_slice(),
                        b"0 0 0 1 0 1 2 1".as_slice(),
                        [1, 2, 2, 1, 2, 2, 0, 2, 2, 1, 1, 0],
                    ),
                    3 => (
                        b"a b".as_slice(),
                        b"0 0 0 1 0 1 2 1".as_slice(),
                        [1, 2, 2, 1, 2, 2, 0, 2, 2, 1, 1, 0],
                    ),
                    _ => (
                        b"c".as_slice(),
                        b"0 2 0 1".as_slice(),
                        [0, 2, 2, 0, 2, 2, 1, 2, 2, 0, 0, 1],
                    ),
                };
                host.content = Some((row, content.to_vec()));
                let mut result = TestResult::default();
                offsets_func(
                    &mut result,
                    &mut host,
                    &mut table,
                    &mut cursor,
                    id,
                    &[arg.callback_value()],
                );
                assert_eq!(result.error, None);
                assert_eq!(
                    result.value,
                    Some(Value::Text {
                        bytes: offsets.to_vec(),
                        encoding: Encoding::Utf8
                    })
                );
                if row == rows[0] {
                    let tree = cursor.expression.as_ref().unwrap();
                    let root = &tree.nodes[tree.root.0];
                    let ahead = if descending {
                        tree.nodes[root.left.unwrap().0].right.unwrap()
                    } else {
                        root.right.unwrap()
                    };
                    let node = &tree.nodes[ahead.0];
                    assert_eq!(node.docid, rows[1]);
                    assert!(node.phrase.as_ref().unwrap().or_positions.is_some());
                }
                let mut result = TestResult::default();
                matchinfo_func(
                    &mut result,
                    &mut host,
                    &mut table,
                    &mut cursor,
                    id,
                    &[arg.callback_value(), xy.callback_value()],
                );
                assert_eq!(result.error, None);
                let Some(Value::Blob(blob)) = result.value else {
                    panic!("expected matchinfo blob")
                };
                assert_eq!(
                    blob,
                    stats
                        .into_iter()
                        .flat_map(u32::to_ne_bytes)
                        .collect::<Vec<_>>()
                );
                (FTS3_MODULE.next)(&mut host, &mut table, &mut cursor).unwrap();
            }
            assert!(cursor.eof);
            (FTS3_MODULE.close)(&mut host, &mut table, cursor).unwrap();
        }
    }

    #[test]
    fn offsets_recovers_an_or_phrase_hit_from_an_advanced_and_branch() {
        let mut host = TestHost {
            segdirs: vec![segdir(
                0,
                0,
                0,
                Value::Blob(leaf(&[
                    (b"a", &[1, 2, 0, 1, 2, 0]),
                    (b"b", &[2, 3, 0]),
                    (b"c", &[1, 3, 0]),
                ])),
            )],
            content: Some((1, b"a c".to_vec())),
            ..Default::default()
        };
        let mut table = (FTS3_MODULE.connect)(
            &mut host,
            &registry(),
            args(&[b"fts3", b"main", b"terms", b"body"]),
        )
        .unwrap();
        let mut cursor = (FTS3_MODULE.open)(&table);
        cursor.search = FTS3_FULLTEXT_SEARCH + table.columns.len() as i16;
        cursor.min_docid = i64::MIN;
        cursor.max_docid = i64::MAX;
        cursor.expression = crate::fts3_expr::fts3_expr_parse_with_syntax(
            &table.tokenizer,
            0,
            &table.columns,
            table.fts4,
            table.columns.len() as i32,
            b"(a AND b) OR c",
            true,
        )
        .unwrap();
        eval_start_with_term_reader(
            &mut host,
            &mut table,
            &mut cursor,
            &mut fts3_term_seg_reader_cursor,
        )
        .unwrap();
        (FTS3_MODULE.next)(&mut host, &mut table, &mut cursor).unwrap();
        assert_eq!((cursor.eof, cursor.previous_id), (false, 1));
        let tree = cursor.expression.as_ref().unwrap();
        let and = &tree.nodes[tree.nodes[tree.root.0].left.unwrap().0];
        let a = &tree.nodes[and.left.unwrap().0];
        assert_eq!((and.docid, a.docid), (2, 2));

        let id = Fts3CursorId(1);
        let mut arg = Mem::default();
        arg.set_pointer(id, CURSOR_TAG, None).unwrap();
        let mut result = TestResult::default();
        offsets_func(
            &mut result,
            &mut host,
            &mut table,
            &mut cursor,
            id,
            &[arg.callback_value()],
        );
        assert_eq!(result.error, None);
        assert_eq!(
            result.value,
            Some(Value::Text {
                bytes: b"0 0 0 1 0 2 2 1".to_vec(),
                encoding: Encoding::Utf8,
            })
        );
        (FTS3_MODULE.next)(&mut host, &mut table, &mut cursor).unwrap();
        assert_eq!((cursor.eof, cursor.previous_id), (false, 2));
        (FTS3_MODULE.next)(&mut host, &mut table, &mut cursor).unwrap();
        assert!(cursor.eof);
        (FTS3_MODULE.close)(&mut host, &mut table, cursor).unwrap();
    }

    #[test]
    fn stale_external_content_is_null_for_repeated_columns_and_auxiliary_functions() {
        let mut host = TestHost {
            segdirs: vec![segdir(
                0,
                0,
                0,
                Value::Blob(leaf(&[
                    (b"cat", &[7, 2, 0]),
                    // First position 3, followed by the signed delta -1.
                    (b"dog", &[7, 5, 0x81, 0, 0]),
                ])),
            )],
            ..Default::default()
        };
        let mut table = (FTS3_MODULE.connect)(
            &mut host,
            &registry(),
            args(&[
                b"fts4",
                b"main",
                b"terms",
                b"body",
                b"extra",
                b"content=source",
            ]),
        )
        .unwrap();
        let id = Fts3CursorId(1);
        let mut arg = Mem::default();
        arg.set_pointer(id, CURSOR_TAG, None).unwrap();
        for term in [b"cat", b"dog"] {
            let mut cursor = match_cursor(&mut host, &mut table, term, None);
            assert!(!cursor.eof);
            assert_eq!((FTS3_MODULE.rowid)(&cursor), 7);
            for column in [0, 1, 0] {
                let mut result = TestResult::default();
                (FTS3_MODULE.column)(&mut host, &mut table, &mut cursor, id, &mut result, column)
                    .unwrap();
                assert_eq!(result.value, Some(Value::Null));
            }
            for name in [b"snippet".as_slice(), b"offsets"] {
                let mut result = TestResult::default();
                (FTS3_MODULE.find_function)(name).unwrap()(
                    &mut result,
                    &mut host,
                    &mut table,
                    &mut cursor,
                    id,
                    &[arg.callback_value()],
                );
                assert_eq!(result.error, None, "{name:?} for {term:?}");
                assert_eq!(result.value, Some(Value::Null));
            }
            (FTS3_MODULE.close)(&mut host, &mut table, cursor).unwrap();
        }
        assert_eq!(host.column_without_row.get(), 0);
    }

    #[test]
    fn stale_external_content_does_not_hide_auxiliary_index_corruption() {
        // The second rowid wraps backwards in an ascending posting list.
        let mut unordered = vec![7, 2, 0];
        append_varint(&mut unordered, -1).unwrap();
        unordered.extend_from_slice(&[2, 0]);
        for (name, doclist) in [
            (b"snippet".as_slice(), &[7, 0x81, 0, 0][..]),
            (b"offsets", unordered.as_slice()),
        ] {
            let mut host = TestHost {
                segdirs: vec![segdir(0, 0, 0, Value::Blob(leaf(&[(b"cat", doclist)])))],
                ..Default::default()
            };
            let mut table = (FTS3_MODULE.connect)(
                &mut host,
                &registry(),
                args(&[b"fts4", b"main", b"terms", b"body", b"content=source"]),
            )
            .unwrap();
            let mut cursor = match_cursor(&mut host, &mut table, b"cat", None);
            assert!(!cursor.eof);
            assert_eq!((FTS3_MODULE.rowid)(&cursor), 7);
            let id = Fts3CursorId(1);
            let mut arg = Mem::default();
            arg.set_pointer(id, CURSOR_TAG, None).unwrap();
            let mut result = TestResult::default();
            (FTS3_MODULE.find_function)(name).unwrap()(
                &mut result,
                &mut host,
                &mut table,
                &mut cursor,
                id,
                &[arg.callback_value()],
            );
            assert_eq!(
                result.error,
                Some(DbError::new(
                    FTS_CORRUPT_VTAB,
                    "database disk image is malformed"
                )),
                "{}",
                std::str::from_utf8(name).unwrap()
            );
            assert_eq!(host.column_without_row.get(), 0);
        }
    }

    #[test]
    fn auxiliary_callbacks_keep_argument_diagnostics_and_canonicalize_operation_errors() {
        let mut host = TestHost {
            segdirs: vec![segdir(0, 0, 0, Value::Blob(leaf(&[(b"cat", &[7, 2, 0])])))],
            fail: Some((b"SAVEPOINT fts3", ResultCode(266))),
            ..Default::default()
        };
        let mut table =
            (FTS3_MODULE.connect)(&mut host, &registry(), args(&[b"fts3", b"main", b"terms"]))
                .unwrap();
        let id = Fts3CursorId(1);
        let mut arg = Mem::default();
        arg.set_pointer(id, CURSOR_TAG, None).unwrap();
        for (name, code, message) in [
            (
                b"snippet".as_slice(),
                FTS_CORRUPT_VTAB,
                "database disk image is malformed",
            ),
            (
                b"offsets",
                FTS_CORRUPT_VTAB,
                "database disk image is malformed",
            ),
            (b"optimize", ResultCode(266), "disk I/O error"),
        ] {
            let mut cursor = match_cursor(&mut host, &mut table, b"cat", None);
            let call = (FTS3_MODULE.find_function)(name).unwrap();
            let mut result = TestResult::default();
            call(
                &mut result,
                &mut host,
                &mut table,
                &mut cursor,
                id,
                &[arg.callback_value()],
            );
            assert_eq!(result.error, Some(DbError::new(code, message)));
            let mut result = TestResult::default();
            call(
                &mut result,
                &mut host,
                &mut table,
                &mut cursor,
                id,
                &[Mem::default().callback_value()],
            );
            assert_eq!(
                result.error.unwrap(),
                DbError::new(
                    ResultCode::ERROR,
                    format!(
                        "illegal first argument to {}",
                        std::str::from_utf8(name).unwrap()
                    )
                )
            );
            (FTS3_MODULE.close)(&mut host, &mut table, cursor).unwrap();
        }
    }

    #[test]
    fn savepoint_flush_respects_nested_insert_authorization_and_reentry() {
        let mut host = TestHost {
            denied_flush: true,
            ..Default::default()
        };
        let mut table =
            (FTS3_MODULE.connect)(&mut host, &registry(), args(&[b"fts3", b"main", b"terms"]))
                .unwrap();
        (FTS3_MODULE.begin)(&mut host, &mut table).unwrap();
        savepoint(&mut host, &mut table, 0).unwrap();
        assert!(host.plain_sql.is_empty());
        write::fts3_pending_terms_docid(&mut host, &mut table, false, 0, 7).unwrap();
        let mut words = 0;
        write::fts3_pending_terms_add(&mut table, 0, Some(b"cat"), 0, &mut words).unwrap();
        let writes = table.writes;
        let flush = b"INSERT INTO 'main'.'terms'('terms') VALUES('flush')";
        assert_eq!(
            savepoint(&mut host, &mut table, 1).unwrap_err(),
            DbError::new(ResultCode::AUTH, "not authorized")
        );
        assert_eq!(host.plain_sql, [flush]);
        assert_eq!(table.savepoint, 1);
        assert!(!table.ignore_savepoint);
        assert!(!table.indexes[0].pending.is_empty());
        assert_eq!(table.writes, writes);
        assert!(!host.sql.iter().any(|sql| sql.starts_with(b"REPLACE INTO")));

        host.denied_flush = false;
        savepoint(&mut host, &mut table, 1).unwrap();
        assert_eq!(host.plain_sql, [flush, flush]);
        assert_eq!(table.savepoint, 2);
        assert!(!table.ignore_savepoint);
        assert!(table.indexes[0].pending.is_empty());
        assert_eq!(table.writes, writes + 1);
        assert!(host
            .sql
            .iter()
            .any(|sql| sql.starts_with(b"REPLACE INTO 'main'.'terms_segdir'")));
    }

    #[test]
    fn seek_distinguishes_index_corruption_from_concurrent_or_external_changes() {
        let registry = registry();
        let mut host = TestHost::default();
        let mut table =
            fts3_connect_method(&mut host, &registry, args(&[b"fts3", b"main", b"terms"])).unwrap();
        let mut cursor = fts3_open_method(&table);
        cursor.require_seek = true;
        assert_eq!(
            fts3_cursor_seek(&mut host, &mut table, &mut cursor)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        assert!(cursor.eof);
        table.writes += 1;
        cursor.eof = false;
        cursor.require_seek = true;
        assert!(!fts3_cursor_seek(&mut host, &mut table, &mut cursor).unwrap());
        assert!(!cursor.eof);
        fts3_close_method(&mut host, &mut table, cursor).unwrap();
    }

    #[test]
    fn failed_shadow_rename_restores_savepoint_handling() {
        let mut host = TestHost {
            fail: Some((b"ALTER TABLE 'main'.'terms_segments'", ResultCode::BUSY)),
            ..Default::default()
        };
        let mut table =
            (FTS3_MODULE.connect)(&mut host, &registry(), args(&[b"fts3", b"main", b"terms"]))
                .unwrap();
        (FTS3_MODULE.begin)(&mut host, &mut table).unwrap();
        assert_eq!(host.checked_stat, [b"terms_stat"]);
        let rename = (FTS3_MODULE.prepare_rename)(&mut host, &mut table, b"new").unwrap();
        savepoint(&mut host, &mut table, 0).unwrap();
        assert_eq!(table.savepoint, 0);
        let result = rename.execute(&mut host);
        rename.finish(&mut table);
        assert_eq!(result.unwrap_err().code, ResultCode::BUSY);
        assert_eq!(
            host.plain_sql,
            [
                b"ALTER TABLE 'main'.'terms_content' RENAME TO 'new_content';".as_slice(),
                b"ALTER TABLE 'main'.'terms_stat' RENAME TO 'new_stat';",
                b"ALTER TABLE 'main'.'terms_segments' RENAME TO 'new_segments';",
            ]
        );
        savepoint(&mut host, &mut table, 0).unwrap();
        assert_eq!(table.savepoint, 1);
        assert_eq!(table.name, b"terms");
    }

    #[test]
    fn integrity_reports_generic_errors_and_preserves_extended_sql_errors() {
        let registry = registry();
        let mut host = TestHost::default();
        let mut table =
            fts3_connect_method(&mut host, &registry, args(&[b"fts4", b"main", b"terms"])).unwrap();
        for (code, message) in [
            (
                ResultCode::ERROR,
                b"unable to validate the inverted index for FTS4 table main.terms: SQL logic error"
                    .as_slice(),
            ),
            (
                ResultCode(ResultCode::CORRUPT.0 | (2 << 8)),
                b"unable to validate the inverted index for FTS4 table main.terms: database disk image is malformed",
            ),
            (
                FTS_CORRUPT_VTAB,
                b"malformed inverted index for FTS4 table main.terms",
            ),
        ] {
            host.fail = Some((b"SELECT ? UNION", code));
            let report = (FTS3_MODULE.integrity)(&mut host, &mut table, b"main", b"terms", false)
                .unwrap();
            assert_eq!(report.as_deref(), Some(message));
        }
        host.fail = Some((b"SELECT ? UNION", ResultCode::ERROR_MISSING_COLLSEQ));
        assert_eq!(
            (FTS3_MODULE.integrity)(&mut host, &mut table, b"main", b"terms", false).unwrap_err(),
            DbError::new(ResultCode::ERROR_MISSING_COLLSEQ, "test prepare failed")
        );
    }
}
