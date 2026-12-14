//! FTS3/4 incremental segment merges, integrity checks and update callbacks.

use super::part_01::*;
use crate::fts3_expr::fts3_open_tokenizer;
use crate::fts3_tokenizer::{Token, TokenizerCursor, TokenizerInput};
use crate::fts3int::*;
use core::sqliteint::{
    ConflictAction, DbError, DbResult, Encoding, FunctionValue, ResultCode, Value,
};
use std::cmp::Ordering;

const _: peer_signatures::Incrmerge = fts3_incrmerge;
const _: peer_signatures::IntegrityCheck = fts3_integrity_check;
const _: peer_signatures::CacheDeferredDoclists = fts3_cache_deferred_doclists;
const _: peer_signatures::DeferToken = fts3_defer_token;
const _: peer_signatures::DeferredTokenList = fts3_deferred_token_list;
const _: peer_signatures::FreeDeferredDoclists = fts3_free_deferred_doclists;
const _: peer_signatures::FreeDeferredTokens = fts3_free_deferred_tokens;
const _: peer_signatures::UpdateMethod = fts3_update_method;
const _: peer_signatures::Optimize = fts3_optimize;

fn fts3_term_cmp(lhs: &[u8], rhs: &[u8]) -> Ordering {
    lhs.cmp(rhs)
}

fn fts3_start_node(node: &mut Blob, height: u8, child: i64) -> DbResult<()> {
    if (height == 0 && child != 0) || (height != 0 && child <= 0) {
        return Err(corrupt("invalid FTS3 node child"));
    }
    blob_grow_buffer(node, 1 + varint_len(child as u64))?;
    node.bytes.clear();
    node.bytes.push(height);
    if child != 0 {
        put_varint(&mut node.bytes, child as u64);
    }
    Ok(())
}

fn fts3_append_to_node(
    node: &mut Blob,
    previous: &mut Blob,
    term: &[u8],
    doclist: Option<&[u8]>,
) -> DbResult<()> {
    if node.bytes.first().map(|&h| h == 0) != Some(doclist.is_some()) {
        return Err(corrupt("invalid FTS3 node entry type"));
    }
    let prefix = fts3_prefix_compress(&previous.bytes, term);
    let suffix = &term[prefix..];
    if suffix.is_empty() {
        return Err(corrupt("empty FTS3 term suffix"));
    }
    let space = match doclist {
        Some(list) => leaf_entry_size(prefix, suffix.len(), list.len())?,
        None => suffix
            .len()
            .checked_add(varint_len(prefix as u64) + varint_len(suffix.len() as u64))
            .ok_or_else(oom)?,
    };
    blob_grow_buffer(node, node.bytes.len().checked_add(space).ok_or_else(oom)?)?;
    blob_grow_buffer(previous, term.len())?;
    if !previous.bytes.is_empty() {
        put_varint(&mut node.bytes, prefix as u64);
    }
    put_varint(&mut node.bytes, suffix.len() as u64);
    node.bytes.extend_from_slice(suffix);
    if let Some(list) = doclist {
        put_varint(&mut node.bytes, list.len() as u64);
        node.bytes.extend_from_slice(list);
    }
    previous.bytes.clear();
    previous.bytes.extend_from_slice(term);
    Ok(())
}

fn fts3_incrmerge_push(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    writer: &mut IncrmergeWriter,
    term: &[u8],
) -> DbResult<()> {
    let mut child = writer.nodes[0].block_id;
    for (height, node) in writer.nodes.iter_mut().enumerate().skip(1) {
        let prefix = fts3_prefix_compress(&node.key.bytes, term);
        let suffix = term.len() - prefix;
        if suffix == 0 {
            return Err(corrupt("empty FTS3 separator suffix"));
        }
        let size = node.block.bytes.len() as u64
            + varint_len(prefix as u64) as u64
            + varint_len(suffix as u64) as u64
            + suffix as u64;
        if node.key.bytes.is_empty() || size <= table.node_size.max(0) as u64 {
            if node.block.bytes.is_empty() {
                fts3_start_node(&mut node.block, height as u8, child)?;
            }
            return fts3_append_to_node(&mut node.block, &mut node.key, term, None);
        }
        fts3_write_segment(host, table, node.block_id, Some(&node.block.bytes))?;
        fts3_start_node(&mut node.block, height as u8, next_block(child)?)?;
        child = node.block_id;
        node.block_id = next_block(node.block_id)?;
        node.key.bytes.clear();
    }
    Err(corrupt("FTS3 appendable segment exceeds maximum height"))
}

fn fts3_incrmerge_append(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    writer: &mut IncrmergeWriter,
    cursor: &Fts3MultiSegReader,
) -> DbResult<()> {
    let term = &cursor.term;
    let doclist = &cursor.doclist;
    let leaf = &writer.nodes[0];
    let prefix = fts3_prefix_compress(&leaf.key.bytes, term);
    if prefix == term.len() {
        return Err(corrupt("empty FTS3 leaf suffix"));
    }
    let mut space = leaf_entry_size(prefix, term.len() - prefix, doclist.len())?;
    let leaf_limit = writer
        .first
        .checked_add(writer.leaf_estimate)
        .ok_or_else(|| corrupt("invalid FTS3 leaf reservation"))?;
    if !leaf.block.bytes.is_empty()
        && leaf.block.bytes.len().saturating_add(space) > table.node_size.max(0) as usize
        && leaf.block_id < leaf_limit
    {
        fts3_write_segment(host, table, leaf.block_id, Some(&leaf.block.bytes))?;
        writer.work += 1;
        fts3_incrmerge_push(host, table, writer, &term[..prefix + 1])?;
        let leaf = &mut writer.nodes[0];
        leaf.block_id = next_block(leaf.block_id)?;
        leaf.key.bytes.clear();
        leaf.block.bytes.clear();
        // For the first entry, the header replaces the prefix-length byte.
        space = leaf_entry_size(0, term.len(), doclist.len())?;
    }
    writer.leaf_bytes = writer
        .leaf_bytes
        .checked_add(i64::try_from(space).map_err(|_| oom())?)
        .ok_or_else(|| corrupt("FTS3 leaf byte count overflow"))?;
    let leaf = &mut writer.nodes[0];
    if leaf.block.bytes.is_empty() {
        fts3_start_node(&mut leaf.block, 0, 0)?;
    }
    fts3_append_to_node(&mut leaf.block, &mut leaf.key, term, Some(doclist))
}

fn fts3_incrmerge_release(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    mut writer: IncrmergeWriter,
    result: DbResult<()>,
) -> DbResult<()> {
    result?;
    let Some(mut height) = writer.nodes.iter().rposition(|n| !n.block.bytes.is_empty()) else {
        return Ok(());
    };
    let last_leaf = writer.nodes[0].block_id;
    if height == 0 {
        // A reserved appendable segment cannot store all content in its root.
        height = 1;
        fts3_start_node(&mut writer.nodes[height].block, height as u8, last_leaf)?;
    }
    for node in &writer.nodes[..height] {
        if !node.block.bytes.is_empty() {
            fts3_write_segment(host, table, node.block_id, Some(&node.block.bytes))?;
        }
    }
    fts3_write_segdir(
        host,
        table,
        SegdirEntry {
            level: writer.absolute_level + 1,
            index: writer.index,
            first: writer.first,
            last_leaf,
            last: writer.last,
            leaf_bytes: if writer.no_leaf_data {
                0
            } else {
                writer.leaf_bytes
            },
            root: &writer.nodes[height].block.bytes,
        },
    )
}

fn fts3_is_appendable(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    end: i64,
) -> DbResult<bool> {
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SEGMENT_IS_APPENDABLE,
        [Value::Integer(end)],
    )?;
    with_reset(host, stmt, |host| Ok(host.step(stmt)? == Fts3Step::Row))
}

fn read_full_node(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    block: i64,
) -> DbResult<Vec<u8>> {
    let data = fts3_read_block(host, table, block, Fts3BlockRead::Full)?;
    let mut bytes = data.bytes.ok_or_else(|| corrupt("missing FTS3 node"))?;
    bytes.truncate(data.len);
    Ok(bytes)
}

fn last_node_entry(node: &[u8], height: u8) -> DbResult<(i64, Blob)> {
    if node.first() != Some(&height) {
        return Err(corrupt("invalid FTS3 node height"));
    }
    let mut reader = node_reader_init(Some(node))?;
    while reader.node.is_some() {
        node_reader_next(&mut reader)?;
    }
    if height != 0 && reader.child <= 0 {
        return Err(corrupt("invalid FTS3 rightmost child"));
    }
    Ok((reader.child, reader.term))
}

fn fts3_incrmerge_load(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    index: i32,
    key: &[u8],
) -> DbResult<IncrmergeWriter> {
    let mut writer = IncrmergeWriter::default();
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_SEGDIR,
        [Value::Integer(level + 1), Value::Integer(i64::from(index))],
    )?;
    with_reset(host, stmt, |host| {
        if host.step(stmt)? != Fts3Step::Row {
            return Ok(());
        }
        let first = host.column(stmt, 1)?.int_value();
        let last_leaf = host.column(stmt, 2)?.int_value();
        let (last, size) = fts3_read_end_block_field(host.column(stmt, 3)?)?.unwrap_or((0, 0));
        writer.leaf_bytes = size
            .checked_abs()
            .ok_or_else(|| corrupt("invalid FTS3 leaf byte count"))?;
        writer.no_leaf_data = size == 0;
        let root = column_blob(host.column(stmt, 4)?)?;
        let height = *root
            .first()
            .ok_or_else(|| corrupt("missing FTS3 segment root"))?;
        if !fts3_is_appendable(host, table, last)? {
            return Ok(());
        }
        let leaf = read_full_node(host, table, last_leaf)?;
        let (_, last_key) = last_node_entry(&leaf, 0)?;
        if fts3_term_cmp(key, &last_key.bytes) != Ordering::Greater {
            return Ok(());
        }
        if height == 0
            || usize::from(height) >= writer.nodes.len()
            || first < 0
            || last < first
            || last == i64::MAX
        {
            return Err(corrupt("invalid FTS3 appendable segment bounds"));
        }
        writer.leaf_estimate = (last - first + 1) / FTS_MAX_APPENDABLE_HEIGHT as i64;
        writer.first = first;
        writer.last = last;
        writer.absolute_level = level;
        writer.index = index;
        for (layer, node) in writer.nodes.iter_mut().enumerate() {
            node.block_id = first + writer.leaf_estimate * layer as i64;
        }
        let mut block = root;
        for layer in (0..=usize::from(height)).rev() {
            let (child, term) = last_node_entry(&block, layer as u8)?;
            writer.nodes[layer].block.bytes = block;
            writer.nodes[layer].key = term;
            if layer == 0 {
                break;
            }
            writer.nodes[layer - 1].block_id = child;
            block = read_full_node(host, table, child)?;
        }
        Ok(())
    })?;
    Ok(writer)
}

fn fts3_incrmerge_output_idx(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
) -> DbResult<i32> {
    Ok(select_number(
        host,
        table,
        SQL_NEXT_SEGMENT_INDEX,
        [Value::Integer(level + 1)],
    )?
    .unwrap_or(0) as i32)
}

fn fts3_incrmerge_writer(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    index: i32,
    count: i32,
) -> DbResult<IncrmergeWriter> {
    let estimate = select_number(
        host,
        table,
        SQL_MAX_LEAF_NODE_ESTIMATE,
        [Value::Integer(level), Value::Integer(i64::from(count))],
    )?
    .ok_or_else(|| corrupt("missing FTS3 leaf estimate"))?;
    let first = select_number(host, table, SQL_NEXT_SEGMENTS_ID, [])?
        .ok_or_else(|| corrupt("missing FTS3 first block id"))?;
    let last = estimate
        .checked_mul(FTS_MAX_APPENDABLE_HEIGHT as i64)
        .and_then(|n| n.checked_sub(1))
        .and_then(|n| first.checked_add(n))
        .filter(|&last| first > 0 && estimate > 0 && last >= first)
        .ok_or_else(|| corrupt("invalid FTS3 appendable reservation"))?;
    fts3_write_segment(host, table, last, None)?;
    let mut writer = IncrmergeWriter {
        first,
        last,
        absolute_level: level,
        index,
        leaf_estimate: estimate,
        ..IncrmergeWriter::default()
    };
    for (layer, node) in writer.nodes.iter_mut().enumerate() {
        node.block_id = first + estimate * layer as i64;
    }
    Ok(writer)
}

fn fts3_remove_segdir_entry(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    index: i32,
) -> DbResult<()> {
    fts3_sql_exec(
        host,
        table,
        SQL_DELETE_SEGDIR_ENTRY,
        [Value::Integer(level), Value::Integer(i64::from(index))],
    )
}

fn fts3_repack_segdir_level(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
) -> DbResult<()> {
    let stmt = fts3_sql_stmt(host, table, SQL_SELECT_INDEXES, [Value::Integer(level)])?;
    let indexes = with_reset(host, stmt, |host| {
        let mut indexes = Vec::new();
        while host.step(stmt)? == Fts3Step::Row {
            indexes.try_reserve(1)?;
            indexes.push(i64::from(host.column(stmt, 0)?.int_value() as i32));
        }
        Ok(indexes)
    })?;
    let update = fts3_sql_stmt(host, table, SQL_SHIFT_SEGDIR_ENTRY, [])?;
    if let Err(error) = host.bind(update, 2, Value::Integer(level)) {
        return with_reset(host, update, |_| Err(error));
    }
    let old_ignore = std::mem::replace(&mut table.ignore_savepoint, true);
    let result = (|| {
        for (next, prev) in indexes.into_iter().enumerate() {
            if prev != next as i64 {
                with_reset(host, update, |host| {
                    host.bind(update, 3, Value::Integer(prev))?;
                    host.bind(update, 1, Value::Integer(next as i64))?;
                    host.step(update).map(|_| ())
                })?;
            }
        }
        Ok(())
    })();
    table.ignore_savepoint = old_ignore;
    result
}

fn fts3_truncate_node(node: &[u8], new: &mut Blob, term: &[u8]) -> DbResult<i64> {
    let &height = node.first().ok_or_else(|| corrupt("empty FTS3 node"))?;
    let mut reader = node_reader_init(Some(node))?;
    let mut previous = Blob::default();
    new.bytes.clear();
    while reader.node.is_some() {
        let cmp = fts3_term_cmp(&reader.term.bytes, term);
        if cmp == Ordering::Greater || (height == 0 && cmp == Ordering::Equal) {
            break;
        }
        node_reader_next(&mut reader)?;
    }
    let first_child = reader.child;
    fts3_start_node(new, height, first_child)?;
    while reader.node.is_some() {
        fts3_append_to_node(new, &mut previous, &reader.term.bytes, reader.doclist)?;
        node_reader_next(&mut reader)?;
    }
    Ok(first_child)
}

fn fts3_truncate_segment(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    index: i32,
    term: &[u8],
) -> DbResult<()> {
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_SEGDIR,
        [Value::Integer(level), Value::Integer(i64::from(index))],
    )?;
    let mut root = Blob::default();
    let (old_start, mut child, mut height) = with_reset(host, stmt, |host| {
        if host.step(stmt)? != Fts3Step::Row {
            return Ok((0, 0, 0));
        }
        let old_start = host.column(stmt, 1)?.int_value();
        let old_root = column_blob(host.column(stmt, 4)?)?;
        let child = fts3_truncate_node(&old_root, &mut root, term)?;
        Ok((old_start, child, root.bytes[0]))
    })?;
    let mut new_start = 0;
    let mut block = Blob::default();
    while child != 0 {
        height = height
            .checked_sub(1)
            .ok_or_else(|| corrupt("invalid FTS3 node depth"))?;
        let bytes = read_full_node(host, table, child)?;
        if bytes.first() != Some(&height) {
            return Err(corrupt("invalid FTS3 child height"));
        }
        new_start = child;
        child = fts3_truncate_node(&bytes, &mut block, term)?;
        fts3_write_segment(host, table, new_start, Some(&block.bytes))?;
    }
    if new_start != 0 {
        fts3_sql_exec(
            host,
            table,
            SQL_DELETE_SEGMENTS_RANGE,
            [Value::Integer(old_start), Value::Integer(new_start - 1)],
        )?;
    }
    let root = if root.bytes.is_empty() {
        Value::Null
    } else {
        Value::Blob(root.bytes)
    };
    let chomp = fts3_sql_stmt(
        host,
        table,
        SQL_CHOMP_SEGDIR,
        [
            Value::Integer(new_start),
            root,
            Value::Integer(level),
            Value::Integer(i64::from(index)),
        ],
    )?;
    let result = with_reset(host, chomp, |host| host.step(chomp).map(|_| ()));
    result.and(host.bind(chomp, 2, Value::Null))
}

fn fts3_incrmerge_chomp(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    cursor: &Fts3MultiSegReader,
) -> DbResult<i32> {
    let mut remaining = 0;
    for age in (0..cursor.segments.len() as i32).rev() {
        let mut readers = cursor.segments.iter();
        let reader = loop {
            let item = readers
                .next()
                .ok_or_else(|| corrupt("missing FTS3 merge input"))?;
            let state = seg(item)?;
            if state.age == age {
                break (item, state);
            }
        };
        if reader.1.doclist.is_none() {
            fts3_delete_segment(host, table, reader.0)?;
            fts3_remove_segdir_entry(host, table, level, age)?;
        } else {
            fts3_truncate_segment(host, table, level, age, &reader.1.term)?;
            remaining += 1;
        }
    }
    if remaining as usize != cursor.segments.len() {
        fts3_repack_segdir_level(host, table, level)?;
    }
    Ok(remaining)
}

fn fts3_incrmerge_hint_store(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    hint: Blob,
) -> DbResult<()> {
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_REPLACE_STAT,
        [
            Value::Integer(FTS_STAT_INCRMERGEHINT),
            Value::Blob(hint.bytes),
        ],
    )?;
    let result = with_reset(host, stmt, |host| host.step(stmt).map(|_| ()));
    result.and(host.bind(stmt, 2, Value::Null))
}

fn fts3_incrmerge_hint_load(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<Blob> {
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_STAT,
        [Value::Integer(FTS_STAT_INCRMERGEHINT)],
    )?;
    with_reset(host, stmt, |host| {
        let bytes = if host.step(stmt)? == Fts3Step::Row {
            column_blob(host.column(stmt, 0)?)?
        } else {
            Vec::new()
        };
        Ok(Blob { bytes })
    })
}

fn fts3_incrmerge_hint_push(hint: &mut Blob, level: i64, count: i32) -> DbResult<()> {
    hint.bytes.try_reserve(2 * FTS3_VARINT_MAX)?;
    put_varint(&mut hint.bytes, level as u64);
    put_varint(&mut hint.bytes, count as u64);
    Ok(())
}

fn fts3_incrmerge_hint_pop(bytes: &mut &[u8]) -> DbResult<(i64, i32)> {
    let Some((&last, rest)) = bytes.split_last() else {
        return Err(corrupt("empty FTS3 merge hint"));
    };
    if last & 0x80 != 0 {
        return Err(corrupt("unterminated FTS3 merge hint"));
    }
    let count_start = rest
        .iter()
        .rposition(|&byte| byte < 0x80)
        .map(|i| i + 1)
        .ok_or_else(|| corrupt("missing FTS3 merge hint level"))?;
    let start = bytes[..count_start - 1]
        .iter()
        .rposition(|&byte| byte < 0x80)
        .map_or(0, |i| i + 1);
    let mut offset = start;
    let level = read_varint(bytes, &mut offset)? as i64;
    if offset != count_start {
        return Err(corrupt("invalid FTS3 merge hint level"));
    }
    let count = read_size(bytes, &mut offset)? as i32;
    if offset != bytes.len() {
        return Err(corrupt("invalid FTS3 merge hint count"));
    }
    *bytes = &bytes[..start];
    Ok((level, count))
}

fn find_merge_level(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    minimum: i32,
) -> DbResult<Option<(i64, i32)>> {
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_FIND_MERGE_LEVEL,
        [Value::Integer(i64::from(minimum.max(2)))],
    )?;
    with_reset(host, stmt, |host| {
        if host.step(stmt)? == Fts3Step::Row {
            Ok(Some((
                host.column(stmt, 0)?.int_value(),
                host.column(stmt, 1)?.int_value() as i32,
            )))
        } else {
            Ok(None)
        }
    })
}

pub fn fts3_incrmerge(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    page_budget: i32,
    min_segments: i32,
) -> DbResult<()> {
    let mut hint = fts3_incrmerge_hint_load(host, table)?;
    let mut dirty = false;
    let mut budget = i64::from(page_budget);
    while budget > 0 {
        let modulus = (table.indexes.len() as i64)
            .checked_mul(i64::from(FTS3_SEGDIR_MAXLEVEL))
            .filter(|&n| (1..=i64::from(i32::MAX)).contains(&n))
            .ok_or_else(|| corrupt("invalid FTS3 merge level range"))?;
        let (mut level, mut count) =
            find_merge_level(host, table, min_segments)?.unwrap_or((0, -1));
        let mut resume = false;
        if !hint.bytes.is_empty() {
            let mut remaining = hint.bytes.as_slice();
            let (hint_level, hint_count) = fts3_incrmerge_hint_pop(&mut remaining)?;
            if count < 0 || level % modulus >= hint_level % modulus {
                hint.bytes.truncate(remaining.len());
                level = hint_level;
                count = min_segments.max(count).min(hint_count);
                resume = true;
                dirty = true;
            }
        }
        if count <= 0 {
            break;
        }
        if level < 0 || level > (modulus << 32) {
            return Err(corrupt("FTS3 merge level out of range"));
        }
        let output = fts3_incrmerge_output_idx(host, table, level)?;
        let mut flags = FTS3_SEGMENT_REQUIRE_POS;
        if (output == 0 || (resume && output == 1))
            && fts3_segment_is_max_level(host, table, level + 1)?
        {
            flags |= FTS3_SEGMENT_IGNORE_EMPTY;
        }
        let mut cursor = fts3_incrmerge_csr(host, table, level, count as usize)?;
        if cursor.segments.len() != count as usize {
            if resume {
                continue;
            }
            return Err(corrupt("FTS3 merge level has missing segments"));
        }
        fts3_seg_reader_start(
            host,
            table,
            &mut cursor,
            Fts3SegFilter {
                term: None,
                flags,
                column: 0,
            },
        )?;
        let mut step = fts3_seg_reader_step(host, table, &mut cursor)?;
        let mut writer = if resume && output > 0 {
            fts3_incrmerge_load(host, table, level, output - 1, &cursor.term)?
        } else {
            fts3_incrmerge_writer(host, table, level, output, count)?
        };
        let work = (|| {
            if writer.leaf_estimate != 0 {
                while step == Fts3Step::Row {
                    fts3_incrmerge_append(host, table, &mut writer, &cursor)?;
                    step = fts3_seg_reader_step(host, table, &mut cursor)?;
                    if writer.work >= budget {
                        break;
                    }
                }
                budget -= 1 + writer.work;
                count = fts3_incrmerge_chomp(host, table, level, &cursor)?;
                if count != 0 {
                    dirty = true;
                    fts3_incrmerge_hint_push(&mut hint, level, count)?;
                }
            }
            if count != 0 {
                writer.leaf_bytes = -writer.leaf_bytes;
            }
            Ok(())
        })();
        let leaf_bytes = writer.leaf_bytes;
        let promote = count == 0 && !writer.no_leaf_data;
        let result = fts3_incrmerge_release(host, table, writer, work);
        if promote {
            // Promotion is best-effort and must not prevent writing a dirty hint.
            let _ = fts3_promote_segments(host, table, level + 1, leaf_bytes);
        }
        result?;
    }
    if dirty {
        fts3_incrmerge_hint_store(host, table, hint)?;
    }
    Ok(())
}

fn fts3_getint(input: &mut &[u8]) -> i32 {
    let mut number = 0;
    while let Some((&digit @ b'0'..=b'9', rest)) = input.split_first() {
        if number >= 214_748_363 {
            break;
        }
        number = number * 10 + i32::from(digit - b'0');
        *input = rest;
    }
    number
}

fn exec_sql(host: &mut (impl Fts3SqlHost + ?Sized), sql: &[u8]) -> DbResult<()> {
    let stmt = host.prepare_from_ddl(sql, PrepareLifetime::Transient, PrepareVtabs::Forbid)?;
    let result = (|| {
        while host.step(stmt)? == Fts3Step::Row {}
        Ok(())
    })();
    result.and(host.finalize(stmt))
}

fn ensure_stat_table(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    if table.stat_table == StatTable::Absent {
        let sql = format_sql(
            b"CREATE TABLE IF NOT EXISTS %Q.'%q_stat'(id INTEGER PRIMARY KEY, value BLOB);",
            &[text(&table.database), text(&table.name)],
        )?;
        exec_sql(host, &sql)?;
        table.stat_table = StatTable::Present;
    }
    Ok(())
}

fn merge_parameters(mut input: &[u8], default_minimum: i32) -> DbResult<(i32, i32)> {
    let pages = fts3_getint(&mut input);
    let minimum = match input {
        [b',', next @ ..] if !next.is_empty() => {
            input = next;
            fts3_getint(&mut input)
        }
        _ => default_minimum,
    };
    if !input.is_empty() || minimum < 2 {
        return Err(DbError::new(
            ResultCode::ERROR,
            "invalid FTS3 merge parameters",
        ));
    }
    Ok((pages, minimum))
}

fn fts3_do_incrmerge(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    input: &[u8],
) -> DbResult<()> {
    let (pages, minimum) = merge_parameters(input, table.merge_count() as i32 / 2)?;
    let result =
        ensure_stat_table(host, table).and_then(|()| fts3_incrmerge(host, table, pages, minimum));
    fts3_segments_close(host, table);
    result
}

fn fts3_do_autoincrmerge(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    mut input: &[u8],
) -> DbResult<()> {
    let mut mode = fts3_getint(&mut input);
    if mode == 1 || mode > table.merge_count() as i32 {
        mode = 8;
    }
    table.auto_incremental_merge = mode;
    ensure_stat_table(host, table)?;
    fts3_sql_exec(
        host,
        table,
        SQL_REPLACE_STAT,
        [
            Value::Integer(FTS_STAT_AUTOINCRMERGE),
            Value::Integer(i64::from(mode)),
        ],
    )
}

fn fts3_checksum_entry(
    term: &[u8],
    language: i32,
    index: i32,
    docid: i64,
    col: i32,
    pos: i32,
) -> u64 {
    let mut checksum = docid as u64;
    for value in [language, index, col, pos] {
        checksum = checksum.wrapping_mul(9).wrapping_add(value as u64);
    }
    for &byte in term {
        checksum = checksum.wrapping_mul(9).wrapping_add(byte as i8 as u64);
    }
    checksum
}

fn checksum_doclist(
    term: &[u8],
    doclist: &[u8],
    language: i32,
    index: i32,
    descending: bool,
) -> DbResult<u64> {
    let mut offset = 0;
    let mut docid = read_varint(doclist, &mut offset)?;
    let mut checksum = 0;
    let mut column = 0;
    let mut position = 0u64;
    while offset < doclist.len() {
        let value = read_varint(doclist, &mut offset)?;
        if offset == doclist.len() {
            break;
        }
        match value {
            0 => {
                column = 0;
                position = 0;
                let delta = read_varint(doclist, &mut offset)?;
                docid = if descending {
                    docid.wrapping_sub(delta)
                } else {
                    docid.wrapping_add(delta)
                };
            }
            1 => {
                column = read_size(doclist, &mut offset)? as i32;
                position = 0;
            }
            n => {
                position = position.wrapping_add(n - 2);
                if position > i32::MAX as u64 {
                    return Err(corrupt("FTS3 token position out of range"));
                }
                checksum ^= fts3_checksum_entry(
                    term,
                    language,
                    index,
                    docid as i64,
                    column,
                    position as i32,
                );
            }
        }
    }
    Ok(checksum)
}

fn fts3_checksum_index(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    index: i32,
) -> DbResult<u64> {
    let mut cursor = new_multi_reader();
    if table.previous_language_id == language {
        if let Some(pending) = fts3_seg_reader_pending(table, index, &[], true)? {
            cursor.segments.try_reserve(1)?;
            cursor.segments.push(pending);
        }
    }
    let stmt = fts3_all_segdirs(host, table, language, index, FTS3_SEGCURSOR_ALL)?;
    load_disk_readers(host, stmt, &mut cursor, None)?;
    let filter = Fts3SegFilter {
        term: None,
        column: 0,
        flags: FTS3_SEGMENT_REQUIRE_POS | FTS3_SEGMENT_IGNORE_EMPTY | FTS3_SEGMENT_SCAN,
    };
    fts3_seg_reader_start(host, table, &mut cursor, filter)?;
    let mut checksum = 0;
    while fts3_seg_reader_step(host, table, &mut cursor)? == Fts3Step::Row {
        checksum ^= checksum_doclist(
            &cursor.term,
            &cursor.doclist,
            language,
            index,
            table.descending_index,
        )?;
    }
    Ok(checksum)
}

fn checksum_content(host: &mut dyn Fts3SqlHost, table: &Fts3Table) -> DbResult<u64> {
    let sql = format_sql(b"SELECT %s", &[text(&table.read_expr_list)])?;
    let stmt = fts3_prepare_stmt(
        host,
        table,
        &sql,
        PrepareLifetime::Transient,
        PrepareVtabs::Allow,
    )?;
    let result = (|| {
        let mut checksum = 0;
        while let Ok(Fts3Step::Row) = host.step(stmt) {
            let docid = host.column(stmt, 0)?.int_value();
            let language = langid_from_select(host, table, stmt)?;
            for (column, &excluded) in table.not_indexed.iter().enumerate() {
                if excluded {
                    continue;
                }
                let column = column as i32;
                let mut cell = host.column(stmt, column + 1)?.copy_cell()?;
                let input = TokenizerInput::from_c_string(cell.value_text(Encoding::Utf8)?)?;
                let mut tokens = fts3_open_tokenizer(&table.tokenizer, language, input)?;
                while let Some(token) = next_write_token(&mut tokens)? {
                    checksum ^=
                        fts3_checksum_entry(token.text, language, 0, docid, column, token.position);
                    for (index, prefix) in table.indexes.iter().enumerate().skip(1) {
                        if let Some(term) = token.text.get(..prefix.prefix_len) {
                            checksum ^= fts3_checksum_entry(
                                term,
                                language,
                                index as i32,
                                docid,
                                column,
                                token.position,
                            );
                        }
                    }
                }
            }
        }
        Ok(checksum)
    })();
    // SQLite uses the rows returned; neither the terminating step nor finalize changes the result.
    let _ = host.finalize(stmt);
    result
}

pub fn fts3_integrity_check(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<bool> {
    let result: DbResult<bool> = (|| {
        let stmt = fts3_sql_stmt(
            host,
            table,
            SQL_SELECT_ALL_LANGID,
            [
                Value::Integer(i64::from(table.previous_language_id)),
                Value::Integer(table.indexes.len() as i64),
            ],
        )?;
        let checksum = with_reset(host, stmt, |host| {
            let mut checksum = 0;
            while host.step(stmt)? == Fts3Step::Row {
                let language = host.column(stmt, 0)?.int_value() as i32;
                for index in 0..table.indexes.len() {
                    checksum ^= fts3_checksum_index(host, table, language, index as i32)?;
                }
            }
            Ok(checksum)
        })?;
        if table.content_table.as_ref().is_some_and(Vec::is_empty) {
            Ok(true)
        } else {
            Ok(checksum == checksum_content(host, table)?)
        }
    })();
    match result {
        Err(error) if error.code == FTS_CORRUPT_VTAB => Ok(false),
        result => result,
    }
}

fn fts3_do_integrity_check(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    if fts3_integrity_check(host, table)? {
        Ok(())
    } else {
        Err(corrupt("FTS3 index failed integrity check"))
    }
}

fn fts3_special_insert(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    value: FunctionValue<'_>,
) -> DbResult<()> {
    let mut cell = value.copy_cell()?;
    let command = cell.value_text(Encoding::Utf8)?.ok_or_else(oom)?;
    if command.eq_ignore_ascii_case(b"optimize") {
        fts3_do_optimize(host, table, false).map(|_| ())
    } else if command.eq_ignore_ascii_case(b"rebuild") {
        fts3_do_rebuild(host, table)
    } else if command.eq_ignore_ascii_case(b"integrity-check") {
        fts3_do_integrity_check(host, table)
    } else if command.len() > 6 && command[..6].eq_ignore_ascii_case(b"merge=") {
        fts3_do_incrmerge(host, table, c_string_prefix(&command[6..]))
    } else if command.len() > 10 && command[..10].eq_ignore_ascii_case(b"automerge=") {
        fts3_do_autoincrmerge(host, table, c_string_prefix(&command[10..]))
    } else if command.eq_ignore_ascii_case(b"flush") {
        fts3_pending_terms_flush(host, table)
    } else {
        Err(DbError::new(ResultCode::ERROR, "unrecognized FTS3 command"))
    }
}

fn c_string_prefix(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len())]
}

fn next_write_token(cursor: &mut impl TokenizerCursor) -> DbResult<Option<Token<'_>>> {
    match cursor.next() {
        Err(error) if error.code == ResultCode::DONE => Ok(None),
        result => result,
    }
}

pub fn fts3_free_deferred_doclists(cursor: &mut Fts3Cursor) {
    for deferred in &mut cursor.deferred {
        if let Some(token) = deferred.state_mut::<DeferredToken>() {
            token.list = None;
        }
    }
}

pub fn fts3_free_deferred_tokens(cursor: &mut Fts3Cursor) {
    if let Some(expression) = &mut cursor.expression {
        for deferred in &cursor.deferred {
            if let Some(deferred) = deferred.state::<DeferredToken>() {
                if let Some(token) = expression
                    .nodes
                    .get_mut(deferred.phrase.0)
                    .and_then(|node| node.phrase.as_mut())
                    .and_then(|phrase| phrase.tokens.get_mut(deferred.token_index))
                {
                    token.deferred = None;
                }
            }
        }
    }
    cursor.deferred.clear();
}

fn phrase_token(
    expression: &Fts3ExprTree,
    phrase: Fts3ExprId,
    token: usize,
) -> DbResult<&Fts3PhraseToken> {
    expression
        .nodes
        .get(phrase.0)
        .and_then(|node| node.phrase.as_ref())
        .and_then(|phrase| phrase.tokens.get(token))
        .ok_or_else(|| misuse("invalid FTS3 phrase token"))
}

pub fn fts3_cache_deferred_doclists(
    host: &mut dyn Fts3SqlHost,
    table: &Fts3Table,
    cursor: &mut Fts3Cursor,
) -> DbResult<()> {
    if cursor.deferred.is_empty() {
        return Ok(());
    }
    let stmt = cursor
        .statement
        .filter(|_| !cursor.require_seek)
        .ok_or_else(|| misuse("FTS3 deferred doclists require a content seek"))?;
    let expression = cursor
        .expression
        .as_ref()
        .ok_or_else(|| misuse("missing FTS3 deferred token expression"))?;
    let docid = if cursor.content_row {
        host.column(stmt, 0)?.int_value()
    } else {
        0
    };
    for (column, &excluded) in table.not_indexed.iter().enumerate() {
        if excluded {
            continue;
        }
        let column = column as i32;
        let input = if cursor.content_row {
            let mut cell = host.column(stmt, column + 1)?.copy_cell()?;
            TokenizerInput::from_c_string(cell.value_text(Encoding::Utf8)?)?
        } else {
            TokenizerInput::from_c_string(None)?
        };
        let mut tokens = fts3_open_tokenizer(&table.tokenizer, cursor.language_id, input)?;
        while let Some(token) = next_write_token(&mut tokens)? {
            for deferred in cursor.deferred.iter_mut().rev() {
                let deferred = deferred
                    .state_mut::<DeferredToken>()
                    .ok_or_else(|| misuse("invalid FTS3 deferred token"))?;
                let query = phrase_token(expression, deferred.phrase, deferred.token_index)?;
                if (deferred.column >= table.columns.len() as i32 || deferred.column == column)
                    && (!query.first || token.position == 0)
                    && (query.prefix || token.text.len() == query.text.len())
                    && token.text.starts_with(&query.text)
                {
                    fts3_pending_list_append(
                        deferred.list.get_or_insert_with(PendingList::default),
                        docid,
                        column,
                        token.position,
                    )?;
                }
            }
        }
    }
    // PendingList already holds the final zero that the C cache explicitly appends.
    Ok(())
}

pub fn fts3_deferred_token_list(token: &Fts3DeferredToken) -> DbResult<Option<Vec<u8>>> {
    let deferred = token
        .state::<DeferredToken>()
        .ok_or_else(|| misuse("invalid FTS3 deferred token"))?;
    deferred
        .list
        .as_ref()
        .map(|list| {
            let mut offset = 0;
            read_varint(list.bytes(), &mut offset)?;
            copy(&list.bytes()[offset..])
        })
        .transpose()
}

pub fn fts3_defer_token(
    cursor: &mut Fts3Cursor,
    phrase: Fts3ExprId,
    token_index: usize,
    column: i32,
) -> DbResult<()> {
    let token = cursor
        .expression
        .as_mut()
        .and_then(|tree| tree.nodes.get_mut(phrase.0))
        .and_then(|node| node.phrase.as_mut())
        .and_then(|phrase| phrase.tokens.get_mut(token_index))
        .ok_or_else(|| misuse("invalid FTS3 phrase token"))?;
    if token.deferred.is_some() {
        return Err(misuse("FTS3 token is already deferred"));
    }
    cursor.deferred.try_reserve(1)?;
    token.deferred = Some(cursor.deferred.len());
    cursor.deferred.push(Fts3DeferredToken::new(DeferredToken {
        phrase,
        token_index,
        column,
        list: None,
    }));
    Ok(())
}

fn fts3_delete_by_rowid(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    rowid: FunctionValue<'_>,
    change: &mut i32,
    sizes: &mut [u32],
) -> DbResult<()> {
    let stride = table.columns.len() + 1;
    if fts3_delete_terms(host, table, rowid, &mut sizes[..stride])? {
        if fts3_is_empty(host, table, rowid)? {
            let result = fts3_delete_all(host, table, true);
            *change = 0;
            sizes.fill(0);
            result?;
        } else {
            *change -= 1;
            if table.content_table.is_none() {
                fts3_sql_exec(
                    host,
                    table,
                    SQL_DELETE_CONTENT,
                    [rowid.copy_cell()?.into_value()?],
                )?;
            }
            if table.has_docsize {
                fts3_sql_exec(
                    host,
                    table,
                    SQL_DELETE_DOCSIZE,
                    [rowid.copy_cell()?.into_value()?],
                )?;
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
    if table.content_lock_depth != 0 {
        return Err(DbError::new(ResultCode::ERROR, "FTS3 content is locked"));
    }
    table.writes = table.writes.wrapping_add(1);
    let result = (|| {
        let columns = table.columns.len();
        let insert = args.len() == columns + 5;
        if !insert && args.len() != 1 {
            return Err(misuse("invalid FTS3 xUpdate argument count"));
        }
        let old = args[0];
        if insert && old.is_null() && !args[columns + 2].is_null() {
            fts3_special_insert(host, table, args[columns + 2])?;
            return Ok(None);
        }
        let language = if insert {
            args[columns + 4].int_value() as i32
        } else {
            0
        };
        if language < 0 {
            return Err(DbError::new(
                ResultCode::CONSTRAINT,
                "negative FTS3 language id",
            ));
        }
        let stride = columns + 1;
        let mut sizes = zeros(stride.checked_mul(2).ok_or_else(oom)?, 0u32)?;
        fts3_writelock(host, table)?;
        let mut change = 0;
        let mut inserted = None;
        if insert && table.content_table.is_none() {
            let docid = args[columns + 3];
            let new = if docid.is_null() { args[1] } else { docid };
            if !new.is_null() && (old.is_null() || old.int_value() != new.int_value()) {
                if conflict == ConflictAction::Replace {
                    fts3_delete_by_rowid(host, table, new, &mut change, &mut sizes)?;
                } else {
                    inserted = Some(fts3_insert_data(host, table, args)?);
                }
            }
        }
        if !old.is_null() {
            fts3_delete_by_rowid(host, table, old, &mut change, &mut sizes)?;
        }
        let (deleted_sizes, inserted_sizes) = sizes.split_at_mut(stride);
        if insert {
            let docid = if let Some(id) = inserted {
                id
            } else {
                fts3_insert_data(host, table, args).map_err(|error| {
                    if table.content_table.is_none() && error.code == ResultCode::CONSTRAINT {
                        corrupt("unexpected FTS3 content rowid conflict")
                    } else {
                        error
                    }
                })?
            };
            fts3_pending_terms_docid(host, table, false, language, docid)?;
            fts3_insert_terms(table, language, args, inserted_sizes)?;
            if table.has_docsize {
                fts3_insert_docsize(host, table, inserted_sizes)?;
            }
            inserted = Some(docid);
            change += 1;
        }
        if table.fts4 {
            fts3_update_doc_totals(host, table, inserted_sizes, deleted_sizes, change)?;
        }
        Ok(inserted)
    })();
    fts3_segments_close(host, table);
    result
}

pub fn fts3_optimize(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
) -> DbResult<Fts3OptimizeOutcome> {
    let result = fts3_optimize_transaction(host, |host| fts3_do_optimize(host, table, true));
    fts3_segments_close(host, table);
    result
}

pub fn fts3_optimize_transaction<H: Fts3SqlHost + ?Sized>(
    host: &mut H,
    merge: impl FnOnce(&mut H) -> DbResult<Fts3OptimizeOutcome>,
) -> DbResult<Fts3OptimizeOutcome> {
    exec_sql(host, b"SAVEPOINT fts3")?;
    match merge(host) {
        Ok(outcome) => {
            exec_sql(host, b"RELEASE fts3")?;
            Ok(outcome)
        }
        Err(error) => {
            let _ = exec_sql(host, b"ROLLBACK TO fts3");
            let _ = exec_sql(host, b"RELEASE fts3");
            Err(error)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_expr::fts3_expr_parse;
    use crate::fts3_tokenizer::ConfiguredTokenizer;
    use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
    use crate::fts3_write::fts3_incrmerge;
    use core::sqliteint::{ConnectionId, StatementId, VirtualTableId};
    use core::vdbemem::Mem;
    use std::collections::{BTreeMap, BTreeSet, VecDeque};

    type ScriptedRow = DbResult<Vec<Value>>;

    #[derive(Clone, Debug, Default, PartialEq)]
    struct Shadow {
        blocks: BTreeMap<i64, Vec<u8>>,
        markers: BTreeSet<i64>,
        dirs: BTreeMap<(i64, i64), Vec<Value>>,
        hint: Vec<u8>,
    }

    impl Shadow {
        fn apply(&mut self, sql: &[u8], params: &[Value]) {
            let int = |i| match params[i] {
                Value::Integer(value) => value,
                _ => panic!("missing shadow write parameter"),
            };
            match sql {
                b"(blockid, block) VALUES" => {
                    if let Value::Blob(bytes) = &params[1] {
                        self.blocks.insert(int(0), bytes.clone());
                    } else {
                        self.markers.insert(int(0));
                    }
                }
                b"_segdir' VALUES" => {
                    self.dirs.insert((int(0), int(1)), params[1..6].to_vec());
                }
                b"SET start_block = ?, root = ?" => {
                    if let Some(row) = self.dirs.get_mut(&(int(2), int(3))) {
                        row[1] = params[0].clone();
                        row[4] = params[1].clone();
                    }
                }
                b"SET idx = ? WHERE level=" => {
                    let mut row = self.dirs.remove(&(int(1), int(2))).unwrap();
                    row[0] = params[0].clone();
                    assert!(self.dirs.insert((int(1), int(0)), row).is_none());
                }
                b"SET level=-1,idx=?" => {
                    let mut row = self.dirs.remove(&(int(1), int(2))).unwrap();
                    row[0] = params[0].clone();
                    assert!(self.dirs.insert((-1, int(0)), row).is_none());
                }
                b"SET level=? WHERE level=-1" => {
                    let temporary: Vec<_> = self
                        .dirs
                        .range((-1, 0)..(0, 0))
                        .map(|(&key, _)| key)
                        .collect();
                    for key in temporary {
                        let row = self.dirs.remove(&key).unwrap();
                        assert!(self.dirs.insert((int(0), key.1), row).is_none());
                    }
                }
                b"_segdir' WHERE level = ? AND idx = ?" => {
                    self.dirs.remove(&(int(0), int(1)));
                }
                b"_segdir' WHERE level = ?" => self.dirs.retain(|(level, _), _| *level != int(0)),
                b"WHERE blockid BETWEEN ? AND ?" => {
                    self.blocks
                        .retain(|&id, _| !(int(0)..=int(1)).contains(&id));
                    self.markers.retain(|&id| !(int(0)..=int(1)).contains(&id));
                }
                b"_stat' VALUES" if params[0] == Value::Integer(FTS_STAT_INCRMERGEHINT) => {
                    let Value::Blob(hint) = &params[1] else {
                        panic!("expected merge hint")
                    };
                    self.hint.clone_from(hint);
                }
                _ => {}
            }
        }

        fn level(&self, level: i64) -> Vec<Vec<Value>> {
            self.dirs
                .range((level, 0)..=(level, i64::MAX))
                .map(|(_, row)| row.clone())
                .collect()
        }
    }

    #[derive(Default)]
    struct Host {
        script: VecDeque<(&'static [u8], Vec<ScriptedRow>)>,
        statements: Vec<Statement>,
        finalized: Vec<(StatementId, Option<ResultCode>)>,
        writes: Vec<(&'static [u8], Vec<Value>)>,
        shadow: Shadow,
        open: Option<i64>,
        last_rowid: i64,
        deny_prepare: Option<&'static [u8]>,
        auto_merge_writes: bool,
        savepoint: Option<Shadow>,
    }

    struct Statement {
        sql: Vec<u8>,
        params: Vec<Value>,
        rows: Option<std::vec::IntoIter<ScriptedRow>>,
        columns: Vec<Mem<'static>>,
        step_error: Option<DbError>,
    }

    impl Host {
        fn begin(&mut self) {
            assert!(self.savepoint.replace(self.shadow.clone()).is_none());
        }

        fn rollback(&mut self) {
            self.shadow = self
                .savepoint
                .take()
                .expect("expected an active transaction");
        }

        fn rows(&mut self, sql: &'static [u8], rows: Vec<Vec<Value>>) {
            self.script
                .push_back((sql, rows.into_iter().map(Ok).collect()));
        }

        fn done(&mut self, sql: &'static [u8]) {
            self.rows(sql, vec![]);
        }

        fn fail(&mut self, sql: &'static [u8], code: ResultCode) {
            self.rows_then_fail(sql, vec![], code);
        }

        fn rows_then_fail(&mut self, sql: &'static [u8], rows: Vec<Vec<Value>>, code: ResultCode) {
            let mut steps: Vec<_> = rows.into_iter().map(Ok).collect();
            steps.push(Err(DbError::new(code, "injected step error")));
            self.script.push_back((sql, steps));
        }
    }

    impl Fts3SqlHost for Host {
        fn prepare_from_ddl(
            &mut self,
            sql: &[u8],
            _: PrepareLifetime,
            _: PrepareVtabs,
        ) -> DbResult<StatementId> {
            if self
                .deny_prepare
                .is_some_and(|fragment| sql.windows(fragment.len()).any(|part| part == fragment))
            {
                return Err(DbError::new(ResultCode::AUTH, "denied shadow statement"));
            }
            let id = StatementId(self.statements.len() as u32);
            self.statements.push(Statement {
                sql: sql.to_vec(),
                params: vec![Value::Null; 6],
                rows: None,
                columns: vec![],
                step_error: None,
            });
            Ok(id)
        }

        fn bind(&mut self, stmt: StatementId, param: i32, value: Value) -> DbResult<()> {
            self.statements[stmt.0 as usize].params[param as usize - 1] = value;
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<Fts3Step> {
            let stmt = &mut self.statements[stmt.0 as usize];
            if stmt.rows.is_none() {
                let contains = |fragment: &[u8]| {
                    stmt.sql
                        .windows(fragment.len())
                        .any(|part| part == fragment)
                };
                let mut scripted = self.script.front().is_some_and(|(sql, _)| contains(sql));
                let automatic = if self.auto_merge_writes && !scripted {
                    [
                        b"(blockid, block) VALUES".as_slice(),
                        b"_segdir' VALUES",
                        b"SET start_block = ?, root = ?",
                        b"_segdir' WHERE level = ? AND idx = ?",
                        b"WHERE blockid BETWEEN ? AND ?",
                        b"SET idx = ? WHERE level=",
                        b"_stat' VALUES",
                    ]
                    .into_iter()
                    .find(|&fragment| contains(fragment))
                } else {
                    None
                };
                let (expected, rows) = if let Some(fragment) = automatic {
                    (fragment, Vec::new())
                } else {
                    scripted = true;
                    self.script.pop_front().expect("unexpected statement")
                };
                assert!(
                    !scripted || contains(expected),
                    "expected {:?}, got {:?}",
                    String::from_utf8_lossy(expected),
                    String::from_utf8_lossy(&stmt.sql)
                );
                if !matches!(rows.first(), Some(Err(_))) {
                    self.shadow.apply(expected, &stmt.params);
                    self.writes.push((expected, stmt.params.clone()));
                }
                stmt.rows = Some(rows.into_iter());
            }
            match stmt.rows.as_mut().unwrap().next() {
                Some(Ok(row)) => {
                    stmt.columns = row
                        .into_iter()
                        .map(|value| Mem::from_value(value, Default::default()))
                        .collect();
                    Ok(Fts3Step::Row)
                }
                Some(Err(error)) => {
                    stmt.step_error = Some(error.clone());
                    Err(error)
                }
                None => Ok(Fts3Step::Done),
            }
        }

        fn column(&self, stmt: StatementId, column: i32) -> DbResult<FunctionValue<'_>> {
            Ok(self.statements[stmt.0 as usize].columns[column as usize].callback_value())
        }

        fn reset(&mut self, stmt: StatementId) -> DbResult<()> {
            let stmt = &mut self.statements[stmt.0 as usize];
            stmt.rows = None;
            stmt.columns.clear();
            stmt.step_error.take().map_or(Ok(()), Err)
        }

        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            let result = self.reset(stmt);
            self.finalized
                .push((stmt, result.as_ref().err().map(|error| error.code)));
            result
        }

        fn last_insert_rowid(&self) -> i64 {
            self.last_rowid
        }

        fn open_read_blob(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            rowid: i64,
        ) -> DbResult<SegmentBlobId> {
            let blob = SegmentBlobId(0);
            self.reopen_blob(blob, rowid)?;
            Ok(blob)
        }

        fn reopen_blob(&mut self, _: SegmentBlobId, rowid: i64) -> DbResult<()> {
            if !self.shadow.blocks.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "missing test block"));
            }
            self.open = Some(rowid);
            Ok(())
        }

        fn blob_len(&self, _: SegmentBlobId) -> DbResult<usize> {
            Ok(self.shadow.blocks[&self.open.unwrap()].len())
        }

        fn read_blob(&mut self, _: SegmentBlobId, offset: usize, out: &mut [u8]) -> DbResult<()> {
            out.copy_from_slice(
                &self.shadow.blocks[&self.open.unwrap()][offset..offset + out.len()],
            );
            Ok(())
        }

        fn close_read_blob(&mut self, _: SegmentBlobId) {
            self.open = None;
        }
    }

    fn table() -> Fts3Table {
        Fts3Table {
            connection: ConnectionId(0),
            handle: VirtualTableId(0),
            database: b"main".to_vec(),
            name: b"docs".to_vec(),
            columns: vec![b"text".to_vec()],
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
            read_expr_list: b"docid, text FROM docs_content".to_vec(),
            write_expr_list: b"?,?".to_vec(),
            node_size: 12,
            fts4: false,
            stat_table: StatTable::Present,
            has_docsize: false,
            descending_index: false,
            ignore_savepoint: false,
            page_size: 4096,
            segments_table: vec![],
            open_segments_blob: None,
            savepoint: -1,
            indexes: vec![Fts3Index::new(0)],
            max_pending_data: FTS3_MAX_PENDING_DATA,
            pending_data: 0,
            previous_docid: 0,
            previous_language_id: 0,
            previous_delete: false,
        }
    }

    fn sql_text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn root_leaf(terms: &[&[u8]]) -> Vec<u8> {
        let mut block = Blob::default();
        let mut key = Blob::default();
        fts3_start_node(&mut block, 0, 0).unwrap();
        for term in terms {
            fts3_append_to_node(&mut block, &mut key, term, Some(&[1, 2, 0])).unwrap();
        }
        block.bytes
    }

    fn segdir_row(idx: i64, term: &[&[u8]]) -> Vec<Value> {
        vec![
            Value::Integer(idx),
            Value::Integer(0),
            Value::Integer(0),
            Value::Integer(0),
            Value::Blob(root_leaf(term)),
        ]
    }

    #[test]
    fn an_uncached_content_insert_is_authorized_before_rejecting_aliases() {
        let null = Mem::default();
        let rowid = Mem::from_value(Value::Integer(8), Default::default());
        let docid = Mem::from_value(Value::Integer(9), Default::default());
        let mut args = [null.callback_value(); 6];
        args[1] = rowid.callback_value();
        args[4] = docid.callback_value();
        for (deny_prepare, expected) in [
            (Some(b"_content' VALUES".as_slice()), ResultCode::AUTH),
            (None, ResultCode::ERROR),
        ] {
            let mut host = Host {
                deny_prepare,
                ..Host::default()
            };
            let mut table = table();
            let error = fts3_insert_data(&mut host, &mut table, &args).unwrap_err();
            assert_eq!(error.code, expected);
            assert!(host.writes.is_empty());
            if deny_prepare.is_none() {
                assert_eq!(host.statements[0].params[0], Value::Integer(8));
            }
        }
    }

    #[test]
    fn rebuild_attempts_doctotal_after_a_scan_error_and_finalizes_the_scan() {
        let scan_error = ResultCode(266);
        for stat_error in [None, Some(ResultCode::AUTH)] {
            let mut host = Host::default();
            let mut table = table();
            table.fts4 = true;
            for shadow in [b"_segments'".as_slice(), b"_segdir'", b"_stat'"] {
                host.done(shadow);
            }
            host.fail(b"SELECT docid, text FROM docs_content", scan_error);
            if let Some(error) = stat_error {
                host.fail(b"SELECT value FROM", error);
            } else {
                host.done(b"SELECT value FROM");
                host.done(b"_stat' VALUES");
            }
            assert_eq!(
                fts3_do_rebuild(&mut host, &mut table).unwrap_err().code,
                stat_error.unwrap_or(scan_error),
            );
            assert!(host.script.is_empty());
            assert_eq!(host.finalized, [(StatementId(3), Some(scan_error))]);
        }
    }

    #[test]
    fn allocating_a_full_segment_level_rolls_it_over_with_all_postings() {
        let mut host = Host::default();
        let mut table = table();
        table.node_size = 512;
        for index in 0..table.merge_count() as i64 {
            let mut row = segdir_row(index, &[b"a"]);
            row[4] = Value::Blob(vec![0, 1, b'a', 3, index as u8 + 1, 2, 0]);
            host.shadow.dirs.insert((0, index), row);
        }
        host.rows(
            b"SELECT (SELECT max(idx)",
            vec![vec![Value::Integer(table.merge_count() as i64)]],
        );
        host.rows(b"WHERE level = ? ORDER BY idx ASC", host.shadow.level(0));
        host.rows(b"SELECT max(level)", vec![vec![Value::Integer(0)]]);
        host.rows(b"SELECT (SELECT max(idx)", vec![vec![Value::Null]]);
        host.rows(b"SELECT coalesce(", vec![vec![Value::Integer(1)]]);
        host.done(b"_segdir' WHERE level = ?");
        host.done(b"_segdir' VALUES");
        assert_eq!(
            fts3_allocate_segdir_idx(&mut host, &mut table, 0, 0, 0).unwrap(),
            0
        );
        assert!(host.shadow.level(0).is_empty());
        let merged = &host.shadow.dirs[&(1, 0)];
        assert_eq!(
            merged[..4],
            [
                Value::Integer(0),
                Value::Integer(0),
                Value::Integer(0),
                sql_text(b"0 52")
            ]
        );
        let Value::Blob(root) = &merged[4] else {
            panic!("missing merged root")
        };
        let reader = node_reader_init(Some(root)).unwrap();
        assert_eq!(reader.term.bytes, b"a");
        assert_eq!(
            reader.doclist.unwrap(),
            [1, 2, 0].repeat(table.merge_count())
        );
        assert!(host.script.is_empty());
    }

    #[test]
    fn promotion_reindexes_oldest_first_at_level_minus_one_and_propagates_write_errors() {
        for fail in [false, true] {
            let mut host = Host::default();
            let mut table = table();
            let entries = [((2, 4), b"a"), ((1, 3), b"b"), ((0, 0), b"c")];
            for ((level, idx), term) in entries {
                host.shadow
                    .dirs
                    .insert((level, idx), segdir_row(idx, &[term]));
            }
            let rows: Vec<_> = entries
                .iter()
                .map(|&((level, idx), _)| {
                    vec![Value::Integer(level), Value::Integer(idx), sql_text(b"0 7")]
                })
                .collect();
            host.rows(b"SELECT level, idx, end_block", rows[..2].to_vec());
            host.rows(b"SELECT level, idx, end_block", rows);
            host.done(b"SET level=-1,idx=?");
            if fail {
                host.fail(b"SET level=-1,idx=?", ResultCode(266));
                assert_eq!(
                    fts3_promote_segments(&mut host, &mut table, 0, 7)
                        .unwrap_err()
                        .code,
                    ResultCode(266)
                );
                assert_eq!(host.shadow.level(-1), [segdir_row(0, &[b"a"])]);
                assert_eq!(host.shadow.level(1), [segdir_row(3, &[b"b"])]);
            } else {
                host.done(b"SET level=-1,idx=?");
                host.done(b"SET level=-1,idx=?");
                host.done(b"SET level=? WHERE level=-1");
                fts3_promote_segments(&mut host, &mut table, 0, 7).unwrap();
                assert_eq!(host.shadow.dirs.len(), 3);
                assert_eq!(
                    host.shadow.level(0),
                    [
                        segdir_row(0, &[b"a"]),
                        segdir_row(1, &[b"b"]),
                        segdir_row(2, &[b"c"])
                    ]
                );
            }
            assert!(host.script.is_empty());
        }
    }

    #[test]
    fn truncation_keeps_equal_leaf_terms_but_steps_past_equal_separators() {
        let mut trimmed = Blob::default();
        let leaf = root_leaf(&[b"aba", b"abb", b"c"]);
        assert_eq!(fts3_truncate_node(&leaf, &mut trimmed, b"abb").unwrap(), 0);
        assert_eq!(
            trimmed.bytes,
            [0, 3, b'a', b'b', b'b', 3, 1, 2, 0, 0, 1, b'c', 3, 1, 2, 0]
        );
        let interior = [1, 9, 1, b'b', 0, 1, b'd'];
        assert_eq!(
            fts3_truncate_node(&interior, &mut trimmed, b"b").unwrap(),
            10
        );
        assert_eq!(trimmed.bytes, [1, 10, 1, b'd']);
        assert_eq!(
            fts3_truncate_node(&interior, &mut trimmed, b"d").unwrap(),
            11
        );
        assert_eq!(trimmed.bytes, [1, 11]);
        assert_eq!(
            fts3_truncate_node(&[0, 9, b'a'], &mut trimmed, b"a")
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn hints_are_a_stack_and_reject_incomplete_pairs() {
        let mut hint = Blob::default();
        fts3_incrmerge_hint_push(&mut hint, 0, 2).unwrap();
        fts3_incrmerge_hint_push(&mut hint, 1 << 40, 234).unwrap();
        let mut bytes = hint.bytes.as_slice();
        assert_eq!(fts3_incrmerge_hint_pop(&mut bytes).unwrap(), (1 << 40, 234));
        assert_eq!(bytes, [0, 2]);
        assert_eq!(fts3_incrmerge_hint_pop(&mut bytes).unwrap(), (0, 2));
        for mut bad in [&[][..], &[1], &[1, 0x80], &[0x80, 1]] {
            assert_eq!(
                fts3_incrmerge_hint_pop(&mut bad).unwrap_err().code,
                FTS_CORRUPT_VTAB
            );
        }
    }

    #[test]
    fn budgeted_merge_writes_a_resumable_segment_and_chomps_only_the_consumed_terms() {
        check_budgeted_merge(None);
    }

    #[test]
    fn resumed_merge_stores_hint_after_promotion_query_failure() {
        check_budgeted_merge(Some(ResultCode::IOERR));
    }

    fn check_budgeted_merge(promotion_error: Option<ResultCode>) {
        let mut host = Host::default();
        let mut table = table();
        let chomp = b"SET start_block = ?, root = ?";
        let block = b"(blockid, block) VALUES";
        let dir = b"_segdir' VALUES";
        let stat = b"_stat' VALUES";
        host.done(b"SELECT value");
        host.rows(
            b"GROUP BY level",
            vec![vec![Value::Integer(0), Value::Integer(2)]],
        );
        host.rows(b"SELECT (SELECT max(idx)", vec![vec![Value::Null]]);
        host.rows(b"SELECT max(level)", vec![vec![Value::Null]]);
        host.rows(
            b"WHERE level = ? ORDER BY idx ASC",
            vec![segdir_row(0, &[b"a", b"c"]), segdir_row(1, &[b"b", b"d"])],
        );
        host.rows(b"SELECT 2 * total(", vec![vec![Value::Real(4.0)]]);
        host.rows(b"SELECT coalesce(", vec![vec![Value::Integer(1)]]);
        host.done(block);
        host.done(block);
        host.rows(b"AND idx = ?", vec![segdir_row(1, &[b"b", b"d"])]);
        host.done(chomp);
        host.rows(b"AND idx = ?", vec![segdir_row(0, &[b"a", b"c"])]);
        for sql in [chomp.as_slice(), block, dir, stat] {
            host.done(sql);
        }
        fts3_incrmerge(&mut host, &mut table, 1, 2).unwrap();
        assert!(host.script.is_empty());
        assert_eq!(host.shadow.blocks[&1], root_leaf(&[b"a"]));
        assert_eq!(host.shadow.blocks[&2], root_leaf(&[b"b"]));
        let marker = &host.writes[7].1;
        assert_eq!(marker[..2], [Value::Integer(64), Value::Null]);
        let mut trims = host
            .writes
            .iter()
            .filter(|(sql, _)| *sql == chomp)
            .map(|(_, values)| &values[1]);
        assert_eq!(trims.next(), Some(&Value::Blob(root_leaf(&[b"d"]))));
        assert_eq!(trims.next(), Some(&Value::Blob(root_leaf(&[b"c"]))));
        assert_eq!(
            host.writes.last().unwrap().1[..2],
            [
                Value::Integer(FTS_STAT_INCRMERGEHINT),
                Value::Blob(vec![0, 2])
            ]
        );
        let output = host
            .writes
            .iter()
            .find(|(sql, _)| *sql == dir)
            .unwrap()
            .1
            .clone();
        assert_eq!(
            output,
            [
                Value::Integer(1),
                Value::Integer(0),
                Value::Integer(1),
                Value::Integer(2),
                sql_text(b"64 -14"),
                Value::Blob(vec![1, 1, 1, b'b'])
            ]
        );
        host.rows(b"SELECT value", vec![vec![Value::Blob(vec![0, 2])]]);
        host.done(b"GROUP BY level");
        host.rows(b"SELECT (SELECT max(idx)", vec![vec![Value::Integer(1)]]);
        host.rows(b"SELECT max(level)", vec![vec![Value::Null]]);
        host.rows(
            b"WHERE level = ? ORDER BY idx ASC",
            vec![segdir_row(0, &[b"c"]), segdir_row(1, &[b"d"])],
        );
        host.rows(b"AND idx = ?", vec![output[1..].to_vec()]);
        host.rows(b"block IS NULL", vec![vec![Value::Integer(1)]]);
        for sql in [
            block.as_slice(),
            block,
            b"AND idx = ?",
            b"AND idx = ?",
            b"ORDER BY 1 ASC",
            block,
            dir,
        ] {
            host.done(sql);
        }
        let promotion = b"SELECT level, idx, end_block";
        if let Some(error) = promotion_error {
            host.fail(promotion, error);
        } else {
            host.done(promotion);
        }
        host.done(b"GROUP BY level");
        host.done(stat);
        fts3_incrmerge(&mut host, &mut table, 100, 2).unwrap();
        assert!(host.script.is_empty());
        assert_eq!(host.shadow.blocks[&3], root_leaf(&[b"c"]));
        assert_eq!(host.shadow.blocks[&4], root_leaf(&[b"d"]));
        let output = &host.writes.iter().rfind(|(sql, _)| *sql == dir).unwrap().1;
        assert_eq!(
            output[..5],
            [
                Value::Integer(1),
                Value::Integer(0),
                Value::Integer(1),
                Value::Integer(4),
                sql_text(b"64 28")
            ]
        );
        assert_eq!(
            host.writes.last().unwrap().1[..2],
            [Value::Integer(1), Value::Blob(vec![])]
        );
    }

    fn long_merge_term(suffix: u8) -> Vec<u8> {
        let mut term = vec![b'0'; 480];
        term.push(suffix);
        term
    }

    fn long_merge_node(height: u8, child: u8, suffix: Option<u8>) -> Vec<u8> {
        let mut node = vec![height, child];
        if let Some(suffix) = suffix {
            node.extend([0xe1, 3]);
            node.extend(long_merge_term(suffix));
        }
        node
    }

    fn long_merge_leaf(suffix: u8) -> Vec<u8> {
        let mut leaf = vec![0, 0xe1, 3];
        leaf.extend(long_merge_term(suffix));
        let (docid, position) = if suffix == b'a' {
            (1, 2)
        } else {
            (2, suffix - b'b' + 2)
        };
        leaf.extend([3, docid, position, 0]);
        leaf
    }

    // SQLite with page_size=512 and terms of 480 ASCII zeros followed by a letter:
    // one row for 'a', then a separate insert with 'b' through 'i' in the second row.
    fn reference_merge_fixture() -> (Host, Fts3Table) {
        let mut host = Host {
            auto_merge_writes: true,
            ..Host::default()
        };
        let mut table = table();
        table.node_size = 512 - 35;
        host.shadow.dirs.insert(
            (0, 0),
            vec![
                Value::Integer(0),
                Value::Integer(0),
                Value::Integer(0),
                sql_text(b"0 488"),
                Value::Blob(long_merge_leaf(b'a')),
            ],
        );
        host.shadow.dirs.insert(
            (0, 1),
            vec![
                Value::Integer(1),
                Value::Integer(1),
                Value::Integer(8),
                sql_text(b"14 3904"),
                Value::Blob(long_merge_node(3, 13, Some(b'f'))),
            ],
        );
        for suffix in b'b'..=b'i' {
            host.shadow
                .blocks
                .insert(i64::from(suffix - b'b' + 1), long_merge_leaf(suffix));
        }
        for (id, height, child, term) in [
            (9, 1, 1, Some(b'c')),
            (10, 1, 3, Some(b'e')),
            (11, 1, 5, Some(b'g')),
            (12, 1, 7, Some(b'i')),
            (13, 2, 9, Some(b'd')),
            (14, 2, 11, Some(b'h')),
        ] {
            host.shadow
                .blocks
                .insert(id, long_merge_node(height, child, term));
        }
        (host, table)
    }

    fn script_first_reference_merge(host: &mut Host, chomp_error: Option<ResultCode>) {
        host.done(b"SELECT value");
        host.rows(
            b"GROUP BY level",
            vec![vec![Value::Integer(0), Value::Integer(2)]],
        );
        host.rows(b"SELECT (SELECT max(idx)", vec![vec![Value::Null]]);
        host.rows(b"SELECT max(level)", vec![vec![Value::Null]]);
        host.rows(b"WHERE level = ? ORDER BY idx ASC", host.shadow.level(0));
        host.rows(b"SELECT 2 * total(", vec![vec![Value::Real(18.0)]]);
        host.rows(b"SELECT coalesce(", vec![vec![Value::Integer(15)]]);
        host.rows(b"AND idx = ?", vec![host.shadow.dirs[&(0, 1)].clone()]);
        if let Some(error) = chomp_error {
            host.fail(b"SET start_block = ?, root = ?", error);
        } else {
            host.rows(b"ORDER BY 1 ASC", vec![vec![Value::Integer(1)]]);
        }
    }

    fn assert_reference_merge_matches(host: &mut Host, table: &mut Fts3Table) {
        for suffix in b'a'..=b'i' {
            host.rows(
                b"WHERE level BETWEEN",
                host.shadow
                    .dirs
                    .iter()
                    .rev()
                    .map(|(_, row)| row.clone())
                    .collect(),
            );
            let mut cursor = Fts3Cursor::new(table.handle);
            cursor.min_docid = i64::MIN;
            cursor.max_docid = i64::MAX;
            cursor.expression = fts3_expr_parse(
                &table.tokenizer,
                0,
                &table.columns,
                true,
                1,
                &long_merge_term(suffix),
            )
            .unwrap();
            crate::fts3_eval_start(host, table, &mut cursor, crate::fts3_seg_reader_cursor)
                .unwrap();
            crate::fts3_eval_next(host, table, &mut cursor).unwrap();
            assert!(!cursor.eof, "missing reference term {}", char::from(suffix));
            assert_eq!(cursor.previous_id, if suffix == b'a' { 1 } else { 2 });
            crate::fts3_eval_next(host, table, &mut cursor).unwrap();
            assert!(cursor.eof);
            fts3_segments_close(host, table);
        }
    }

    #[test]
    fn multi_level_merge_resumes_a_block_backed_survivor_after_renumbering() {
        let (mut host, mut table) = reference_merge_fixture();
        assert_reference_merge_matches(&mut host, &mut table);
        script_first_reference_merge(&mut host, None);
        fts3_incrmerge(&mut host, &mut table, 3, 2).unwrap();
        assert_eq!(
            host.shadow.dirs.keys().copied().collect::<Vec<_>>(),
            [(0, 0), (1, 0)]
        );
        assert_eq!(
            host.shadow.dirs[&(0, 0)],
            [
                Value::Integer(0),
                Value::Integer(4),
                Value::Integer(8),
                sql_text(b"14 3904"),
                Value::Blob(long_merge_node(3, 13, Some(b'f'))),
            ]
        );
        assert!((1..4).all(|id| !host.shadow.blocks.contains_key(&id)));
        assert_eq!(host.shadow.blocks[&13], long_merge_node(2, 10, None));
        assert_eq!(host.shadow.blocks[&10], long_merge_node(1, 4, None));
        assert_eq!(
            host.shadow.dirs[&(1, 0)],
            [
                Value::Integer(0),
                Value::Integer(15),
                Value::Integer(18),
                sql_text(b"302 -1952"),
                Value::Blob(long_merge_node(2, 33, Some(b'c'))),
            ]
        );
        assert_eq!(host.shadow.blocks[&33], long_merge_node(1, 15, Some(b'b')));
        assert_eq!(host.shadow.blocks[&34], long_merge_node(1, 17, Some(b'd')));
        assert_eq!(host.shadow.hint, [0, 1]);
        assert_reference_merge_matches(&mut host, &mut table);

        host.rows(
            b"SELECT value",
            vec![vec![Value::Blob(host.shadow.hint.clone())]],
        );
        host.done(b"GROUP BY level");
        host.rows(b"SELECT (SELECT max(idx)", vec![vec![Value::Integer(1)]]);
        host.rows(b"SELECT max(level)", vec![vec![Value::Null]]);
        host.rows(b"WHERE level = ? ORDER BY idx ASC", host.shadow.level(0));
        host.rows(b"AND idx = ?", host.shadow.level(1));
        assert!(host.shadow.markers.contains(&302));
        host.rows(b"block IS NULL", vec![vec![Value::Integer(1)]]);
        host.done(b"ORDER BY 1 ASC");
        host.done(b"SELECT level, idx, end_block");
        host.done(b"GROUP BY level");
        fts3_incrmerge(&mut host, &mut table, 20, 2).unwrap();
        assert_eq!(
            host.shadow.dirs.keys().copied().collect::<Vec<_>>(),
            [(1, 0)]
        );
        assert_eq!(
            host.shadow.dirs[&(1, 0)],
            [
                Value::Integer(0),
                Value::Integer(15),
                Value::Integer(23),
                sql_text(b"302 4392"),
                Value::Blob(long_merge_node(4, 69, Some(b'i'))),
            ]
        );
        for (id, height, child, term) in [
            (51, 2, 33, Some(b'c')),
            (52, 2, 35, Some(b'g')),
            (53, 2, 37, None),
            (69, 3, 51, Some(b'e')),
            (70, 3, 53, None),
        ] {
            assert_eq!(
                host.shadow.blocks[&id],
                long_merge_node(height, child, term)
            );
        }
        assert!(host.shadow.hint.is_empty());
        assert_reference_merge_matches(&mut host, &mut table);
        assert!(host.script.is_empty());
    }

    #[test]
    fn failed_merge_write_preserves_the_extended_error_until_caller_rollback() {
        let (mut host, mut table) = reference_merge_fixture();
        let original = host.shadow.clone();
        host.begin();
        let error = ResultCode(778);
        script_first_reference_merge(&mut host, Some(error));
        assert_eq!(
            fts3_incrmerge(&mut host, &mut table, 3, 2)
                .unwrap_err()
                .code,
            error
        );
        assert!(host.script.is_empty());
        assert!(host.shadow.blocks.contains_key(&15));
        assert!(!host.shadow.blocks.contains_key(&1));
        assert!(!host
            .writes
            .iter()
            .any(|(sql, _)| matches!(*sql, b"_stat' VALUES" | b"_segdir' VALUES")));

        // The enclosing SQL transaction, not the merge itself, rolls back shadow writes.
        host.rollback();
        assert_eq!(host.shadow, original);
        assert_reference_merge_matches(&mut host, &mut table);
    }

    #[test]
    fn missing_fresh_merge_inputs_are_corrupt_but_stale_hints_are_cleared() {
        for resume in [false, true] {
            let mut host = Host::default();
            let mut table = table();
            if resume {
                host.rows(b"SELECT value", vec![vec![Value::Blob(vec![0, 2])]]);
                host.done(b"GROUP BY level");
            } else {
                host.done(b"SELECT value");
                host.rows(
                    b"GROUP BY level",
                    vec![vec![Value::Integer(0), Value::Integer(2)]],
                );
            }
            host.rows(b"SELECT (SELECT max(idx)", vec![vec![Value::Null]]);
            host.rows(b"SELECT max(level)", vec![vec![Value::Null]]);
            host.rows(
                b"WHERE level = ? ORDER BY idx ASC",
                vec![segdir_row(0, &[b"a"])],
            );
            if resume {
                host.done(b"GROUP BY level");
                host.done(b"_stat' VALUES");
                crate::fts3_incrmerge(&mut host, &mut table, 1, 2).unwrap();
                assert_eq!(
                    host.writes.last().unwrap().1[..2],
                    [Value::Integer(FTS_STAT_INCRMERGEHINT), Value::Blob(vec![])]
                );
            } else {
                assert_eq!(
                    crate::fts3_incrmerge(&mut host, &mut table, 1, 2)
                        .unwrap_err()
                        .code,
                    FTS_CORRUPT_VTAB
                );
            }
            assert!(host.script.is_empty());
            assert!(host.shadow.blocks.is_empty());
        }
    }

    #[test]
    fn checksum_sign_extends_high_term_bytes() {
        assert_eq!(fts3_checksum_entry(b"\xffa", 0, 0, 0, 0, 0), 88);
    }

    #[test]
    fn checksums_cover_pending_prefixes_and_report_index_content_mismatch() {
        let mut host = Host::default();
        let mut table = table();
        table.indexes.push(Fts3Index::new(2));
        let args = [
            Value::Null,
            Value::Null,
            sql_text(b"Alpha"),
            Value::Null,
            Value::Null,
            Value::Null,
        ]
        .map(|value| Mem::from_value(value, Default::default()));
        host.last_rowid = -4;
        host.done(b"DELETE FROM");
        host.done(b"INSERT INTO");
        assert_eq!(
            fts3_update_method(
                &mut host,
                &mut table,
                ConflictAction::Abort,
                &args.each_ref().map(Mem::callback_value)
            )
            .unwrap(),
            Some(-4)
        );
        for (text, equal) in [(b"Alpha".as_slice(), true), (b"Alpine".as_slice(), false)] {
            host.rows(b"SELECT ? UNION", vec![vec![Value::Integer(0)]]);
            host.done(b"WHERE level BETWEEN");
            host.done(b"WHERE level BETWEEN");
            host.rows(
                b"SELECT docid, text",
                vec![vec![Value::Integer(-4), sql_text(text)]],
            );
            assert_eq!(fts3_integrity_check(&mut host, &mut table).unwrap(), equal);
        }
        assert!(host.script.is_empty());
        assert_eq!(table.writes, 1);
    }

    #[test]
    fn integrity_check_handles_descending_docids_columns_and_position_limits() {
        let mut host = Host::default();
        let mut table = table();
        table.fts4 = true;
        table.descending_index = true;
        table.columns.push(b"second".to_vec());
        table.not_indexed.push(false);
        table.read_expr_list = b"docid, text, second FROM docs_content".to_vec();
        // Reference FTS4 order=DESC for row 3 ('a','a a') and row 9 ('a a','a').
        let reference = [9, 2, 3, 1, 1, 2, 0, 6, 2, 1, 1, 2, 3, 0];
        let overflow = i32::MAX as u64 + 3;
        for mutation in [None, Some(4), Some(overflow)] {
            let mut doclist = reference[..12].to_vec();
            put_varint(&mut doclist, mutation.unwrap_or(u64::from(reference[12])));
            doclist.push(0);
            let mut root = vec![0, 1, b'a', doclist.len() as u8];
            root.extend_from_slice(&doclist);
            let mut row = segdir_row(0, &[b"a"]);
            row[4] = Value::Blob(root);
            host.rows(b"SELECT ? UNION", vec![vec![Value::Integer(0)]]);
            host.rows(b"WHERE level BETWEEN", vec![row]);
            if mutation == Some(overflow) {
                assert_eq!(
                    checksum_doclist(b"a", &doclist, 0, 0, true)
                        .unwrap_err()
                        .code,
                    FTS_CORRUPT_VTAB
                );
                assert!(!fts3_integrity_check(&mut host, &mut table).unwrap());
            } else {
                host.rows(
                    b"SELECT docid, text, second",
                    vec![
                        vec![Value::Integer(3), sql_text(b"a"), sql_text(b"a a")],
                        vec![Value::Integer(9), sql_text(b"a a"), sql_text(b"a")],
                    ],
                );
                assert_eq!(
                    fts3_integrity_check(&mut host, &mut table).unwrap(),
                    mutation.is_none()
                );
            }
        }
        assert!(host.script.is_empty());
    }

    #[test]
    fn external_content_integrity_uses_rows_before_a_view_error() {
        let command = [
            Value::Null,
            Value::Null,
            Value::Null,
            sql_text(b"integrity-check"),
            Value::Null,
            Value::Null,
        ]
        .map(|value| Mem::from_value(value, Default::default()));
        let query = b"SELECT rowid, text FROM docs_source";
        // The reference view yields row 1, then its abs(i64::MIN) expression fails on row 2.
        for (text, verdict) in [
            (b"Alpha".as_slice(), Ok(None)),
            (b"Alpine", Err(FTS_CORRUPT_VTAB)),
        ] {
            let mut host = Host::default();
            let mut table = table();
            table.fts4 = true;
            table.content_table = Some(b"docs_source".to_vec());
            table.read_expr_list = b"rowid, text FROM docs_source".to_vec();
            host.rows(b"SELECT ? UNION", vec![vec![Value::Integer(0)]]);
            host.rows(b"WHERE level BETWEEN", vec![segdir_row(0, &[b"alpha"])]);
            host.rows_then_fail(
                query,
                vec![vec![Value::Integer(1), sql_text(text)]],
                ResultCode::ERROR,
            );
            assert_eq!(
                fts3_update_method(
                    &mut host,
                    &mut table,
                    ConflictAction::Abort,
                    &command.each_ref().map(Mem::callback_value),
                )
                .map_err(|error| error.code),
                verdict
            );
            assert!(host.script.is_empty());
            assert_eq!(host.finalized.len(), 1);
            let (stmt, error) = host.finalized[0];
            assert_eq!(host.statements[stmt.0 as usize].sql, query);
            assert_eq!(error, Some(ResultCode::ERROR));
        }
    }

    #[test]
    fn fts4_last_row_replace_restarts_statistics_and_propagates_write_errors() {
        let rowid = 10;
        let args = [
            Value::Null,
            Value::Integer(rowid),
            sql_text(b"new text"),
            Value::Null,
            Value::Null,
            Value::Null,
        ]
        .map(|value| Mem::from_value(value, Default::default()));
        let docsize = b"REPLACE INTO 'main'.'docs_docsize'";
        let doctotal = b"REPLACE INTO 'main'.'docs_stat'";
        let write_error = ResultCode(ResultCode::IOERR.0 | (3 << 8));
        for failure in [None, Some(write_error)] {
            let mut host = Host {
                last_rowid: rowid,
                ..Host::default()
            };
            let mut table = table();
            table.fts4 = true;
            table.has_docsize = true;
            host.done(b"DELETE FROM 'main'.'docs_segdir' WHERE level = ?");
            host.rows(
                b"WHERE rowid=?",
                vec![vec![
                    Value::Integer(rowid),
                    sql_text(b"old row with several tokens"),
                ]],
            );
            host.rows(b"SELECT NOT EXISTS", vec![vec![Value::Integer(1)]]);
            for sql in [
                b"DELETE FROM 'main'.'docs_content'".as_slice(),
                b"DELETE FROM 'main'.'docs_segments'",
                b"DELETE FROM 'main'.'docs_segdir'",
                b"DELETE FROM 'main'.'docs_docsize'",
                b"DELETE FROM 'main'.'docs_stat'",
                b"INSERT INTO 'main'.'docs_content'",
                docsize,
                b"SELECT value FROM 'main'.'docs_stat'",
            ] {
                host.done(sql);
            }
            if let Some(error) = failure {
                host.fail(doctotal, error);
            } else {
                host.done(doctotal);
            }

            let result = fts3_update_method(
                &mut host,
                &mut table,
                ConflictAction::Replace,
                &args.each_ref().map(Mem::callback_value),
            );
            if let Some(error) = failure {
                assert_eq!(result.unwrap_err().code, error);
            } else {
                assert_eq!(result.unwrap(), Some(rowid));
                assert_eq!(
                    host.writes.last().unwrap().1[..2],
                    [
                        Value::Integer(FTS_STAT_DOCTOTAL),
                        Value::Blob(vec![1, 2, 8])
                    ]
                );
            }
            assert!(host.script.is_empty());
            let (_, params) = host.writes.iter().find(|(sql, _)| *sql == docsize).unwrap();
            assert_eq!(params[..2], [Value::Integer(rowid), Value::Blob(vec![2])]);
        }
    }

    #[test]
    fn rowid_conflicts_are_detected_before_deleting_the_old_row() {
        let mut host = Host::default();
        let mut table = table();
        let args = [
            Value::Integer(10),
            Value::Integer(11),
            sql_text(b"new text"),
            Value::Null,
            Value::Null,
            Value::Null,
        ]
        .map(|value| Mem::from_value(value, Default::default()));
        host.done(b"DELETE FROM 'main'.'docs_segdir'");
        let constraint = ResultCode(ResultCode::CONSTRAINT.0 | (6 << 8));
        host.fail(b"INSERT INTO 'main'.'docs_content'", constraint);
        assert_eq!(
            fts3_update_method(
                &mut host,
                &mut table,
                ConflictAction::Abort,
                &args.each_ref().map(Mem::callback_value),
            )
            .unwrap_err()
            .code,
            constraint
        );
        assert!(host.script.is_empty());
        assert_eq!(table.pending_data, 0);
        assert_eq!(table.writes, 1);
    }

    #[test]
    fn late_internal_insert_only_maps_plain_constraint_to_corruption() {
        let args = [
            Value::Integer(10),
            Value::Integer(10),
            sql_text(b"new text"),
            Value::Null,
            Value::Null,
            Value::Null,
        ]
        .map(|value| Mem::from_value(value, Default::default()));
        let extended = ResultCode(ResultCode::CONSTRAINT.0 | (6 << 8));
        for (code, expected) in [
            (ResultCode::CONSTRAINT, FTS_CORRUPT_VTAB),
            (extended, extended),
        ] {
            let mut host = Host::default();
            let mut table = table();
            host.done(b"DELETE FROM 'main'.'docs_segdir'");
            host.rows(
                b"WHERE rowid=?",
                vec![vec![Value::Integer(10), sql_text(b"old text")]],
            );
            host.rows(b"SELECT NOT EXISTS", vec![vec![Value::Integer(0)]]);
            host.done(b"DELETE FROM 'main'.'docs_content'");
            host.fail(b"INSERT INTO 'main'.'docs_content'", code);

            let error = fts3_update_method(
                &mut host,
                &mut table,
                ConflictAction::Abort,
                &args.each_ref().map(Mem::callback_value),
            )
            .unwrap_err();
            assert_eq!(error.code, expected);
            assert!(host.script.is_empty());
        }
    }

    #[test]
    fn deferred_prefix_and_first_position_filters_are_rebuilt_for_each_row() {
        let mut host = Host::default();
        let table = table();
        let mut cursor = Fts3Cursor::new(table.handle);
        let stmt = host
            .prepare_from_ddl(
                b"test current row",
                PrepareLifetime::Transient,
                PrepareVtabs::Forbid,
            )
            .unwrap();
        cursor.statement = Some(stmt);
        cursor.content_row = true;
        host.rows(
            b"test current row",
            vec![vec![Value::Integer(-8), sql_text(b"Alphabet beta alpha")]],
        );
        host.step(stmt).unwrap();
        cursor.expression =
            fts3_expr_parse(&table.tokenizer, 0, &table.columns, true, 1, b"alph*").unwrap();
        let id = cursor.expression.as_ref().unwrap().root;
        cursor.expression.as_mut().unwrap().nodes[id.0]
            .phrase
            .as_mut()
            .unwrap()
            .tokens[0]
            .first = true;
        fts3_defer_token(&mut cursor, id, 0, 1).unwrap();
        assert_eq!(
            fts3_defer_token(&mut cursor, id, 0, 1).unwrap_err().code,
            ResultCode::MISUSE
        );
        fts3_cache_deferred_doclists(&mut host, &table, &mut cursor).unwrap();
        assert_eq!(
            fts3_deferred_token_list(&cursor.deferred[0]).unwrap(),
            Some(vec![2, 0])
        );
        fts3_free_deferred_doclists(&mut cursor);
        assert_eq!(fts3_deferred_token_list(&cursor.deferred[0]).unwrap(), None);
        host.reset(stmt).unwrap();
        host.rows(
            b"test current row",
            vec![vec![Value::Integer(9), sql_text(b"beta alpha")]],
        );
        host.step(stmt).unwrap();
        fts3_cache_deferred_doclists(&mut host, &table, &mut cursor).unwrap();
        assert_eq!(fts3_deferred_token_list(&cursor.deferred[0]).unwrap(), None);
        fts3_free_deferred_tokens(&mut cursor);
        assert_eq!(
            phrase_token(cursor.expression.as_ref().unwrap(), id, 0)
                .unwrap()
                .deferred,
            None
        );
    }

    #[test]
    fn optimize_rolls_back_and_releases_after_merge_error() {
        let mut host = Host::default();
        let mut table = table();
        host.done(b"SAVEPOINT fts3");
        host.fail(b"SELECT ? UNION", ResultCode::IOERR);
        host.done(b"ROLLBACK TO fts3");
        host.done(b"RELEASE fts3");
        assert_eq!(
            fts3_optimize(&mut host, &mut table).unwrap_err().code,
            ResultCode::IOERR
        );
        assert!(host.script.is_empty());
    }

    #[test]
    fn merge_command_enforces_decimal_bounds_and_automerge_persists_normalized_mode() {
        assert_eq!(
            merge_parameters(b"2147483629,16", 8).unwrap(),
            (2_147_483_629, 16)
        );
        assert_eq!(merge_parameters(b",2", 8).unwrap(), (0, 2));
        for bad in [b"2147483630".as_slice(), b"4,", b"4,1", b" 4"] {
            assert_eq!(
                merge_parameters(bad, 8).unwrap_err().code,
                ResultCode::ERROR
            );
        }
        let mut host = Host::default();
        let mut table = table();
        table.stat_table = StatTable::Absent;
        host.done(b"CREATE TABLE IF NOT EXISTS");
        host.done(b"REPLACE INTO");
        let command = Mem::from_value(sql_text(b"AutoMerge=1unparsed"), Default::default());
        fts3_special_insert(&mut host, &mut table, command.callback_value()).unwrap();
        assert_eq!(table.stat_table, StatTable::Present);
        assert_eq!(table.auto_incremental_merge, 8);
        assert_eq!(
            host.writes.last().unwrap().1[..2],
            [Value::Integer(FTS_STAT_AUTOINCRMERGE), Value::Integer(8)]
        );
    }
}
