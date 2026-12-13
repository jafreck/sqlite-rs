//! Readers for FTS5 leaf pages, doclist indexes and merged postings.

use super::format::{
    fts5_add_pgno, fts5_buffer_safe_append_blob, fts5_buffer_safe_append_varint, fts5_dlidx_rowid,
    fts5_get_u32, fts5_get_u64, fts5_index_prepare_stmt, fts5_segment_rowid, fts5_tombstone_rowid,
    Fts5CResult, Fts5Data, Fts5DlidxIter, Fts5DlidxLvl, Fts5Index, Fts5Iter, Fts5IterOutput,
    Fts5PoslistSource, Fts5SegIter, Fts5Structure, Fts5StructureSegment, Fts5TombstoneArray,
    FTS5_DATA_HEIGHT_B, FTS5_DATA_ZERO_PADDING, FTS5_MAX_PGNO, FTS5_SEGITER_ONETERM,
    FTS5_SEGITER_REVERSE,
};
use crate::buffer::{fts5_mprintf, BufferOps};
use crate::spine::{Fts5Config, Fts5Detail};
use crate::types::{
    Fts5Buffer, Fts5Colset, Fts5IndexQueryFlags, FTS5INDEX_QUERY_DESC, FTS5INDEX_QUERY_NOOUTPUT,
    FTS5INDEX_QUERY_SCAN, FTS5INDEX_QUERY_SCANONETERM, FTS5INDEX_QUERY_SKIPEMPTY,
    FTS5INDEX_QUERY_SKIPHASH, FTS5_CORRUPT, FTS5_CURRENT_VERSION,
};
use crate::varint::{fts5_get_varint, fts5_get_varint32};
use core::printf::PrintfArg::Text;
use core::sqliteint::{DbError, DbResult, ResultCode, SqlHost, StatementId, StepOutcome, Value};
use std::cmp::Ordering;
use std::ops::Range;
use std::sync::Arc;

const LEAF_HEADER: usize = 4;

fn corrupt() -> DbError {
    DbError::new(FTS5_CORRUPT, "invalid FTS5 iterator record")
}

fn with_index<T>(
    index: &mut Fts5Index,
    operation: impl FnOnce(&mut Fts5Index) -> DbResult<T>,
) -> DbResult<T> {
    if let Some(error) = &index.error {
        return Err(error.clone());
    }
    let result = operation(index);
    if let Err(error) = &result {
        index.error = Some(error.clone());
    }
    result
}

fn read_varint<T>(
    bytes: &[u8],
    offset: &mut usize,
    decode: fn(&[u8]) -> DbResult<(T, u8)>,
) -> DbResult<T> {
    let (value, width) = decode(bytes.get(*offset..).ok_or_else(corrupt)?)?;
    *offset += usize::from(width);
    Ok(value)
}

fn fts5_index_skip_varint(bytes: &[u8], offset: &mut usize) -> DbResult<()> {
    read_varint(bytes, offset, fts5_get_varint).map(|_| ())
}

fn fts5_dlidx_lvl_next(level: &mut Fts5DlidxLvl) -> DbResult<bool> {
    if level.eof {
        return Ok(true);
    }
    let bytes = level.data.as_ref().ok_or_else(corrupt)?.as_bytes();
    if level.offset == 0 {
        let mut offset = 1;
        level.leaf_page = read_varint(bytes, &mut offset, fts5_get_varint32)?;
        level.rowid = read_varint(bytes, &mut offset, fts5_get_varint)? as i64;
        level.offset = offset;
        level.first_offset = offset;
    } else {
        let tail = bytes.get(level.offset..).ok_or_else(corrupt)?;
        if let Some(zeros) = tail.iter().position(|&byte| byte != 0) {
            let mut offset = level.offset + zeros;
            let delta = read_varint(bytes, &mut offset, fts5_get_varint)?;
            level.leaf_page = fts5_add_pgno(level.leaf_page as i32, (zeros + 1) as i32) as u32;
            level.rowid = level.rowid.wrapping_add(delta as i64);
            level.offset = offset;
        } else {
            level.eof = true;
        }
    }
    Ok(level.eof)
}

fn fts5_dlidx_lvl_prev(level: &mut Fts5DlidxLvl) -> DbResult<bool> {
    if level.offset <= level.first_offset {
        level.eof = true;
    } else {
        let current = level.offset;
        level.offset = 0;
        fts5_dlidx_lvl_next(level)?;
        loop {
            let previous = (level.offset, level.leaf_page, level.rowid);
            if fts5_dlidx_lvl_next(level)? || level.offset > current {
                return Err(corrupt());
            }
            if level.offset == current {
                (level.offset, level.leaf_page, level.rowid) = previous;
                break;
            }
        }
    }
    Ok(level.eof)
}

fn dlidx_load_level(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: u32,
    height: usize,
    page: u32,
) -> DbResult<Fts5DlidxLvl> {
    if page == 0 || page > FTS5_MAX_PGNO {
        return Err(index.corrupt_index(config));
    }
    Ok(Fts5DlidxLvl {
        data: Some(index.data_read(
            host,
            config,
            fts5_dlidx_rowid(segment, height as u32, page),
        )?),
        ..Fts5DlidxLvl::default()
    })
}

fn fts5_dlidx_iter_first(iter: &mut Fts5DlidxIter) -> DbResult<()> {
    for level in &mut iter.levels {
        fts5_dlidx_lvl_next(level)?;
    }
    Ok(())
}

fn dlidx_lvl_last(level: &mut Fts5DlidxLvl) -> DbResult<()> {
    while !fts5_dlidx_lvl_next(level)? {}
    level.eof = false;
    Ok(())
}

fn fts5_dlidx_iter_last(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5DlidxIter,
) -> DbResult<()> {
    for height in (0..iter.levels.len()).rev() {
        dlidx_lvl_last(&mut iter.levels[height])?;
        if height > 0 {
            iter.levels[height - 1] = dlidx_load_level(
                index,
                host,
                config,
                iter.segment_id,
                height - 1,
                iter.levels[height].leaf_page,
            )?;
        }
    }
    Ok(())
}

// The same parent walk implements NextR and PrevR. Exhausting a child
// advances its parent and opens the child named by the new parent entry.
fn dlidx_step(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5DlidxIter,
    height: usize,
    reverse: bool,
) -> DbResult<()> {
    let end = if reverse {
        fts5_dlidx_lvl_prev(&mut iter.levels[height])?
    } else {
        fts5_dlidx_lvl_next(&mut iter.levels[height])?
    };
    if end && height + 1 < iter.levels.len() {
        dlidx_step(index, host, config, iter, height + 1, reverse)?;
        let parent = &iter.levels[height + 1];
        if !parent.eof {
            let mut child = dlidx_load_level(
                index,
                host,
                config,
                iter.segment_id,
                height,
                parent.leaf_page,
            )?;
            if reverse {
                dlidx_lvl_last(&mut child)?;
            } else {
                fts5_dlidx_lvl_next(&mut child)?;
            }
            iter.levels[height] = child;
        }
    }
    Ok(())
}

pub fn fts5_dlidx_iter_init(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    reverse: bool,
    segment: u32,
    page: u32,
) -> DbResult<Fts5DlidxIter> {
    with_index(index, |index| {
        let mut iter = Fts5DlidxIter::new(segment, 0)?;
        for height in 0..(1 << FTS5_DATA_HEIGHT_B) {
            let level = dlidx_load_level(index, host, config, segment, height, page)?;
            let has_parent = level
                .data
                .as_ref()
                .and_then(|d| d.as_bytes().first())
                .ok_or_else(corrupt)?
                & 1
                != 0;
            iter.levels.try_reserve(1)?;
            iter.levels.push(level);
            if !has_parent {
                if reverse {
                    fts5_dlidx_iter_last(index, host, config, &mut iter)?;
                } else {
                    fts5_dlidx_iter_first(&mut iter)?;
                }
                return Ok(iter);
            }
        }
        Err(index.corrupt_index(config))
    })
}

pub fn fts5_dlidx_iter_eof(index: &Fts5Index, iter: &Fts5DlidxIter) -> bool {
    index.error.is_some() || iter.levels.first().is_none_or(|level| level.eof)
}

pub fn fts5_dlidx_iter_next(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5DlidxIter,
) -> DbResult<bool> {
    dlidx_advance(index, host, config, iter, false)
}

pub fn fts5_dlidx_iter_prev(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5DlidxIter,
) -> DbResult<bool> {
    dlidx_advance(index, host, config, iter, true)
}

fn dlidx_advance(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5DlidxIter,
    reverse: bool,
) -> DbResult<bool> {
    with_index(index, |index| {
        if !fts5_dlidx_iter_eof(index, iter) {
            dlidx_step(index, host, config, iter, 0, reverse)?;
        }
        Ok(fts5_dlidx_iter_eof(index, iter))
    })
}

pub fn fts5_dlidx_iter_rowid(iter: &Fts5DlidxIter) -> i64 {
    iter.levels[0].rowid
}

pub fn fts5_dlidx_iter_pgno(iter: &Fts5DlidxIter) -> u32 {
    iter.levels[0].leaf_page
}

fn first_term(leaf: &Fts5Data) -> DbResult<(usize, usize)> {
    if leaf.leaf_is_termless() {
        return Ok((leaf.len() + 1, leaf.len()));
    }
    let mut footer = leaf.leaf_size();
    let start = read_varint(leaf.as_bytes(), &mut footer, fts5_get_varint32)? as usize;
    if !(LEAF_HEADER..leaf.leaf_size()).contains(&start) {
        return Err(corrupt());
    }
    Ok((start, footer))
}

fn set_leaf(iter: &mut Fts5SegIter, leaf: Fts5Data) -> DbResult<()> {
    (iter.end_of_doclist, iter.page_index_offset) = first_term(&leaf)?;
    iter.leaf = Some(leaf);
    Ok(())
}

fn fts5_seg_iter_next_page(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    let segment = iter.segment.ok_or_else(corrupt)?;
    let page = iter.leaf_page.checked_add(1).ok_or_else(corrupt)?;
    fts5_seg_iter_open_page(index, host, config, iter, segment, page)
}

fn fts5_seg_iter_open_page(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    segment: Fts5StructureSegment,
    page: u32,
) -> DbResult<()> {
    iter.leaf = None;
    iter.leaf_page = page;
    if iter.leaf_page <= segment.last_page {
        let leaf = match iter.next_leaf.take() {
            Some(leaf) => leaf,
            None => index.leaf_read(
                host,
                config,
                fts5_segment_rowid(segment.segment_id, iter.leaf_page),
            )?,
        };
        set_leaf(iter, leaf).map_err(|_| index.corrupt_iter(config, iter))?;
    }
    Ok(())
}

fn leaf_body(iter: &Fts5SegIter) -> DbResult<&[u8]> {
    let leaf = iter.leaf.as_ref().ok_or_else(corrupt)?;
    Ok(&leaf.as_bytes()[..leaf.leaf_size()])
}

fn doclist_body(iter: &Fts5SegIter) -> DbResult<&[u8]> {
    let body = leaf_body(iter)?;
    Ok(&body[..body.len().min(iter.end_of_doclist)])
}

/// Decode the payload length, deletion bit and width of a position-list header.
pub fn fts5_get_poslist_size(bytes: &[u8]) -> DbResult<(usize, bool, u8)> {
    let (field, width) = fts5_get_varint32(bytes)?;
    Ok(((field >> 1) as usize, field & 1 != 0, width))
}

fn row_fields(
    detail: Fts5Detail,
    bytes: &[u8],
    mut offset: usize,
) -> DbResult<(usize, usize, bool)> {
    if detail == Fts5Detail::None {
        let deleted = bytes.get(offset) == Some(&0);
        offset += usize::from(deleted);
        let present = !deleted || bytes.get(offset) == Some(&0);
        offset += usize::from(deleted && present);
        Ok((offset, usize::from(present), deleted))
    } else {
        let (size, deleted, width) =
            fts5_get_poslist_size(bytes.get(offset..).ok_or_else(corrupt)?)?;
        Ok((offset + usize::from(width), size, deleted))
    }
}

fn fts5_seg_iter_load_npos(detail: Fts5Detail, iter: &mut Fts5SegIter) -> DbResult<()> {
    (iter.leaf_offset, iter.poslist_size, iter.deleted) =
        row_fields(detail, doclist_body(iter)?, iter.leaf_offset)?;
    if detail != Fts5Detail::None
        && iter.end_of_doclist <= leaf_body(iter)?.len()
        && iter.leaf_offset + iter.poslist_size > iter.end_of_doclist
    {
        return Err(corrupt());
    }
    Ok(())
}

fn read_rowid(iter: &mut Fts5SegIter, mut offset: usize, absolute: bool) -> DbResult<()> {
    let value = read_varint(doclist_body(iter)?, &mut offset, fts5_get_varint)? as i64;
    iter.rowid = if absolute {
        value
    } else {
        iter.rowid.wrapping_add(value)
    };
    iter.leaf_offset = offset;
    Ok(())
}

fn fts5_seg_iter_load_rowid(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    while iter.leaf_offset >= leaf_body(iter)?.len() {
        fts5_seg_iter_next_page(index, host, config, iter)?;
        if iter.leaf.is_none() {
            return Err(index.corrupt_iter(config, iter));
        }
        iter.leaf_offset = LEAF_HEADER;
    }
    read_rowid(iter, iter.leaf_offset, true)
}

// Decode the term before consulting the next footer entry, which an exact
// seek may not need.
fn read_term(
    index: &mut Fts5Index,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    start: usize,
    first: bool,
) -> DbResult<()> {
    let leaf = iter.leaf.as_ref().ok_or_else(corrupt)?;
    let bytes = leaf.as_bytes();
    let mut offset = start;
    let prefix = if first {
        0
    } else {
        read_varint(&bytes[..leaf.leaf_size()], &mut offset, fts5_get_varint32)? as usize
    };
    let suffix = read_varint(&bytes[..leaf.leaf_size()], &mut offset, fts5_get_varint32)? as usize;
    let end = offset
        .checked_add(suffix)
        .ok_or_else(|| index.corrupt_iter(config, iter))?;
    if suffix == 0 || end > leaf.leaf_size() || prefix > iter.term.as_bytes().len() {
        return Err(index.corrupt_iter(config, iter));
    }
    iter.term.bytes.truncate(prefix);
    iter.term.append_blob::<BufferOps>(&bytes[offset..end])?;
    iter.term_leaf_page = iter.leaf_page;
    iter.term_leaf_offset = end;
    iter.leaf_offset = end;
    Ok(())
}

fn read_term_end(
    index: &mut Fts5Index,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    start: usize,
) -> DbResult<()> {
    let leaf = iter.leaf.as_ref().ok_or_else(corrupt)?;
    let bytes = leaf.as_bytes();
    iter.end_of_doclist = if iter.page_index_offset == bytes.len() {
        bytes.len() + 1
    } else {
        let delta = read_varint(bytes, &mut iter.page_index_offset, fts5_get_varint32)? as usize;
        let next = start
            .checked_add(delta)
            .ok_or_else(|| index.corrupt_iter(config, iter))?;
        if next < iter.term_leaf_offset || next >= leaf.leaf_size() {
            return Err(index.corrupt_iter(config, iter));
        }
        next
    };
    Ok(())
}

fn fts5_seg_iter_load_term(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    start: usize,
    first: bool,
) -> DbResult<()> {
    read_term(index, config, iter, start, first)?;
    read_term_end(index, config, iter, start)?;
    fts5_seg_iter_load_rowid(index, host, config, iter)?;
    fts5_seg_iter_load_npos(config.detail, iter)
}

fn fts5_seg_iter_set_next(iter: &mut Fts5SegIter, detail: Fts5Detail) {
    iter.next = Some(if iter.flags.contains(FTS5_SEGITER_REVERSE) {
        fts5_seg_iter_next_reverse
    } else if detail == Fts5Detail::None {
        fts5_seg_iter_next_none
    } else {
        fts5_seg_iter_next
    });
}

fn fts5_seg_iter_alloc_tombstone(iter: &mut Fts5SegIter) -> DbResult<()> {
    if let Some(segment) = iter.segment.filter(|segment| segment.tombstone_pages != 0) {
        iter.tombstones = Some(Arc::new(Fts5TombstoneArray::new(
            segment.tombstone_pages as usize,
        )?));
    }
    Ok(())
}

pub fn fts5_seg_iter_clear(iter: &mut Fts5SegIter) {
    *iter = Fts5SegIter::default();
}

pub fn fts5_seg_iter_init(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: &Fts5StructureSegment,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    with_index(index, |index| {
        fts5_seg_iter_clear(iter);
        if segment.first_page == 0 {
            return Ok(());
        }
        iter.segment = Some(*segment);
        iter.leaf_page = segment.first_page - 1;
        fts5_seg_iter_set_next(iter, config.detail);
        loop {
            fts5_seg_iter_next_page(index, host, config, iter)?;
            match &iter.leaf {
                None => return Ok(()),
                Some(leaf) if leaf.len() == LEAF_HEADER => continue,
                Some(leaf) if !leaf.leaf_is_termless() && iter.end_of_doclist == LEAF_HEADER => {
                    break
                }
                Some(_) => return Err(index.corrupt_iter(config, iter)),
            }
        }
        fts5_seg_iter_load_term(index, host, config, iter, LEAF_HEADER, true)?;
        fts5_seg_iter_alloc_tombstone(iter)
    })
}

fn fts5_leaf_seek(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    term: &[u8],
    ge: bool,
) -> DbResult<()> {
    loop {
        let Some(leaf) = &iter.leaf else {
            return Ok(());
        };
        if !leaf.leaf_is_termless() {
            let size = leaf.leaf_size();
            let mut first = true;
            while iter.end_of_doclist < size {
                let start = iter.end_of_doclist;
                read_term(index, config, iter, start, first)?;
                first = false;
                match iter.term.as_bytes().cmp(term) {
                    Ordering::Less => {
                        read_term_end(index, config, iter, start)?;
                        continue;
                    }
                    Ordering::Equal => (),
                    Ordering::Greater if ge => (),
                    Ordering::Greater => break,
                }
                read_term_end(index, config, iter, start)?;
                fts5_seg_iter_load_rowid(index, host, config, iter)?;
                return fts5_seg_iter_load_npos(config.detail, iter);
            }
        }
        if !ge {
            iter.leaf = None;
            return Ok(());
        }
        fts5_seg_iter_next_page(index, host, config, iter)?;
    }
}

fn idx_stmt(
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    slot: &mut Option<StatementId>,
    format: &[u8],
) -> DbResult<StatementId> {
    if let Some(stmt) = *slot {
        return Ok(stmt);
    }
    let sql = fts5_mprintf(
        format,
        &[Text(Some(&config.database)), Text(Some(&config.table))],
    )?;
    let stmt = fts5_index_prepare_stmt(host, sql.as_ref())?;
    *slot = Some(stmt);
    Ok(stmt)
}

pub fn fts5_idx_select_stmt(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
) -> DbResult<StatementId> {
    with_index(index, |index| {
        idx_stmt(
            host,
            config,
            &mut index.statements.idx_select,
            b"SELECT pgno FROM '%q'.'%q_idx' \
              WHERE segid=? AND term<=? ORDER BY term DESC LIMIT 1",
        )
    })
}

fn fts5_idx_next_stmt(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
) -> DbResult<StatementId> {
    idx_stmt(
        host,
        config,
        &mut index.statements.idx_next_select,
        b"SELECT pgno FROM '%q'.'%q_idx' \
          WHERE segid=? AND term>? ORDER BY term ASC LIMIT 1",
    )
}

fn idx_lookup(
    host: &mut dyn SqlHost,
    stmt: StatementId,
    segment: u32,
    term: &[u8],
) -> DbResult<Option<i64>> {
    let mut key = Vec::new();
    key.try_reserve_exact(term.len())?;
    key.extend_from_slice(term);
    host.bind(stmt, 1, &Value::Integer(i64::from(segment)))?;
    let result = host.bind(stmt, 2, &Value::Blob(key)).and_then(|()| {
        let page = if matches!(host.step(stmt), Ok(StepOutcome::Row)) {
            host.column(stmt, 0).and_then(|value| match value {
                Value::Integer(page) | Value::IntReal(page) => Ok(Some(*page)),
                value if value.is_null() => Ok(Some(0)),
                _ => host
                    .column_value(stmt, 0)
                    .map(|value| Some(value.int_value())),
            })
        } else {
            Ok(None)
        };
        let reset = host.reset(stmt);
        page.and_then(|page| reset.map(|()| page))
    });
    let clear = host.bind(stmt, 2, &Value::Null);
    result.and_then(|page| clear.map(|()| page))
}

pub fn fts5_seg_iter_seek_init(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    term: &[u8],
    flags: Fts5IndexQueryFlags,
    segment: &Fts5StructureSegment,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    with_index(index, |index| {
        let ge = flags.contains(FTS5INDEX_QUERY_SCAN);
        let reverse = flags.contains(FTS5INDEX_QUERY_DESC);
        let scan_one = flags.contains(FTS5INDEX_QUERY_SCANONETERM);
        if ge && reverse {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "descending FTS5 term scan",
            ));
        }
        fts5_seg_iter_clear(iter);
        iter.segment = Some(*segment);
        let stmt = fts5_idx_select_stmt(index, host, config)?;
        let (page, indexed) = match idx_lookup(host, stmt, segment.segment_id, term)? {
            Some(value) => {
                // The predecessor query uses sqlite3_column_int, not int64.
                let page = (value as i32) >> 1;
                if i64::from(page) < i64::from(segment.first_page) {
                    (segment.first_page, false)
                } else {
                    (page as u32, value & 1 != 0)
                }
            }
            None => (segment.first_page.max(1), false),
        };
        fts5_seg_iter_open_page(index, host, config, iter, *segment, page)?;
        fts5_leaf_seek(index, host, config, iter, term, ge)?;
        if !ge || scan_one {
            iter.flags = FTS5_SEGITER_ONETERM;
            if iter.leaf.is_some() {
                if reverse {
                    iter.flags = iter.flags | FTS5_SEGITER_REVERSE;
                }
                if indexed && page == iter.term_leaf_page {
                    fts5_seg_iter_load_dlidx(index, host, config, iter)?;
                }
                if reverse {
                    fts5_seg_iter_reverse(index, host, config, iter)?;
                }
            }
        }
        fts5_seg_iter_set_next(iter, config.detail);
        if !scan_one {
            fts5_seg_iter_alloc_tombstone(iter)?;
        }
        Ok(())
    })
}

pub fn fts5_seg_iter_next_init(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    term: &[u8],
    segment: &Fts5StructureSegment,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    with_index(index, |index| {
        let stmt = fts5_idx_next_stmt(index, host, config)?;
        let result = idx_lookup(host, stmt, segment.segment_id, term)?;
        fts5_seg_iter_clear(iter);
        iter.segment = Some(*segment);
        iter.flags = FTS5_SEGITER_ONETERM;
        fts5_seg_iter_set_next(iter, config.detail);
        if let Some((page, value)) = result
            .map(|value| ((value >> 1) as i32, value))
            .filter(|(page, _)| *page >= 0)
        {
            fts5_seg_iter_open_page(index, host, config, iter, *segment, page as u32)?;
            if iter.leaf.is_some() {
                fts5_seg_iter_load_term(index, host, config, iter, iter.end_of_doclist, true)?;
                if value & 1 != 0 {
                    fts5_seg_iter_load_dlidx(index, host, config, iter)?;
                }
            }
        }
        Ok(())
    })
}

fn fts5_seg_iter_load_dlidx(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    if iter.term_leaf_page != iter.leaf_page || iter.end_of_doclist >= leaf_body(iter)?.len() {
        iter.doclist_index = Some(fts5_dlidx_iter_init(
            index,
            host,
            config,
            iter.flags.contains(FTS5_SEGITER_REVERSE),
            iter.segment.ok_or_else(corrupt)?.segment_id,
            iter.term_leaf_page,
        )?);
    }
    Ok(())
}

fn set_doclist(iter: &mut Fts5SegIter, detail: Fts5Detail, mut data: Fts5Data) -> DbResult<()> {
    data.mark_termless();
    iter.end_of_doclist = data.len();
    iter.leaf = Some(data);
    read_rowid(iter, 0, true)?;
    if iter.flags.contains(FTS5_SEGITER_REVERSE) {
        fts5_seg_iter_reverse_init_page(detail, iter)
    } else {
        fts5_seg_iter_load_npos(detail, iter)
    }
}

fn load_hash_entry(
    index: &mut Fts5Index,
    detail: Fts5Detail,
    iter: &mut Fts5SegIter,
) -> DbResult<bool> {
    let hash = index.hash.as_mut().ok_or_else(corrupt)?;
    let Some((term, doclist)) = hash.scan_entry()? else {
        iter.leaf = None;
        return Ok(false);
    };
    iter.term.set::<BufferOps>(term)?;
    set_doclist(iter, detail, Fts5Data::from_bytes(doclist)?)?;
    Ok(true)
}

pub fn fts5_seg_iter_hash_init(
    index: &mut Fts5Index,
    config: &Fts5Config,
    term: Option<&[u8]>,
    flags: Fts5IndexQueryFlags,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    with_index(index, |index| {
        fts5_seg_iter_clear(iter);
        let hash = index.hash.as_mut().ok_or_else(corrupt)?;
        if let Some(term) = term.filter(|_| !flags.contains(FTS5INDEX_QUERY_SCAN)) {
            iter.flags = FTS5_SEGITER_ONETERM;
            if flags.contains(FTS5INDEX_QUERY_DESC) {
                iter.flags = iter.flags | FTS5_SEGITER_REVERSE;
            }
            if let Some(doclist) = hash.query(0, term)? {
                iter.term.set::<BufferOps>(term)?;
                set_doclist(iter, config.detail, Fts5Data::from_bytes(&doclist)?)?;
            }
        } else {
            if flags.contains(FTS5INDEX_QUERY_DESC) {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "descending FTS5 hash scan",
                ));
            }
            hash.scan_init(term);
            index.delete = false;
            load_hash_entry(index, config.detail, iter)?;
        }
        fts5_seg_iter_set_next(iter, config.detail);
        Ok(())
    })
}

fn seg_iter_forward(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    payload: usize,
) -> DbResult<bool> {
    let Some(leaf) = &iter.leaf else {
        return Ok(false);
    };
    let offset = iter.leaf_offset.checked_add(payload).ok_or_else(corrupt)?;
    let one_term = iter.flags.contains(FTS5_SEGITER_ONETERM);
    if offset < leaf.leaf_size() {
        if offset < iter.end_of_doclist {
            read_rowid(iter, offset, false)?;
            fts5_seg_iter_load_npos(config.detail, iter)?;
            return Ok(false);
        }
        if offset != iter.end_of_doclist {
            return Err(index.corrupt_iter(config, iter));
        }
        if one_term {
            iter.leaf = None;
            return Ok(false);
        }
        let first_on_page = offset == first_term(leaf)?.0;
        fts5_seg_iter_load_term(index, host, config, iter, offset, first_on_page)?;
        return Ok(true);
    }
    if iter.segment.is_none() {
        if offset > leaf.leaf_size() {
            return Err(index.corrupt_iter(config, iter));
        }
        if one_term {
            iter.leaf = None;
            return Ok(false);
        }
        index.hash.as_mut().ok_or_else(corrupt)?.scan_next();
        return load_hash_entry(index, config.detail, iter);
    }
    loop {
        fts5_seg_iter_next_page(index, host, config, iter)?;
        let Some(leaf) = &iter.leaf else {
            return Ok(false);
        };
        let rowid_offset = usize::from(leaf.leaf_first_rowid_off()?);
        if rowid_offset != 0 {
            let leaf_size = leaf.leaf_size();
            if !(LEAF_HEADER..leaf_size.min(iter.end_of_doclist)).contains(&rowid_offset) {
                return Err(index.corrupt_iter(config, iter));
            }
            read_rowid(iter, rowid_offset, true)?;
            if config.detail != Fts5Detail::None && iter.leaf_offset >= leaf_size {
                return Err(index.corrupt_iter(config, iter));
            }
            fts5_seg_iter_load_npos(config.detail, iter)?;
            return Ok(false);
        }
        if !leaf.leaf_is_termless() {
            if one_term {
                iter.leaf = None;
                return Ok(false);
            }
            fts5_seg_iter_load_term(index, host, config, iter, iter.end_of_doclist, true)?;
            return Ok(true);
        }
    }
}

pub fn fts5_seg_iter_next(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<bool> {
    with_index(index, |index| {
        seg_iter_forward(index, host, config, iter, iter.poslist_size)
    })
}

fn fts5_seg_iter_next_none(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<bool> {
    with_index(index, |index| {
        seg_iter_forward(index, host, config, iter, 0)
    })
}

fn fts5_seg_iter_reverse_init_page(detail: Fts5Detail, iter: &mut Fts5SegIter) -> DbResult<()> {
    iter.rowid_offsets.clear();
    loop {
        let (content, len, _) = row_fields(detail, doclist_body(iter)?, iter.leaf_offset)?;
        let mut next = content + if detail == Fts5Detail::None { 0 } else { len };
        let bytes = doclist_body(iter)?;
        if next >= bytes.len() {
            break;
        }
        let delta = read_varint(bytes, &mut next, fts5_get_varint)?;
        iter.rowid_offsets.try_reserve(1)?;
        iter.rowid_offsets.push(iter.leaf_offset);
        iter.leaf_offset = next;
        iter.rowid = iter.rowid.wrapping_add(delta as i64);
    }
    iter.rowid_offset_index = iter.rowid_offsets.len();
    fts5_seg_iter_load_npos(detail, iter)
}

fn fts5_seg_iter_reverse_new_page(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    iter.leaf = None;
    while iter.leaf_page > iter.term_leaf_page {
        let segment = iter.segment.ok_or_else(corrupt)?;
        iter.leaf_page -= 1;
        let leaf = index.leaf_read(
            host,
            config,
            fts5_segment_rowid(segment.segment_id, iter.leaf_page),
        )?;
        let offset = if iter.leaf_page == iter.term_leaf_page {
            if iter.term_leaf_offset == leaf.leaf_size() {
                break;
            }
            iter.term_leaf_offset
        } else {
            usize::from(leaf.leaf_first_rowid_off()?)
        };
        if offset == 0 {
            continue;
        }
        set_leaf(iter, leaf)?;
        if iter.leaf_page == iter.term_leaf_page {
            // Earlier terms on the term's original page are not boundaries
            // for the final doclist on that page.
            iter.end_of_doclist = iter.leaf.as_ref().ok_or_else(corrupt)?.len() + 1;
        }
        if !(LEAF_HEADER..doclist_body(iter)?.len()).contains(&offset) {
            return Err(index.corrupt_iter(config, iter));
        }
        read_rowid(iter, offset, true)?;
        return fts5_seg_iter_reverse_init_page(config.detail, iter);
    }
    Ok(())
}

fn fts5_seg_iter_next_reverse(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<bool> {
    with_index(index, |index| {
        if iter.leaf.is_some() {
            if iter.rowid_offset_index == 0 {
                fts5_seg_iter_reverse_new_page(index, host, config, iter)?;
            } else {
                iter.rowid_offset_index -= 1;
                iter.leaf_offset = iter.rowid_offsets[iter.rowid_offset_index];
                fts5_seg_iter_load_npos(config.detail, iter)?;
                let mut offset = iter.leaf_offset
                    + if config.detail == Fts5Detail::None {
                        0
                    } else {
                        iter.poslist_size
                    };
                let delta = read_varint(doclist_body(iter)?, &mut offset, fts5_get_varint)?;
                iter.rowid = iter.rowid.wrapping_sub(delta as i64);
            }
        }
        Ok(false)
    })
}

fn fts5_seg_iter_reverse(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<()> {
    let segment = iter.segment.ok_or_else(corrupt)?;
    let mut last = None;
    if let Some(dlidx) = iter
        .doclist_index
        .as_ref()
        .filter(|_| config.settings.version == Some(FTS5_CURRENT_VERSION))
    {
        let page = fts5_dlidx_iter_pgno(dlidx);
        if page <= iter.term_leaf_page || page > segment.last_page {
            return Err(index.corrupt_iter(config, iter));
        }
        let leaf = index.leaf_read(host, config, fts5_segment_rowid(segment.segment_id, page))?;
        last = Some((page, leaf));
    } else {
        let mut offset = if iter.leaf_page == iter.term_leaf_page {
            iter.term_leaf_offset
        } else {
            LEAF_HEADER
        };
        fts5_index_skip_varint(doclist_body(iter)?, &mut offset)?;
        iter.leaf_offset = offset;
        if iter.end_of_doclist >= leaf_body(iter)?.len() {
            for page in iter.leaf_page + 1..=segment.last_page {
                let leaf =
                    index.leaf_read(host, config, fts5_segment_rowid(segment.segment_id, page))?;
                let termless = leaf.leaf_is_termless();
                if leaf.leaf_first_rowid_off()? != 0 {
                    last = Some((page, leaf));
                }
                if !termless {
                    break;
                }
            }
        }
    }
    if let Some((page, leaf)) = last {
        iter.leaf_page = page;
        let offset = usize::from(leaf.leaf_first_rowid_off()?);
        set_leaf(iter, leaf)?;
        if !(LEAF_HEADER..doclist_body(iter)?.len()).contains(&offset) {
            return Err(index.corrupt_iter(config, iter));
        }
        read_rowid(iter, offset, true)?;
    }
    fts5_seg_iter_reverse_init_page(config.detail, iter)
}

fn fts5_seg_iter_goto_page(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    page: u32,
) -> DbResult<()> {
    if page <= iter.leaf_page || page > iter.segment.ok_or_else(corrupt)?.last_page {
        return Err(index.corrupt_index(config));
    }
    iter.next_leaf = None;
    iter.leaf_page = page - 1;
    loop {
        fts5_seg_iter_next_page(index, host, config, iter)?;
        let Some(leaf) = &iter.leaf else {
            return Ok(());
        };
        let offset = usize::from(leaf.leaf_first_rowid_off()?);
        if offset > 0 {
            if !(LEAF_HEADER..doclist_body(iter)?.len()).contains(&offset) {
                return Err(index.corrupt_index(config));
            }
            read_rowid(iter, offset, true)?;
            return fts5_seg_iter_load_npos(config.detail, iter);
        }
        if !leaf.leaf_is_termless() {
            iter.leaf = None;
            return Ok(());
        }
    }
}

fn advance_segment(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
) -> DbResult<bool> {
    if iter.leaf.is_none() {
        return Ok(false);
    }
    // This bit belongs to the entry that won the duplicate comparison.
    iter.shadows_delete = false;
    iter.next.ok_or_else(corrupt)?(index, host, config, iter)
}

pub fn fts5_seg_iter_next_from(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    target: i64,
) -> DbResult<()> {
    with_index(index, |index| {
        if iter.leaf.is_none() {
            return Ok(());
        }
        let reverse = iter.flags.contains(FTS5_SEGITER_REVERSE);
        let mut move_once = true;
        if let Some(dlidx) = &mut iter.doclist_index {
            let mut page = iter.leaf_page;
            if !reverse {
                while !fts5_dlidx_iter_eof(index, dlidx) && target > fts5_dlidx_iter_rowid(dlidx) {
                    page = fts5_dlidx_iter_pgno(dlidx);
                    fts5_dlidx_iter_next(index, host, config, dlidx)?;
                }
                if page > iter.leaf_page {
                    fts5_seg_iter_goto_page(index, host, config, iter, page)?;
                    move_once = false;
                }
            } else if target < iter.rowid {
                while !fts5_dlidx_iter_eof(index, dlidx) && target < fts5_dlidx_iter_rowid(dlidx) {
                    fts5_dlidx_iter_prev(index, host, config, dlidx)?;
                }
                page = fts5_dlidx_iter_pgno(dlidx);
                if page < iter.leaf_page {
                    if page <= iter.term_leaf_page {
                        return Err(index.corrupt_iter(config, iter));
                    }
                    iter.leaf_page = page + 1;
                    fts5_seg_iter_reverse_new_page(index, host, config, iter)?;
                    move_once = false;
                }
            }
        }
        if move_once {
            advance_segment(index, host, config, iter)?;
        } else {
            iter.shadows_delete = false;
        }
        while iter.leaf.is_some()
            && if reverse {
                iter.rowid > target
            } else {
                iter.rowid < target
            }
        {
            advance_segment(index, host, config, iter)?;
        }
        Ok(())
    })
}

pub fn fts5_tombstone_key_size(data: &Fts5Data) -> DbResult<usize> {
    Ok(if data.as_bytes().first().ok_or_else(corrupt)? == &4 {
        4
    } else {
        8
    })
}

pub fn fts5_tombstone_slot_count(data: &Fts5Data) -> DbResult<usize> {
    Ok(if data.len() > 16 {
        (data.len() - 8) / fts5_tombstone_key_size(data)?
    } else {
        1
    })
}

fn fts5_index_tombstone_query(data: &Fts5Data, pages: usize, rowid: u64) -> DbResult<bool> {
    let bytes = data.as_bytes();
    let key_size = fts5_tombstone_key_size(data)?;
    let slots = fts5_tombstone_slot_count(data)?;
    if rowid == 0 {
        return Ok(*bytes.get(1).ok_or_else(corrupt)? != 0);
    }
    let mut slot = ((rowid / pages as u64) % slots as u64) as usize;
    for _ in 0..slots {
        let key = bytes.get(8 + slot * key_size..).ok_or_else(corrupt)?;
        let value = if key_size == 4 {
            u64::from(fts5_get_u32(key)?)
        } else {
            fts5_get_u64(key)?
        };
        if value == 0 || value == rowid {
            return Ok(value != 0);
        }
        slot = (slot + 1) % slots;
    }
    Ok(false)
}

fn segment_is_deleted(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &Fts5SegIter,
) -> DbResult<bool> {
    let Some(tombstones) = iter.tombstones.as_ref().filter(|_| iter.leaf.is_some()) else {
        return Ok(false);
    };
    let segment = iter.segment.ok_or_else(corrupt)?;
    let lock = || {
        tombstones.pages.lock().map_err(|_| {
            DbError::new(
                ResultCode::INTERNAL,
                "FTS5 tombstone page cache lock poisoned",
            )
        })
    };
    let rowid = iter.rowid as u64;
    let slot;
    {
        let pages = lock()?;
        if pages.is_empty() {
            return Err(corrupt());
        }
        slot = (rowid % pages.len() as u64) as usize;
        if let Some(page) = &pages[slot] {
            return fts5_index_tombstone_query(page, pages.len(), rowid);
        }
    }
    let data = index.data_read(
        host,
        config,
        fts5_tombstone_rowid(segment.segment_id, slot as u32)?,
    )?;
    let mut pages = lock()?;
    let count = pages.len();
    let data = pages.get_mut(slot).ok_or_else(corrupt)?.get_or_insert(data);
    fts5_index_tombstone_query(data, count, rowid)
}

/// Stream the current posting's position bytes without materializing its doclist.
pub fn fts5_chunk_iterate(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    mut chunk: impl FnMut(&mut Fts5Index, &mut dyn SqlHost, &[u8]) -> DbResult<()>,
) -> DbResult<()> {
    with_index(index, |index| {
        if config.detail == Fts5Detail::None {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "detail=none has no FTS5 position bytes",
            ));
        }
        let bytes = doclist_body(iter)?
            .get(iter.leaf_offset..)
            .ok_or_else(|| index.corrupt_index(config))?;
        let count = iter.poslist_size.min(bytes.len());
        chunk(index, host, &bytes[..count])?;
        let mut remaining = iter.poslist_size - count;
        let mut page = iter.leaf_page;
        let mut save_next = !iter.flags.contains(FTS5_SEGITER_REVERSE);
        while remaining > 0 {
            let Some(segment) = iter.segment else {
                return Err(index.corrupt_index(config));
            };
            page = page.checked_add(1).ok_or_else(corrupt)?;
            if page > segment.last_page {
                return Err(index.corrupt_iter(config, iter));
            }
            let data;
            let leaf = if save_next {
                save_next = false;
                if iter.next_leaf.is_none() {
                    iter.next_leaf = Some(index.leaf_read(
                        host,
                        config,
                        fts5_segment_rowid(segment.segment_id, page),
                    )?);
                }
                iter.next_leaf.as_ref().ok_or_else(corrupt)?
            } else {
                data =
                    index.leaf_read(host, config, fts5_segment_rowid(segment.segment_id, page))?;
                &data
            };
            let mut end = leaf.leaf_size().min(first_term(leaf)?.0);
            let rowid = usize::from(leaf.leaf_first_rowid_off()?);
            if rowid != 0 {
                end = end.min(rowid);
            }
            let bytes = leaf.as_bytes().get(LEAF_HEADER..end).ok_or_else(corrupt)?;
            let count = remaining.min(bytes.len());
            chunk(index, host, &bytes[..count])?;
            remaining -= count;
            if remaining != 0 && end < leaf.leaf_size() {
                return Err(index.corrupt_iter(config, iter));
            }
        }
        Ok(())
    })
}

fn fts5_index_colset_test(columns: &Fts5Colset, col: i32) -> bool {
    columns.columns.contains(&col)
}

enum FilterState {
    Skip,
    Include,
    Column,
}

struct PoslistCallbackCtx<'a> {
    buffer: &'a mut Fts5Buffer,
    columns: &'a Fts5Colset,
    state: FilterState,
}

struct PoslistOffsetsCtx<'a> {
    buffer: &'a mut Fts5Buffer,
    columns: &'a Fts5Colset,
    read: i64,
    written: i64,
}

fn fts5_poslist_offsets_callback(
    index: &mut Fts5Index,
    config: &Fts5Config,
    ctx: &mut PoslistOffsetsCtx<'_>,
    bytes: &[u8],
) -> DbResult<()> {
    let mut offset = 0;
    while offset < bytes.len() {
        let value = read_varint(bytes, &mut offset, fts5_get_varint32)
            .map_err(|_| index.corrupt_index(config))?;
        if value < 2 {
            return Err(index.corrupt_index(config));
        }
        ctx.read += i64::from(value - 2);
        if ctx.read as u64 >= config.columns.len() as u64 {
            return Err(index.corrupt_index(config));
        }
        if fts5_index_colset_test(ctx.columns, ctx.read as i32) {
            fts5_buffer_safe_append_varint(ctx.buffer, (ctx.read + 2 - ctx.written) as u64)?;
            ctx.written = ctx.read;
        }
    }
    Ok(())
}

fn fts5_poslist_filter_callback(
    index: &mut Fts5Index,
    config: &Fts5Config,
    ctx: &mut PoslistCallbackCtx<'_>,
    bytes: &[u8],
) -> DbResult<()> {
    let mut offset = 0;
    while offset < bytes.len() {
        if matches!(ctx.state, FilterState::Column) {
            let start = offset;
            let col = read_varint(bytes, &mut offset, fts5_get_varint32)
                .map_err(|_| index.corrupt_index(config))? as i32;
            if fts5_index_colset_test(ctx.columns, col) {
                fts5_buffer_safe_append_blob(ctx.buffer, &[1])?;
                fts5_buffer_safe_append_blob(ctx.buffer, &bytes[start..offset])?;
                ctx.state = FilterState::Include;
            } else {
                ctx.state = FilterState::Skip;
            }
        }
        let start = offset;
        while offset < bytes.len() && bytes[offset] != 1 {
            fts5_index_skip_varint(bytes, &mut offset).map_err(|_| index.corrupt_index(config))?;
        }
        if matches!(ctx.state, FilterState::Include) {
            fts5_buffer_safe_append_blob(ctx.buffer, &bytes[start..offset])?;
        }
        if offset < bytes.len() {
            offset += 1;
            ctx.state = FilterState::Column;
        }
    }
    Ok(())
}

/// Append a posting's payload without copying its size/delete field.
pub fn fts5_segiter_poslist(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5SegIter,
    columns: Option<&Fts5Colset>,
    buffer: &mut Fts5Buffer,
) -> DbResult<()> {
    with_index(index, |index| {
        if config.detail == Fts5Detail::None {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "detail=none has no FTS5 position bytes",
            ));
        }
        buffer.grow(iter.poslist_size + FTS5_DATA_ZERO_PADDING)?;
        match columns {
            None => fts5_chunk_iterate(index, host, config, iter, |_, _, bytes| {
                fts5_buffer_safe_append_blob(buffer, bytes)
            }),
            Some(columns) if config.detail == Fts5Detail::Full => {
                let mut ctx = PoslistCallbackCtx {
                    buffer,
                    columns,
                    state: if fts5_index_colset_test(columns, 0) {
                        FilterState::Include
                    } else {
                        FilterState::Skip
                    },
                };
                fts5_chunk_iterate(index, host, config, iter, |index, _, bytes| {
                    fts5_poslist_filter_callback(index, config, &mut ctx, bytes)
                })
            }
            Some(columns) => {
                let mut ctx = PoslistOffsetsCtx {
                    buffer,
                    columns,
                    read: 0,
                    written: 0,
                };
                fts5_chunk_iterate(index, host, config, iter, |index, _, bytes| {
                    fts5_poslist_offsets_callback(index, config, &mut ctx, bytes)
                })
            }
        }
    })
}

// Return a borrowed range for singleton filters; otherwise copy selected
// columns (including their original column markers) into the output buffer.
fn fts5_index_extract_colset(
    bytes: &[u8],
    columns: &Fts5Colset,
    buffer: &mut Fts5Buffer,
) -> DbResult<Option<Range<usize>>> {
    let single = columns.columns.len() == 1;
    if !single {
        buffer.grow(bytes.len() + FTS5_DATA_ZERO_PADDING)?;
    }
    let mut columns = columns.columns.iter().copied().peekable();
    let mut column = 0;
    let mut start = 0;
    let mut offset = 0;
    loop {
        while columns.peek().is_some_and(|&wanted| wanted < column) {
            columns.next();
        }
        let Some(&wanted) = columns.peek() else {
            return Ok(None);
        };
        while offset < bytes.len() && bytes[offset] != 1 {
            fts5_index_skip_varint(bytes, &mut offset)?;
        }
        if wanted == column {
            if single {
                return Ok(Some(start..offset));
            }
            fts5_buffer_safe_append_blob(buffer, &bytes[start..offset])?;
        }
        if offset == bytes.len() {
            return Ok(None);
        }
        start = offset;
        offset += 1;
        column = read_varint(bytes, &mut offset, fts5_get_varint32)? as i32;
    }
}

fn fts5_iter_set_outputs_col100(
    bytes: &[u8],
    columns: &Fts5Colset,
    buffer: &mut Fts5Buffer,
) -> DbResult<()> {
    let mut wanted = columns.columns.iter().copied().peekable();
    let (mut read, mut written) = (0i32, 0);
    for &byte in bytes {
        read += i32::from(byte) - 2;
        while wanted.peek().is_some_and(|&column| column < read) {
            wanted.next();
        }
        match wanted.peek() {
            None => break,
            Some(&column) if column == read => {
                fts5_buffer_safe_append_blob(buffer, &[(read - written + 2) as u8])?;
                written = read;
            }
            _ => {}
        }
    }
    Ok(())
}

fn fts5_iter_set_outputs_noop<TokenData>(
    _: &mut Fts5Iter<'_, TokenData>,
    _: usize,
) -> DbResult<()> {
    Ok(())
}

/// Enable the built-in output policy. A supplied `set_outputs` function
/// overrides it (for example for a cursor that only needs raw merge entries).
pub fn fts5_iter_set_output_cb<TokenData>(
    index: &mut Fts5Index,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
) -> DbResult<()> {
    with_index(index, |_| {
        if config.detail == Fts5Detail::Columns
            && config.columns.len() <= 100
            && iter
                .columns
                .is_some_and(|columns| !columns.columns.is_empty())
        {
            iter.poslist.grow(config.columns.len())?;
        }
        iter.set_outputs = None;
        Ok(())
    })
}

/// Refresh the public posting, also usable after a raw `next2` advance.
pub fn fts5_iter_set_outputs<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
) -> DbResult<()> {
    with_index(index, |index| {
        let segment = winner_index(iter);
        if iter.segments[segment].leaf.is_none() {
            iter.output = None;
            return Ok(());
        }
        if let Some(callback) = iter.set_outputs {
            return callback(iter, segment);
        }
        iter.poslist.zero::<BufferOps>();
        let seg = &mut iter.segments[segment];
        let rowid = seg.rowid;
        let poslist = if config.detail == Fts5Detail::None {
            // Only the presence bit in `poslist_size` is meaningful here.
            Fts5PoslistSource::Buffer
        } else if iter
            .columns
            .is_some_and(|columns| columns.columns.is_empty())
        {
            for segment in &mut iter.segments {
                fts5_seg_iter_clear(segment);
            }
            fts5_multi_iter_set_eof(iter);
            return Ok(());
        } else {
            let start = seg.leaf_offset;
            let end = start.checked_add(seg.poslist_size).ok_or_else(corrupt)?;
            let direct = doclist_body(seg)?.get(start..end);
            match (iter.columns, direct) {
                (None, Some(_)) => Fts5PoslistSource::Leaf {
                    segment,
                    range: start..end,
                },
                (Some(columns), Some(bytes)) if config.detail == Fts5Detail::Full => {
                    match fts5_index_extract_colset(bytes, columns, &mut iter.poslist)? {
                        Some(range) => Fts5PoslistSource::Leaf {
                            segment,
                            range: start + range.start..start + range.end,
                        },
                        None => Fts5PoslistSource::Buffer,
                    }
                }
                (Some(columns), Some(bytes))
                    if config.columns.len() <= 100 && bytes.len() <= config.columns.len() =>
                {
                    fts5_iter_set_outputs_col100(bytes, columns, &mut iter.poslist)?;
                    Fts5PoslistSource::Buffer
                }
                (columns, _) => {
                    fts5_segiter_poslist(index, host, config, seg, columns, &mut iter.poslist)?;
                    Fts5PoslistSource::Buffer
                }
            }
        };
        iter.output = Some(Fts5IterOutput { rowid, poslist });
        Ok(())
    })
}

fn rowid_cmp(left: i64, right: i64, reverse: bool) -> Ordering {
    if reverse {
        right.cmp(&left)
    } else {
        left.cmp(&right)
    }
}

fn winner_index<TokenData>(iter: &Fts5Iter<'_, TokenData>) -> usize {
    usize::from(iter.first[1].first)
}

pub fn fts5_multi_iter_rowid<TokenData>(iter: &Fts5Iter<'_, TokenData>) -> i64 {
    iter.segments[winner_index(iter)].rowid
}

pub fn fts5_multi_iter_term<'a, TokenData>(iter: &'a Fts5Iter<'_, TokenData>) -> &'a [u8] {
    iter.segments[winner_index(iter)].term.as_bytes()
}

pub fn fts5_multi_iter_eof<TokenData>(index: &Fts5Index, iter: &Fts5Iter<'_, TokenData>) -> bool {
    index.error.is_some() || iter.segments[winner_index(iter)].leaf.is_none()
}

fn fts5_multi_iter_is_empty<TokenData>(iter: &Fts5Iter<'_, TokenData>) -> bool {
    let seg = &iter.segments[winner_index(iter)];
    seg.leaf.is_some() && seg.poslist_size == 0
}

pub fn fts5_multi_iter_is_deleted<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &Fts5Iter<'_, TokenData>,
) -> DbResult<bool> {
    with_index(index, |index| {
        segment_is_deleted(index, host, config, &iter.segments[winner_index(iter)])
    })
}

fn comparison_inputs<TokenData>(iter: &Fts5Iter<'_, TokenData>, node: usize) -> (usize, usize) {
    let leaves = iter.segments.len() / 2;
    if node >= leaves {
        let left = (node - leaves) * 2;
        (left, left + 1)
    } else {
        (
            usize::from(iter.first[node * 2].first),
            usize::from(iter.first[node * 2 + 1].first),
        )
    }
}

fn compare_key(lhs: &Fts5SegIter, rhs: &Fts5SegIter, reverse: bool) -> (Ordering, bool) {
    match (lhs.leaf.is_some(), rhs.leaf.is_some()) {
        (false, _) => (Ordering::Greater, false),
        (true, false) => (Ordering::Less, false),
        (true, true) => {
            let terms = lhs.term.as_bytes().cmp(rhs.term.as_bytes());
            if terms.is_eq() {
                (rowid_cmp(lhs.rowid, rhs.rowid, reverse), true)
            } else {
                (terms, false)
            }
        }
    }
}

fn fts5_multi_iter_do_compare<TokenData>(
    iter: &mut Fts5Iter<'_, TokenData>,
    node: usize,
) -> Option<usize> {
    let (left, right) = comparison_inputs(iter, node);
    let (order, terms_equal) =
        compare_key(&iter.segments[left], &iter.segments[right], iter.reverse);
    if order.is_eq() {
        // The left subtree contains only newer segments than the right.
        let duplicate = &mut iter.segments[right];
        let deleted = duplicate.deleted || duplicate.shadows_delete;
        duplicate.shadows_delete = false;
        iter.segments[left].shadows_delete |= deleted;
        return Some(right);
    }
    iter.first[node] = Fts5CResult {
        first: if order.is_lt() {
            left as u16
        } else {
            right as u16
        },
        terms_equal,
    };
    None
}

fn fts5_multi_iter_set_eof<TokenData>(iter: &mut Fts5Iter<'_, TokenData>) {
    let seg = &iter.segments[winner_index(iter)];
    iter.switch_rowid = seg.rowid;
    if seg.leaf.is_none() {
        iter.output = None;
    }
}

fn fts5_assert_multi_iter_setup<TokenData>(iter: &Fts5Iter<'_, TokenData>) {
    if cfg!(debug_assertions) {
        let winner = winner_index(iter);
        let first = &iter.segments[winner];
        for (i, seg) in iter.segments.iter().enumerate() {
            debug_assert!(
                i == winner
                    || seg.leaf.is_none()
                    || first.term.as_bytes() != seg.term.as_bytes()
                    || !rowid_cmp(seg.rowid, iter.switch_rowid, iter.reverse).is_lt()
            );
        }
        for node in 1..iter.segments.len() {
            let (left, right) = comparison_inputs(iter, node);
            let (order, terms_equal) =
                compare_key(&iter.segments[left], &iter.segments[right], iter.reverse);
            debug_assert!(!order.is_eq());
            debug_assert_eq!(iter.first[node].terms_equal, terms_equal);
            if iter.segments[left].leaf.is_some() || iter.segments[right].leaf.is_some() {
                debug_assert_eq!(
                    usize::from(iter.first[node].first),
                    if order.is_lt() { left } else { right }
                );
            }
        }
    }
}

fn fts5_multi_iter_advanced<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
    changed: usize,
    stop: usize,
) -> DbResult<()> {
    let len = iter.segments.len();
    let mut node = (len + changed) / 2;
    while node >= stop {
        if let Some(duplicate) = fts5_multi_iter_do_compare(iter, node) {
            advance_segment(index, host, config, &mut iter.segments[duplicate])?;
            node = (len + duplicate) / 2;
        } else {
            node /= 2;
        }
    }
    Ok(())
}

fn fts5_multi_iter_advance_rowid<TokenData>(
    iter: &mut Fts5Iter<'_, TokenData>,
    changed: usize,
) -> bool {
    if rowid_cmp(
        iter.segments[changed].rowid,
        iter.switch_rowid,
        iter.reverse,
    )
    .is_lt()
    {
        return true;
    }
    let mut candidate = changed;
    let mut other = changed ^ 1;
    let mut node = (iter.segments.len() + changed) / 2;
    iter.switch_rowid = if iter.reverse { i64::MIN } else { i64::MAX };
    loop {
        if iter.first[node].terms_equal {
            let rowid = iter.segments[other].rowid;
            match rowid_cmp(rowid, iter.segments[candidate].rowid, iter.reverse) {
                Ordering::Equal => return false,
                Ordering::Less => {
                    iter.switch_rowid = rowid;
                    candidate = other;
                }
                Ordering::Greater => {
                    if rowid_cmp(rowid, iter.switch_rowid, iter.reverse).is_lt() {
                        iter.switch_rowid = rowid;
                    }
                }
            }
        }
        iter.first[node].first = candidate as u16;
        if node == 1 {
            return true;
        }
        other = usize::from(iter.first[node ^ 1].first);
        node /= 2;
    }
}

pub fn fts5_multi_iter_alloc<'columns, TokenData>(
    index: &mut Fts5Index,
    count: usize,
    columns: Option<&'columns Fts5Colset>,
) -> DbResult<Fts5Iter<'columns, TokenData>> {
    with_index(index, |_| {
        if count > usize::from(u16::MAX) + 1 {
            return Err(DbError::new(
                ResultCode::NOMEM,
                "too many FTS5 segment iterators",
            ));
        }
        let mut iter = Fts5Iter::new(count, columns)?;
        iter.set_outputs = Some(fts5_iter_set_outputs_noop);
        Ok(iter)
    })
}

pub fn fts5_multi_iter_finish_setup<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
) -> DbResult<()> {
    with_index(index, |index| {
        for node in (1..iter.segments.len()).rev() {
            if let Some(duplicate) = fts5_multi_iter_do_compare(iter, node) {
                advance_segment(index, host, config, &mut iter.segments[duplicate])?;
                fts5_multi_iter_advanced(index, host, config, iter, duplicate, node)?;
            }
        }
        fts5_multi_iter_set_eof(iter);
        fts5_assert_multi_iter_setup(iter);
        if (iter.skip_empty && fts5_multi_iter_is_empty(iter))
            || fts5_multi_iter_is_deleted(index, host, config, iter)?
        {
            fts5_multi_iter_next(index, host, config, iter, None)
        } else {
            fts5_iter_set_outputs(index, host, config, iter)
        }
    })
}

#[derive(Default)]
pub struct Fts5MergeOptions<'columns, 'term> {
    pub flags: Fts5IndexQueryFlags,
    pub columns: Option<&'columns Fts5Colset>,
    pub term: Option<&'term [u8]>,
    /// Only merge up to this many of the oldest segments in the given level.
    pub level: Option<(usize, usize)>,
}

pub fn fts5_multi_iter_new<'columns, TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &Fts5Structure,
    options: Fts5MergeOptions<'columns, '_>,
) -> DbResult<Fts5Iter<'columns, TokenData>> {
    with_index(index, |index| {
        let flags = options.flags;
        let hash = options.level.is_none()
            && !flags.contains(FTS5INDEX_QUERY_SKIPHASH)
            && index.hash.is_some();
        let count = if let Some((level, count)) = options.level {
            structure
                .levels
                .get(level)
                .ok_or_else(corrupt)?
                .segments
                .len()
                .min(count)
        } else {
            structure.segment_count() + usize::from(hash)
        };
        let mut iter = fts5_multi_iter_alloc(index, count, options.columns)?;
        iter.reverse = flags.contains(FTS5INDEX_QUERY_DESC);
        iter.skip_empty = flags.contains(FTS5INDEX_QUERY_SKIPEMPTY);
        if iter.reverse && (options.term.is_none() || flags.contains(FTS5INDEX_QUERY_SCAN)) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "descending FTS5 merge requires an exact term",
            ));
        }
        if !flags.contains(FTS5INDEX_QUERY_NOOUTPUT) {
            fts5_iter_set_output_cb(index, config, &mut iter)?;
        }
        if let Some((level, _)) = options.level {
            if options.term.is_some() {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "FTS5 level merge cannot seek a term",
                ));
            }
            for (slot, seg) in structure.levels[level].segments[..count]
                .iter()
                .rev()
                .enumerate()
            {
                fts5_seg_iter_init(index, host, config, seg, &mut iter.segments[slot])?;
            }
        } else {
            if hash {
                fts5_seg_iter_hash_init(index, config, options.term, flags, &mut iter.segments[0])?;
            }
            let segments = structure
                .levels
                .iter()
                .flat_map(|level| level.segments.iter().rev());
            for (slot, seg) in iter.segments[usize::from(hash)..].iter_mut().zip(segments) {
                if let Some(term) = options.term {
                    fts5_seg_iter_seek_init(index, host, config, term, flags, seg, slot)?;
                } else {
                    fts5_seg_iter_init(index, host, config, seg, slot)?;
                }
            }
        }
        fts5_multi_iter_finish_setup(index, host, config, &mut iter)?;
        Ok(iter)
    })
}

pub fn fts5_multi_iter_new2<'columns, TokenData>(
    index: &mut Fts5Index,
    config: &Fts5Config,
    data: Fts5Data,
    reverse: bool,
) -> DbResult<Fts5Iter<'columns, TokenData>> {
    with_index(index, |index| {
        let mut iter = fts5_multi_iter_alloc(index, 2, None)?;
        iter.reverse = reverse;
        iter.first[1].first = 1;
        let seg = &mut iter.segments[1];
        seg.flags = if reverse {
            FTS5_SEGITER_ONETERM | FTS5_SEGITER_REVERSE
        } else {
            FTS5_SEGITER_ONETERM
        };
        if !data.is_empty() {
            set_doclist(seg, config.detail, data)?;
        }
        fts5_seg_iter_set_next(seg, config.detail);
        fts5_multi_iter_set_eof(&mut iter);
        Ok(iter)
    })
}

fn advance_winner<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
    from: Option<i64>,
) -> DbResult<bool> {
    iter.output = None;
    let first = winner_index(iter);
    let seg = &mut iter.segments[first];
    let new_term = if let Some(rowid) = from.filter(|_| seg.doclist_index.is_some()) {
        fts5_seg_iter_next_from(index, host, config, seg, rowid)?;
        false
    } else {
        advance_segment(index, host, config, seg)?
    };
    let rebuilt = seg.leaf.is_none() || new_term || !fts5_multi_iter_advance_rowid(iter, first);
    if rebuilt {
        fts5_multi_iter_advanced(index, host, config, iter, first, 1)?;
        fts5_multi_iter_set_eof(iter);
    }
    fts5_assert_multi_iter_setup(iter);
    Ok(rebuilt)
}

pub fn fts5_multi_iter_next<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
    mut from: Option<i64>,
) -> DbResult<()> {
    with_index(index, |index| {
        while !fts5_multi_iter_eof(index, iter) {
            advance_winner(index, host, config, iter, from.take())?;
            if fts5_multi_iter_eof(index, iter) {
                break;
            }
            if (!iter.skip_empty || !fts5_multi_iter_is_empty(iter))
                && !fts5_multi_iter_is_deleted(index, host, config, iter)?
            {
                return fts5_iter_set_outputs(index, host, config, iter);
            }
        }
        Ok(())
    })
}

pub fn fts5_multi_iter_next2<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
) -> DbResult<bool> {
    with_index(index, |index| {
        let mut new_term = false;
        while !fts5_multi_iter_eof(index, iter) {
            new_term |= advance_winner(index, host, config, iter, None)?;
            if !(fts5_multi_iter_is_empty(iter)
                || fts5_multi_iter_is_deleted(index, host, config, iter)?)
            {
                break;
            }
        }
        Ok(new_term)
    })
}

pub fn fts5_multi_iter_next_from<TokenData>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5Iter<'_, TokenData>,
    target: i64,
) -> DbResult<()> {
    loop {
        fts5_multi_iter_next(index, host, config, iter, Some(target))?;
        if fts5_multi_iter_eof(index, iter)
            || !rowid_cmp(fts5_multi_iter_rowid(iter), target, iter.reverse).is_lt()
        {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::format::Fts5StructureLevel;
    use super::*;
    use crate::hash::Fts5Hash;
    use crate::spine::Fts5Column;
    use crate::varint::fts5_put_varint;
    use core::sqliteint::{
        BlobId, BlobMode, Encoding, FunctionValue, PrepareFlags, VariableNumber,
    };
    use core::vdbemem::{Mem, ValueSettings};
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct Host {
        blocks: BTreeMap<i64, Vec<u8>>,
        splits: BTreeMap<u32, BTreeMap<Vec<u8>, Value>>,
        encoding: Encoding,
        prepared: Vec<Vec<u8>>,
        reads: Vec<i64>,
        open: Option<i64>,
        segment: u32,
        key: Option<Vec<u8>>,
        value: Option<Value>,
        blob_cell: Mem<'static>,
        page_cell: Mem<'static>,
        resets: usize,
        step_error: Option<DbError>,
        reset_error: Option<DbError>,
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            assert_eq!(
                flags,
                PrepareFlags::PERSISTENT
                    .union(PrepareFlags::NO_VTAB)
                    .union(PrepareFlags::FROM_DDL)
            );
            let id = StatementId(self.prepared.len() as u32);
            self.prepared.push(sql.to_vec());
            Ok(Some(id))
        }

        fn bind(&mut self, _: StatementId, param: VariableNumber, value: &Value) -> DbResult<()> {
            match (param, value) {
                (1, Value::Integer(id)) => self.segment = *id as u32,
                (2, Value::Blob(key)) => self.key = Some(key.clone()),
                (2, Value::Null) => self.key = None,
                _ => unreachable!(),
            }
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<StepOutcome> {
            if let Some(error) = self.step_error.take() {
                return Err(error);
            }
            let key = self.key.as_deref().unwrap();
            let sql = &self.prepared[stmt.0 as usize];
            let ascending = sql.ends_with(b"ASC LIMIT 1");
            let result = self.splits.get(&self.segment).and_then(|terms| {
                if ascending {
                    terms.iter().find(|(term, _)| term.as_slice() > key)
                } else {
                    terms.iter().rfind(|(term, _)| term.as_slice() <= key)
                }
            });
            Ok(if let Some((_, value)) = result {
                self.page_cell = Mem::from_value(value.clone(), ValueSettings::default());
                if matches!(value, Value::Blob(_)) {
                    self.page_cell.change_encoding(self.encoding)?;
                }
                self.value = Some(value.clone());
                StepOutcome::Row
            } else {
                StepOutcome::Done
            })
        }

        fn column(&self, _: StatementId, column: usize) -> DbResult<&Value> {
            assert_eq!(column, 0);
            Ok(self.value.as_ref().unwrap())
        }

        fn column_value(&self, _: StatementId, column: usize) -> DbResult<FunctionValue<'_>> {
            assert_eq!(column, 0);
            Ok(self.page_cell.callback_value())
        }

        fn column_blob(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            let value = self.column(stmt, column)?.clone();
            self.blob_cell = Mem::from_value(value, Default::default());
            self.blob_cell.value_blob()
        }

        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            self.resets += 1;
            self.reset_error.take().map_or(Ok(()), Err)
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
            rowid: i64,
            mode: BlobMode,
        ) -> DbResult<BlobId> {
            assert_eq!(mode, BlobMode::ReadOnly);
            self.blob_reopen(BlobId(0), rowid)?;
            Ok(BlobId(0))
        }

        fn blob_reopen(&mut self, _: BlobId, rowid: i64) -> DbResult<()> {
            self.reads.push(rowid);
            if self.blocks.contains_key(&rowid) {
                self.open = Some(rowid);
                Ok(())
            } else {
                self.open = None;
                Err(DbError::new(ResultCode::ERROR, "missing FTS5 blob"))
            }
        }

        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(self.blocks[&self.open.unwrap()].len())
        }

        fn blob_read(&mut self, _: BlobId, offset: usize, out: &mut [u8]) -> DbResult<()> {
            out.copy_from_slice(&self.blocks[&self.open.unwrap()][offset..][..out.len()]);
            Ok(())
        }

        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }

        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            self.open = None;
            Ok(())
        }
    }

    fn test_config(detail: Fts5Detail, columns: usize) -> Fts5Config {
        let mut config = Fts5Config::new(b"main".to_vec(), b"d'oc".to_vec());
        config.detail = detail;
        config.settings.version = Some(FTS5_CURRENT_VERSION);
        config.columns = (0..columns)
            .map(|i| Fts5Column {
                name: format!("c{i}").into_bytes(),
                unindexed: false,
            })
            .collect();
        config
    }

    fn segment(id: u32, pages: u32) -> Fts5StructureSegment {
        Fts5StructureSegment {
            segment_id: id,
            first_page: 1,
            last_page: pages,
            ..Fts5StructureSegment::default()
        }
    }

    fn structure(segments: Vec<Fts5StructureSegment>) -> Fts5Structure {
        Fts5Structure {
            levels: vec![Fts5StructureLevel {
                merging: 0,
                segments,
            }],
            ..Fts5Structure::default()
        }
    }

    fn varint(out: &mut Vec<u8>, value: u64) {
        let mut buf = [0; 9];
        let len = fts5_put_varint(&mut buf, value).unwrap();
        out.extend_from_slice(&buf[..usize::from(len)]);
    }

    fn leaf(rowid_offset: u16, continuation: &[u8], terms: &[(&[u8], &[u8])]) -> Vec<u8> {
        let mut body = vec![0; LEAF_HEADER];
        body[..2].copy_from_slice(&rowid_offset.to_be_bytes());
        body.extend_from_slice(continuation);
        let mut footer = Vec::new();
        let mut previous_offset = 0;
        let mut previous_term: Option<&[u8]> = None;
        for &(term, doclist) in terms {
            varint(&mut footer, (body.len() - previous_offset) as u64);
            previous_offset = body.len();
            let keep = previous_term.map_or(0, |previous| {
                previous
                    .iter()
                    .zip(term)
                    .take_while(|(a, b)| a == b)
                    .count()
            });
            if previous_term.is_some() {
                varint(&mut body, keep as u64);
            }
            varint(&mut body, (term.len() - keep) as u64);
            body.extend_from_slice(&term[keep..]);
            body.extend_from_slice(doclist);
            previous_term = Some(term);
        }
        let size = body.len() as u16;
        body[2..4].copy_from_slice(&size.to_be_bytes());
        body.extend(footer);
        body
    }

    #[test]
    fn seeks_compressed_terms_and_follows_shadow_page_keys() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let segment = segment(7, 2);
        host.blocks.insert(
            fts5_segment_rowid(7, 1),
            leaf(0, &[], &[(b"0aa", &[1, 2, 2]), (b"0ab", &[3, 2, 2])]),
        );
        host.blocks.insert(
            fts5_segment_rowid(7, 2),
            leaf(0, &[], &[(b"0ba", &[9, 2, 2])]),
        );
        host.splits
            .entry(7)
            .or_default()
            .insert(b"0b".to_vec(), Value::Integer(2 << 1));
        let mut seg = Fts5SegIter::default();

        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0ab",
            Fts5IndexQueryFlags::default(),
            &segment,
            &mut seg,
        )
        .unwrap();
        assert_eq!((seg.term.as_bytes(), seg.rowid), (&b"0ab"[..], 3));
        assert!(!advance_segment(&mut index, &mut host, &config, &mut seg).unwrap());
        assert!(seg.leaf.is_none());

        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0az",
            FTS5INDEX_QUERY_SCAN,
            &segment,
            &mut seg,
        )
        .unwrap();
        assert_eq!((seg.term.as_bytes(), seg.rowid), (&b"0ba"[..], 9));
        fts5_seg_iter_next_init(&mut index, &mut host, &config, b"0aa", &segment, &mut seg)
            .unwrap();
        assert_eq!((seg.term.as_bytes(), seg.rowid), (&b"0ba"[..], 9));
        assert_eq!(host.prepared.len(), 2);
        assert_eq!(host.prepared[0], b"SELECT pgno FROM 'main'.'d''oc_idx' WHERE segid=? AND term<=? ORDER BY term DESC LIMIT 1");
        assert_eq!(host.prepared[1], b"SELECT pgno FROM 'main'.'d''oc_idx' WHERE segid=? AND term>? ORDER BY term ASC LIMIT 1");
        assert_eq!(host.resets, 3);
        assert!(host.key.is_none());
    }

    #[test]
    fn shadow_page_lookup_coerces_text_at_the_width_of_each_query() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        let next_page = 0x4000_0001;
        let segment = segment(7, next_page);
        host.blocks.insert(
            fts5_segment_rowid(7, 1),
            leaf(0, &[], &[(b"0b", &[3, 2, 2])]),
        );
        host.blocks.insert(
            fts5_segment_rowid(7, next_page),
            leaf(0, &[], &[(b"0c", &[9, 2, 2])]),
        );
        host.splits.entry(7).or_default().insert(
            b"0b".to_vec(),
            Value::Text {
                bytes: (i64::from(next_page) << 1).to_string().into_bytes(),
                encoding: Encoding::Utf8,
            },
        );
        let mut seg = Fts5SegIter::default();

        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0b",
            Fts5IndexQueryFlags::default(),
            &segment,
            &mut seg,
        )
        .unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (1, 3));

        fts5_seg_iter_next_init(&mut index, &mut host, &config, b"0a", &segment, &mut seg).unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (next_page, 9));
    }

    #[test]
    fn shadow_page_lookup_casts_utf16_blobs_before_returning_them() {
        let config = test_config(Fts5Detail::Full, 1);
        let segment = segment(7, 12);
        for (encoding, bytes) in [
            (Encoding::Utf16Le, [b'2', 0, b'4', 0]),
            (Encoding::Utf16Be, [0, b'2', 0, b'4']),
        ] {
            let mut index = Fts5Index::new(&config).unwrap();
            let mut host = Host {
                encoding,
                ..Host::default()
            };
            host.blocks.insert(
                fts5_segment_rowid(7, 1),
                leaf(0, &[], &[(b"0a", &[3, 2, 2])]),
            );
            host.blocks.insert(
                fts5_segment_rowid(7, 12),
                leaf(0, &[], &[(b"0b", &[9, 2, 2])]),
            );
            host.splits
                .entry(7)
                .or_default()
                .insert(b"0b".to_vec(), Value::Blob(bytes.to_vec()));
            let mut seg = Fts5SegIter::default();

            fts5_seg_iter_seek_init(
                &mut index,
                &mut host,
                &config,
                b"0b",
                Fts5IndexQueryFlags::default(),
                &segment,
                &mut seg,
            )
            .unwrap();
            assert_eq!((seg.leaf_page, seg.rowid), (12, 9));

            fts5_seg_iter_next_init(&mut index, &mut host, &config, b"0a", &segment, &mut seg)
                .unwrap();
            assert_eq!((seg.leaf_page, seg.rowid), (12, 9));
            assert_eq!(host.reads, [fts5_segment_rowid(7, 12); 2]);
        }
    }

    #[test]
    fn shadow_page_lookup_distinguishes_null_pgno_from_no_row() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        host.splits
            .entry(7)
            .or_default()
            .insert(b"0b".to_vec(), Value::Null);
        let stmt = fts5_idx_select_stmt(&mut index, &mut host, &config).unwrap();

        assert_eq!(idx_lookup(&mut host, stmt, 7, b"0b").unwrap(), Some(0));
        assert_eq!(idx_lookup(&mut host, stmt, 7, b"0a").unwrap(), None);
    }

    #[test]
    fn successor_page_shifts_then_narrows_and_distinguishes_zero_from_eof() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        let segment = segment(7, 1);
        for (page, rowid) in [(0, 3), (1, 7)] {
            host.blocks.insert(
                fts5_segment_rowid(7, page),
                leaf(0, &[], &[(b"0b", &[rowid, 2, 2])]),
            );
        }
        let mut iter = Fts5SegIter::default();
        for (value, rowid) in [
            (None, None),
            (Some(-2), None),
            (Some(0), Some(3)),
            (Some(8_589_934_594), Some(7)),
        ] {
            let splits = host.splits.entry(7).or_default();
            splits.clear();
            if let Some(value) = value {
                splits.insert(b"0b".to_vec(), Value::Integer(value));
            }
            fts5_seg_iter_next_init(&mut index, &mut host, &config, b"0a", &segment, &mut iter)
                .unwrap();
            assert_eq!(iter.leaf.as_ref().map(|_| iter.rowid), rowid);
        }
        assert_eq!(
            host.reads,
            [fts5_segment_rowid(7, 0), fts5_segment_rowid(7, 1)]
        );
    }

    #[test]
    fn scans_first_term_after_a_continued_doclist_on_the_same_leaf() {
        for detail in [Fts5Detail::Full, Fts5Detail::None] {
            let config = test_config(detail, 1);
            let mut index = Fts5Index::new(&config).unwrap();
            let mut host = Host::default();
            let doclist = |rowid| match detail {
                Fts5Detail::None => vec![rowid],
                _ => vec![rowid, 2, 2],
            };
            host.blocks.insert(
                fts5_segment_rowid(7, 1),
                leaf(0, &[], &[(b"0a", &doclist(5))]),
            );
            host.blocks.insert(
                fts5_segment_rowid(7, 2),
                leaf(
                    4,
                    &doclist(12),
                    &[(b"0bbb", &doclist(3)), (b"0bbc", &doclist(8))],
                ),
            );
            let mut iter = Fts5SegIter::default();
            fts5_seg_iter_init(&mut index, &mut host, &config, &segment(7, 2), &mut iter).unwrap();
            assert_eq!((iter.term.as_bytes(), iter.rowid), (&b"0a"[..], 5));
            for (new_term, term, rowid) in [
                (false, &b"0a"[..], 12),
                (true, b"0bbb", 3),
                (true, b"0bbc", 8),
            ] {
                assert_eq!(
                    advance_segment(&mut index, &mut host, &config, &mut iter).unwrap(),
                    new_term
                );
                assert_eq!((iter.term.as_bytes(), iter.rowid), (term, rowid));
            }
            assert!(!advance_segment(&mut index, &mut host, &config, &mut iter).unwrap());
            assert!(iter.leaf.is_none());
        }
    }

    #[test]
    fn continuation_rowid_at_leaf_end_requires_a_position_size_except_in_detail_none() {
        for detail in [Fts5Detail::Full, Fts5Detail::Columns, Fts5Detail::None] {
            let config = test_config(detail, 1);
            let mut index = Fts5Index::new(&config).unwrap();
            let mut host = Host::default();
            let first_doclist: &[u8] = if detail == Fts5Detail::None {
                &[5]
            } else {
                &[5, 2, 2]
            };
            host.blocks.insert(
                fts5_segment_rowid(6, 1),
                leaf(0, &[], &[(b"0a", first_doclist)]),
            );
            host.blocks
                .insert(fts5_segment_rowid(6, 2), leaf(4, &[0x81, 0], &[]));
            let mut iter = Fts5SegIter::default();
            fts5_seg_iter_init(&mut index, &mut host, &config, &segment(6, 2), &mut iter).unwrap();

            let result = advance_segment(&mut index, &mut host, &config, &mut iter);
            if detail == Fts5Detail::None {
                assert!(!result.unwrap());
                assert_eq!((iter.leaf_page, iter.rowid), (2, 128));
            } else {
                let error = result.unwrap_err();
                assert_eq!(error.code, FTS5_CORRUPT);
                assert_eq!(
                    error.message_bytes(),
                    b"fts5: corruption on page 2, segment 6, table \"d'oc\""
                );
                assert_eq!(index.error, Some(error));
            }
        }
    }

    #[test]
    fn follows_doclist_index_children_and_skips_zero_page_entries_in_both_directions() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        host.blocks
            .insert(fts5_dlidx_rowid(4, 0, 1), vec![1, 3, 10, 0, 5, 0]);
        host.blocks
            .insert(fts5_dlidx_rowid(4, 1, 1), vec![0, 1, 10, 12]);
        host.blocks
            .insert(fts5_dlidx_rowid(4, 0, 2), vec![1, 7, 22, 0, 4]);
        let expected = [(3, 10), (5, 15), (7, 22), (9, 26)];
        for reverse in [false, true] {
            let mut it =
                fts5_dlidx_iter_init(&mut index, &mut host, &config, reverse, 4, 1).unwrap();
            let mut values = Vec::new();
            while !fts5_dlidx_iter_eof(&index, &it) {
                values.push((fts5_dlidx_iter_pgno(&it), fts5_dlidx_iter_rowid(&it)));
                if reverse {
                    fts5_dlidx_iter_prev(&mut index, &mut host, &config, &mut it).unwrap();
                } else {
                    fts5_dlidx_iter_next(&mut index, &mut host, &config, &mut it).unwrap();
                }
            }
            if reverse {
                values.reverse();
            }
            assert_eq!(values, expected);
        }
    }

    #[test]
    fn indexed_next_from_jumps_and_always_advances_in_both_directions() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Full, 1);
        let segment = segment(3, 4);
        host.blocks.insert(
            fts5_segment_rowid(3, 1),
            leaf(0, &[], &[(b"0a", &[5, 2, 2])]),
        );
        host.blocks
            .insert(fts5_segment_rowid(3, 2), leaf(0, &[], &[]));
        host.blocks
            .insert(fts5_segment_rowid(3, 3), leaf(4, &[40, 2, 2, 5, 2, 2], &[]));
        host.blocks
            .insert(fts5_segment_rowid(3, 4), leaf(4, &[80, 2, 2, 5, 2, 2], &[]));
        host.blocks
            .insert(fts5_dlidx_rowid(3, 0, 1), vec![0, 3, 40, 40]);
        host.splits
            .entry(3)
            .or_default()
            .insert(b"0a".to_vec(), Value::Integer((1 << 1) | 1));

        let mut index = Fts5Index::new(&config).unwrap();
        let mut seg = Fts5SegIter::default();
        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0a",
            Fts5IndexQueryFlags::default(),
            &segment,
            &mut seg,
        )
        .unwrap();
        fts5_seg_iter_next_from(&mut index, &mut host, &config, &mut seg, 82).unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (4, 85));
        assert!(!host.reads.contains(&fts5_segment_rowid(3, 2)));
        assert!(!host.reads.contains(&fts5_segment_rowid(3, 3)));
        fts5_seg_iter_next_from(&mut index, &mut host, &config, &mut seg, 85).unwrap();
        assert!(seg.leaf.is_none());

        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0a",
            FTS5INDEX_QUERY_DESC,
            &segment,
            &mut seg,
        )
        .unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (4, 85));
        fts5_seg_iter_next_from(&mut index, &mut host, &config, &mut seg, 45).unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (3, 45));
        fts5_seg_iter_next_from(&mut index, &mut host, &config, &mut seg, 45).unwrap();
        assert_eq!(seg.rowid, 40);
        fts5_seg_iter_next_from(&mut index, &mut host, &config, &mut seg, 5).unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (1, 5));

        let mut config = config;
        config.settings.version = Some(crate::types::FTS5_CURRENT_VERSION_SECUREDELETE);
        host.blocks
            .insert(fts5_segment_rowid(3, 4), leaf(0, &[], &[]));
        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0a",
            FTS5INDEX_QUERY_DESC,
            &segment,
            &mut seg,
        )
        .unwrap();
        assert_eq!((seg.leaf_page, seg.rowid), (3, 45));

        while seg.leaf.is_some() {
            advance_segment(&mut index, &mut host, &config, &mut seg).unwrap();
        }
        let last_index_page = fts5_dlidx_iter_pgno(seg.doclist_index.as_ref().unwrap());
        fts5_seg_iter_next_from(&mut index, &mut host, &config, &mut seg, i64::MIN).unwrap();
        let dlidx = seg.doclist_index.as_ref().unwrap();
        assert!(!fts5_dlidx_iter_eof(&index, dlidx));
        assert_eq!(fts5_dlidx_iter_pgno(dlidx), last_index_page);
    }

    #[test]
    fn detail_none_decodes_both_delete_markers_and_signed_extremes() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::None, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut doclist = Vec::new();
        varint(&mut doclist, i64::MIN as u64);
        doclist.push(0);
        varint(&mut doclist, u64::MAX - 1);
        doclist.extend_from_slice(&[0, 0, 1]);
        let mut iter = fts5_multi_iter_new2::<()>(
            &mut index,
            &config,
            Fts5Data::from_bytes(&doclist).unwrap(),
            true,
        )
        .unwrap();
        fts5_iter_set_output_cb(&mut index, &config, &mut iter).unwrap();
        for expected in [
            (i64::MAX, false, 1),
            (i64::MAX - 1, true, 1),
            (i64::MIN, true, 0),
        ] {
            fts5_iter_set_outputs(&mut index, &mut host, &config, &mut iter).unwrap();
            let seg = &iter.segments[winner_index(&iter)];
            assert_eq!((seg.rowid, seg.deleted, seg.poslist_size), expected);
            let posting = iter.posting().unwrap().unwrap();
            assert_eq!(posting.rowid, expected.0);
            assert!(posting.poslist.is_empty());
            fts5_multi_iter_next(&mut index, &mut host, &config, &mut iter, None).unwrap();
        }
        assert!(fts5_multi_iter_eof(&index, &iter));
    }

    #[test]
    fn standalone_doclist_rejects_truncated_payload_before_exposing_posting() {
        let config = test_config(Fts5Detail::Full, 1);
        for reverse in [false, true] {
            let mut index = Fts5Index::new(&config).unwrap();
            let data = Fts5Data::from_bytes(&[5, 4, 2]).unwrap();
            let Err(error) = fts5_multi_iter_new2::<()>(&mut index, &config, data, reverse) else {
                panic!("posting payload longer than the standalone doclist was accepted");
            };
            assert_eq!(error.code, FTS5_CORRUPT);
            assert_eq!(index.error, Some(error));
        }
    }

    #[test]
    fn filters_split_full_poslist_at_a_column_marker_and_reuses_next_page() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Full, 132);
        let mut index = Fts5Index::new(&config).unwrap();
        host.blocks.insert(
            fts5_segment_rowid(6, 1),
            leaf(0, &[], &[(b"0a", &[5, 18, 2, 1])]),
        );
        host.blocks.insert(
            fts5_segment_rowid(6, 2),
            leaf(
                11,
                &[0x81, 2, 4, 1, 0x81, 3, 2, 12, 8, 1, 0x81, 2, 2],
                &[(b"0b", &[1, 2, 2])],
            ),
        );
        let columns = Fts5Colset { columns: vec![130] };
        let mut iter = fts5_multi_iter_new::<()>(
            &mut index,
            &mut host,
            &config,
            &structure(vec![segment(6, 2)]),
            Fts5MergeOptions {
                columns: Some(&columns),
                term: Some(b"0a"),
                ..Fts5MergeOptions::default()
            },
        )
        .unwrap();
        let posting = iter.posting().unwrap().unwrap();
        assert_eq!(
            (posting.rowid, posting.poslist),
            (5, &b"\x01\x81\x02\x04"[..])
        );
        assert!(matches!(
            iter.output.as_ref().unwrap().poslist,
            Fts5PoslistSource::Buffer
        ));
        fts5_multi_iter_next(&mut index, &mut host, &config, &mut iter, None).unwrap();
        let posting = iter.posting().unwrap().unwrap();
        assert_eq!(
            (posting.rowid, posting.poslist),
            (12, &b"\x01\x81\x02\x02"[..])
        );
        assert!(matches!(
            iter.output.as_ref().unwrap().poslist,
            Fts5PoslistSource::Leaf { .. }
        ));
        assert_eq!(
            host.reads,
            [fts5_segment_rowid(6, 1), fts5_segment_rowid(6, 2)]
        );
        fts5_multi_iter_next(&mut index, &mut host, &config, &mut iter, None).unwrap();
        assert!(fts5_multi_iter_eof(&index, &iter));
    }

    #[test]
    fn streaming_callback_failure_latches_before_reading_the_continuation() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        let segment = segment(6, 2);
        let first = fts5_segment_rowid(6, 1);
        host.blocks
            .insert(first, leaf(0, &[], &[(b"0a", &[5, 4, 2])]));
        host.blocks
            .insert(fts5_segment_rowid(6, 2), leaf(0, &[3], &[]));
        let mut iter = Fts5SegIter::default();
        fts5_seg_iter_init(&mut index, &mut host, &config, &segment, &mut iter).unwrap();

        let error = DbError::new(ResultCode::IOERR, "FTS5 merge output fault");
        assert_eq!(
            fts5_chunk_iterate(&mut index, &mut host, &config, &mut iter, |_, _, chunk| {
                assert_eq!(chunk, [2]);
                Err(error.clone())
            }),
            Err(error.clone())
        );
        assert_eq!(index.error, Some(error.clone()));
        assert_eq!(
            fts5_chunk_iterate(&mut index, &mut host, &config, &mut iter, |_, _, _| {
                panic!("failed index must not stream any more data")
            }),
            Err(error)
        );
        assert_eq!(host.reads, [first]);
    }

    #[test]
    fn malformed_poslist_chunks_report_table_corruption_without_reading_ahead() {
        for (detail, prefix, bad_chunk) in
            [(Fts5Detail::Full, 1, 0x81), (Fts5Detail::Columns, 0x7f, 78)]
        {
            let config = test_config(detail, 200);
            let mut index = Fts5Index::new(&config).unwrap();
            let mut host = Host::default();
            let first = fts5_segment_rowid(6, 1);
            let second = fts5_segment_rowid(6, 2);
            host.blocks
                .insert(first, leaf(0, &[], &[(b"0a", &[5, 6, prefix])]));
            host.blocks.insert(second, leaf(0, &[bad_chunk], &[]));
            let mut iter = Fts5SegIter::default();
            fts5_seg_iter_init(&mut index, &mut host, &config, &segment(6, 3), &mut iter).unwrap();
            let columns = Fts5Colset { columns: vec![125] };
            let error = fts5_segiter_poslist(
                &mut index,
                &mut host,
                &config,
                &mut iter,
                Some(&columns),
                &mut Fts5Buffer::default(),
            )
            .unwrap_err();
            assert_eq!(error.code, FTS5_CORRUPT);
            assert_eq!(error.message_bytes(), b"fts5: corruption in table \"d'oc\"");
            assert_eq!(index.error, Some(error));
            assert_eq!(host.reads, [first, second]);
        }
    }

    #[test]
    fn column_deltas_are_rebased_across_chunks_and_on_the_small_column_fast_path() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Columns, 200);
        let mut index = Fts5Index::new(&config).unwrap();
        host.blocks.insert(
            fts5_segment_rowid(8, 1),
            leaf(0, &[], &[(b"0a", &[5, 8, 2])]),
        );
        host.blocks
            .insert(fts5_segment_rowid(8, 2), leaf(0, &[0x81, 4, 4], &[]));
        let columns = Fts5Colset { columns: vec![132] };
        let structure = structure(vec![segment(8, 2)]);
        let iter = fts5_multi_iter_new::<()>(
            &mut index,
            &mut host,
            &config,
            &structure,
            Fts5MergeOptions {
                columns: Some(&columns),
                ..Fts5MergeOptions::default()
            },
        )
        .unwrap();
        assert_eq!(iter.posting().unwrap().unwrap().poslist, [0x81, 6]);

        let small = test_config(Fts5Detail::Columns, 100);
        let columns = Fts5Colset {
            columns: vec![4, 6],
        };
        let mut iter = fts5_multi_iter_new2::<()>(
            &mut index,
            &small,
            Fts5Data::from_bytes(&[2, 8, 2, 4, 4, 4]).unwrap(),
            false,
        )
        .unwrap();
        iter.columns = Some(&columns);
        fts5_iter_set_output_cb(&mut index, &small, &mut iter).unwrap();
        fts5_iter_set_outputs(&mut index, &mut host, &small, &mut iter).unwrap();
        assert_eq!(iter.posting().unwrap().unwrap().poslist, [6, 4]);
        let empty = Fts5Colset {
            columns: Vec::new(),
        };
        iter.columns = Some(&empty);
        fts5_iter_set_outputs(&mut index, &mut host, &small, &mut iter).unwrap();
        assert!(fts5_multi_iter_eof(&index, &iter));
    }

    #[test]
    fn merge_keeps_newest_keys_and_lazily_applies_tombstones() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut hash = Fts5Hash::new(config.detail).unwrap();
        hash.write(&mut 0, 1, -1, 0, b'0', b"a").unwrap();
        hash.write(&mut 0, 5, 0, 2, b'0', b"a").unwrap();
        index.hash = Some(hash);
        index.delete = true;

        let old = segment(1, 1);
        let mut middle = segment(2, 1);
        let newest = segment(3, 1);
        middle.tombstone_pages = 1;
        host.blocks.insert(
            fts5_segment_rowid(1, 1),
            leaf(0, &[], &[(b"0a", &[1, 2, 2, 2, 2, 3])]),
        );
        host.blocks.insert(
            fts5_segment_rowid(2, 1),
            leaf(0, &[], &[(b"0a", &[0, 2, 2, 1, 1, 1, 2, 2])]),
        );
        host.blocks.insert(
            fts5_segment_rowid(3, 1),
            leaf(0, &[], &[(b"0a", &[4, 2, 3, 1, 2, 5]), (b"0b", &[2, 2, 2])]),
        );
        host.blocks.insert(
            fts5_tombstone_rowid(2, 0).unwrap(),
            vec![4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
        );
        let structure = structure(vec![old, middle, newest]);

        let mut iter = fts5_multi_iter_new::<()>(
            &mut index,
            &mut host,
            &config,
            &structure,
            Fts5MergeOptions::default(),
        )
        .unwrap();
        assert_eq!(fts5_multi_iter_rowid(&iter), 1);
        assert!(iter.segments[winner_index(&iter)].shadows_delete);
        assert!(!index.delete);

        iter.skip_empty = true;
        let mut entries = Vec::new();
        while !fts5_multi_iter_eof(&index, &iter) {
            let posting = iter.posting().unwrap().unwrap();
            entries.push((
                fts5_multi_iter_term(&iter).to_vec(),
                posting.rowid,
                posting.poslist.to_vec(),
            ));
            fts5_multi_iter_next(&mut index, &mut host, &config, &mut iter, None).unwrap();
        }
        assert_eq!(
            entries,
            [
                (b"0a".to_vec(), 1, vec![]),
                (b"0a".to_vec(), 3, vec![3]),
                (b"0a".to_vec(), 4, vec![3]),
                (b"0a".to_vec(), 5, vec![4]),
                (b"0b".to_vec(), 2, vec![2]),
            ]
        );
        assert_eq!(
            host.reads
                .iter()
                .filter(|&&rowid| rowid == fts5_tombstone_rowid(2, 0).unwrap())
                .count(),
            1
        );
    }

    #[test]
    fn prefix_scan_can_advance_without_materializing_outputs() {
        let mut host = Host::default();
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut hash = Fts5Hash::new(config.detail).unwrap();
        let mut pending = 0;
        hash.write(&mut pending, 1, 0, 0, b'0', b"ab").unwrap();
        hash.write(&mut pending, 2, -1, 0, b'0', b"ab").unwrap();
        hash.write(&mut pending, 3, 0, 0, b'0', b"ab").unwrap();
        hash.write(&mut pending, 1, 0, 0, b'0', b"ac").unwrap();
        hash.write(&mut pending, 1, 0, 0, b'0', b"ba").unwrap();
        index.hash = Some(hash);

        let mut iter = fts5_multi_iter_new::<()>(
            &mut index,
            &mut host,
            &config,
            &Fts5Structure::default(),
            Fts5MergeOptions {
                term: Some(b"0a"),
                flags: FTS5INDEX_QUERY_SCAN | FTS5INDEX_QUERY_NOOUTPUT | FTS5INDEX_QUERY_SKIPEMPTY,
                ..Fts5MergeOptions::default()
            },
        )
        .unwrap();
        assert_eq!(fts5_multi_iter_rowid(&iter), 1);
        assert!(iter.posting().unwrap().is_none());
        fts5_iter_set_output_cb(&mut index, &config, &mut iter).unwrap();
        assert!(!fts5_multi_iter_next2(&mut index, &mut host, &config, &mut iter).unwrap());
        assert_eq!(fts5_multi_iter_rowid(&iter), 3);
        assert!(iter.posting().unwrap().is_none());
        fts5_iter_set_outputs(&mut index, &mut host, &config, &mut iter).unwrap();
        assert_eq!(iter.posting().unwrap().unwrap().poslist, [2]);
        assert!(fts5_multi_iter_next2(&mut index, &mut host, &config, &mut iter).unwrap());
        assert_eq!(fts5_multi_iter_term(&iter), b"0ac");
        fts5_multi_iter_next_from(&mut index, &mut host, &config, &mut iter, 1).unwrap();
        assert!(fts5_multi_iter_eof(&index, &iter));
    }

    #[test]
    fn trimmed_segment_runs_lookup_and_uses_reset_error_over_step_error() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let error = DbError::new(ResultCode::IOERR, "index read fault");
        let mut host = Host {
            step_error: Some(DbError::new(ResultCode::BUSY, "step fault")),
            reset_error: Some(error.clone()),
            ..Host::default()
        };
        let mut iter = Fts5SegIter::default();
        let segment = Fts5StructureSegment {
            segment_id: 9,
            ..Default::default()
        };
        assert_eq!(
            fts5_seg_iter_seek_init(
                &mut index,
                &mut host,
                &config,
                b"0a",
                FTS5INDEX_QUERY_SCAN,
                &segment,
                &mut iter
            ),
            Err(error.clone())
        );
        assert!(host.key.is_none());
        assert_eq!(host.resets, 1);
        assert_eq!(
            fts5_seg_iter_init(&mut index, &mut host, &config, &segment, &mut iter),
            Err(error)
        );
        assert!(host.reads.is_empty());
        index.error = None;
        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0a",
            FTS5INDEX_QUERY_SCAN,
            &segment,
            &mut iter,
        )
        .unwrap();
        assert!(iter.leaf.is_none() && host.reads.is_empty());
        assert_eq!(host.prepared.len(), 1);
        assert_eq!(host.resets, 2);
    }

    #[test]
    fn trimmed_segment_reads_page_zero_when_predecessor_pgno_is_null() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        let segment = Fts5StructureSegment {
            segment_id: 9,
            ..Default::default()
        };
        host.splits
            .entry(segment.segment_id)
            .or_default()
            .insert(b"0a".to_vec(), Value::Null);

        let error = fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0a",
            FTS5INDEX_QUERY_SCAN,
            &segment,
            &mut Fts5SegIter::default(),
        )
        .unwrap_err();
        assert_eq!(error.code, FTS5_CORRUPT);
        assert_eq!(host.reads, [fts5_segment_rowid(segment.segment_id, 0)]);
    }

    #[test]
    fn invalid_initial_footer_offset_is_corruption_but_exact_miss_does_not_read_next_delta() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        let mut iter = Fts5SegIter::default();
        let segment = segment(9, 1);
        let mut leaf_with_tail = leaf(0, &[], &[(b"0b", &[5, 2, 2]), (b"0c", &[6, 2, 2])]);
        *leaf_with_tail.last_mut().unwrap() = 0x7f;
        host.blocks.insert(fts5_segment_rowid(9, 1), leaf_with_tail);
        fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0a",
            Fts5IndexQueryFlags::default(),
            &segment,
            &mut iter,
        )
        .unwrap();
        assert!(iter.leaf.is_none());
        let mut broken = leaf(0, &[], &[(b"0a", &[5, 2, 2])]);
        *broken.last_mut().unwrap() = 0x7f;
        host.blocks.insert(fts5_segment_rowid(9, 1), broken);
        let error =
            fts5_seg_iter_init(&mut index, &mut host, &config, &segment, &mut iter).unwrap_err();
        assert_eq!(error.code, FTS5_CORRUPT);
        assert!(error
            .message_bytes()
            .starts_with(b"fts5: corruption on page 1, segment 9"));
    }

    #[test]
    fn malformed_term_prefix_reports_the_leaf_during_scan_and_seek() {
        let config = test_config(Fts5Detail::Full, 1);
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host::default();
        let mut iter = Fts5SegIter::default();
        let segment = segment(9, 1);
        let first_doclist = [5, 2, 2];
        let mut page = leaf(0, &[], &[(b"0a", &first_doclist), (b"0b", &[6, 2, 2])]);
        page[LEAF_HEADER + 1 + b"0a".len() + first_doclist.len()] = 3;
        host.blocks.insert(fts5_segment_rowid(9, 1), page);

        fts5_seg_iter_init(&mut index, &mut host, &config, &segment, &mut iter).unwrap();
        let scan_error = advance_segment(&mut index, &mut host, &config, &mut iter).unwrap_err();
        assert_eq!(scan_error.code, FTS5_CORRUPT);
        assert!(scan_error
            .message_bytes()
            .starts_with(b"fts5: corruption on page 1, segment 9"));
        assert_eq!(index.error.take(), Some(scan_error.clone()));

        let seek_error = fts5_seg_iter_seek_init(
            &mut index,
            &mut host,
            &config,
            b"0b",
            Fts5IndexQueryFlags::default(),
            &segment,
            &mut iter,
        )
        .unwrap_err();
        assert_eq!(seek_error, scan_error);
        assert_eq!(index.error, Some(seek_error));
    }
}
