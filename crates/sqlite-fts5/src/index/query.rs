//! Index queries, write lifecycle, and contentless-delete tombstones.

use super::format::{
    fts5_get_u32, fts5_get_u64, fts5_tombstone_rowid, Fts5Data, Fts5DoclistIter, Fts5Index,
    Fts5Iter, Fts5IterOutput, Fts5PoslistSource, Fts5SegIter, Fts5Structure, Fts5StructureSegment,
    Fts5TombstoneArray, FTS5_AVERAGES_ROWID, FTS5_MAIN_PREFIX, FTS5_OPT_WORK_UNIT,
    FTS5_SEGITER_ONETERM, FTS5_STRUCTURE_ROWID,
};
use super::integrity::{sqlite3_fts5_index_integrity_check, sqlite3_fts5_index_reset};
use super::iter::{
    fts5_get_poslist_size, fts5_iter_set_output_cb, fts5_iter_set_outputs, fts5_multi_iter_alloc,
    fts5_multi_iter_eof, fts5_multi_iter_finish_setup, fts5_multi_iter_new, fts5_multi_iter_new2,
    fts5_multi_iter_next, fts5_multi_iter_next_from, fts5_multi_iter_term, fts5_seg_iter_next_init,
    fts5_seg_iter_seek_init, Fts5MergeOptions,
};
use super::merge::{
    fts5_index_discard_data, fts5_index_flush, fts5_index_merge, fts5_index_merge_level,
    fts5_index_optimize_struct, fts5_index_return, sqlite3_fts5_index_close_reader,
};
use crate::buffer::{
    fts5_get32, fts5_mprintf, fts5_poslist_next64, fts5_poslist_reader_init,
    fts5_poslist_reader_next, fts5_poslist_safe_append, BufferOps,
};
use crate::hash::Fts5Hash;
use crate::spine::{Fts5Config, Fts5Detail, Fts5Settings};
use crate::storage::{sqlite3_fts5_create_table, Fts5StorageIndex};
use crate::types::{
    Fts5Buffer, Fts5Colset, Fts5IndexIter, Fts5IndexQueryFlags, Fts5PoslistReader,
    FTS5INDEX_QUERY_DESC, FTS5INDEX_QUERY_NOTOKENDATA, FTS5INDEX_QUERY_PREFIX,
    FTS5INDEX_QUERY_SCAN, FTS5INDEX_QUERY_SCANONETERM, FTS5INDEX_QUERY_SKIPEMPTY,
    FTS5INDEX_QUERY_TEST_NOIDX, FTS5_CORRUPT,
};
use crate::varint::fts5_get_varint;
use core::printf::PrintfArg::Text;
use core::sqliteint::{BlobMode, DbError, DbResult, Encoding, ResultCode, SqlHost};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use std::mem;
use std::sync::Arc;

const FTS5_MERGE_NLIST: usize = 16;

fn corrupt() -> DbError {
    DbError::new(FTS5_CORRUPT, "invalid FTS5 query data")
}

fn no_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "FTS5 query allocation is too large")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn finish<T>(index: &mut Fts5Index, result: DbResult<T>) -> DbResult<T> {
    let status = fts5_index_return(index);
    result.and_then(|value| status.map(|()| value))
}

pub fn sqlite3_fts5_index_optimize(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
) -> DbResult<()> {
    let result = (|| {
        let structure = fts5_index_flush(index, host, config, encoding)
            .and_then(|()| index.read_structure(host, config, encoding));
        index.invalidate_structure();
        let Some(mut structure) = fts5_index_optimize_struct(index, &structure?)? else {
            return Ok(());
        };
        let level = structure
            .levels
            .iter()
            .position(|level| !level.segments.is_empty())
            .ok_or_else(corrupt)?;
        while !structure.levels[level].segments.is_empty() {
            let mut work = FTS5_OPT_WORK_UNIT as i32;
            fts5_index_merge_level(index, host, config, &mut structure, level, Some(&mut work))?;
        }
        index.write_structure(host, config, &structure)
    })();
    finish(index, result)
}

pub fn sqlite3_fts5_index_merge(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    pages: i32,
) -> DbResult<()> {
    let result = (|| {
        fts5_index_flush(index, host, config, encoding)?;
        let mut structure = index.read_structure(host, config, encoding)?;
        index.invalidate_structure();
        let (pages, minimum) = if pages < 0 {
            let Some(optimized) = fts5_index_optimize_struct(index, &structure)? else {
                return Ok(());
            };
            structure = optimized;
            (pages.saturating_abs(), 1)
        } else {
            (pages, config.settings.user_merge as usize)
        };
        if !structure.levels.is_empty()
            && fts5_index_merge(index, host, config, &mut structure, pages, minimum)?
        {
            index.write_structure(host, config, &structure)?;
        }
        Ok(())
    })();
    finish(index, result)
}

fn ensure_write_hash(index: &mut Fts5Index, config: &Fts5Config) -> DbResult<()> {
    if index.hash.is_none() {
        index.hash = Some(Fts5Hash::new(config.detail)?);
    }
    Ok(())
}

pub fn sqlite3_fts5_index_begin_write(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    delete: bool,
    rowid: i64,
) -> DbResult<()> {
    let result = (|| {
        if let Some(error) = &index.error {
            return Err(error.clone());
        }
        let flush = ensure_write_hash(index, config).and_then(|()| {
            if rowid < index.write_rowid
                || (rowid == index.write_rowid && !index.delete)
                || index.pending_bytes > config.settings.hash_size
            {
                fts5_index_flush(index, host, config, encoding)?;
            }
            Ok(())
        });
        index.write_rowid = rowid;
        index.delete = delete;
        if !delete {
            index.pending_rows = index.pending_rows.wrapping_add(1);
        }
        flush
    })();
    finish(index, result)
}

pub fn sqlite3_fts5_index_sync(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
) -> DbResult<()> {
    if index.in_sync {
        return Ok(());
    }
    index.in_sync = true;
    let result = fts5_index_flush(index, host, config, encoding).and(index.close_reader(host));
    index.in_sync = false;
    finish(index, result)
}

pub fn sqlite3_fts5_index_rollback(index: &mut Fts5Index, host: &mut dyn SqlHost) -> DbResult<()> {
    let closed = index.close_reader(host);
    fts5_index_discard_data(index);
    index.invalidate_structure();
    finish(index, closed)
}

pub fn sqlite3_fts5_index_reinit(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
) -> DbResult<()> {
    index.invalidate_structure();
    fts5_index_discard_data(index);
    let structure = Fts5Structure {
        next_origin: u64::from(config.contentless_delete),
        ..Default::default()
    };
    let result = index
        .data_write(host, config, FTS5_AVERAGES_ROWID, &[])
        .and_then(|()| index.write_structure(host, config, &structure));
    finish(index, result)
}

pub fn sqlite3_fts5_index_open(
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    create: bool,
) -> DbResult<Fts5Index> {
    let mut index = Fts5Index::new(config)?;
    if create {
        let result = sqlite3_fts5_create_table(
            host,
            config,
            b"data",
            b"id INTEGER PRIMARY KEY, block BLOB",
            false,
        )
        .and_then(|()| {
            sqlite3_fts5_create_table(
                host,
                config,
                b"idx",
                b"segid, term, pgno, PRIMARY KEY(segid, term)",
                true,
            )
        })
        .and_then(|()| sqlite3_fts5_index_reinit(&mut index, host, config));
        if let Err(error) = result {
            let _ = sqlite3_fts5_index_close(index, host);
            return Err(error);
        }
    }
    Ok(index)
}

pub fn sqlite3_fts5_index_close(mut index: Fts5Index, host: &mut dyn SqlHost) -> DbResult<()> {
    sqlite3_fts5_index_close_reader(&mut index, host);
    index.invalidate_structure();
    let statements = index.statements;
    for statement in [
        statements.writer,
        statements.deleter,
        statements.idx_writer,
        statements.idx_deleter,
        statements.idx_select,
        statements.idx_next_select,
        statements.data_version,
        statements.delete_from_idx,
        statements.idx_key_update,
        statements.idx_clear_dlidx,
    ]
    .into_iter()
    .flatten()
    {
        let _ = host.finalize(statement);
    }
    Ok(())
}

pub fn sqlite3_fts5_index_charlen_to_bytelen(token: &[u8], chars: usize) -> usize {
    let mut offset = 0;
    for _ in 0..chars {
        let Some(&head) = token.get(offset) else {
            return 0;
        };
        offset += 1;
        if head >= 0xc0 {
            if offset == token.len() {
                return 0;
            }
            while token.get(offset).is_some_and(|byte| byte & 0xc0 == 0x80) {
                offset += 1;
            }
        }
    }
    offset
}

fn fts5_index_charlen(token: &[u8]) -> usize {
    let mut chars = 0;
    let mut in_sequence = false;
    for &byte in token {
        if !in_sequence || byte & 0xc0 != 0x80 {
            chars += 1;
            in_sequence = byte >= 0xc0;
        }
    }
    chars
}

pub fn sqlite3_fts5_index_write(
    index: &mut Fts5Index,
    config: &Fts5Config,
    column: i32,
    position: i32,
    token: &[u8],
) -> DbResult<()> {
    if index.delete != (column < 0) {
        return Err(misuse(
            "FTS5 token write does not match the current write mode",
        ));
    }
    let hash = index
        .hash
        .as_mut()
        .ok_or_else(|| misuse("FTS5 write has not begun"))?;
    let mut pending = index.pending_bytes.min(i32::MAX as usize) as i32;
    let mut write = |prefix, token: &[u8]| {
        hash.write(
            &mut pending,
            index.write_rowid,
            column,
            position,
            prefix,
            token,
        )
    };
    let result = (|| {
        write(FTS5_MAIN_PREFIX, token)?;
        for (i, &chars) in config.prefix_indexes.iter().enumerate() {
            let bytes = sqlite3_fts5_index_charlen_to_bytelen(token, chars);
            if bytes != 0 {
                write(prefix_byte(i + 1)?, &token[..bytes])?;
            }
        }
        Ok(())
    })();
    index.pending_bytes = pending as usize;
    result
}

fn next_rowid(bytes: &mut &[u8], rowid: &mut i64) -> DbResult<bool> {
    if bytes.is_empty() {
        return Ok(false);
    }
    let (delta, width) = fts5_get_varint(bytes)?;
    *bytes = &bytes[usize::from(width)..];
    *rowid = rowid.wrapping_add(delta as i64);
    Ok(true)
}

pub fn sqlite3_fts5_index_get_averages(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    rows: &mut i64,
    sizes: &mut [i64],
) -> DbResult<()> {
    let result = (|| {
        let sizes = sizes
            .get_mut(..config.columns.len())
            .ok_or_else(|| misuse("FTS5 averages output has too few columns"))?;
        *rows = 0;
        sizes.fill(0);
        let data = index.data_read(host, config, FTS5_AVERAGES_ROWID)?;
        let mut offset = 0;
        for value in std::iter::once(rows).chain(sizes) {
            if offset >= data.len() {
                break;
            }
            let (number, width) = fts5_get_varint(&data.padded_bytes()[offset..])?;
            *value = number as i64;
            offset += usize::from(width);
        }
        Ok(())
    })();
    finish(index, result)
}

pub fn sqlite3_fts5_index_set_averages(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    record: &[u8],
) -> DbResult<()> {
    let result = index.data_write(host, config, FTS5_AVERAGES_ROWID, record);
    finish(index, result)
}

pub fn sqlite3_fts5_index_reads(index: &Fts5Index) -> i32 {
    index.reads
}

pub fn sqlite3_fts5_index_set_cookie(
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    cookie: i32,
) -> DbResult<()> {
    let table = fts5_mprintf(b"%s_data", &[Text(Some(&config.table))])?;
    let blob = host.blob_open(
        &config.database,
        table.as_ref(),
        b"block",
        FTS5_STRUCTURE_ROWID,
        BlobMode::ReadWrite,
    )?;
    let _ = host.blob_write(blob, 0, &cookie.to_be_bytes());
    host.blob_close(blob)
}

pub fn sqlite3_fts5_index_read_cookie(
    host: &mut dyn SqlHost,
    config: &Fts5Config,
) -> DbResult<Option<i32>> {
    let table = fts5_mprintf(b"%s_data", &[Text(Some(&config.table))])?;
    let blob = match host.blob_open(
        &config.database,
        table.as_ref(),
        b"block",
        FTS5_STRUCTURE_ROWID,
        BlobMode::ReadOnly,
    ) {
        Err(error) if error.code == ResultCode::ERROR => return Ok(None),
        result => result?,
    };
    let result = (|| {
        let mut bytes = [0; 4];
        if host.blob_size(blob)? < bytes.len() {
            return Ok(None);
        }
        host.blob_read(blob, 0, &mut bytes)?;
        fts5_get32(&bytes).map(Some)
    })();
    let _ = host.blob_close(blob);
    result
}

pub fn sqlite3_fts5_index_load_config(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
) -> DbResult<()> {
    let result = index.read_structure(host, config, encoding).map(drop);
    finish(index, result)
}

pub fn sqlite3_fts5_index_get_origin(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
) -> DbResult<i64> {
    let result = index
        .read_structure(host, config, encoding)
        .map(|s| s.next_origin as i64);
    finish(index, result)
}

const TOMBSTONE_HEADER: usize = 8;
const TOMBSTONE_MIN_SLOTS: usize = 32;

fn tombstone_layout(page: &[u8]) -> DbResult<(usize, usize, u32)> {
    let key = match page.first() {
        Some(4) => 4,
        Some(8) => 8,
        _ => return Err(corrupt()),
    };
    let payload = page
        .len()
        .checked_sub(TOMBSTONE_HEADER)
        .ok_or_else(corrupt)?;
    let slots = payload / key;
    let entries = fts5_get_u32(&page[4..])?;
    if slots == 0 || payload % key != 0 || entries as usize > slots {
        return Err(corrupt());
    }
    Ok((key, slots, entries))
}

#[derive(PartialEq, Eq)]
enum TombstoneInsert {
    Inserted,
    Full,
    Widen,
}

fn fts5_index_tombstone_add_to_page(
    page: &mut [u8],
    force: bool,
    pages: u32,
    rowid: u64,
) -> DbResult<TombstoneInsert> {
    let (key, slots, entries) = tombstone_layout(page)?;
    if key == 4 && rowid > u64::from(u32::MAX) {
        return Ok(TombstoneInsert::Widen);
    }
    if rowid == 0 {
        page[1] = 1;
        return Ok(TombstoneInsert::Inserted);
    }
    if !force && entries as usize >= slots / 2 {
        return Ok(TombstoneInsert::Full);
    }
    let mut slot = ((rowid / u64::from(pages)) % slots as u64) as usize;
    for _ in 0..slots {
        let offset = TOMBSTONE_HEADER + slot * key;
        if page[offset..offset + key].iter().all(|&byte| byte == 0) {
            page[offset..offset + key].copy_from_slice(&rowid.to_be_bytes()[8 - key..]);
            page[4..8].copy_from_slice(&(entries + 1).to_be_bytes());
            return Ok(TombstoneInsert::Inserted);
        }
        slot = (slot + 1) % slots;
    }
    Err(corrupt())
}

fn fts5_index_tombstone_rehash(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: &Fts5StructureSegment,
    loaded: Option<(u32, &[u8])>,
    key: usize,
    output: &mut [Vec<u8>],
) -> DbResult<bool> {
    for page in output.iter_mut() {
        page[0] = key as u8;
    }
    let pages = output.len() as u32;
    for number in 0..segment.tombstone_pages {
        let data;
        let page = if let Some((_, page)) = loaded.filter(|(page, _)| *page == number) {
            page
        } else {
            data = index.data_read(
                host,
                config,
                fts5_tombstone_rowid(segment.segment_id, number)?,
            )?;
            data.as_bytes()
        };
        let (key, _, _) = tombstone_layout(page)?;
        for slot in page[TOMBSTONE_HEADER..].chunks_exact(key) {
            let rowid = if key == 4 {
                u64::from(fts5_get_u32(slot)?)
            } else {
                fts5_get_u64(slot)?
            };
            if rowid != 0 {
                match fts5_index_tombstone_add_to_page(
                    &mut output[(rowid % u64::from(pages)) as usize],
                    false,
                    pages,
                    rowid,
                )? {
                    TombstoneInsert::Inserted => (),
                    TombstoneInsert::Full => return Ok(false),
                    TombstoneInsert::Widen => return Err(corrupt()),
                }
            }
        }
        if number == 0 {
            output[0][1] = page[1];
        }
    }
    Ok(true)
}

fn tombstone_expand_pages(pages: u32) -> DbResult<u32> {
    pages
        .checked_mul(2)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(no_memory)
}

fn fts5_index_tombstone_rebuild(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: &Fts5StructureSegment,
    loaded: Option<(u32, &[u8])>,
    key: usize,
) -> DbResult<Vec<Vec<u8>>> {
    let max_slots = (config
        .settings
        .page_size
        .unwrap_or(Fts5Settings::DEFAULT_PAGE_SIZE)
        .saturating_sub(TOMBSTONE_HEADER)
        / key)
        .max(TOMBSTONE_MIN_SLOTS);
    let (mut pages, mut slots) = match segment.tombstone_pages {
        0 => (1, TOMBSTONE_MIN_SLOTS),
        1 => {
            let (_, page) = loaded.filter(|(page, _)| *page == 0).ok_or_else(corrupt)?;
            let (_, _, entries) = tombstone_layout(page)?;
            if entries as usize <= max_slots / 4 {
                (1, (entries as usize * 4).max(TOMBSTONE_MIN_SLOTS))
            } else {
                (3, max_slots)
            }
        }
        pages => (tombstone_expand_pages(pages)?, max_slots),
    };
    loop {
        let page_size = slots
            .checked_mul(key)
            .and_then(|size| size.checked_add(TOMBSTONE_HEADER))
            .ok_or_else(no_memory)?;
        if (pages as usize)
            .checked_mul(page_size)
            .is_none_or(|bytes| bytes > SQLITE_MAX_ALLOCATION_SIZE)
        {
            return Err(no_memory());
        }
        let mut output = Vec::new();
        output.try_reserve_exact(pages as usize)?;
        for _ in 0..pages {
            output.push(index.allocate_zeroed(page_size)?);
        }
        if fts5_index_tombstone_rehash(index, host, config, segment, loaded, key, &mut output)? {
            return Ok(output);
        }
        pages = tombstone_expand_pages(pages)?;
        slots = max_slots;
    }
}

fn fts5_index_tombstone_add(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: &mut Fts5StructureSegment,
    rowid: u64,
) -> DbResult<bool> {
    index.contentless_deletes = index.contentless_deletes.wrapping_add(1);
    let pages = segment.tombstone_pages;
    let mut key = 4;
    let mut loaded = None;
    if pages != 0 {
        let number = (rowid % u64::from(pages)) as u32;
        let page_id = fts5_tombstone_rowid(segment.segment_id, number)?;
        let data = index.data_read(host, config, page_id)?;
        let mut page = Vec::new();
        page.try_reserve_exact(data.len())?;
        page.extend_from_slice(data.as_bytes());
        key = tombstone_layout(&page)?.0;
        if fts5_index_tombstone_add_to_page(&mut page, false, pages, rowid)?
            == TombstoneInsert::Inserted
        {
            return index
                .data_write(host, config, page_id, &page)
                .map(|()| false);
        }
        loaded = Some((number, page));
    }
    if rowid > u64::from(u32::MAX) {
        key = 8;
    }
    let loaded = loaded
        .as_ref()
        .map(|(number, page)| (*number, page.as_slice()));
    let mut output = fts5_index_tombstone_rebuild(index, host, config, segment, loaded, key)?;
    let pages = output.len() as u32;
    if fts5_index_tombstone_add_to_page(
        &mut output[(rowid % u64::from(pages)) as usize],
        true,
        pages,
        rowid,
    )? != TombstoneInsert::Inserted
    {
        return Err(corrupt());
    }
    for (number, page) in output.iter().enumerate() {
        index.data_write(
            host,
            config,
            fts5_tombstone_rowid(segment.segment_id, number as u32)?,
            page,
        )?;
    }
    segment.tombstone_pages = pages;
    Ok(true)
}

pub fn sqlite3_fts5_index_contentless_delete(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    origin: i64,
    rowid: i64,
) -> DbResult<()> {
    let result = (|| {
        let mut snapshot = index.read_structure(host, config, encoding)?;
        let matches =
            |s: &Fts5StructureSegment| (s.first_origin..=s.last_origin).contains(&(origin as u64));
        if !snapshot
            .levels
            .iter()
            .flat_map(|level| &level.segments)
            .any(matches)
        {
            return Ok(());
        }
        // A tombstone-only flush still needs an accumulator for merge maintenance.
        ensure_write_hash(index, config)?;
        let structure = Fts5Structure::make_writable_tombstones(&mut snapshot)?;
        let updated = (|| {
            let mut first = true;
            for level in (0..structure.levels.len()).rev() {
                for position in (0..structure.levels[level].segments.len()).rev() {
                    let segment = &mut structure.levels[level].segments[position];
                    if matches(segment) {
                        if mem::take(&mut first) {
                            segment.tombstone_entries = segment.tombstone_entries.wrapping_add(1);
                        }
                        if fts5_index_tombstone_add(index, host, config, segment, rowid as u64)? {
                            index.write_structure(host, config, structure)?;
                        }
                    }
                }
            }
            Ok(())
        })();
        index.update_tombstone_structure(snapshot);
        updated
    })();
    finish(index, result)
}

fn append_rowid(buffer: &mut Fts5Buffer, previous: &mut i64, rowid: i64) -> DbResult<()> {
    buffer.append_varint::<BufferOps>(rowid.wrapping_sub(*previous))?;
    *previous = rowid;
    Ok(())
}

fn append_poslist(buffer: &mut Fts5Buffer, poslist: &[u8]) -> DbResult<()> {
    let size = i64::try_from(poslist.len()).map_err(|_| no_memory())?;
    buffer.append_varint::<BufferOps>(size.checked_mul(2).ok_or_else(no_memory)?)?;
    buffer.append_blob::<BufferOps>(poslist)
}

fn fts5_doclist_iter_next(iter: &mut Fts5DoclistIter<'_>) -> DbResult<()> {
    iter.poslist = None;
    if next_rowid(&mut iter.remaining, &mut iter.rowid)? {
        let (size, _, width) = fts5_get_poslist_size(iter.remaining)?;
        let end = usize::from(width).checked_add(size).ok_or_else(corrupt)?;
        iter.poslist = Some(iter.remaining.get(..end).ok_or_else(corrupt)?);
        iter.size = u32::from(width);
        iter.remaining = &iter.remaining[end..];
    }
    Ok(())
}

fn fts5_merge_rowid_lists(first: &mut Fts5Buffer, second: &Fts5Buffer) -> DbResult<()> {
    if second.as_bytes().is_empty() {
        return Ok(());
    }
    let (mut left, mut right) = (first.as_bytes(), second.as_bytes());
    let (mut lrow, mut rrow, mut previous) = (0, 0, 0);
    let mut have_left = next_rowid(&mut left, &mut lrow)?;
    let mut have_right = next_rowid(&mut right, &mut rrow)?;
    let mut output = Fts5Buffer::default();
    while have_left || have_right {
        let rowid = if have_left && (!have_right || lrow < rrow) {
            lrow
        } else {
            rrow
        };
        append_rowid(&mut output, &mut previous, rowid)?;
        if have_left && lrow == rowid {
            have_left = next_rowid(&mut left, &mut lrow)?;
        }
        if have_right && rrow == rowid {
            have_right = next_rowid(&mut right, &mut rrow)?;
        }
    }
    *first = output;
    Ok(())
}

#[derive(Default)]
struct PrefixMerger<'a> {
    iter: Fts5DoclistIter<'a>,
    position: Fts5PoslistReader<'a>,
}

fn fts5_merge_prefix_lists(first: &mut Fts5Buffer, others: &[Fts5Buffer]) -> DbResult<()> {
    if others.iter().all(|list| list.as_bytes().is_empty()) {
        return Ok(());
    }
    let mut streams: [PrefixMerger<'_>; FTS5_MERGE_NLIST] =
        std::array::from_fn(|_| Default::default());
    let streams = streams.get_mut(..others.len() + 1).ok_or_else(corrupt)?;
    for (stream, list) in streams
        .iter_mut()
        .zip(std::iter::once(&*first).chain(others))
    {
        stream.iter.remaining = list.as_bytes();
        fts5_doclist_iter_next(&mut stream.iter)?;
    }
    let mut output = Fts5Buffer::default();
    let mut merged = Fts5Buffer::default();
    let mut previous = 0;
    while let Some((winner, _)) = streams
        .iter()
        .enumerate()
        .filter(|(_, s)| s.iter.poslist.is_some())
        .min_by_key(|(_, s)| s.iter.rowid)
    {
        let rowid = streams[winner].iter.rowid;
        append_rowid(&mut output, &mut previous, rowid)?;
        let matches = |s: &PrefixMerger<'_>| s.iter.rowid == rowid && s.iter.poslist.is_some();
        if streams.iter().filter(|s| matches(s)).count() == 1 {
            output.append_blob::<BufferOps>(streams[winner].iter.poslist.ok_or_else(corrupt)?)?;
            fts5_doclist_iter_next(&mut streams[winner].iter)?;
            continue;
        }
        let mut active = 0;
        for stream in streams.iter_mut() {
            stream.position.eof = true;
            if matches(stream) {
                let bytes = stream.iter.poslist.ok_or_else(corrupt)?;
                let positions = &bytes[stream.iter.size as usize..];
                if !fts5_poslist_reader_init(positions, &mut stream.position)? {
                    active += 1;
                }
            }
        }
        if active < 2 {
            return Err(corrupt());
        }
        merged.zero::<BufferOps>();
        let mut last = None;
        let mut position = 0;
        while let Some(stream) = streams
            .iter_mut()
            .filter(|stream| !stream.position.eof)
            .min_by_key(|stream| stream.position.position)
        {
            let reader = &mut stream.position;
            if last != Some(reader.position) {
                merged.grow(20)?;
                fts5_poslist_safe_append(&mut merged, &mut position, reader.position)?;
                last = Some(reader.position);
            }
            if active == 1 {
                merged.append_blob::<BufferOps>(&reader.bytes[reader.cursor..])?;
                break;
            }
            if fts5_poslist_reader_next(reader)? {
                active -= 1;
            }
        }
        append_poslist(&mut output, merged.as_bytes())?;
        for stream in streams.iter_mut().filter(|stream| matches(stream)) {
            fts5_doclist_iter_next(&mut stream.iter)?;
        }
    }
    *first = output;
    Ok(())
}

struct PrefixSetupCtx {
    last_rowid: i64,
    detail: Fts5Detail,
    doclist: Fts5Buffer,
    buffers: Vec<Fts5Buffer>,
    token_data: Option<TokendataSetupCtx>,
}

impl PrefixSetupCtx {
    fn new(detail: Fts5Detail, inst_token: bool) -> DbResult<Self> {
        let count = if detail == Fts5Detail::None {
            32
        } else {
            (FTS5_MERGE_NLIST - 1) * 8
        };
        let mut buffers = Vec::new();
        buffers.try_reserve_exact(count)?;
        buffers.resize_with(count, Fts5Buffer::default);
        Ok(Self {
            last_rowid: 0,
            detail,
            doclist: Fts5Buffer::default(),
            buffers,
            token_data: inst_token.then(TokendataSetupCtx::default),
        })
    }

    fn append(
        &mut self,
        posting: crate::spine::Fts5Posting<'_>,
        term: Option<&[u8]>,
    ) -> DbResult<()> {
        let rowid = posting.rowid;
        if self.detail == Fts5Detail::None || !posting.poslist.is_empty() {
            if rowid <= self.last_rowid && !self.doclist.as_bytes().is_empty() {
                let fan_in = if self.detail == Fts5Detail::None {
                    1
                } else {
                    FTS5_MERGE_NLIST - 1
                };
                for group in self.buffers.chunks_mut(fan_in) {
                    if let Some(empty) = group.iter_mut().find(|buf| buf.as_bytes().is_empty()) {
                        mem::swap(&mut self.doclist, empty);
                        break;
                    }
                    Self::merge(self.detail, &mut self.doclist, group)?;
                    for buffer in group {
                        buffer.zero::<BufferOps>();
                    }
                }
                if !self.doclist.as_bytes().is_empty() {
                    return Err(no_memory());
                }
                self.last_rowid = 0;
            }
            append_rowid(&mut self.doclist, &mut self.last_rowid, rowid)?;
            if self.detail != Fts5Detail::None {
                append_poslist(&mut self.doclist, posting.poslist)?;
            }
        }
        if let Some(data) = &mut self.token_data {
            data.visit(posting, term)?;
        }
        Ok(())
    }

    fn merge(detail: Fts5Detail, doclist: &mut Fts5Buffer, group: &[Fts5Buffer]) -> DbResult<()> {
        if detail == Fts5Detail::None {
            fts5_merge_rowid_lists(doclist, &group[0])
        } else {
            fts5_merge_prefix_lists(doclist, group)
        }
    }

    fn finish(mut self) -> DbResult<(Fts5Data, Option<TokendataSetupCtx>)> {
        let fan_in = if self.detail == Fts5Detail::None {
            1
        } else {
            FTS5_MERGE_NLIST - 1
        };
        for group in self.buffers.chunks(fan_in) {
            Self::merge(self.detail, &mut self.doclist, group)?;
        }
        Ok((
            Fts5Data::from_bytes(self.doclist.as_bytes())?,
            self.token_data,
        ))
    }
}

fn fts5_visit_entries(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &Fts5Structure,
    options: Fts5MergeOptions<'_, '_>,
    mut visit: impl FnMut(crate::spine::Fts5Posting<'_>, Option<&[u8]>) -> DbResult<()>,
) -> DbResult<()> {
    let key = options
        .term
        .ok_or_else(|| misuse("FTS5 entry visit requires a term"))?;
    let mut iter: Fts5Iter<'_> = fts5_multi_iter_new(index, host, config, structure, options)?;
    let mut previous = Fts5Buffer::default();
    while !fts5_multi_iter_eof(index, &iter) {
        let term = fts5_multi_iter_term(&iter);
        if !term.starts_with(key) {
            break;
        }
        let changed = term != previous.as_bytes();
        if changed {
            previous.set::<BufferOps>(term)?;
        }
        if let Some(posting) = iter.posting()? {
            visit(posting, changed.then_some(term))?;
        }
        fts5_multi_iter_next(index, host, config, &mut iter, None)?;
    }
    Ok(())
}

fn setup_prefix_iter<'a, T>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &Fts5Structure,
    key: &mut [u8],
    prefix_index: usize,
    options: Fts5QueryOptions<'a>,
) -> DbResult<(Fts5Iter<'a, T>, Option<TokendataSetupCtx>)> {
    let inst_token = prefix_index == 0
        && config.detail == Fts5Detail::Full
        && (config.settings.inst_token || options.inst_token_query);
    let mut setup = PrefixSetupCtx::new(config.detail, inst_token)?;
    if prefix_index != 0 {
        // The longer prefix index omits the term that is exactly the query prefix.
        fts5_visit_entries(
            index,
            host,
            config,
            structure,
            Fts5MergeOptions {
                flags: FTS5INDEX_QUERY_SKIPEMPTY,
                columns: options.columns,
                term: Some(key),
                level: None,
            },
            |posting, term| setup.append(posting, term),
        )?;
    }
    key[0] = prefix_byte(prefix_index)?;
    fts5_visit_entries(
        index,
        host,
        config,
        structure,
        Fts5MergeOptions {
            flags: FTS5INDEX_QUERY_SCAN | FTS5INDEX_QUERY_SKIPEMPTY,
            columns: options.columns,
            term: Some(key),
            level: None,
        },
        |posting, term| setup.append(posting, term),
    )?;
    let (doclist, data) = setup.finish()?;
    let mut iter = fts5_multi_iter_new2(
        index,
        config,
        doclist,
        options.flags.contains(FTS5INDEX_QUERY_DESC),
    )?;
    fts5_iter_set_output_cb(index, config, &mut iter)?;
    fts5_iter_set_outputs(index, host, config, &mut iter)?;
    Ok((iter, data))
}

#[derive(Clone, Copy, Debug)]
pub struct Fts5TokenDataMap {
    pub rowid: i64,
    pub position: i64,
    pub token: usize,
    pub bytes: usize,
}

impl Fts5TokenDataMap {
    fn key(self) -> (i64, i64) {
        (self.rowid, self.position)
    }
}

struct TokenIter<'a> {
    term: Fts5Buffer,
    iter: Fts5Iter<'a>,
}

#[derive(Default)]
pub struct Fts5TokenDataIter<'a> {
    map: Vec<Fts5TokenDataMap>,
    terms: Fts5Buffer,
    iterators: Vec<TokenIter<'a>>,
}

pub type Fts5QueryIter<'a> = Fts5Iter<'a, Fts5TokenDataIter<'a>>;

impl Fts5TokenDataIter<'_> {
    fn append_map(
        &mut self,
        token: usize,
        bytes: usize,
        rowid: i64,
        position: i64,
    ) -> DbResult<()> {
        self.map.try_reserve(1)?;
        self.map.push(Fts5TokenDataMap {
            rowid,
            position,
            token,
            bytes,
        });
        Ok(())
    }

    fn sort_map(&mut self) -> DbResult<()> {
        let len = self.map.len();
        if len < 2 {
            return Ok(());
        }
        let mut scratch = Vec::new();
        scratch.try_reserve_exact(len)?;
        scratch.extend_from_slice(&self.map);
        let mut width = 1;
        while width < len {
            for (input, output) in self
                .map
                .chunks(2 * width)
                .zip(scratch.chunks_mut(2 * width))
            {
                let (left, right) = input.split_at(width.min(input.len()));
                fts5_tokendata_merge(left, right, output);
            }
            mem::swap(&mut self.map, &mut scratch);
            width *= 2;
        }
        Ok(())
    }

    fn token(&self, rowid: i64, position: i64, exact: bool) -> DbResult<Option<&[u8]>> {
        let (mut low, mut high) = (0, self.map.len());
        while low < high {
            let middle = low + (high - low) / 2;
            let entry = self.map[middle];
            if entry.rowid == rowid && (entry.position == position || entry.position < 0) {
                let token = if exact {
                    self.iterators
                        .get(entry.token)
                        .and_then(|source| source.term.as_bytes().get(1..))
                } else {
                    self.terms
                        .as_bytes()
                        .get(entry.token..entry.token + entry.bytes)
                };
                return token.map(Some).ok_or_else(corrupt);
            }
            if entry.key() < (rowid, position) {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        Ok(None)
    }
}

fn fts5_tokendata_merge<'a>(
    mut left: &'a [Fts5TokenDataMap],
    mut right: &'a [Fts5TokenDataMap],
    out: &mut [Fts5TokenDataMap],
) {
    for next in out {
        let source = if right.is_empty() || (!left.is_empty() && left[0].key() <= right[0].key()) {
            &mut left
        } else {
            &mut right
        };
        *next = source[0];
        *source = &source[1..];
    }
}

#[derive(Default)]
struct TokendataSetupCtx {
    terms: Fts5Buffer,
    map: Vec<Fts5TokenDataMap>,
    term_offset: usize,
    term_bytes: usize,
}

impl TokendataSetupCtx {
    fn visit(
        &mut self,
        posting: crate::spine::Fts5Posting<'_>,
        term: Option<&[u8]>,
    ) -> DbResult<()> {
        if let Some(term) = term {
            let term = term.get(1..).ok_or_else(corrupt)?;
            self.term_offset = self.terms.as_bytes().len();
            self.term_bytes = term.len();
            self.terms.append_blob::<BufferOps>(term)?;
        }
        let (mut cursor, mut position) = (0, 0);
        while !fts5_poslist_next64(posting.poslist, &mut cursor, &mut position)? {
            self.map.try_reserve(1)?;
            self.map.push(Fts5TokenDataMap {
                rowid: posting.rowid,
                position,
                token: self.term_offset,
                bytes: self.term_bytes,
            });
        }
        Ok(())
    }

    fn finish<'a>(self) -> DbResult<Box<Fts5TokenDataIter<'a>>> {
        let mut data = Fts5TokenDataIter {
            map: self.map,
            terms: self.terms,
            iterators: Vec::new(),
        };
        data.sort_map()?;
        Ok(Box::new(data))
    }
}

fn fts5_is_tokendata_prefix(term: &[u8], key: &[u8]) -> bool {
    term.strip_prefix(key)
        .is_some_and(|rest| rest.is_empty() || rest[0] == 0)
}

fn fts5_seg_iter_set_eof(seg: &mut Fts5SegIter) {
    seg.leaf = None;
}

fn fts5_setup_tokendata_iter<'a>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &Fts5Structure,
    key: &[u8],
    columns: Option<&'a Fts5Colset>,
) -> DbResult<Fts5QueryIter<'a>> {
    let mut data = Fts5TokenDataIter::default();
    let mut seek = Fts5Buffer::default();
    loop {
        let previous = data.iterators.last_mut();
        if let Some(previous) = &previous {
            seek.set::<BufferOps>(previous.term.as_bytes())?;
            seek.append_blob::<BufferOps>(&[0])?;
        } else {
            seek.set::<BufferOps>(key)?;
        }
        let mut iter = fts5_multi_iter_alloc(index, structure.segment_count(), columns)?;
        let segments = structure
            .levels
            .iter()
            .flat_map(|level| level.segments.iter().rev());
        for (i, segment) in segments.enumerate() {
            let slot = &mut iter.segments[i];
            let mut next_page = false;
            if let Some(previous) = previous.as_deref() {
                let old = &previous.iter.segments[i];
                next_page = old.leaf.as_ref().is_some_and(|leaf| {
                    old.term.as_bytes() == previous.term.as_bytes()
                        && old.end_of_doclist > leaf.leaf_size()
                });
            }
            if let Some(previous) = previous.as_ref() {
                let old = &previous.iter.segments[i];
                if old.term.as_bytes() != previous.term.as_bytes() {
                    continue;
                }
            }
            if next_page {
                let bytes = seek.as_bytes();
                fts5_seg_iter_next_init(
                    index,
                    host,
                    config,
                    &bytes[..bytes.len() - 1],
                    segment,
                    slot,
                )?;
            } else {
                fts5_seg_iter_seek_init(
                    index,
                    host,
                    config,
                    seek.as_bytes(),
                    FTS5INDEX_QUERY_SCAN | FTS5INDEX_QUERY_SCANONETERM,
                    segment,
                    slot,
                )?;
            }
            if let Some(previous) = previous.as_ref() {
                slot.tombstones = previous.iter.segments[i].tombstones.clone();
            } else if segment.tombstone_pages != 0 {
                slot.tombstones = Some(Arc::new(Fts5TombstoneArray::new(
                    segment.tombstone_pages as usize,
                )?));
            }
        }
        if let Some(previous) = previous {
            for (old, new) in previous.iter.segments.iter_mut().zip(&mut iter.segments) {
                if old.term.as_bytes() != previous.term.as_bytes() {
                    *new = mem::take(old);
                }
            }
        }
        for seg in &mut iter.segments {
            if !fts5_is_tokendata_prefix(seg.term.as_bytes(), key) {
                fts5_seg_iter_set_eof(seg);
            }
        }
        let Some(smallest) = iter
            .segments
            .iter()
            .filter(|seg| seg.leaf.is_some())
            .map(|seg| seg.term.as_bytes())
            .min()
        else {
            // Discarding the final seek cursor releases its shared BLOB reader.
            drop(iter);
            index.close_reader(host)?;
            break;
        };
        let mut term = Fts5Buffer::default();
        term.set::<BufferOps>(smallest)?;
        iter.skip_empty = true;
        fts5_iter_set_output_cb(index, config, &mut iter)?;
        data.iterators.try_reserve(1)?;
        data.iterators.push(TokenIter { term, iter });
    }
    for source in &mut data.iterators {
        for seg in &mut source.iter.segments {
            seg.flags = seg.flags | FTS5_SEGITER_ONETERM;
        }
        fts5_multi_iter_finish_setup(index, host, config, &mut source.iter)?;
    }
    let mut result = fts5_multi_iter_alloc(index, 0, columns)?;
    result.segments.clear();
    result.first.clear();
    result.token_data = Some(Box::new(data));
    fts5_iter_set_outputs_tokendata(config.detail, &mut result)?;
    Ok(result)
}

fn fts5_iter_set_outputs_tokendata(
    detail: Fts5Detail,
    iter: &mut Fts5QueryIter<'_>,
) -> DbResult<()> {
    iter.output = None;
    iter.poslist.zero::<BufferOps>();
    let data = iter.token_data.as_mut().ok_or_else(corrupt)?;
    let mut smallest = None;
    let mut hits = 0;
    for (i, source) in data.iterators.iter().enumerate() {
        if let Some(posting) = source.iter.posting()? {
            if smallest.is_none_or(|(rowid, _)| posting.rowid < rowid) {
                smallest = Some((posting.rowid, i));
                hits = 1;
            } else if smallest.is_some_and(|(rowid, _)| posting.rowid == rowid) {
                hits += 1;
            }
        }
    }
    let Some((rowid, first)) = smallest else {
        return Ok(());
    };
    if hits == 1 {
        let posting = data.iterators[first].iter.posting()?.ok_or_else(corrupt)?;
        iter.poslist.append_blob::<BufferOps>(posting.poslist)?;
        if detail == Fts5Detail::Full {
            data.append_map(first, 0, rowid, -1)?;
        }
    } else if detail != Fts5Detail::None {
        let mut readers = Vec::new();
        readers.try_reserve_exact(hits)?;
        for (i, source) in data.iterators.iter().enumerate() {
            if let Some(posting) = source.iter.posting()?.filter(|p| p.rowid == rowid) {
                let mut reader = Fts5PoslistReader::default();
                fts5_poslist_reader_init(posting.poslist, &mut reader)?;
                readers.push((i, reader));
            }
        }
        let mut previous = 0;
        while let Some((i, reader)) = readers
            .iter_mut()
            .filter(|(_, r)| !r.eof)
            .min_by_key(|(_, r)| r.position)
        {
            iter.poslist.grow(20)?;
            fts5_poslist_safe_append(&mut iter.poslist, &mut previous, reader.position)?;
            if detail == Fts5Detail::Full {
                data.map.try_reserve(1)?;
                data.map.push(Fts5TokenDataMap {
                    rowid,
                    position: reader.position,
                    token: *i,
                    bytes: 0,
                });
            }
            fts5_poslist_reader_next(reader)?;
        }
    }
    iter.output = Some(Fts5IterOutput {
        rowid,
        poslist: Fts5PoslistSource::Buffer,
    });
    Ok(())
}

fn fts5_tokendata_iter_next(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5QueryIter<'_>,
    from: Option<i64>,
) -> DbResult<()> {
    let Some(rowid) = iter.output.as_ref().map(|output| output.rowid) else {
        return Ok(());
    };
    let data = iter.token_data.as_mut().ok_or_else(corrupt)?;
    for source in &mut data.iterators {
        if source.iter.output.as_ref().is_some_and(|output| {
            output.rowid == rowid || from.is_some_and(|from| output.rowid < from)
        }) {
            if let Some(from) = from {
                fts5_multi_iter_next_from(index, host, config, &mut source.iter, from)?;
            } else {
                fts5_multi_iter_next(index, host, config, &mut source.iter, None)?;
            }
        }
    }
    fts5_iter_set_outputs_tokendata(config.detail, iter)
}

#[derive(Clone, Copy, Default)]
pub struct Fts5QueryOptions<'a> {
    pub flags: Fts5IndexQueryFlags,
    pub columns: Option<&'a Fts5Colset>,
    pub inst_token_query: bool,
}

fn prefix_byte(index: usize) -> DbResult<u8> {
    u8::try_from(index)
        .ok()
        .and_then(|index| FTS5_MAIN_PREFIX.checked_add(index))
        .ok_or_else(|| misuse("FTS5 prefix index number is out of range"))
}

fn term_key(index: usize, token: &[u8]) -> DbResult<Fts5Buffer> {
    let mut key = Fts5Buffer::default();
    key.append_blob::<BufferOps>(&[prefix_byte(index)?])?;
    key.append_blob::<BufferOps>(token)?;
    Ok(key)
}

enum QueryPlan {
    Exact(usize),
    Prefix(usize),
    TokenData,
}

fn query_plan(config: &Fts5Config, token: &[u8], flags: Fts5IndexQueryFlags) -> QueryPlan {
    if flags.contains(FTS5INDEX_QUERY_PREFIX) {
        if flags.contains(FTS5INDEX_QUERY_TEST_NOIDX) {
            return QueryPlan::Prefix(0);
        }
        let chars = fts5_index_charlen(token);
        let mut longer = 0;
        for (i, &length) in config.prefix_indexes.iter().enumerate() {
            if length == chars {
                return QueryPlan::Exact(i + 1);
            }
            if length == chars + 1 {
                longer = i + 1;
            }
        }
        QueryPlan::Prefix(longer)
    } else if config.token_data
        && !flags.contains(FTS5INDEX_QUERY_NOTOKENDATA)
        && !flags.contains(FTS5INDEX_QUERY_SCAN)
    {
        QueryPlan::TokenData
    } else {
        QueryPlan::Exact(0)
    }
}

fn exact_iter<'a, T>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &Fts5Structure,
    key: &[u8],
    options: Fts5QueryOptions<'a>,
) -> DbResult<Fts5Iter<'a, T>> {
    fts5_multi_iter_new(
        index,
        host,
        config,
        structure,
        Fts5MergeOptions {
            flags: options.flags | FTS5INDEX_QUERY_SKIPEMPTY,
            columns: options.columns,
            term: Some(key),
            level: None,
        },
    )
}

pub fn sqlite3_fts5_index_query<'a>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    token: &[u8],
    options: Fts5QueryOptions<'a>,
) -> DbResult<Fts5QueryIter<'a>> {
    let result = (|| {
        if options.flags.contains(FTS5INDEX_QUERY_SCAN) && options.flags != FTS5INDEX_QUERY_SCAN {
            return Err(misuse(
                "FTS5 scan must not be combined with other query flags",
            ));
        }
        let mut key = term_key(0, token)?;
        if config.token_data {
            fts5_index_flush(index, host, config, encoding)?;
        }
        let structure = index.read_structure(host, config, encoding)?;
        match query_plan(config, token, options.flags) {
            QueryPlan::Exact(number) => {
                key.bytes[0] = prefix_byte(number)?;
                exact_iter(index, host, config, &structure, key.as_bytes(), options)
            }
            QueryPlan::Prefix(longer) => {
                let (mut iter, data) = setup_prefix_iter(
                    index,
                    host,
                    config,
                    &structure,
                    &mut key.bytes,
                    longer,
                    options,
                )?;
                iter.token_data = data.map(TokendataSetupCtx::finish).transpose()?;
                Ok(iter)
            }
            QueryPlan::TokenData => fts5_setup_tokendata_iter(
                index,
                host,
                config,
                &structure,
                key.as_bytes(),
                options.columns,
            ),
        }
    })();
    if result.is_err() {
        let _ = index.close_reader(host);
    }
    finish(index, result)
}

// Integrity checking already holds a decoded structure and uses raw, non-tokendata cursors.
pub fn fts5_query_for_integrity_check(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    token: &[u8],
    flags: Fts5IndexQueryFlags,
) -> DbResult<Fts5Iter<'static>> {
    let snapshot = index.structure_ref().ok_or_else(corrupt)?;
    let options = Fts5QueryOptions {
        flags: flags | FTS5INDEX_QUERY_NOTOKENDATA,
        ..Default::default()
    };
    match query_plan(config, token, options.flags) {
        QueryPlan::Exact(number) => {
            let key = term_key(number, token)?;
            exact_iter(index, host, config, &snapshot, key.as_bytes(), options)
        }
        QueryPlan::Prefix(longer) => {
            let mut key = term_key(0, token)?;
            setup_prefix_iter(
                index,
                host,
                config,
                &snapshot,
                &mut key.bytes,
                longer,
                options,
            )
            .map(|(iter, _)| iter)
        }
        QueryPlan::TokenData => Err(misuse("FTS5 integrity query requires raw terms")),
    }
}

pub fn sqlite3_fts5_iter_posting<'row>(
    iter: &'row Fts5QueryIter<'_>,
) -> DbResult<Fts5IndexIter<'row>> {
    iter.posting()
}

pub fn sqlite3_fts5_iter_next(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5QueryIter<'_>,
) -> DbResult<()> {
    let result = if iter.segments.is_empty() {
        fts5_tokendata_iter_next(index, host, config, iter, None)
    } else {
        fts5_multi_iter_next(index, host, config, iter, None)
    };
    finish(index, result)
}

pub fn sqlite3_fts5_iter_next_from(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5QueryIter<'_>,
    rowid: i64,
) -> DbResult<()> {
    let result = if iter.segments.is_empty() {
        fts5_tokendata_iter_next(index, host, config, iter, Some(rowid))
    } else {
        fts5_multi_iter_next_from(index, host, config, iter, rowid)
    };
    finish(index, result)
}

pub fn sqlite3_fts5_iter_next_scan(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    iter: &mut Fts5QueryIter<'_>,
) -> DbResult<()> {
    if iter.segments.is_empty() {
        return Err(misuse("FTS5 tokendata iterator cannot scan raw terms"));
    }
    let result = fts5_multi_iter_next(index, host, config, iter, None);
    if result.is_ok()
        && !fts5_multi_iter_eof(index, iter)
        && fts5_multi_iter_term(iter).first() != Some(&FTS5_MAIN_PREFIX)
    {
        fts5_seg_iter_set_eof(&mut iter.segments[usize::from(iter.first[1].first)]);
        iter.output = None;
    }
    finish(index, result)
}

pub fn sqlite3_fts5_iter_term<'a>(iter: &'a Fts5QueryIter<'_>) -> Option<&'a [u8]> {
    if iter.segments.is_empty() {
        return None;
    }
    fts5_multi_iter_term(iter).get(1..)
}

fn fts5_setup_prefix_iter_tokendata<'a>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    token: &[u8],
) -> DbResult<Box<Fts5TokenDataIter<'a>>> {
    let key = term_key(0, token)?;
    let mut data = TokendataSetupCtx::default();
    let structure = index.read_structure(host, config, encoding)?;
    fts5_visit_entries(
        index,
        host,
        config,
        &structure,
        Fts5MergeOptions {
            flags: FTS5INDEX_QUERY_SCAN | FTS5INDEX_QUERY_SKIPEMPTY,
            term: Some(key.as_bytes()),
            ..Default::default()
        },
        |posting, term| data.visit(posting, term),
    )?;
    data.finish()
}

fn token_position(column: i32, offset: i32) -> i64 {
    (i64::from(column) << 32).wrapping_add(i64::from(offset))
}

pub struct Fts5TokenLocation {
    pub rowid: i64,
    pub column: i32,
    pub offset: i32,
}

pub fn sqlite3_fts5_iter_token<'row>(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    iter: &'row mut Fts5QueryIter<'_>,
    prefix: Option<&[u8]>,
    location: Fts5TokenLocation,
) -> DbResult<Option<&'row [u8]>> {
    if iter.token_data.is_none() {
        let prefix = prefix.ok_or_else(|| misuse("FTS5 token lookup requires a prefix"))?;
        let data = fts5_setup_prefix_iter_tokendata(index, host, config, encoding, prefix);
        iter.token_data = Some(finish(index, data)?);
    }
    let data = iter.token_data.as_ref().ok_or_else(corrupt)?;
    data.token(
        location.rowid,
        token_position(location.column, location.offset),
        iter.segments.is_empty(),
    )
}

pub fn sqlite3_fts5_index_iter_clear_tokendata(iter: &mut Fts5QueryIter<'_>, detail: Fts5Detail) {
    if iter.segments.is_empty() || detail != Fts5Detail::Full {
        if let Some(data) = &mut iter.token_data {
            data.map.clear();
        }
    }
}

pub fn sqlite3_fts5_index_iter_write_tokendata(
    iter: &mut Fts5QueryIter<'_>,
    detail: Fts5Detail,
    token: &[u8],
    rowid: i64,
    column: i32,
    offset: i32,
) -> DbResult<()> {
    if detail == Fts5Detail::Full {
        return Err(misuse(
            "FTS5 full-detail token mappings come from the index",
        ));
    }
    let position = token_position(column, offset);
    if iter.segments.is_empty() {
        let data = iter.token_data.as_mut().ok_or_else(corrupt)?;
        if let Some(i) = data
            .iterators
            .iter()
            .position(|source| source.term.as_bytes().get(1..) == Some(token))
        {
            data.append_map(i, 0, rowid, position)?;
        }
    } else {
        let data = iter.token_data.get_or_insert_with(Default::default);
        let start = data.terms.as_bytes().len();
        data.terms.grow(token.len())?;
        data.append_map(start, token.len(), rowid, position)?;
        data.terms.append_blob::<BufferOps>(token)?;
    }
    Ok(())
}

pub fn sqlite3_fts5_iter_close(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    iter: Fts5QueryIter<'_>,
) -> DbResult<()> {
    drop(iter);
    sqlite3_fts5_index_close_reader(index, host);
    Ok(())
}

impl Fts5StorageIndex for Fts5Index {
    fn get_averages(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rows: &mut i64,
        sizes: &mut [i64],
    ) -> DbResult<()> {
        sqlite3_fts5_index_get_averages(self, host, config, rows, sizes)
    }

    fn set_averages(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        record: &[u8],
    ) -> DbResult<()> {
        sqlite3_fts5_index_set_averages(self, host, config, record)
    }

    fn begin_write(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        delete: bool,
        rowid: i64,
    ) -> DbResult<()> {
        sqlite3_fts5_index_begin_write(self, host, config, encoding, delete, rowid)
    }

    fn write(
        &mut self,
        config: &Fts5Config,
        column: i32,
        position: i32,
        term: &[u8],
    ) -> DbResult<()> {
        sqlite3_fts5_index_write(self, config, column, position, term)
    }

    fn get_origin(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<i64> {
        sqlite3_fts5_index_get_origin(self, host, config, encoding)
    }

    fn contentless_delete(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        origin: i64,
        rowid: i64,
    ) -> DbResult<()> {
        sqlite3_fts5_index_contentless_delete(self, host, config, encoding, origin, rowid)
    }

    fn read_cookie(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
    ) -> DbResult<Option<i32>> {
        sqlite3_fts5_index_read_cookie(host, config)
    }

    fn set_cookie(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        cookie: i32,
    ) -> DbResult<()> {
        sqlite3_fts5_index_set_cookie(host, config, cookie)
    }

    fn reinit(&mut self, host: &mut dyn SqlHost, config: &Fts5Config) -> DbResult<()> {
        sqlite3_fts5_index_reinit(self, host, config)
    }

    fn optimize(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<()> {
        sqlite3_fts5_index_optimize(self, host, config, encoding)
    }

    fn merge(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        pages: i32,
    ) -> DbResult<()> {
        sqlite3_fts5_index_merge(self, host, config, encoding, pages)
    }

    fn reset(&mut self, host: &mut dyn SqlHost, config: &Fts5Config) -> DbResult<()> {
        sqlite3_fts5_index_reset(self, host, config)
    }

    fn sync(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<()> {
        sqlite3_fts5_index_sync(self, host, config, encoding)
    }

    fn rollback(&mut self, host: &mut dyn SqlHost) -> DbResult<()> {
        sqlite3_fts5_index_rollback(self, host)
    }

    fn integrity_check(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        expected: Option<u64>,
    ) -> DbResult<()> {
        sqlite3_fts5_index_integrity_check(self, host, config, encoding, expected)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::Fts5Column;
    use core::sqliteint::{BlobId, PrepareFlags, StatementId, StepOutcome, Value, VariableNumber};
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct Host {
        blocks: BTreeMap<i64, Vec<u8>>,
        splits: BTreeMap<i64, BTreeMap<Vec<u8>, i64>>,
        statements: BTreeMap<u32, (Vec<u8>, [Value; 3])>,
        blobs: BTreeMap<u32, i64>,
        next: u32,
        row: Option<Value>,
        fail_write: bool,
        reader_close_error: Option<DbError>,
        finalize_error: Option<DbError>,
        blob_read_error: Option<DbError>,
        blob_write_error: Option<DbError>,
        block_writes: Vec<i64>,
        creates: Vec<Vec<u8>>,
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            self.next += 1;
            self.statements.insert(
                self.next,
                (sql.to_vec(), [Value::Null, Value::Null, Value::Null]),
            );
            Ok(Some(StatementId(self.next)))
        }

        fn bind(&mut self, id: StatementId, param: VariableNumber, value: &Value) -> DbResult<()> {
            self.statements.get_mut(&id.0).unwrap().1[param as usize - 1] = value.clone();
            Ok(())
        }

        fn step(&mut self, id: StatementId) -> DbResult<StepOutcome> {
            let (sql, args) = &self.statements[&id.0];
            let integer = |i: usize| match args[i] {
                Value::Integer(value) => value,
                _ => panic!("expected integer bind"),
            };
            let blob = |i: usize| match &args[i] {
                Value::Blob(value) => value,
                _ => panic!("expected blob bind"),
            };
            self.row = None;
            if sql.starts_with(b"PRAGMA") {
                self.row = Some(Value::Integer(1));
            } else if sql.starts_with(b"CREATE TABLE") {
                self.creates.push(sql.clone());
            } else if sql.ends_with(b"_data'(id, block) VALUES(?,?)") {
                self.block_writes.push(integer(0));
                if self.fail_write {
                    return Err(DbError::new(
                        ResultCode::IOERR,
                        "injected block write failure",
                    ));
                }
                self.blocks.insert(integer(0), blob(1).clone());
            } else if sql.starts_with(b"INSERT") {
                self.splits
                    .entry(integer(0))
                    .or_default()
                    .insert(blob(1).clone(), integer(2));
            } else if sql.starts_with(b"SELECT pgno FROM ") {
                self.row = self
                    .splits
                    .get(&integer(0))
                    .and_then(|terms| {
                        if sql.ends_with(b"ASC LIMIT 1") {
                            terms.iter().find(|&(key, _)| key > blob(1))
                        } else {
                            terms.iter().rfind(|&(key, _)| key <= blob(1))
                        }
                    })
                    .map(|(_, &page)| Value::Integer(page));
            } else if sql.ends_with(b"_data' WHERE id>=? AND id<=?") {
                self.blocks
                    .retain(|id, _| !(integer(0)..=integer(1)).contains(id));
            } else if sql.ends_with(b"_idx' WHERE segid=?") {
                self.splits.remove(&integer(0));
            } else {
                panic!("unexpected SQL: {}", String::from_utf8_lossy(sql));
            }
            Ok(if self.row.is_some() {
                StepOutcome::Row
            } else {
                StepOutcome::Done
            })
        }

        fn column(&self, _: StatementId, col: usize) -> DbResult<&Value> {
            assert_eq!(col, 0);
            Ok(self.row.as_ref().unwrap())
        }

        fn column_blob(&mut self, stmt: StatementId, col: usize) -> DbResult<Option<&[u8]>> {
            match self.column(stmt, col)? {
                Value::Blob(bytes) => Ok(Some(bytes)),
                Value::Null => Ok(None),
                _ => panic!("unexpected column type"),
            }
        }

        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            Ok(())
        }

        fn clear_bindings(&mut self, id: StatementId) -> DbResult<()> {
            self.statements.get_mut(&id.0).unwrap().1.fill(Value::Null);
            Ok(())
        }

        fn finalize(&mut self, id: StatementId) -> DbResult<()> {
            assert!(self.statements.remove(&id.0).is_some());
            self.finalize_error.take().map_or(Ok(()), Err)
        }

        fn changes(&self) -> i64 {
            1
        }
        fn last_insert_rowid(&self) -> i64 {
            0
        }
        fn set_last_insert_rowid(&mut self, _: i64) {}

        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            rowid: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            self.next += 1;
            let id = BlobId(self.next);
            self.blob_reopen(id, rowid)?;
            Ok(id)
        }

        fn blob_reopen(&mut self, id: BlobId, rowid: i64) -> DbResult<()> {
            if !self.blocks.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "missing block"));
            }
            self.blobs.insert(id.0, rowid);
            Ok(())
        }

        fn blob_size(&self, id: BlobId) -> DbResult<usize> {
            Ok(self.blocks[&self.blobs[&id.0]].len())
        }

        fn blob_read(&mut self, id: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
            if let Some(error) = self.blob_read_error.take() {
                return Err(error);
            }
            output.copy_from_slice(&self.blocks[&self.blobs[&id.0]][offset..offset + output.len()]);
            Ok(())
        }

        fn blob_write(&mut self, id: BlobId, offset: usize, input: &[u8]) -> DbResult<()> {
            if let Some(error) = self.blob_write_error.take() {
                return Err(error);
            }
            let bytes = self.blocks.get_mut(&self.blobs[&id.0]).unwrap();
            bytes
                .get_mut(offset..offset + input.len())
                .ok_or_else(corrupt)?
                .copy_from_slice(input);
            Ok(())
        }

        fn blob_close(&mut self, id: BlobId) -> DbResult<()> {
            assert!(self.blobs.remove(&id.0).is_some());
            self.reader_close_error.take().map_or(Ok(()), Err)
        }
    }

    const UTF8: Encoding = Encoding::Utf8;

    fn config() -> Fts5Config {
        let mut config = Fts5Config::new(b"main".to_vec(), b"test".to_vec());
        config.settings.page_size = Some(128);
        config.settings.cookie = 0;
        config.settings.version = Some(4);
        config.settings.automerge = 0;
        config.columns = vec![
            Fts5Column {
                name: b"first".to_vec(),
                unindexed: false,
            },
            Fts5Column {
                name: b"second".to_vec(),
                unindexed: false,
            },
        ];
        config
    }

    fn write(
        index: &mut Fts5Index,
        host: &mut Host,
        config: &mut Fts5Config,
        row: i64,
        tokens: &[(i32, i32, &[u8])],
    ) {
        index.begin_write(host, config, UTF8, false, row).unwrap();
        for &(col, pos, token) in tokens {
            index.write(config, col, pos, token).unwrap();
        }
    }

    #[test]
    fn prefix_union_is_identical_for_indexed_and_fallback_paths() {
        let mut host = Host::default();
        let mut config = config();
        config.prefix_indexes = vec![3, 5];
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        write(
            &mut index,
            &mut host,
            &mut config,
            i64::MIN,
            &[(0, 0, b"ca"), (1, 0, b"car")],
        );
        write(
            &mut index,
            &mut host,
            &mut config,
            0,
            &[(1, 1, b"car"), (1, 1, b"cat"), (1, 2, b"cat")],
        );
        write(
            &mut index,
            &mut host,
            &mut config,
            i64::MAX,
            &[(1, 0, b"cats")],
        );
        let columns = Fts5Colset { columns: vec![1] };
        for flags in [
            FTS5INDEX_QUERY_PREFIX | FTS5INDEX_QUERY_DESC,
            FTS5INDEX_QUERY_PREFIX | FTS5INDEX_QUERY_DESC | FTS5INDEX_QUERY_TEST_NOIDX,
        ] {
            let mut cursor = sqlite3_fts5_index_query(
                &mut index,
                &mut host,
                &mut config,
                UTF8,
                b"ca",
                Fts5QueryOptions {
                    flags,
                    columns: Some(&columns),
                    inst_token_query: false,
                },
            )
            .unwrap();
            assert_eq!(cursor.posting().unwrap().unwrap().rowid, i64::MAX);
            sqlite3_fts5_iter_next_from(&mut index, &mut host, &config, &mut cursor, 0).unwrap();
            let posting = cursor.posting().unwrap().unwrap();
            assert_eq!((posting.rowid, posting.poslist), (0, &[1, 1, 3, 3][..]));
            sqlite3_fts5_iter_next(&mut index, &mut host, &config, &mut cursor).unwrap();
            assert_eq!(cursor.posting().unwrap().unwrap().rowid, i64::MIN);
            sqlite3_fts5_iter_next(&mut index, &mut host, &config, &mut cursor).unwrap();
            assert!(cursor.posting().unwrap().is_none());
            sqlite3_fts5_iter_close(&mut index, &mut host, cursor).unwrap();
        }
        let cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"car",
            Fts5QueryOptions {
                flags: FTS5INDEX_QUERY_PREFIX,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(cursor.posting().unwrap().unwrap().rowid, i64::MIN);
    }

    #[test]
    fn detail_none_merges_many_runs_and_rejects_truncated_doclists() {
        let mut host = Host::default();
        let mut config = config();
        config.detail = Fts5Detail::None;
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        index
            .begin_write(&mut host, &mut config, UTF8, false, -1)
            .unwrap();
        for i in 0..70 {
            index
                .write(&config, 0, i, format!("prefix{i:02}").as_bytes())
                .unwrap();
        }
        write(
            &mut index,
            &mut host,
            &mut config,
            1,
            &[(0, 0, b"prefix69")],
        );
        let mut cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"prefix",
            Fts5QueryOptions {
                flags: FTS5INDEX_QUERY_PREFIX,
                ..Default::default()
            },
        )
        .unwrap();
        for rowid in [-1, 1] {
            let posting = cursor.posting().unwrap().unwrap();
            assert_eq!(posting.rowid, rowid);
            assert!(posting.poslist.is_empty());
            sqlite3_fts5_iter_next(&mut index, &mut host, &config, &mut cursor).unwrap();
        }
        assert!(cursor.posting().unwrap().is_none());
        let mut truncated = Fts5DoclistIter {
            remaining: &[1, 8, 2],
            ..Default::default()
        };
        assert_eq!(
            fts5_doclist_iter_next(&mut truncated).unwrap_err().code,
            FTS5_CORRUPT
        );
    }

    #[test]
    fn tokendata_merges_exact_variants_and_lazily_resolves_prefix_instances() {
        let mut host = Host::default();
        let mut config = config();
        config.token_data = true;
        config.prefix_indexes = vec![2];
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        write(
            &mut index,
            &mut host,
            &mut config,
            1,
            &[(0, 0, b"cat\0a"), (0, 1, b"cat\0b"), (0, 2, b"cats\0c")],
        );
        index.sync(&mut host, &mut config, UTF8).unwrap();
        write(&mut index, &mut host, &mut config, 3, &[(0, 0, b"cat\0b")]);
        let mut exact = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"cat",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert_eq!(exact.posting().unwrap().unwrap().poslist, [2, 3]);
        for (offset, expected) in [(0, b"cat\0a"), (1, b"cat\0b")] {
            assert_eq!(
                sqlite3_fts5_iter_token(
                    &mut index,
                    &mut host,
                    &mut config,
                    UTF8,
                    &mut exact,
                    None,
                    Fts5TokenLocation {
                        rowid: 1,
                        column: 0,
                        offset,
                    },
                )
                .unwrap(),
                Some(expected.as_slice())
            );
        }
        sqlite3_fts5_iter_next_from(&mut index, &mut host, &config, &mut exact, 3).unwrap();
        assert_eq!(exact.posting().unwrap().unwrap().rowid, 3);
        assert_eq!(
            sqlite3_fts5_iter_token(
                &mut index,
                &mut host,
                &mut config,
                UTF8,
                &mut exact,
                None,
                Fts5TokenLocation {
                    rowid: 3,
                    column: 0,
                    offset: 0,
                },
            )
            .unwrap(),
            Some(b"cat\0b".as_slice())
        );
        sqlite3_fts5_index_iter_clear_tokendata(&mut exact, Fts5Detail::Full);
        assert!(sqlite3_fts5_iter_token(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            &mut exact,
            None,
            Fts5TokenLocation {
                rowid: 3,
                column: 0,
                offset: 0,
            },
        )
        .unwrap()
        .is_none());
        sqlite3_fts5_iter_close(&mut index, &mut host, exact).unwrap();

        let mut prefix = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"ca",
            Fts5QueryOptions {
                flags: FTS5INDEX_QUERY_PREFIX,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(prefix.posting().unwrap().unwrap().poslist, [2, 3, 3]);
        assert_eq!(
            sqlite3_fts5_iter_token(
                &mut index,
                &mut host,
                &mut config,
                UTF8,
                &mut prefix,
                Some(b"ca"),
                Fts5TokenLocation {
                    rowid: 1,
                    column: 0,
                    offset: 2,
                },
            )
            .unwrap(),
            Some(b"cats\0c".as_slice())
        );
    }

    #[test]
    fn exact_tokendata_releases_the_seek_reader_before_iteration() {
        let mut host = Host::default();
        let mut config = config();
        config.token_data = true;
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        for rowid in 1..=100 {
            write(
                &mut index,
                &mut host,
                &mut config,
                rowid,
                &[(0, 0, b"term\0a")],
            );
        }
        write(
            &mut index,
            &mut host,
            &mut config,
            101,
            &[(0, 0, b"term\0b")],
        );
        index.sync(&mut host, &mut config, UTF8).unwrap();

        let mut cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"term",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert!(host.blobs.is_empty());
        assert_eq!(cursor.posting().unwrap().unwrap().rowid, 1);
        sqlite3_fts5_iter_next_from(&mut index, &mut host, &config, &mut cursor, 100).unwrap();
        assert_eq!(cursor.posting().unwrap().unwrap().rowid, 100);
        sqlite3_fts5_iter_next(&mut index, &mut host, &config, &mut cursor).unwrap();
        assert_eq!(cursor.posting().unwrap().unwrap().rowid, 101);
        sqlite3_fts5_iter_close(&mut index, &mut host, cursor).unwrap();

        host.reader_close_error = Some(DbError::new(ResultCode::IOERR, "injected close failure"));
        let err = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"missing",
            Fts5QueryOptions::default(),
        )
        .err()
        .expect("a failed seek-reader close must fail the query");
        assert_eq!(err.code, ResultCode::IOERR);
        assert!(host.blobs.is_empty());
        let cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"missing",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert!(cursor.posting().unwrap().is_none());
        assert!(host.blobs.is_empty());
    }

    #[test]
    fn existing_tombstone_page_does_not_write_or_invalidate_structure() {
        let mut host = Host::default();
        let mut config = config();
        config.contentless_delete = true;
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        let origin = index.get_origin(&mut host, &mut config, UTF8).unwrap();
        for rowid in [1, 2] {
            write(
                &mut index,
                &mut host,
                &mut config,
                rowid,
                &[(0, 0, b"term")],
            );
        }
        index.sync(&mut host, &mut config, UTF8).unwrap();
        index
            .contentless_delete(&mut host, &mut config, UTF8, origin, 1)
            .unwrap();
        let snapshot = index.structure_ref().unwrap();
        let segment = snapshot.levels[0].segments[0].segment_id;
        host.block_writes.clear();
        index
            .contentless_delete(&mut host, &mut config, UTF8, origin, 2)
            .unwrap();
        assert_eq!(
            host.block_writes,
            [fts5_tombstone_rowid(segment, 0).unwrap()]
        );
        assert_eq!(index.structure_test(&snapshot), Ok(()));
        assert_eq!(
            index.structure_ref().unwrap().levels[0].segments[0].tombstone_entries,
            2
        );
    }

    #[test]
    fn prefix_merge_counts_only_readers_that_have_a_position() {
        let posting = |positions: &[u8]| {
            let mut doclist = Fts5Buffer::default();
            append_rowid(&mut doclist, &mut 0, 7).unwrap();
            append_poslist(&mut doclist, positions).unwrap();
            doclist
        };
        let mut first = posting(&[1, 1, 1]);
        fts5_merge_prefix_lists(&mut first, &[posting(&[2]), posting(&[3])]).unwrap();
        assert_eq!(first.bytes, posting(&[2, 3]).bytes);
        let mut first = posting(&[1, 1, 1]);
        assert_eq!(
            fts5_merge_prefix_lists(&mut first, &[posting(&[2])])
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
    }

    #[test]
    fn cookie_closes_every_handle_with_asymmetric_error_precedence() {
        let write = DbError::new(ResultCode::FULL, "write failed");
        let read = DbError::new(ResultCode(266), "read failed");
        let close = DbError::new(ResultCode::BUSY, "close failed");
        let config = config();
        let mut host = Host::default();
        host.blocks.insert(FTS5_STRUCTURE_ROWID, vec![0; 3]);
        assert_eq!(sqlite3_fts5_index_set_cookie(&mut host, &config, 5), Ok(()));
        host.reader_close_error = Some(close.clone());
        assert_eq!(sqlite3_fts5_index_read_cookie(&mut host, &config), Ok(None));
        host.blocks
            .insert(FTS5_STRUCTURE_ROWID, 42_i32.to_be_bytes().to_vec());
        host.blob_write_error = Some(write);
        host.reader_close_error = Some(close.clone());
        assert_eq!(
            sqlite3_fts5_index_set_cookie(&mut host, &config, 5),
            Err(close.clone())
        );
        host.reader_close_error = Some(close.clone());
        assert_eq!(
            sqlite3_fts5_index_read_cookie(&mut host, &config),
            Ok(Some(42))
        );
        host.blob_read_error = Some(read.clone());
        host.reader_close_error = Some(close);
        assert_eq!(
            sqlite3_fts5_index_read_cookie(&mut host, &config),
            Err(read)
        );
        assert!(host.blobs.is_empty());
    }

    #[test]
    fn iterator_and_index_teardown_release_handles_despite_cleanup_errors() {
        let mut host = Host::default();
        let mut config = config();
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        let iter = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"term",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        let error = DbError::new(ResultCode::IOERR, "cleanup failed");
        assert!(!host.blobs.is_empty());
        host.reader_close_error = Some(error.clone());
        assert_eq!(sqlite3_fts5_iter_close(&mut index, &mut host, iter), Ok(()));
        assert!(host.blobs.is_empty() && index.error.is_none());
        index
            .data_read(&mut host, &config, FTS5_STRUCTURE_ROWID)
            .unwrap();
        host.reader_close_error = Some(error.clone());
        host.finalize_error = Some(error);
        assert!(host.statements.len() > 1);
        assert_eq!(sqlite3_fts5_index_close(index, &mut host), Ok(()));
        assert!(
            host.blobs.is_empty() && host.statements.is_empty() && host.finalize_error.is_none()
        );
    }

    #[test]
    fn contentless_tombstones_grow_widen_and_survive_index_reopen() {
        let mut host = Host::default();
        let mut config = config();
        config.contentless_delete = true;
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        let origin = index.get_origin(&mut host, &mut config, UTF8).unwrap();
        let rows = (0..20).chain([i64::MAX]);
        for rowid in rows.clone() {
            write(
                &mut index,
                &mut host,
                &mut config,
                rowid,
                &[(0, 0, b"term")],
            );
        }
        write(
            &mut index,
            &mut host,
            &mut config,
            i64::MAX,
            &[(0, 0, b"other")],
        );
        index.sync(&mut host, &mut config, UTF8).unwrap();
        for rowid in rows {
            index
                .contentless_delete(&mut host, &mut config, UTF8, origin, rowid)
                .unwrap();
        }
        let structure = Fts5Structure::decode(&host.blocks[&FTS5_STRUCTURE_ROWID])
            .unwrap()
            .1;
        let segment = structure
            .levels
            .iter()
            .flat_map(|level| &level.segments)
            .find(|seg| seg.first_origin == origin as u64)
            .unwrap();
        assert_eq!(segment.tombstone_entries, 21);
        assert!(segment.tombstone_pages > 1);
        let zero = &host.blocks[&fts5_tombstone_rowid(segment.segment_id, 0).unwrap()];
        assert_eq!(&zero[..2], &[8, 1]);
        sqlite3_fts5_index_close(index, &mut host).unwrap();
        let mut index = sqlite3_fts5_index_open(&mut host, &config, false).unwrap();
        let cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"term",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert!(cursor.posting().unwrap().is_none());
        let untouched = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"other",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert_eq!(untouched.posting().unwrap().unwrap().rowid, i64::MAX);
    }

    #[test]
    fn a_tombstone_only_write_on_a_reopened_index_can_sync() {
        let mut host = Host::default();
        let mut config = config();
        config.contentless_delete = true;
        config.settings.delete_merge = 0;
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        let origin = index.get_origin(&mut host, &mut config, UTF8).unwrap();
        for rowid in [-1, 1] {
            write(
                &mut index,
                &mut host,
                &mut config,
                rowid,
                &[(0, 0, b"term")],
            );
        }
        index.sync(&mut host, &mut config, UTF8).unwrap();
        sqlite3_fts5_index_close(index, &mut host).unwrap();

        let mut index = sqlite3_fts5_index_open(&mut host, &config, false).unwrap();
        index
            .contentless_delete(&mut host, &mut config, UTF8, origin, -1)
            .unwrap();
        index.sync(&mut host, &mut config, UTF8).unwrap();
        assert!(host.blobs.is_empty());

        let mut cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"term",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert_eq!(cursor.posting().unwrap().unwrap().rowid, 1);
        sqlite3_fts5_iter_next(&mut index, &mut host, &config, &mut cursor).unwrap();
        assert!(cursor.posting().unwrap().is_none());
    }

    #[test]
    fn lifecycle_keeps_cookie_bytes_and_recovers_from_a_failed_flush() {
        let mut host = Host::default();
        let mut config = config();
        assert_eq!(
            sqlite3_fts5_index_read_cookie(&mut host, &config).unwrap(),
            None
        );
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        assert_eq!(host.creates.len(), 2);
        assert!(host.creates[1].ends_with(b"WITHOUT ROWID"));
        index.set_averages(&mut host, &config, &[9, 17]).unwrap();
        let (mut rows, mut counts) = (0, [0; 2]);
        index
            .get_averages(&mut host, &config, &mut rows, &mut counts)
            .unwrap();
        assert_eq!((rows, counts), (9, [17, 0]));
        assert_eq!(sqlite3_fts5_index_reads(&index), 1);
        index.set_cookie(&mut host, &config, -2).unwrap();
        assert_eq!(
            &host.blocks[&FTS5_STRUCTURE_ROWID][..4],
            &(-2i32).to_be_bytes()
        );
        assert_eq!(index.read_cookie(&mut host, &config).unwrap(), Some(-2));
        index.set_cookie(&mut host, &config, 0).unwrap();
        write(&mut index, &mut host, &mut config, 1, &[(0, 0, b"discard")]);
        host.fail_write = true;
        assert_eq!(
            index.sync(&mut host, &mut config, UTF8).unwrap_err().code,
            ResultCode::IOERR
        );
        assert!(!index.in_sync);
        assert!(host.blobs.is_empty());
        host.fail_write = false;
        index.rollback(&mut host).unwrap();
        let cursor = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"discard",
            Fts5QueryOptions::default(),
        )
        .unwrap();
        assert!(cursor.posting().unwrap().is_none());
        sqlite3_fts5_index_close(index, &mut host).unwrap();
        assert!(host.blobs.is_empty() && host.statements.is_empty());
    }

    #[test]
    fn averages_preserve_signed_varints_and_only_fill_configured_columns() {
        let mut host = Host::default();
        let config = config();
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        let mut record = Fts5Buffer::default();
        for value in [i64::MAX, i64::MIN] {
            record.append_varint::<BufferOps>(value).unwrap();
        }
        index
            .set_averages(&mut host, &config, record.as_bytes())
            .unwrap();

        let (mut rows, mut counts) = (0, [123; 3]);
        index
            .get_averages(&mut host, &config, &mut rows, &mut counts)
            .unwrap();
        assert_eq!((rows, counts), (i64::MAX, [i64::MIN, 0, 123]));
        assert_eq!(
            index
                .get_averages(&mut host, &config, &mut rows, &mut counts[..1])
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn manual_merge_and_optimize_preserve_a_main_index_scan() {
        let mut host = Host::default();
        let mut config = config();
        config.prefix_indexes = vec![2];
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        for (rowid, term) in [(1, b"alpha".as_slice()), (2, b"alps"), (3, b"beta")] {
            write(&mut index, &mut host, &mut config, rowid, &[(0, 0, term)]);
            index.sync(&mut host, &mut config, UTF8).unwrap();
        }
        let count = |host: &Host| {
            Fts5Structure::decode(&host.blocks[&FTS5_STRUCTURE_ROWID])
                .unwrap()
                .1
                .segment_count()
        };
        assert_eq!(count(&host), 3);
        index.merge(&mut host, &mut config, UTF8, i32::MIN).unwrap();
        assert_eq!(count(&host), 1);
        write(&mut index, &mut host, &mut config, 4, &[(0, 0, b"zeta")]);
        index.optimize(&mut host, &mut config, UTF8).unwrap();
        assert_eq!(count(&host), 1);
        let mut scan = sqlite3_fts5_index_query(
            &mut index,
            &mut host,
            &mut config,
            UTF8,
            b"",
            Fts5QueryOptions {
                flags: FTS5INDEX_QUERY_SCAN,
                ..Default::default()
            },
        )
        .unwrap();
        for (rowid, term) in [
            (1, b"alpha".as_slice()),
            (2, b"alps"),
            (3, b"beta"),
            (4, b"zeta"),
        ] {
            assert_eq!(sqlite3_fts5_iter_term(&scan), Some(term));
            assert_eq!(scan.posting().unwrap().unwrap().rowid, rowid);
            sqlite3_fts5_iter_next_scan(&mut index, &mut host, &config, &mut scan).unwrap();
        }
        assert!(scan.posting().unwrap().is_none());
    }

    #[test]
    fn no_detail_can_attach_and_clear_retokenized_instances() {
        let mut host = Host::default();
        let mut config = config();
        config.detail = Fts5Detail::None;
        config.token_data = true;
        let mut index = sqlite3_fts5_index_open(&mut host, &config, true).unwrap();
        write(
            &mut index,
            &mut host,
            &mut config,
            1,
            &[(0, 0, b"term\0extra")],
        );
        for (token, flags) in [
            (b"ter".as_slice(), FTS5INDEX_QUERY_PREFIX),
            (b"term".as_slice(), Fts5IndexQueryFlags::default()),
        ] {
            let mut cursor = sqlite3_fts5_index_query(
                &mut index,
                &mut host,
                &mut config,
                UTF8,
                token,
                Fts5QueryOptions {
                    flags,
                    ..Default::default()
                },
            )
            .unwrap();
            sqlite3_fts5_index_iter_write_tokendata(
                &mut cursor,
                config.detail,
                b"term\0extra",
                1,
                0,
                4,
            )
            .unwrap();
            assert_eq!(
                sqlite3_fts5_iter_token(
                    &mut index,
                    &mut host,
                    &mut config,
                    UTF8,
                    &mut cursor,
                    None,
                    Fts5TokenLocation {
                        rowid: 1,
                        column: 0,
                        offset: 4,
                    },
                )
                .unwrap(),
                Some(b"term\0extra".as_slice())
            );
            sqlite3_fts5_index_iter_clear_tokendata(&mut cursor, config.detail);
            assert!(sqlite3_fts5_iter_token(
                &mut index,
                &mut host,
                &mut config,
                UTF8,
                &mut cursor,
                None,
                Fts5TokenLocation {
                    rowid: 1,
                    column: 0,
                    offset: 4,
                },
            )
            .unwrap()
            .is_none());
        }
    }

    #[test]
    fn character_prefixes_follow_fts5_byte_rules() {
        assert_eq!(
            sqlite3_fts5_index_charlen_to_bytelen("🍊é".as_bytes(), 1),
            4
        );
        assert_eq!(
            sqlite3_fts5_index_charlen_to_bytelen("🍊é".as_bytes(), 2),
            6
        );
        assert_eq!(
            sqlite3_fts5_index_charlen_to_bytelen("🍊é".as_bytes(), 3),
            0
        );
        assert_eq!(sqlite3_fts5_index_charlen_to_bytelen(b"a\xc2", 2), 0);
        assert_eq!(fts5_index_charlen(b"\x80\xc2\x80\x80"), 2);
    }
}
