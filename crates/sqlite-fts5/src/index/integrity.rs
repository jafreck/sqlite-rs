//! FTS5 index checksums, structural checks, and optional diagnostic SQL helpers.

use super::format::{
    fts5_add_pgno, fts5_get_u16, fts5_get_u32, fts5_get_u64, fts5_index_prepare_stmt,
    fts5_segment_rowid, Fts5Data, Fts5Index, Fts5Iter, Fts5Structure, Fts5StructureSegment,
    FTS5_AVERAGES_ROWID, FTS5_DATA_DLI_B, FTS5_DATA_HEIGHT_B, FTS5_DATA_ID_B, FTS5_DATA_PAGE_B,
    FTS5_MAIN_PREFIX,
};
use super::iter::{
    fts5_dlidx_iter_eof, fts5_dlidx_iter_init, fts5_dlidx_iter_next, fts5_dlidx_iter_pgno,
    fts5_dlidx_iter_prev, fts5_dlidx_iter_rowid, fts5_get_poslist_size, fts5_multi_iter_eof,
    fts5_multi_iter_new, fts5_multi_iter_next, fts5_multi_iter_rowid, fts5_multi_iter_term,
    fts5_segiter_poslist, Fts5MergeOptions,
};
use super::merge::fts5_index_return;
use crate::buffer::{fts5_buffer_append_printf, fts5_mprintf, fts5_poslist_next64, BufferOps};
use crate::spine::{Fts5Config, Fts5Detail};
use crate::types::{
    fts5_pos2column, fts5_pos2offset, Fts5Buffer, Fts5IndexQueryFlags, FTS5INDEX_QUERY_DESC,
    FTS5INDEX_QUERY_NOOUTPUT, FTS5INDEX_QUERY_NOTOKENDATA, FTS5INDEX_QUERY_PREFIX,
    FTS5INDEX_QUERY_TEST_NOIDX, FTS5_CORRUPT, FTS5_CURRENT_VERSION_SECUREDELETE,
};
use crate::varint::{fts5_get_varint, fts5_get_varint32};
use core::printf::PrintfArg::{Integer, Text};
use core::sqliteint::{
    DbError, DbResult, Encoding, FuncDef, FunctionContext, FunctionImplementation, FunctionValue,
    ResultCode, SqlHost, StatementId, StepOutcome, Value,
};
use std::ffi::c_char;
use std::sync::Arc;

const LEAF_HEADER: usize = 4;

pub fn sqlite3_fts5_index_entry_cksum(
    rowid: i64,
    column: i32,
    position: i32,
    index: i32,
    term: &[u8],
) -> u64 {
    fn add(sum: u64, value: i64) -> u64 {
        sum.wrapping_mul(9).wrapping_add(value as u64)
    }

    let mut sum = add(add(rowid as u64, i64::from(column)), i64::from(position));
    if index >= 0 {
        sum = add(sum, i64::from(FTS5_MAIN_PREFIX) + i64::from(index));
    }
    for &byte in term {
        sum = add(sum, i64::from(byte as c_char));
    }
    sum
}

fn corrupt() -> DbError {
    DbError::new(FTS5_CORRUPT, "malformed FTS5 index record")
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

fn decode_term_suffix(
    bytes: &[u8],
    offset: &mut usize,
    end: usize,
) -> DbResult<std::ops::Range<usize>> {
    let length = read_varint(bytes, offset, fts5_get_varint32)? as usize;
    let start = *offset;
    *offset = start
        .checked_add(length)
        .filter(|&next| next <= end)
        .ok_or_else(corrupt)?;
    Ok(start..*offset)
}

fn fts5_index_integrity_check_empty(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: &Fts5StructureSegment,
    first: u32,
    no_rowid: u32,
    last: u32,
) -> DbResult<()> {
    for page in first..=last {
        let rowid = fts5_segment_rowid(segment.segment_id, page);
        let leaf = index.leaf_read(host, config, rowid)?;
        if !leaf.leaf_is_termless() || (page >= no_rowid && leaf.leaf_first_rowid_off()? != 0) {
            return Err(index.corrupt_rowid(config, rowid));
        }
    }
    Ok(())
}

fn fts5_integrity_check_pgidx(leaf: &Fts5Data) -> DbResult<()> {
    let mut term = Fts5Buffer::default();
    let mut term_offset = 0usize;
    let mut footer = leaf.leaf_size();
    let bytes = leaf.padded_bytes();
    while footer < leaf.len() {
        let first = term_offset == 0;
        let delta = read_varint(bytes, &mut footer, fts5_get_varint32)? as usize;
        term_offset = term_offset
            .checked_add(delta)
            .filter(|&off| off < leaf.leaf_size())
            .ok_or_else(corrupt)?;
        let mut offset = term_offset;
        let keep = if first {
            0
        } else {
            read_varint(bytes, &mut offset, fts5_get_varint32)? as usize
        };
        let suffix = &bytes[decode_term_suffix(bytes, &mut offset, leaf.leaf_size())?];
        let old_suffix = term.as_bytes().get(keep..).ok_or_else(corrupt)?;
        if !first && suffix <= old_suffix {
            return Err(corrupt());
        }
        term.bytes.truncate(keep);
        term.append_blob::<BufferOps>(suffix)?;
    }
    Ok(())
}

fn check_split_key(leaf: &Fts5Data, key: &[u8], secure_delete: bool) -> DbResult<()> {
    if leaf.leaf_is_termless() {
        // Secure-delete leaves the leading empty %_idx entry on an empty page.
        return if key.is_empty() && secure_delete && leaf.len() == LEAF_HEADER {
            Ok(())
        } else {
            Err(corrupt())
        };
    }

    let mut offset = leaf.leaf_first_term_off()? as usize;
    if usize::from(leaf.leaf_first_rowid_off()?) >= offset || offset >= leaf.leaf_size() {
        return Err(corrupt());
    }
    let bytes = leaf.padded_bytes();
    let term = &bytes[decode_term_suffix(bytes, &mut offset, leaf.leaf_size())?];
    if term < key {
        return Err(corrupt());
    }
    fts5_integrity_check_pgidx(leaf)
}

fn fts5_test_dlidx_reverse(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: u32,
    leaf_page: u32,
) -> DbResult<()> {
    let mut sums = [13u64; 2];
    for (reverse, sum) in [false, true].into_iter().zip(&mut sums) {
        let mut iter = fts5_dlidx_iter_init(index, host, config, reverse, segment, leaf_page)?;
        while !fts5_dlidx_iter_eof(index, &iter) {
            let page = fts5_dlidx_iter_pgno(&iter);
            debug_assert!(page > leaf_page);
            *sum = sum
                .wrapping_add(fts5_dlidx_iter_rowid(&iter) as u64)
                .wrapping_add(u64::from(page) << 32);
            if reverse {
                fts5_dlidx_iter_prev(index, host, config, &mut iter)?;
            } else {
                fts5_dlidx_iter_next(index, host, config, &mut iter)?;
            }
        }
    }
    if sums[0] != sums[1] {
        return Err(corrupt());
    }
    Ok(())
}

fn check_dlidx(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: u32,
    leaf_page: u32,
    secure_delete: bool,
) -> DbResult<u32> {
    let mut iter = fts5_dlidx_iter_init(index, host, config, false, segment, leaf_page)?;
    let mut previous = leaf_page;
    let mut gap_end = 0;
    while !fts5_dlidx_iter_eof(index, &iter) {
        let page = fts5_dlidx_iter_pgno(&iter);
        gap_end = (previous + 1).max(page);
        for empty in previous + 1..page {
            let rowid = fts5_segment_rowid(segment, empty);
            let leaf = index.leaf_read(host, config, rowid)?;
            if leaf.leaf_first_rowid_off()? != 0 {
                return Err(index.corrupt_rowid(config, rowid));
            }
        }
        previous = page;
        let rowid = fts5_segment_rowid(segment, page);
        let leaf = index.leaf_read(host, config, rowid)?;
        let offset = usize::from(leaf.leaf_first_rowid_off()?);
        if offset >= leaf.leaf_size() {
            return Err(index.corrupt_rowid(config, rowid));
        }
        if !secure_delete || offset > 0 {
            let (decoded, _) = fts5_get_varint(&leaf.padded_bytes()[offset..])
                .map_err(|_| index.corrupt_rowid(config, rowid))?;
            let indexed = fts5_dlidx_iter_rowid(&iter);
            if (decoded as i64) < indexed || (!secure_delete && decoded as i64 != indexed) {
                return Err(index.corrupt_rowid(config, rowid));
            }
        }
        fts5_dlidx_iter_next(index, host, config, &mut iter)?;
    }
    Ok(gap_end)
}

fn page_column(host: &dyn SqlHost, statement: StatementId, column: usize) -> DbResult<i32> {
    // Both bitwise expressions produce either a SQL integer or NULL.
    match host.column(statement, column)? {
        Value::Integer(value) | Value::IntReal(value) => Ok(*value as i32),
        Value::Null => Ok(0),
        _ => Err(DbError::new(
            ResultCode::INTERNAL,
            "non-integer FTS5 page column",
        )),
    }
}

fn fts5_index_integrity_check_segment(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: &Fts5StructureSegment,
    check_reverse: bool,
) -> DbResult<()> {
    if segment.first_page == 0 {
        return Ok(());
    }
    let sql = fts5_mprintf(
        b"SELECT segid, term, (pgno>>1), (pgno&1) FROM %Q.'%q_idx' WHERE segid=%d ORDER BY 1, 2",
        &[
            Text(Some(&config.database)),
            Text(Some(&config.table)),
            Integer(i64::from(segment.segment_id)),
        ],
    )?;
    let statement = fts5_index_prepare_stmt(host, sql.as_ref())?;
    let secure_delete = config.settings.version == Some(FTS5_CURRENT_VERSION_SECUREDELETE);
    let mut previous_leaf = segment.first_page - 1;
    let mut previous_dlidx_leaf = segment.last_page;
    let mut key = Fts5Buffer::default();
    let mut step_error = None;
    let result = (|| {
        loop {
            match host.step(statement) {
                Ok(StepOutcome::Row) => {}
                Ok(StepOutcome::Done) => break,
                Err(error) => {
                    step_error = Some(error);
                    break;
                }
            }
            // Convert the original result cell; a SQL cast would change prepare-time
            // authorization and can change the bytes in a non-UTF-8 database.
            let blob = host.column_blob(statement, 1)?.unwrap_or(&[]);
            // Only bytes through the end of the largest leaf term can affect comparison.
            let compare_bytes = blob.len().min(usize::from(u16::MAX) + 1);
            key.set::<BufferOps>(&blob[..compare_bytes])?;
            let page = page_column(host, statement, 2)?;
            let has_dlidx = page_column(host, statement, 3)? != 0;
            if page < segment.first_page as i32 {
                continue;
            }
            let page = page as u32;
            let rowid = fts5_segment_rowid(segment.segment_id, page);
            if page > segment.last_page {
                return Err(index.corrupt_rowid(config, rowid));
            }
            let leaf = index.leaf_read(host, config, rowid)?;
            check_split_key(&leaf, key.as_bytes(), secure_delete).map_err(|error| {
                if error.code == FTS5_CORRUPT {
                    index.corrupt_rowid(config, rowid)
                } else {
                    error
                }
            })?;
            fts5_index_integrity_check_empty(
                index,
                host,
                config,
                segment,
                previous_leaf + 1,
                previous_dlidx_leaf + 1,
                page - 1,
            )?;

            previous_dlidx_leaf = if has_dlidx {
                let end =
                    check_dlidx(index, host, config, segment.segment_id, page, secure_delete)?;
                if check_reverse {
                    fts5_test_dlidx_reverse(index, host, config, segment.segment_id, page)?;
                }
                end
            } else {
                segment.last_page
            };
            previous_leaf = page;
        }
        Ok(())
    })();
    // SQLite takes the statement's execution result from finalization unless
    // an independent integrity check has already failed.
    result
        .and(host.finalize(statement))
        .and(step_error.map_or(Ok(()), Err))
}

fn checksum_positions(
    sum: &mut u64,
    rowid: i64,
    index: i32,
    term: &[u8],
    positions: &[u8],
) -> DbResult<()> {
    let (mut offset, mut position) = (0, 0);
    while !fts5_poslist_next64(positions, &mut offset, &mut position)? {
        *sum ^= sqlite3_fts5_index_entry_cksum(
            rowid,
            fts5_pos2column(position),
            fts5_pos2offset(position),
            index,
            term,
        );
    }
    Ok(())
}

/// Exact/prefix query entry point supplied by the index query module for SQLite's
/// optional SQLITE_DEBUG checks. These queries never request column or token data.
pub type Fts5IntegrityQuery = fn(
    &mut Fts5Index,
    &mut dyn SqlHost,
    &Fts5Config,
    &[u8],
    Fts5IndexQueryFlags,
) -> DbResult<Fts5Iter<'static>>;

struct TermCheck {
    query: Fts5IntegrityQuery,
    previous: Fts5Buffer,
    sum: u64,
    failed: bool,
}

fn fts5_query_cksum(
    query: Fts5IntegrityQuery,
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    term_index: i32,
    term: &[u8],
    flags: Fts5IndexQueryFlags,
) -> DbResult<u64> {
    let mut iter = query(
        index,
        host,
        config,
        term,
        flags | FTS5INDEX_QUERY_NOTOKENDATA,
    )?;
    let result = (|| {
        let mut sum = 0;
        while !fts5_multi_iter_eof(index, &iter) {
            let posting = iter.posting()?.ok_or_else(corrupt)?;
            if config.detail == Fts5Detail::None {
                sum ^= sqlite3_fts5_index_entry_cksum(posting.rowid, 0, 0, term_index, term);
            } else {
                checksum_positions(&mut sum, posting.rowid, term_index, term, posting.poslist)?;
            }
            fts5_multi_iter_next(index, host, config, &mut iter, None)?;
        }
        Ok(sum)
    })();
    drop(iter);
    let close = index.close_reader(host);
    result.and_then(|sum| close.map(|()| sum))
}

fn fts5_test_utf8(mut term: &[u8]) -> bool {
    // SQLite's debug check validates byte shapes, not Unicode scalar values.
    while let Some(&head) = term.first() {
        let width = match head {
            0x00..=0x7f => 1,
            0xc0..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xf7 => 4,
            _ => return false,
        };
        let Some(tail) = term.get(1..width) else {
            return false;
        };
        if tail.iter().any(|byte| byte & 0xc0 != 0x80) {
            return false;
        }
        term = &term[width..];
    }
    true
}

fn fts5_test_term(
    check: &mut TermCheck,
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    next: &[u8],
    expected: u64,
) -> DbResult<()> {
    let Some((&prefix, term)) = check.previous.as_bytes().split_first() else {
        return check.previous.set::<BufferOps>(next);
    };
    if check.failed
        || check.previous.as_bytes() == next
        || index.hash.as_ref().is_some_and(|hash| !hash.is_empty())
    {
        return Ok(());
    }

    let term_index = i32::from(prefix) - i32::from(FTS5_MAIN_PREFIX);
    let flags = if term_index == 0 {
        Fts5IndexQueryFlags::default()
    } else {
        FTS5INDEX_QUERY_PREFIX
    };
    let check_no_index = term_index > 0 && index.pending_bytes == 0 && fts5_test_utf8(term);
    let mut checksum =
        |flags| fts5_query_cksum(check.query, index, host, config, term_index, term, flags);
    let forward = checksum(flags)?;
    if forward != checksum(flags | FTS5INDEX_QUERY_DESC)? {
        return Err(corrupt());
    }
    if check_no_index {
        let flags = flags | FTS5INDEX_QUERY_TEST_NOIDX;
        if forward != checksum(flags)? || forward != checksum(flags | FTS5INDEX_QUERY_DESC)? {
            return Err(corrupt());
        }
    }
    check.previous.set::<BufferOps>(next)?;
    check.sum ^= forward;
    check.failed = check.sum != expected;
    Ok(())
}

fn checksum_mismatch(config: &Fts5Config) -> DbError {
    let mut message = Fts5Buffer::default();
    match fts5_buffer_append_printf(
        &mut message,
        b"fts5: checksum mismatch for table \"%s\"",
        &[Text(Some(&config.table))],
    ) {
        Ok(()) => DbError::from_bytes(FTS5_CORRUPT, message.bytes),
        // Building the auxiliary message must not replace the corruption code.
        Err(_) => DbError::new(FTS5_CORRUPT, "fts5: checksum mismatch"),
    }
}

fn integrity_check(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    expected: Option<u64>,
    mut debug: Option<TermCheck>,
) -> DbResult<()> {
    let structure = index.read_structure(host, config, encoding)?;
    for segment in structure.levels.iter().flat_map(|level| &level.segments) {
        fts5_index_integrity_check_segment(index, host, config, segment, debug.is_some())?;
    }
    let mut iter: Fts5Iter<'_> = fts5_multi_iter_new(
        index,
        host,
        config,
        &structure,
        Fts5MergeOptions {
            flags: FTS5INDEX_QUERY_NOOUTPUT,
            ..Fts5MergeOptions::default()
        },
    )?;
    let mut positions = Fts5Buffer::default();
    let mut sum = 0;
    while !fts5_multi_iter_eof(index, &iter) {
        let rowid = fts5_multi_iter_rowid(&iter);
        let term = fts5_multi_iter_term(&iter);
        if let Some(debug) = &mut debug {
            fts5_test_term(debug, index, host, config, term, sum)?;
        }
        let winner = usize::from(iter.first[1].first);
        if config.detail == Fts5Detail::None {
            if iter.segments[winner].poslist_size != 0 {
                sum ^= sqlite3_fts5_index_entry_cksum(rowid, 0, 0, -1, term);
            }
        } else {
            positions.zero::<BufferOps>();
            fts5_segiter_poslist(
                index,
                host,
                config,
                &mut iter.segments[winner],
                None,
                &mut positions,
            )?;
            positions.append_blob::<BufferOps>(&[0; 4])?;
            checksum_positions(
                &mut sum,
                rowid,
                -1,
                fts5_multi_iter_term(&iter),
                positions.as_bytes(),
            )?;
        }
        fts5_multi_iter_next(index, host, config, &mut iter, None)?;
    }
    if let Some(debug) = &mut debug {
        fts5_test_term(debug, index, host, config, &[], sum)?;
    }
    if expected.is_some_and(|expected| expected != sum) {
        let error = checksum_mismatch(config);
        index.diagnostic = Some(error.clone());
        return Err(error);
    }
    if debug.is_some_and(|debug| debug.failed) {
        return Err(corrupt());
    }
    Ok(())
}

pub fn sqlite3_fts5_index_integrity_check(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    expected: Option<u64>,
) -> DbResult<()> {
    let result = integrity_check(index, host, config, encoding, expected, None);
    result.and(fts5_index_return(index))
}

pub fn fts5_index_integrity_check_debug(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    expected: Option<u64>,
    query: Fts5IntegrityQuery,
) -> DbResult<()> {
    let check = TermCheck {
        query,
        previous: Fts5Buffer::default(),
        sum: 0,
        failed: false,
    };
    let result = integrity_check(index, host, config, encoding, expected, Some(check));
    result.and(fts5_index_return(index))
}

pub fn sqlite3_fts5_index_reset(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
) -> DbResult<()> {
    let version = index.data_version(host, config);
    // SQLite treats a version read that fails or is skipped as version zero.
    if version.as_ref().copied().unwrap_or(0) != index.structure_version {
        index.invalidate_structure();
    }
    fts5_index_return(index).and(version.map(|_| ()))
}

fn decode_averages(data: &Fts5Data, output: &mut Fts5Buffer) -> DbResult<()> {
    let mut offset = 0;
    let mut separator: &[u8] = b"";
    while offset < data.len() {
        let value = read_varint(data.padded_bytes(), &mut offset, fts5_get_varint)?;
        fts5_buffer_append_printf(
            output,
            b"%s%d",
            &[Text(Some(separator)), Integer(i64::from(value as i32))],
        )?;
        separator = b" ";
    }
    Ok(())
}

fn decode_structure(bytes: &[u8], output: &mut Fts5Buffer) -> DbResult<()> {
    let (_, structure) = Fts5Structure::decode(bytes)?;
    for (number, level) in structure.levels.iter().enumerate() {
        fts5_buffer_append_printf(
            output,
            b" {lvl=%d nMerge=%d nSeg=%d",
            &[
                Integer(number as i64),
                Integer(level.merging as i64),
                Integer(level.segments.len() as i64),
            ],
        )?;
        for segment in &level.segments {
            fts5_buffer_append_printf(
                output,
                b" {id=%d leaves=%d..%d",
                &[
                    Integer(i64::from(segment.segment_id)),
                    Integer(i64::from(segment.first_page)),
                    Integer(i64::from(segment.last_page)),
                ],
            )?;
            let first_origin = segment.first_origin as i64;
            if first_origin > 0 {
                fts5_buffer_append_printf(
                    output,
                    b" origin=%lld..%lld",
                    &[Integer(first_origin), Integer(segment.last_origin as i64)],
                )?;
            }
            output.append_blob::<BufferOps>(b"}")?;
        }
        output.append_blob::<BufferOps>(b"}")?;
    }
    Ok(())
}

fn decode_dlidx(data: &Fts5Data, output: &mut Fts5Buffer) -> DbResult<()> {
    let bytes = data.padded_bytes();
    let mut offset = 1;
    let mut page = read_varint(bytes, &mut offset, fts5_get_varint32)? as i32;
    let mut rowid = read_varint(bytes, &mut offset, fts5_get_varint)? as i64;
    loop {
        fts5_buffer_append_printf(
            output,
            b" %d(%lld)",
            &[Integer(i64::from(page)), Integer(rowid)],
        )?;
        let tail = data.as_bytes().get(offset..).unwrap_or(&[]);
        let Some(zeros) = tail.iter().position(|&byte| byte != 0) else {
            return Ok(());
        };
        offset += zeros;
        page = fts5_add_pgno(page, (zeros + 1) as i32);
        rowid = rowid.wrapping_add(read_varint(bytes, &mut offset, fts5_get_varint)? as i64);
    }
}

fn decode_tombstone(data: &Fts5Data, output: &mut Fts5Buffer) -> DbResult<()> {
    let bytes = data.padded_bytes();
    let key_size = if bytes[0] == 4 { 4 } else { 8 };
    let entries = fts5_get_u32(&bytes[4..])? as i32;
    fts5_buffer_append_printf(output, b" nElem=%d", &[Integer(i64::from(entries))])?;
    if bytes[1] != 0 {
        output.append_blob::<BufferOps>(b" 0")?;
    }
    for slot in data
        .as_bytes()
        .get(8..)
        .unwrap_or(&[])
        .chunks_exact(key_size)
    {
        let key = if key_size == 4 {
            u64::from(fts5_get_u32(slot)?)
        } else {
            fts5_get_u64(slot)?
        };
        if key != 0 {
            fts5_buffer_append_printf(output, b" %lld", &[Integer(key as i64)])?;
        }
    }
    Ok(())
}

fn decode_poslist(
    bytes: &[u8],
    offset: &mut usize,
    end: usize,
    output: &mut Fts5Buffer,
) -> DbResult<()> {
    while *offset < end {
        let value = read_varint(bytes, offset, fts5_get_varint32)?;
        fts5_buffer_append_printf(output, b" %d", &[Integer(i64::from(value))])?;
    }
    Ok(())
}

fn decode_doclist(
    bytes: &[u8],
    mut offset: usize,
    end: usize,
    detail_none: bool,
    output: &mut Fts5Buffer,
) -> DbResult<()> {
    let mut rowid = 0i64;
    while offset < end {
        rowid = rowid.wrapping_add(read_varint(bytes, &mut offset, fts5_get_varint)? as i64);
        if detail_none {
            let mut marker: &[u8] = b"";
            if offset < end && bytes[offset] == 0 {
                marker = b"*";
                offset += 1;
                if offset < end && bytes[offset] == 0 {
                    marker = b"+";
                    offset += 1;
                }
            }
            fts5_buffer_append_printf(output, b" %lld%s", &[Integer(rowid), Text(Some(marker))])?;
        } else {
            fts5_buffer_append_printf(output, b" id=%lld", &[Integer(rowid)])?;
            if offset < end {
                let (size, deleted, width) = fts5_get_poslist_size(&bytes[offset..])?;
                offset += usize::from(width);
                fts5_buffer_append_printf(
                    output,
                    b" nPos=%d%s",
                    &[
                        Integer(size as i64),
                        Text(Some(if deleted { b"*" } else { b"" })),
                    ],
                )?;
                let positions_end = end.min(offset + size);
                decode_poslist(bytes, &mut offset, positions_end, output)?;
            }
        }
    }
    Ok(())
}

fn decode_leaf(data: &Fts5Data, detail_none: bool, output: &mut Fts5Buffer) -> DbResult<()> {
    if data.len() < LEAF_HEADER && !detail_none {
        return output.set::<BufferOps>(b"corrupt");
    }
    let bytes = data.padded_bytes();
    let leaf_end = usize::from(fts5_get_u16(&bytes[2..])?);
    if leaf_end > data.len() {
        return Err(corrupt());
    }
    let mut footer = leaf_end;
    let mut indexed_term = footer < data.len();
    let mut term_offset = if indexed_term {
        read_varint(bytes, &mut footer, fts5_get_varint32)? as usize
    } else {
        leaf_end
    };
    if term_offset > data.len() {
        return Err(corrupt());
    }
    let doclist_end = if term_offset == 0 && !detail_none {
        leaf_end
    } else {
        term_offset
    };
    let mut offset = LEAF_HEADER;
    if !detail_none {
        let rowid_offset = usize::from(fts5_get_u16(bytes)?);
        let tail_end = if rowid_offset == 0 {
            doclist_end
        } else {
            rowid_offset
        };
        if tail_end > data.len() {
            return Err(corrupt());
        }
        decode_poslist(bytes, &mut offset, tail_end, output)?;
        offset = tail_end;
    }
    decode_doclist(bytes, offset, doclist_end, detail_none, output)?;

    let mut term = Fts5Buffer::default();
    let mut first = true;
    // The full decoder walks every footer entry, even one pointing to the leaf end.
    while indexed_term && (!detail_none || term_offset < leaf_end) {
        indexed_term = footer < data.len();
        let end = if indexed_term {
            let delta = read_varint(bytes, &mut footer, fts5_get_varint32)? as usize;
            term_offset
                .checked_add(delta)
                .filter(|&off| off <= leaf_end)
                .ok_or_else(corrupt)?
        } else {
            leaf_end
        };
        let mut offset = term_offset;
        let keep = if first {
            0
        } else {
            read_varint(bytes, &mut offset, fts5_get_varint32)? as usize
        };
        if keep > term.bytes.len() {
            return Err(corrupt());
        }
        term.bytes.truncate(keep);
        term.append_blob::<BufferOps>(&bytes[decode_term_suffix(bytes, &mut offset, data.len())?])?;
        output.append_blob::<BufferOps>(b" term=")?;
        for chunk in term.as_bytes().split_inclusive(|&byte| byte == 0) {
            if let Some(nonzero) = chunk.strip_suffix(&[0]) {
                output.append_blob::<BufferOps>(nonzero)?;
                output.append_blob::<BufferOps>(b"\\0")?;
            } else {
                output.append_blob::<BufferOps>(chunk)?;
            }
        }
        decode_doclist(bytes, offset, end, detail_none, output)?;
        term_offset = end;
        first = false;
    }
    Ok(())
}

/// Format a `%_data` row using the same byte-oriented output as `fts5_decode()`.
pub fn fts5_decode(rowid: i64, blob: &[u8], detail_none: bool) -> DbResult<Vec<u8>> {
    let data = Fts5Data::from_bytes(blob)?;
    let mut output = Fts5Buffer::default();
    let height = (rowid >> FTS5_DATA_PAGE_B) & ((1 << FTS5_DATA_HEIGHT_B) - 1);
    let dlidx_shift = FTS5_DATA_PAGE_B + FTS5_DATA_HEIGHT_B;
    let segment_shift = dlidx_shift + FTS5_DATA_DLI_B;
    let segment = (rowid >> segment_shift) & ((1 << FTS5_DATA_ID_B) - 1);
    let dlidx = rowid & (1 << dlidx_shift) != 0;
    let tombstone = rowid & (1 << (segment_shift + FTS5_DATA_ID_B)) != 0;
    if segment == 0 {
        if rowid == FTS5_AVERAGES_ROWID {
            output.append_blob::<BufferOps>(b"{averages} ")?;
        } else {
            output.append_blob::<BufferOps>(b"{structure}")?;
        }
    } else {
        let page = rowid & ((1 << FTS5_DATA_PAGE_B) - 1);
        fts5_buffer_append_printf(
            &mut output,
            b"{%s%ssegid=%d h=%d pgno=%d}",
            &[
                Text(Some(if dlidx { b"dlidx " } else { b"" })),
                Text(Some(if tombstone { b"tombstone " } else { b"" })),
                Integer(segment),
                Integer(height),
                Integer(page),
            ],
        )?;
    }
    if dlidx {
        decode_dlidx(&data, &mut output)?;
    } else if tombstone {
        decode_tombstone(&data, &mut output)?;
    } else if segment == 0 {
        if rowid == FTS5_AVERAGES_ROWID {
            decode_averages(&data, &mut output)?;
        } else {
            decode_structure(data.as_bytes(), &mut output)?;
        }
    } else {
        decode_leaf(&data, detail_none, &mut output)?;
    }
    Ok(output.bytes)
}

fn decode_function(args: &[FunctionValue<'_>], detail_none: bool) -> DbResult<Value> {
    let [rowid, data] = args else {
        return Err(DbError::new(
            ResultCode::ERROR,
            "fts5_decode requires two arguments",
        ));
    };
    let mut cell = data.copy_cell()?;
    cell.value_bytes(Encoding::Utf8)?;
    let bytes = cell.value_blob()?.unwrap_or(&[]);
    let bytes = fts5_decode(rowid.int_value(), bytes, detail_none)?;
    Ok(Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    })
}

fn rowid_function(args: &[FunctionValue<'_>]) -> DbResult<Value> {
    let Some((subject, tail)) = args.split_first() else {
        return Err(DbError::new(
            ResultCode::ERROR,
            "should be: fts5_rowid(subject, ....)",
        ));
    };
    let mut subject = subject.copy_cell()?;
    let subject_name = subject
        .value_text(Encoding::Utf8)?
        .and_then(|text| text.split(|&byte| byte == 0).next());
    if !subject_name.is_some_and(|name| name.eq_ignore_ascii_case(b"segment")) {
        return Err(DbError::new(
            ResultCode::ERROR,
            "first arg to fts5_rowid() must be 'segment'",
        ));
    }
    let [segment, page] = tail else {
        return Err(DbError::new(
            ResultCode::ERROR,
            "should be: fts5_rowid('segment', segid, pgno))",
        ));
    };
    let shift = FTS5_DATA_PAGE_B + FTS5_DATA_HEIGHT_B + FTS5_DATA_DLI_B;
    let rowid = i64::from(segment.int_value() as i32) << shift;
    Ok(Value::Integer(
        rowid.wrapping_add(i64::from(page.int_value() as i32)),
    ))
}

/// Eponymous, read-only `fts5_structure` module for test/debug SQL profiles.
pub struct Fts5StructureModule;

impl Fts5StructureModule {
    pub const SCHEMA: &'static [u8] =
        b"CREATE TABLE xyz(level, segment, merge, segid, leaf1, leaf2, \
        loc1, loc2, npgtombstone, nentrytombstone, nentry, struct HIDDEN);";
    pub const ESTIMATED_COST: f64 = 100.0;
    pub const ESTIMATED_ROWS: i64 = 100;

    /// Select the first usable equality constraint on the hidden structure column.
    /// The caller assigns it argument 1 and marks it as consumed (`omit`).
    pub fn best_index(
        equality_constraints: impl IntoIterator<Item = (usize, usize)>,
    ) -> DbResult<usize> {
        equality_constraints
            .into_iter()
            .find_map(|(constraint, column)| (column == 11).then_some(constraint))
            .ok_or_else(|| DbError::new(ResultCode::CONSTRAINT, "fts5_structure requires struct=?"))
    }
}

#[derive(Default)]
pub struct Fts5StructureCursor {
    structure: Option<Fts5Structure>,
    level: usize,
    segment: usize,
    rowid: i64,
}

impl Fts5StructureCursor {
    pub fn filter(&mut self, structure: &[u8]) -> DbResult<()> {
        *self = Self::default();
        self.structure = Some(Fts5Structure::decode(structure)?.1);
        self.rowid = 1;
        self.skip_empty_levels();
        Ok(())
    }

    fn skip_empty_levels(&mut self) {
        if let Some(structure) = &self.structure {
            while let Some(level) = structure.levels.get(self.level) {
                if self.segment < level.segments.len() {
                    return;
                }
                self.segment = 0;
                self.level += 1;
            }
        }
        self.structure = None;
    }

    pub fn advance(&mut self) {
        if self.structure.is_some() {
            self.segment += 1;
            self.rowid += 1;
            self.skip_empty_levels();
        }
    }

    pub fn eof(&self) -> bool {
        self.structure.is_none()
    }

    pub fn rowid(&self) -> i64 {
        self.rowid
    }

    pub fn column(&self, column: usize) -> Value {
        let Some(structure) = &self.structure else {
            return Value::Null;
        };
        let level = &structure.levels[self.level];
        let segment = &level.segments[self.segment];
        Value::Integer(match column {
            0 => self.level as i64,
            1 => self.segment as i64,
            2 => i64::from(self.segment < level.merging),
            3 => i64::from(segment.segment_id),
            4 => i64::from(segment.first_page),
            5 => i64::from(segment.last_page),
            6 => segment.first_origin as i64,
            7 => segment.last_origin as i64,
            8 => i64::from(segment.tombstone_pages),
            9 => segment.tombstone_entries as i64,
            10 => segment.entries as i64,
            _ => return Value::Null,
        })
    }
}

pub trait Fts5IndexDiagnosticRegistry {
    fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()>;
    fn register_structure(&mut self, module: Fts5StructureModule) -> DbResult<()>;
}

/// No diagnostic SQL names are registered by the default (non-test) profile.
pub fn sqlite3_fts5_index_init(
    registry: Option<&mut dyn Fts5IndexDiagnosticRegistry>,
) -> DbResult<()> {
    let Some(registry) = registry else {
        return Ok(());
    };
    type Scalar = fn(&[FunctionValue<'_>]) -> DbResult<Value>;
    let functions: [(&[u8], i16, Scalar); 3] = [
        (b"fts5_decode", 2, |args| decode_function(args, false)),
        (b"fts5_decode_none", 2, |args| decode_function(args, true)),
        (b"fts5_rowid", -1, rowid_function),
    ];
    for (name, arity, function) in functions {
        registry.register_scalar(FuncDef {
            name: Arc::from(name),
            arity,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new(
                move |context: &mut dyn FunctionContext, args| match function(args) {
                    Ok(value) => context.set_result(value),
                    Err(error) if error.code == ResultCode::NOMEM => context.set_error_nomem(),
                    Err(error) => context.set_error(error),
                },
            )),
            destructor: None,
        })?;
    }
    registry.register_structure(Fts5StructureModule)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::format::{fts5_dlidx_rowid, Fts5StructureLevel, FTS5_STRUCTURE_ROWID};
    use crate::types::FTS5_CURRENT_VERSION;
    use core::sqliteint::{BlobId, BlobMode, PrepareFlags, VariableNumber};
    use core::vdbemem::{Mem, ValueSettings};
    use std::collections::BTreeMap;

    const LEAF: &[u8] = &[0, 0, 0, 10, 2, b'0', b'a', 1, 2, 2, 4];
    const VERSION: StatementId = StatementId(1);
    const SEGMENT: StatementId = StatementId(2);
    const BLOB: BlobId = BlobId(1);

    struct Host {
        records: BTreeMap<i64, Vec<u8>>,
        blob: Option<i64>,
        column_limit: usize,
        permit_term_reads: usize,
        term_reads: usize,
        key: Mem<'static>,
        key_reads: usize,
        key_error: Option<DbError>,
        leaf_page: Value,
        has_dlidx: Value,
        version: Value,
        version_error: Option<DbError>,
        segment_active: bool,
        segment_at_row: bool,
        segment_step_error: Option<DbError>,
        segment_finalize_error: Option<DbError>,
        finalized: usize,
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            assert_eq!(
                flags,
                PrepareFlags::PERSISTENT
                    .union(PrepareFlags::NO_VTAB)
                    .union(PrepareFlags::FROM_DDL),
            );
            if sql == b"PRAGMA 'main'.data_version" {
                return Ok(Some(VERSION));
            }
            let sql = std::str::from_utf8(sql).unwrap();
            let (select, _) = sql.split_once(" FROM ").expect("segment check SELECT");
            if select.split(',').count() > self.column_limit {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "too many columns in result set",
                ));
            }
            self.term_reads += select
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .filter(|&word| word == "term")
                .count();
            if self.term_reads > self.permit_term_reads {
                return Err(DbError::new(
                    ResultCode::AUTH,
                    "denied repeat read of docs_idx.term",
                ));
            }
            assert_eq!(
                sql,
                "SELECT segid, term, (pgno>>1), (pgno&1) FROM 'main'.'docs_idx' \
                WHERE segid=1 ORDER BY 1, 2",
            );
            assert!(!self.segment_active);
            self.segment_active = true;
            Ok(Some(SEGMENT))
        }

        fn bind(&mut self, _: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
            panic!("integrity check must not bind parameters")
        }

        fn step(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
            if statement == VERSION {
                return self.version_error.clone().map_or(Ok(StepOutcome::Row), Err);
            }
            assert_eq!(statement, SEGMENT);
            assert!(self.segment_active);
            if let Some(error) = &self.segment_step_error {
                return Err(error.clone());
            }
            if self.segment_at_row {
                self.segment_at_row = false;
                Ok(StepOutcome::Done)
            } else {
                self.segment_at_row = true;
                Ok(StepOutcome::Row)
            }
        }

        fn column(&self, statement: StatementId, column: usize) -> DbResult<&Value> {
            match (statement, column) {
                (VERSION, 0) => Ok(&self.version),
                (SEGMENT, 2) if self.segment_at_row => Ok(&self.leaf_page),
                (SEGMENT, 3) if self.segment_at_row => Ok(&self.has_dlidx),
                _ => panic!("unexpected column {column} of {statement:?}"),
            }
        }

        fn column_blob(
            &mut self,
            statement: StatementId,
            column: usize,
        ) -> DbResult<Option<&[u8]>> {
            assert_eq!((statement, column), (SEGMENT, 1));
            assert!(self.segment_at_row);
            self.key_reads += 1;
            if let Some(error) = &self.key_error {
                return Err(error.clone());
            }
            self.key.value_blob()
        }

        fn reset(&mut self, statement: StatementId) -> DbResult<()> {
            assert_eq!(statement, VERSION);
            Ok(())
        }

        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            panic!("integrity check must not clear bindings")
        }

        fn finalize(&mut self, statement: StatementId) -> DbResult<()> {
            assert_eq!(statement, SEGMENT);
            assert!(self.segment_active);
            self.segment_active = false;
            self.segment_at_row = false;
            self.finalized += 1;
            self.segment_finalize_error.clone().map_or(Ok(()), Err)
        }

        fn changes(&self) -> i64 {
            0
        }

        fn last_insert_rowid(&self) -> i64 {
            0
        }

        fn set_last_insert_rowid(&mut self, _: i64) {
            panic!("integrity check must not change last_insert_rowid")
        }

        fn blob_open(
            &mut self,
            database: &[u8],
            table: &[u8],
            column: &[u8],
            rowid: i64,
            mode: BlobMode,
        ) -> DbResult<BlobId> {
            assert_eq!(database, b"main");
            assert_eq!(table, b"docs_data");
            assert_eq!(column, b"block");
            assert_eq!(mode, BlobMode::ReadOnly);
            self.blob_reopen(BLOB, rowid)?;
            Ok(BLOB)
        }

        fn blob_reopen(&mut self, blob: BlobId, rowid: i64) -> DbResult<()> {
            assert_eq!(blob, BLOB);
            if !self.records.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "no such row"));
            }
            self.blob = Some(rowid);
            Ok(())
        }

        fn blob_size(&self, blob: BlobId) -> DbResult<usize> {
            assert_eq!(blob, BLOB);
            Ok(self.records[&self.blob.unwrap()].len())
        }

        fn blob_read(&mut self, blob: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
            assert_eq!(blob, BLOB);
            output
                .copy_from_slice(&self.records[&self.blob.unwrap()][offset..offset + output.len()]);
            Ok(())
        }

        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            panic!("integrity check must not write")
        }

        fn blob_close(&mut self, blob: BlobId) -> DbResult<()> {
            assert_eq!(blob, BLOB);
            self.blob = None;
            Ok(())
        }
    }

    fn fixture(key: Value) -> (Host, Fts5Index, Fts5Config, Fts5StructureSegment) {
        let segment = Fts5StructureSegment {
            segment_id: 1,
            first_page: 1,
            last_page: 1,
            ..Fts5StructureSegment::default()
        };
        let structure = Fts5Structure {
            levels: vec![Fts5StructureLevel {
                merging: 0,
                segments: vec![segment],
            }],
            ..Fts5Structure::default()
        };
        let mut config = Fts5Config::new(b"main".to_vec(), b"docs".to_vec());
        config.settings.version = Some(FTS5_CURRENT_VERSION);
        config.settings.cookie = 0;
        config.settings.page_size = Some(4050);
        let index = Fts5Index::new(&config).unwrap();
        let host = Host {
            records: BTreeMap::from([
                (FTS5_STRUCTURE_ROWID, structure.encode(0).unwrap()),
                (fts5_segment_rowid(1, 1), LEAF.to_vec()),
            ]),
            blob: None,
            column_limit: 4,
            permit_term_reads: 1,
            term_reads: 0,
            key: Mem::from_value(key, ValueSettings::default()),
            key_reads: 0,
            key_error: None,
            leaf_page: Value::Integer(1),
            has_dlidx: Value::Integer(0),
            version: Value::Integer(17),
            version_error: None,
            segment_active: false,
            segment_at_row: false,
            segment_step_error: None,
            segment_finalize_error: None,
            finalized: 0,
        };
        (host, index, config, segment)
    }

    #[test]
    fn integrity_uses_four_columns_and_authorizes_term_once() {
        for (columns, term_reads) in [(4, usize::MAX), (usize::MAX, 1)] {
            // UTF-16BE bytes sort before "0a", whereas UTF-8 "a" sorts after it.
            let (mut host, mut index, mut config, _) = fixture(Value::Text {
                bytes: vec![0, b'a'],
                encoding: Encoding::Utf16Be,
            });
            host.column_limit = columns;
            host.permit_term_reads = term_reads;
            sqlite3_fts5_index_integrity_check(
                &mut index,
                &mut host,
                &mut config,
                Encoding::Utf16Be,
                Some(7090),
            )
            .unwrap();
            assert_eq!((host.term_reads, host.key_reads, host.finalized), (1, 1, 1));
        }
    }

    #[test]
    fn integrity_preserves_conversion_failures_and_finalizes() {
        let (mut host, mut index, mut config, _) = fixture(Value::Integer(0));
        let conversion = DbError::new(ResultCode::NOMEM, "split-key conversion exhausted memory");
        host.key_error = Some(conversion.clone());
        assert_eq!(
            sqlite3_fts5_index_integrity_check(
                &mut index,
                &mut host,
                &mut config,
                Encoding::Utf8,
                None
            ),
            Err(conversion),
        );
        assert_eq!((host.key_reads, host.finalized), (1, 1));
        assert!(index.error.is_none());
    }

    #[test]
    fn integrity_uses_the_finalized_statement_error_on_step_failure() {
        let (mut host, mut index, config, segment) = fixture(Value::Null);
        host.segment_step_error = Some(DbError::new(ResultCode::ERROR, "step failed"));
        let finalized = DbError::new(
            ResultCode(ResultCode::IOERR.0 | (1 << 8)),
            "segment read failed",
        );
        host.segment_finalize_error = Some(finalized.clone());
        assert_eq!(
            fts5_index_integrity_check_segment(&mut index, &mut host, &config, &segment, false),
            Err(finalized),
        );
        assert_eq!((host.key_reads, host.finalized), (0, 1));
    }

    #[test]
    fn integrity_reports_split_key_and_checksum_corruption_separately() {
        let (mut host, mut index, mut config, _) = fixture(Value::Blob(b"0b".to_vec()));
        let error = sqlite3_fts5_index_integrity_check(
            &mut index,
            &mut host,
            &mut config,
            Encoding::Utf8,
            None,
        )
        .unwrap_err();
        assert_eq!(error.code, FTS5_CORRUPT);
        assert_eq!(
            error.message_bytes(),
            b"fts5: corruption found reading blob 137438953473 from table \"docs\""
        );
        assert_eq!(host.finalized, 1);
        assert!(index.error.is_none());

        let (mut host, mut index, mut config, _) = fixture(Value::Blob(Vec::new()));
        let error = sqlite3_fts5_index_integrity_check(
            &mut index,
            &mut host,
            &mut config,
            Encoding::Utf8,
            Some(0),
        )
        .unwrap_err();
        assert_eq!(error.code, FTS5_CORRUPT);
        assert_eq!(
            error.message_bytes(),
            b"fts5: checksum mismatch for table \"docs\""
        );
    }

    #[test]
    fn leaf_footer_checks_order_and_allows_the_secure_delete_empty_leaf() {
        let mut leaf = Fts5Data::from_bytes(&[0, 0, 0, 9, 1, b'a', 0, 1, b'b', 4, 2]).unwrap();
        leaf.init_leaf().unwrap();
        assert_eq!(check_split_key(&leaf, b"a", false), Ok(()));
        let mut descending =
            Fts5Data::from_bytes(&[0, 0, 0, 9, 1, b'b', 0, 1, b'a', 4, 2]).unwrap();
        descending.init_leaf().unwrap();
        assert_eq!(
            check_split_key(&descending, b"", false).unwrap_err().code,
            FTS5_CORRUPT
        );

        let mut empty = Fts5Data::from_bytes(&[0, 0, 0, 4]).unwrap();
        empty.init_leaf().unwrap();
        assert_eq!(check_split_key(&empty, b"", true), Ok(()));
        assert_eq!(
            check_split_key(&empty, b"", false).unwrap_err().code,
            FTS5_CORRUPT
        );
        assert_eq!(
            check_split_key(&empty, b"a", true).unwrap_err().code,
            FTS5_CORRUPT
        );
    }

    #[test]
    fn empty_leaf_range_checks_terms_and_the_rowid_cutoff() {
        let (mut host, mut index, config, mut segment) = fixture(Value::Null);
        segment.last_page = 3;
        host.records
            .insert(fts5_segment_rowid(1, 2), vec![0, 4, 0, 5, 12]);
        host.records
            .insert(fts5_segment_rowid(1, 3), vec![0, 0, 0, 4]);
        assert_eq!(
            fts5_index_integrity_check_empty(&mut index, &mut host, &config, &segment, 2, 3, 3),
            Ok(())
        );
        assert_eq!(
            fts5_index_integrity_check_empty(&mut index, &mut host, &config, &segment, 2, 2, 3)
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
        assert!(fts5_index_return(&mut index).is_err());
        assert_eq!(
            fts5_index_integrity_check_empty(&mut index, &mut host, &config, &segment, 1, 3, 3)
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
    }

    #[test]
    fn detail_none_checksum_omits_delete_markers_but_keeps_live_replacements() {
        let (mut host, mut index, mut config, _) = fixture(Value::Null);
        config.detail = Fts5Detail::None;
        host.records.insert(
            fts5_segment_rowid(1, 1),
            vec![0, 0, 0, 13, 2, b'0', b'a', 1, 0, 1, 1, 0, 0, 4],
        );
        assert_eq!(
            sqlite3_fts5_index_integrity_check(
                &mut index,
                &mut host,
                &mut config,
                Encoding::Utf8,
                Some(13_651 ^ 20_212),
            ),
            Ok(())
        );
    }

    #[test]
    fn doclist_index_allows_a_later_first_rowid_only_after_secure_delete() {
        for secure_delete in [false, true] {
            let (mut host, mut index, mut config, mut segment) = fixture(Value::Null);
            if secure_delete {
                config.settings.version = Some(FTS5_CURRENT_VERSION_SECUREDELETE);
            }
            host.has_dlidx = Value::Integer(1);
            host.records
                .insert(fts5_dlidx_rowid(1, 0, 1), vec![0, 2, 11]);
            host.records
                .insert(fts5_segment_rowid(1, 2), vec![0, 4, 0, 5, 12]);
            segment.last_page = 2;
            let result =
                fts5_index_integrity_check_segment(&mut index, &mut host, &config, &segment, true);
            if secure_delete {
                assert_eq!(result, Ok(()));
            } else {
                assert_eq!(result.unwrap_err().code, FTS5_CORRUPT);
            }
            assert_eq!(host.finalized, 1);
        }
    }

    #[test]
    fn reset_keeps_only_the_current_structure_and_consumes_errors() {
        let (mut host, mut index, mut config, _) = fixture(Value::Null);
        let structure = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        sqlite3_fts5_index_reset(&mut index, &mut host, &config).unwrap();
        assert!(index.structure_test(&structure).is_ok());
        host.version = Value::Integer(18);
        sqlite3_fts5_index_reset(&mut index, &mut host, &config).unwrap();
        assert!(index.structure_ref().is_none());
        index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();

        let error = DbError::new(ResultCode::BUSY, "data_version busy");
        host.version_error = Some(error.clone());
        assert_eq!(
            sqlite3_fts5_index_reset(&mut index, &mut host, &config),
            Err(error)
        );
        assert!(index.structure_ref().is_none() && index.error.is_none());
    }

    #[test]
    fn checksum_uses_wrapping_c_arithmetic_and_an_optional_prefix() {
        let expected = if c_char::MIN == 0 {
            -5874_i64
        } else {
            -6130_i64
        };
        assert_eq!(
            sqlite3_fts5_index_entry_cksum(-1, 0, 0, 0, &[0xff]),
            expected as u64
        );
        assert_eq!(sqlite3_fts5_index_entry_cksum(1, 0, 0, -1, b"0a"), 7090);
        assert_eq!(sqlite3_fts5_index_entry_cksum(1, 0, 0, 0, b"a"), 7090);
    }

    #[test]
    fn rowid_diagnostic_checks_subject_and_arity() {
        let subject = |bytes: &[u8]| {
            Mem::from_value(
                Value::Text {
                    bytes: bytes.to_vec(),
                    encoding: Encoding::Utf8,
                },
                ValueSettings::default(),
            )
        };
        let segment = subject(b"SeGmEnT");
        let other = subject(b"structure");
        let null = Mem::from_value(Value::Null, ValueSettings::default());
        let id = Mem::from_value(Value::Integer(1), ValueSettings::default());
        let page = Mem::from_value(Value::Integer(5), ValueSettings::default());
        assert_eq!(
            rowid_function(&[
                segment.callback_value(),
                id.callback_value(),
                page.callback_value()
            ]),
            Ok(Value::Integer(fts5_segment_rowid(1, 5))),
        );
        for (args, message) in [
            (&[][..], "should be: fts5_rowid(subject, ....)"),
            (
                &[segment.callback_value()][..],
                "should be: fts5_rowid('segment', segid, pgno))",
            ),
            (
                &[other.callback_value()][..],
                "first arg to fts5_rowid() must be 'segment'",
            ),
            (
                &[null.callback_value()][..],
                "first arg to fts5_rowid() must be 'segment'",
            ),
        ] {
            assert_eq!(
                rowid_function(args),
                Err(DbError::new(ResultCode::ERROR, message))
            );
        }
    }

    #[test]
    fn diagnostics_decode_leaves_and_walk_structure_rows() {
        assert_eq!(
            fts5_decode(fts5_segment_rowid(1, 1), LEAF, false).unwrap(),
            b"{segid=1 h=0 pgno=1} term=0a id=1 nPos=1 2",
        );
        let none = [0, 0, 0, 14, 2, b'0', 0, 1, 0, 2, 0, 0, 1, 3, 4];
        assert_eq!(
            fts5_decode(fts5_segment_rowid(1, 1), &none, true).unwrap(),
            b"{segid=1 h=0 pgno=1} term=0\\0 1* 3+ 4 7",
        );
        assert_eq!(
            fts5_decode(fts5_dlidx_rowid(1, 0, 1), &[0, 2, 9, 0, 2], false).unwrap(),
            b"{dlidx segid=1 h=0 pgno=1} 2(9) 4(11)",
        );
        let (host, _, _, _) = fixture(Value::Null);
        let bytes = &host.records[&FTS5_STRUCTURE_ROWID];
        assert_eq!(
            fts5_decode(FTS5_STRUCTURE_ROWID, bytes, false).unwrap(),
            b"{structure} {lvl=0 nMerge=0 nSeg=1 {id=1 leaves=1..1}}",
        );
        let mut cursor = Fts5StructureCursor::default();
        assert_eq!(Fts5StructureModule::best_index([(0, 1), (3, 11)]), Ok(3));
        assert_eq!(
            Fts5StructureModule::best_index([]).unwrap_err().code,
            ResultCode::CONSTRAINT
        );
        cursor.filter(bytes).unwrap();
        assert!(!cursor.eof());
        assert_eq!(cursor.rowid(), 1);
        assert_eq!(cursor.column(3), Value::Integer(1));
        cursor.advance();
        assert!(cursor.eof());
    }

    #[test]
    fn full_diagnostic_checks_footer_entries_at_the_leaf_end() {
        let rowid = fts5_segment_rowid(1, 1);
        for malformed in [&[0, 0, 0, 4, 4][..], &[0, 0, 0, 6, 1, b'a', 4, 2]] {
            assert_eq!(
                fts5_decode(rowid, malformed, false).unwrap_err().code,
                FTS5_CORRUPT
            );
        }
        assert_eq!(
            fts5_decode(rowid, &[0, 0, 0, 4, 4], true).unwrap(),
            b"{segid=1 h=0 pgno=1}"
        );
    }
}
