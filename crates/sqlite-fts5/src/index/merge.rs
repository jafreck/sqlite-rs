//! Segment writing, pending-hash flushes and incremental merge policy.

use super::format::{
    fts5_dlidx_rowid, fts5_index_prepare_stmt, fts5_put_u16, fts5_segment_rowid,
    fts5_step_and_reset, Fts5DlidxWriter, Fts5Index, Fts5Iter, Fts5SegIter, Fts5SegWriter,
    Fts5Structure, Fts5StructureLevel, Fts5StructureRef, Fts5StructureSegment, FTS5_DATA_HEIGHT_B,
    FTS5_DATA_PADDING, FTS5_MAX_LEVEL, FTS5_MAX_PGNO, FTS5_MIN_DLIDX_SIZE,
};
use super::iter::{
    fts5_chunk_iterate, fts5_get_poslist_size, fts5_multi_iter_eof, fts5_multi_iter_new,
    fts5_multi_iter_next, fts5_multi_iter_next_from, fts5_multi_iter_rowid, Fts5MergeOptions,
};
use crate::buffer::{fts5_buffer_size, fts5_mprintf, BufferOps};
use crate::hash::Fts5Hash;
use crate::spine::{Fts5Config, Fts5Detail};
use crate::types::{
    Fts5Buffer, FTS5INDEX_QUERY_NOOUTPUT, FTS5INDEX_QUERY_SKIPHASH, FTS5_CORRUPT,
    FTS5_CURRENT_VERSION_SECUREDELETE, FTS5_MAX_SEGMENT,
};
use crate::varint::{fts5_get_varint, fts5_get_varint32};
use core::printf::PrintfArg::{Integer, Text};
use core::sqliteint::{
    DbError, DbResult, Encoding, ResultCode, SqlHost, StatementId, Value, VariableNumber,
};

const HEADER: usize = 4;
const EMPTY_LEAF: [u8; HEADER] = [0, 0, 0, HEADER as u8];

fn corrupt() -> DbError {
    DbError::new(FTS5_CORRUPT, "invalid FTS5 segment data")
}

fn full() -> DbError {
    DbError::new(ResultCode::FULL, "FTS5 segment limit reached")
}

fn with_index<T>(
    index: &mut Fts5Index,
    work: impl FnOnce(&mut Fts5Index) -> DbResult<T>,
) -> DbResult<T> {
    if let Some(error) = &index.error {
        return Err(error.clone());
    }
    let result = work(index);
    if let Err(error) = &result {
        index.error = Some(error.clone());
    }
    result
}

pub fn fts5_allocate_segid(index: &mut Fts5Index, structure: &Fts5Structure) -> DbResult<u32> {
    with_index(index, |_| {
        if structure.segment_count() >= FTS5_MAX_SEGMENT {
            return Err(full());
        }
        let mut used = [0u32; FTS5_MAX_SEGMENT.div_ceil(32)];
        for segment in structure.levels.iter().flat_map(|level| &level.segments) {
            let id = segment.segment_id as usize;
            if (1..=FTS5_MAX_SEGMENT).contains(&id) {
                used[(id - 1) / 32] |= 1 << ((id - 1) % 32);
            }
        }
        used.iter()
            .enumerate()
            .find(|&(_, &bits)| bits != u32::MAX)
            .map(|(slot, bits)| (slot * 32) as u32 + bits.trailing_ones() + 1)
            .ok_or_else(full)
    })
}

pub fn fts5_index_discard_data(index: &mut Fts5Index) {
    if let Some(hash) = &mut index.hash {
        hash.clear();
        index.pending_bytes = 0;
        index.pending_rows = 0;
        index.flush_error = None;
    }
    index.contentless_deletes = 0;
}

pub fn fts5_index_return(index: &mut Fts5Index) -> DbResult<()> {
    index.error.take().map_or(Ok(()), Err)
}

pub fn sqlite3_fts5_index_close_reader(index: &mut Fts5Index, host: &mut dyn SqlHost) {
    // The void public wrapper consumes both a pending error and a close error.
    let _ = index.close_reader(host);
    let _ = fts5_index_return(index);
}

fn prefix_compress(old: &[u8], new: &[u8]) -> usize {
    old.iter().zip(new).take_while(|(a, b)| a == b).count()
}

fn append_varint(out: &mut Fts5Buffer, value: u64) -> DbResult<()> {
    out.append_varint::<BufferOps>(value as i64)
}

fn append_bytes(out: &mut Fts5Buffer, bytes: &[u8]) -> DbResult<()> {
    out.append_blob::<BufferOps>(bytes)
}

fn read_varint(bytes: &[u8], offset: &mut usize) -> DbResult<u64> {
    let (value, width) = fts5_get_varint(bytes.get(*offset..).ok_or_else(corrupt)?)?;
    *offset += usize::from(width);
    Ok(value)
}

fn read_varint32(bytes: &[u8], offset: &mut usize) -> DbResult<usize> {
    let (value, width) = fts5_get_varint32(bytes.get(*offset..).ok_or_else(corrupt)?)?;
    *offset += usize::from(width);
    Ok(value as usize)
}

fn put_offset(bytes: &mut [u8], offset: usize) -> DbResult<()> {
    fts5_put_u16(bytes, u16::try_from(offset).map_err(|_| full())?)
}

fn page_size(config: &Fts5Config) -> DbResult<usize> {
    config
        .settings
        .page_size
        .filter(|&size| size > HEADER)
        .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "FTS5 page size was not loaded"))
}

fn prepare_cached(
    host: &mut dyn SqlHost,
    slot: &mut Option<StatementId>,
    config: &Fts5Config,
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

fn bind_int(
    host: &mut dyn SqlHost,
    stmt: StatementId,
    slot: VariableNumber,
    value: i64,
) -> DbResult<()> {
    host.bind(stmt, slot, &Value::Integer(value))
}

fn blob_value(bytes: &[u8]) -> DbResult<Value> {
    let mut buffer = Fts5Buffer::default();
    append_bytes(&mut buffer, bytes)?;
    Ok(Value::Blob(buffer.bytes))
}

struct Fts5FlushCtx<'a> {
    p_idx: &'a mut Fts5Index,
    writer: Fts5SegWriter,
}

fn dlidx_extract_first_rowid(bytes: &[u8]) -> DbResult<i64> {
    let mut offset = 1;
    read_varint(bytes, &mut offset)?;
    Ok(read_varint(bytes, &mut offset)? as i64)
}

impl Fts5SegWriter {
    fn write_init(
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        segment_id: u32,
    ) -> DbResult<Self> {
        let size = page_size(config)?
            .checked_add(FTS5_DATA_PADDING)
            .ok_or_else(full)?;
        let mut writer = Self {
            segment_id,
            first_term_in_page: true,
            split_page: 1,
            ..Self::default()
        };
        writer.writer.page = 1;
        writer.write_dlidx_grow(1)?;
        fts5_buffer_size(&mut writer.writer.data, size)?;
        fts5_buffer_size(&mut writer.writer.page_index, size)?;
        let stmt = prepare_cached(
            host,
            &mut index.statements.idx_writer,
            config,
            b"INSERT INTO '%q'.'%q_idx'(segid,term,pgno) VALUES(?,?,?)",
        )?;
        append_bytes(&mut writer.writer.data, &[0; HEADER])?;
        bind_int(host, stmt, 1, i64::from(segment_id))?;
        Ok(writer)
    }

    fn write_dlidx_grow(&mut self, levels: usize) -> DbResult<()> {
        if levels > self.doclist_index.len() {
            if levels > 1 << FTS5_DATA_HEIGHT_B {
                return Err(full());
            }
            self.doclist_index
                .try_reserve(levels - self.doclist_index.len())?;
            self.doclist_index
                .resize_with(levels, Fts5DlidxWriter::default);
        }
        Ok(())
    }

    fn write_dlidx_clear(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        flush: bool,
    ) -> DbResult<()> {
        for (height, level) in self.doclist_index.iter_mut().enumerate() {
            if level.data.bytes.is_empty() {
                break;
            }
            if flush {
                let id = fts5_dlidx_rowid(self.segment_id, height as u32, level.page);
                index.data_write(host, config, id, level.data.as_bytes())?;
            }
            level.data.zero::<BufferOps>();
            level.previous_rowid = None;
        }
        Ok(())
    }

    fn write_flush_dlidx(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
    ) -> DbResult<bool> {
        let flush = self.empty_leaves >= FTS5_MIN_DLIDX_SIZE
            && !self.doclist_index[0].data.bytes.is_empty();
        self.write_dlidx_clear(index, host, config, flush)?;
        self.empty_leaves = 0;
        Ok(flush)
    }

    fn write_flush_btree(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
    ) -> DbResult<()> {
        if self.split_page != 0 {
            let dlidx = self.write_flush_dlidx(index, host, config)?;
            let stmt = index.statements.idx_writer.ok_or_else(corrupt)?;
            let pgno = (i64::from(self.split_page) << 1) | i64::from(dlidx);
            let term = blob_value(self.split_term.as_bytes())?;
            let write = host
                .bind(stmt, 2, &term)
                .and_then(|()| bind_int(host, stmt, 3, pgno))
                .and_then(|()| fts5_step_and_reset(host, stmt));
            write.and(host.bind(stmt, 2, &Value::Null))?;
            self.split_page = 0;
        }
        Ok(())
    }

    fn write_btree_term(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        term: &[u8],
    ) -> DbResult<()> {
        self.write_flush_btree(index, host, config)?;
        self.split_term.set::<BufferOps>(term)?;
        self.split_page = self.writer.page;
        Ok(())
    }

    fn write_btree_no_term(&mut self) -> DbResult<()> {
        let level = &mut self.doclist_index[0];
        if self.first_rowid_in_page && !level.data.bytes.is_empty() {
            append_varint(&mut level.data, 0)?;
        }
        self.empty_leaves += 1;
        Ok(())
    }

    fn write_dlidx_append(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
    ) -> DbResult<()> {
        let size = page_size(config)?;
        let mut height = 0;
        loop {
            let level = &mut self.doclist_index[height];
            let split = level.data.bytes.len() >= size;
            if split {
                level.data.bytes[0] = 1;
                let page = level.page;
                index.data_write(
                    host,
                    config,
                    fts5_dlidx_rowid(self.segment_id, height as u32, page),
                    level.data.as_bytes(),
                )?;
                self.write_dlidx_grow(height + 2)?;
                let (lower, upper) = self.doclist_index.split_at_mut(height + 1);
                let level = &mut lower[height];
                let parent = &mut upper[0];
                if parent.data.bytes.is_empty() {
                    let first = dlidx_extract_first_rowid(level.data.as_bytes())?;
                    parent.page = page;
                    append_varint(&mut parent.data, 0)?;
                    append_varint(&mut parent.data, u64::from(page))?;
                    append_varint(&mut parent.data, first as u64)?;
                    parent.previous_rowid = Some(first);
                }
                level.data.zero::<BufferOps>();
                level.previous_rowid = None;
                level.page += 1;
            }

            let child_page = if height == 0 {
                self.writer.page
            } else {
                self.doclist_index[height - 1].page
            };
            let level = &mut self.doclist_index[height];
            let value = if let Some(previous) = level.previous_rowid {
                rowid.wrapping_sub(previous) as u64
            } else {
                append_varint(&mut level.data, u64::from(split))?;
                append_varint(&mut level.data, u64::from(child_page))?;
                rowid as u64
            };
            append_varint(&mut level.data, value)?;
            level.previous_rowid = Some(rowid);
            if !split {
                return Ok(());
            }
            height += 1;
        }
    }

    fn write_flush_leaf(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
    ) -> DbResult<()> {
        let page = self.writer.page;
        if page > FTS5_MAX_PGNO {
            return Err(full());
        }
        // SQLite writes the low 16 bits of szLeaf, even when a 65536-byte leaf
        // wraps to zero and the reader will report corruption.
        let size = self.writer.data.bytes.len();
        fts5_put_u16(&mut self.writer.data.bytes[2..], size as u16)?;
        if self.first_term_in_page {
            self.write_btree_no_term()?;
        } else {
            append_bytes(&mut self.writer.data, self.writer.page_index.as_bytes())?;
        }
        index.data_write(
            host,
            config,
            fts5_segment_rowid(self.segment_id, page),
            self.writer.data.as_bytes(),
        )?;

        self.writer.data.set::<BufferOps>(&[0; HEADER])?;
        self.writer.page_index.zero::<BufferOps>();
        self.writer.previous_index_offset = 0;
        self.writer.page += 1;
        self.leaves_written += 1;
        self.first_term_in_page = true;
        self.first_rowid_in_page = true;
        Ok(())
    }

    fn used(&self) -> usize {
        self.writer.data.bytes.len() + self.writer.page_index.bytes.len()
    }

    fn write_append_term(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        term: &[u8],
    ) -> DbResult<()> {
        let previous = self.writer.term.as_bytes();
        if term <= previous {
            return Err(index.corrupt_index(config));
        }
        let common = prefix_compress(previous, term);
        let have_previous = !previous.is_empty();
        if self.used() + term.len() + 2 >= page_size(config)?
            && self.writer.data.bytes.len() > HEADER
        {
            self.write_flush_leaf(index, host, config)?;
        }
        let offset = self.writer.data.bytes.len();
        append_varint(
            &mut self.writer.page_index,
            (offset - self.writer.previous_index_offset) as u64,
        )?;
        self.writer.previous_index_offset = offset;

        let prefix = if self.first_term_in_page {
            if self.writer.page != 1 {
                let split = if have_previous {
                    common + 1
                } else {
                    term.len()
                };
                self.write_btree_term(index, host, config, &term[..split])?;
            }
            0
        } else {
            append_varint(&mut self.writer.data, common as u64)?;
            common
        };
        append_varint(&mut self.writer.data, (term.len() - prefix) as u64)?;
        append_bytes(&mut self.writer.data, &term[prefix..])?;
        self.writer.term.set::<BufferOps>(term)?;
        self.first_term_in_page = false;
        self.first_rowid_in_page = false;
        self.first_rowid_in_doclist = true;
        self.doclist_index[0].page = self.writer.page;
        Ok(())
    }

    fn append_rowid(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
    ) -> DbResult<()> {
        if self.first_rowid_in_page {
            let offset = self.writer.data.bytes.len();
            put_offset(&mut self.writer.data.bytes, offset)?;
            self.write_dlidx_append(index, host, config, rowid)?;
        }
        let encoded = if self.first_rowid_in_doclist || self.first_rowid_in_page {
            rowid
        } else {
            rowid.wrapping_sub(self.previous_rowid)
        };
        append_varint(&mut self.writer.data, encoded as u64)?;
        self.previous_rowid = rowid;
        self.first_rowid_in_doclist = false;
        self.first_rowid_in_page = false;
        Ok(())
    }

    fn write_append_rowid(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
    ) -> DbResult<()> {
        if self.used() >= page_size(config)? {
            self.write_flush_leaf(index, host, config)?;
        }
        self.append_rowid(index, host, config, rowid)
    }

    fn write_append_poslist_data(
        &mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        mut data: &[u8],
    ) -> DbResult<()> {
        let size = page_size(config)?;
        while self.used() + data.len() >= size {
            let required = size.saturating_sub(self.used());
            let mut end = 0;
            while end < required {
                read_varint(data, &mut end)?;
            }
            append_bytes(&mut self.writer.data, &data[..end])?;
            data = &data[end..];
            self.write_flush_leaf(index, host, config)?;
        }
        append_bytes(&mut self.writer.data, data)
    }

    fn write_finish(
        mut self,
        index: &mut Fts5Index,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
    ) -> DbResult<(u32, usize)> {
        if self.writer.data.bytes.len() > HEADER {
            self.write_flush_leaf(index, host, config)?;
        }
        if self.writer.page > 1 {
            self.write_flush_btree(index, host, config)?;
        }
        Ok((self.writer.page - 1, self.leaves_written))
    }
}

fn fts5_merge_chunk_callback(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    writer: &mut Fts5SegWriter,
    chunk: &[u8],
) -> DbResult<()> {
    writer.write_append_poslist_data(index, host, config, chunk)
}

fn trim_segments(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    inputs: &mut [Fts5StructureSegment],
    iter: &Fts5Iter<'_>,
) -> DbResult<()> {
    let mut buffer = Fts5Buffer::default();
    for (segment, cursor) in inputs.iter_mut().rev().zip(&iter.segments) {
        if cursor.leaf.is_none() {
            segment.first_page = 0;
            segment.last_page = 0;
            continue;
        }
        let page = cursor.term_leaf_page;
        let rowid = fts5_segment_rowid(segment.segment_id, page);
        let data = index.leaf_read(host, config, rowid)?;
        let body = &data.as_bytes()[..data.leaf_size()];
        let rest = body
            .get(cursor.term_leaf_offset..)
            .ok_or_else(|| index.corrupt_rowid(config, rowid))?;
        buffer.set::<BufferOps>(&[0; HEADER])?;
        let term = cursor.term.as_bytes();
        append_varint(&mut buffer, term.len() as u64)?;
        append_bytes(&mut buffer, term)?;
        append_bytes(&mut buffer, rest)?;
        let leaf_size = buffer.bytes.len();
        put_offset(&mut buffer.bytes[2..], leaf_size)?;

        append_varint(&mut buffer, HEADER as u64)?;
        if cursor.leaf_page == page && cursor.end_of_doclist < body.len() {
            let next_term = leaf_size
                .checked_sub(body.len() - cursor.end_of_doclist)
                .filter(|&offset| offset > HEADER)
                .ok_or_else(|| index.corrupt_rowid(config, rowid))?;
            let footer = data
                .as_bytes()
                .get(cursor.page_index_offset..)
                .ok_or_else(|| index.corrupt_rowid(config, rowid))?;
            append_varint(&mut buffer, (next_term - HEADER) as u64)?;
            append_bytes(&mut buffer, footer)?;
        }
        segment.first_page = page;
        index.data_delete(
            host,
            config,
            fts5_segment_rowid(segment.segment_id, 1),
            rowid,
        )?;
        index.data_write(host, config, rowid, buffer.as_bytes())?;
    }
    Ok(())
}

impl Fts5FlushCtx<'_> {
    fn merge_postings(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        iter: &mut Fts5Iter<'_>,
        oldest: bool,
        budget: Option<i32>,
    ) -> DbResult<()> {
        let mut term = Fts5Buffer::default();
        let mut term_written = false;
        while !fts5_multi_iter_eof(self.p_idx, iter) {
            let posting = &mut iter.segments[usize::from(iter.first[1].first)];
            let deleted = !oldest && (posting.deleted || posting.shadows_delete);
            posting.shadows_delete = false;
            let key = posting.term.as_bytes();
            if key != term.as_bytes() {
                if budget
                    .is_some_and(|budget| self.writer.leaves_written as i64 > i64::from(budget))
                {
                    break;
                }
                term.set::<BufferOps>(key)?;
                term_written = false;
            }
            if posting.poslist_size != 0 || deleted {
                if !term_written {
                    self.writer
                        .write_append_term(self.p_idx, host, config, key)?;
                    term_written = true;
                }
                self.writer
                    .write_append_rowid(self.p_idx, host, config, posting.rowid)?;
                if config.detail == Fts5Detail::None {
                    if deleted {
                        let markers = if posting.poslist_size == 0 {
                            &[0][..]
                        } else {
                            &[0, 0][..]
                        };
                        append_bytes(&mut self.writer.writer.data, markers)?;
                    }
                } else {
                    append_varint(
                        &mut self.writer.writer.data,
                        (posting.poslist_size as u64 * 2) | u64::from(deleted),
                    )?;
                    fts5_chunk_iterate(self.p_idx, host, config, posting, |index, host, chunk| {
                        fts5_merge_chunk_callback(index, host, config, &mut self.writer, chunk)
                    })?;
                }
            }
            fts5_multi_iter_next(self.p_idx, host, config, iter, None)?;
        }
        Ok(())
    }
}

pub fn fts5_index_merge_level(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &mut Fts5StructureRef,
    level: usize,
    remaining: Option<&mut i32>,
) -> DbResult<()> {
    with_index(index, |index| {
        let input = structure.levels.get(level).ok_or_else(corrupt)?;
        let merging = input.merging;
        let input_len = input.segments.len();
        if input_len == 0 || merging > input_len {
            return Err(index.corrupt_index(config));
        }
        let out_level = level + 1;
        let (writer, input_count) = if merging != 0 {
            let output = structure
                .levels
                .get(out_level)
                .and_then(|level| level.segments.last())
                .ok_or_else(|| index.corrupt_index(config))?;
            let mut writer = Fts5SegWriter::write_init(index, host, config, output.segment_id)?;
            writer.writer.page = output.last_page.checked_add(1).ok_or_else(full)?;
            writer.split_page = 0;
            (writer, merging)
        } else {
            let id = fts5_allocate_segid(index, structure)?;
            if out_level == structure.levels.len() {
                Fts5Structure::add_level(structure)?;
            }
            let structure = Fts5Structure::make_writable(structure)?;
            let input = &structure.levels[level].segments;
            let (first_origin, last_origin) = if structure.next_origin == 0 {
                (0, 0)
            } else {
                (input[0].first_origin, input[input_len - 1].last_origin)
            };
            let output = &mut structure.extend_level(out_level, 1, false)?[0];
            let writer = Fts5SegWriter::write_init(index, host, config, id)?;
            *output = Fts5StructureSegment {
                segment_id: id,
                first_page: 1,
                first_origin,
                last_origin,
                ..Fts5StructureSegment::default()
            };
            (writer, input_len)
        };
        let oldest = structure.levels[out_level].segments.len() == 1
            && structure.levels.len() == out_level + 1;
        let mut iter = fts5_multi_iter_new::<()>(
            index,
            host,
            config,
            structure,
            Fts5MergeOptions {
                flags: FTS5INDEX_QUERY_NOOUTPUT,
                level: Some((level, input_count)),
                ..Fts5MergeOptions::default()
            },
        )?;
        let mut flush = Fts5FlushCtx {
            p_idx: index,
            writer,
        };
        flush.merge_postings(
            host,
            config,
            &mut iter,
            oldest,
            remaining.as_deref().copied(),
        )?;
        let (last_page, pages_written) = flush.writer.write_finish(index, host, config)?;

        let structure = Fts5Structure::make_writable(structure)?;
        let (lower, upper) = structure.levels.split_at_mut(out_level);
        let input = &mut lower[level];
        let output = &mut upper[0].segments;
        let segment = output.last_mut().ok_or_else(corrupt)?;
        segment.last_page = last_page;
        if fts5_multi_iter_eof(index, &iter) {
            for old in &input.segments[..input_count] {
                segment.entries = segment
                    .entries
                    .wrapping_add(old.entries.wrapping_sub(old.tombstone_entries));
                index.data_remove_segment(host, config, old)?;
            }
            input.segments.drain(..input_count);
            input.merging = 0;
            if last_page == 0 {
                output.pop();
            }
        } else {
            if last_page == 0 {
                return Err(index.corrupt_index(config));
            }
            trim_segments(
                index,
                host,
                config,
                &mut input.segments[..input_count],
                &iter,
            )?;
            input.merging = input_count;
        }
        if let Some(remaining) = remaining {
            *remaining = remaining.wrapping_sub(pages_written as i32);
        }
        Ok(())
    })
}

fn index_find_delete_merge(config: &Fts5Config, structure: &Fts5Structure) -> Option<usize> {
    if !config.contentless_delete || config.settings.delete_merge == 0 {
        return None;
    }
    let mut best = None;
    let mut best_percent = 0;
    for (idx, level) in structure.levels.iter().enumerate() {
        let (entries, tombstones) = level.segments.iter().fold((0u128, 0u128), |(n, t), seg| {
            (
                n + u128::from(seg.entries),
                t + u128::from(seg.tombstone_entries),
            )
        });
        if let Some(percent) = (tombstones * 100).checked_div(entries) {
            if percent > best_percent && percent >= u128::from(config.settings.delete_merge) {
                best = Some(idx);
                best_percent = percent;
            }
        }
        if level.merging != 0 {
            break;
        }
    }
    best
}

fn merge_candidate(
    config: &Fts5Config,
    structure: &Fts5Structure,
    minimum: usize,
) -> Option<usize> {
    let mut best = 0;
    let mut best_level = None;
    for (idx, level) in structure.levels.iter().enumerate() {
        if level.merging != 0 {
            if level.merging > best {
                return Some(idx);
            }
            break;
        }
        if level.segments.len() > best {
            best_level = Some(idx);
            best = level.segments.len();
        }
    }
    if best >= minimum {
        best_level
    } else {
        index_find_delete_merge(config, structure)
    }
}

pub fn fts5_index_merge(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &mut Fts5StructureRef,
    mut pages: i32,
    mut minimum: usize,
) -> DbResult<bool> {
    with_index(index, |index| {
        let mut changed = false;
        while pages > 0 {
            let Some(level) = merge_candidate(config, structure, minimum) else {
                break;
            };
            fts5_index_merge_level(index, host, config, structure, level, Some(&mut pages))?;
            if structure.levels[level].merging == 0 {
                Fts5Structure::make_writable(structure)?.promote(level + 1)?;
            }
            changed = true;
            if minimum == 1 {
                minimum = 2;
            }
        }
        Ok(changed)
    })
}

fn index_automerge(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &mut Fts5StructureRef,
    leaves: usize,
) -> DbResult<()> {
    let minimum = config.settings.automerge as usize;
    if minimum != 0 {
        let unit = index.work_unit as u64;
        if unit == 0 {
            return Err(DbError::new(ResultCode::INTERNAL, "FTS5 work unit is zero"));
        }
        let before = structure.write_counter;
        let after = before.wrapping_add(leaves as u64);
        let work = (after / unit).wrapping_sub(before / unit);
        let pages = unit
            .wrapping_mul(work)
            .wrapping_mul(structure.levels.len() as u64) as i32;
        Fts5Structure::make_writable(structure)?.write_counter = after;
        fts5_index_merge(index, host, config, structure, pages, minimum)?;
    }
    Ok(())
}

fn index_crisismerge(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    structure: &mut Fts5StructureRef,
) -> DbResult<()> {
    let minimum = config.settings.crisis_merge as usize;
    let mut level = 0;
    while structure
        .levels
        .get(level)
        .is_some_and(|l| l.segments.len() >= minimum)
    {
        fts5_index_merge_level(index, host, config, structure, level, None)?;
        Fts5Structure::make_writable(structure)?.promote(level + 1)?;
        level += 1;
    }
    Ok(())
}

pub fn fts5_index_optimize_struct(
    index: &mut Fts5Index,
    structure: &Fts5StructureRef,
) -> DbResult<Option<Fts5StructureRef>> {
    with_index(index, |_| {
        let count = structure.segment_count();
        if count == 0 {
            return Ok(None);
        }
        for level in &structure.levels {
            let len = level.segments.len();
            if len > 0 && (len == count || (len == count - 1 && level.merging == len)) {
                return if count == 1 && level.segments[0].tombstone_pages == 0 {
                    Ok(None)
                } else {
                    Ok(Some(structure.clone()))
                };
            }
        }
        let num_levels = (structure.levels.len() + 1).min(FTS5_MAX_LEVEL);
        let mut levels = Vec::new();
        levels.try_reserve_exact(num_levels)?;
        levels.resize_with(num_levels, Fts5StructureLevel::default);
        let segments = &mut levels[num_levels - 1].segments;
        segments.try_reserve_exact(count)?;
        for level in structure.levels.iter().rev() {
            segments.extend_from_slice(&level.segments);
        }
        Ok(Some(Fts5StructureRef::new(Fts5Structure {
            write_counter: structure.write_counter,
            next_origin: structure.next_origin,
            levels,
        })))
    })
}

fn secure_delete_idx_entry(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: u32,
    page: u32,
) -> DbResult<()> {
    if page != 1 {
        let stmt = prepare_cached(
            host,
            &mut index.statements.delete_from_idx,
            config,
            b"DELETE FROM '%q'.'%q_idx' WHERE (segid, (pgno/2)) = (?1, ?2)",
        )?;
        bind_int(host, stmt, 1, i64::from(segment))?;
        bind_int(host, stmt, 2, i64::from(page))?;
        fts5_step_and_reset(host, stmt)?;
    }
    Ok(())
}

fn secure_update_idx_entry(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: u32,
    page: u32,
    term: &[u8],
) -> DbResult<()> {
    let stmt = prepare_cached(
        host,
        &mut index.statements.idx_key_update,
        config,
        b"UPDATE OR FAIL '%q'.'%q_idx' SET term=?1 WHERE (segid, (pgno/2)) = (?2, ?3)",
    )?;
    let term = blob_value(term)?;
    let write = host
        .bind(stmt, 1, &term)
        .and_then(|()| bind_int(host, stmt, 2, i64::from(segment)))
        .and_then(|()| bind_int(host, stmt, 3, i64::from(page)))
        .and_then(|()| fts5_step_and_reset(host, stmt));
    write.and(host.bind(stmt, 1, &Value::Null))
}

fn secure_clear_dlidx_flag(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: u32,
    page: u32,
) -> DbResult<()> {
    let stmt = prepare_cached(
        host,
        &mut index.statements.idx_clear_dlidx,
        config,
        b"UPDATE '%q'.'%q_idx' SET pgno=(pgno & ~1) WHERE (segid, (pgno/2)) = (?1, ?2)",
    )?;
    bind_int(host, stmt, 1, i64::from(segment))?;
    bind_int(host, stmt, 2, i64::from(page))?;
    fts5_step_and_reset(host, stmt)
}

fn secure_delete_overflow(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    segment: Fts5StructureSegment,
    start_page: u32,
) -> DbResult<bool> {
    for page in start_page..=segment.last_page {
        let rowid = fts5_segment_rowid(segment.segment_id, page);
        let leaf = index.leaf_read(host, config, rowid)?;
        let (body, footer) = leaf.as_bytes().split_at(leaf.leaf_size());
        let first_rowid = usize::from(leaf.leaf_first_rowid_off()?);
        if first_rowid != 0 && config.detail == Fts5Detail::None {
            return Ok(false);
        }
        let mut footer_offset = 0;
        let first_term = if footer.is_empty() {
            0
        } else {
            read_varint32(footer, &mut footer_offset)
                .map_err(|_| index.corrupt_rowid(config, rowid))?
        };
        let next = if first_rowid != 0 {
            first_rowid
        } else {
            first_term
        };
        if next == 0 {
            if config.detail != Fts5Detail::None {
                index.data_write(host, config, rowid, &EMPTY_LEAF)?;
            }
            continue;
        }
        if config.detail != Fts5Detail::None {
            if !(HEADER..body.len()).contains(&next) || (!footer.is_empty() && first_term < next) {
                return Err(index.corrupt_rowid(config, rowid));
            }
            let shift = next - HEADER;
            let mut rewritten = Fts5Buffer::default();
            append_bytes(&mut rewritten, &EMPTY_LEAF)?;
            if first_rowid != 0 {
                put_offset(&mut rewritten.bytes, HEADER)?;
            }
            put_offset(&mut rewritten.bytes[2..], body.len() - shift)?;
            append_bytes(&mut rewritten, &body[next..])?;
            if !footer.is_empty() {
                append_varint(&mut rewritten, (first_term - shift) as u64)?;
                append_bytes(&mut rewritten, &footer[footer_offset..])?;
            }
            index.data_write(host, config, rowid, rewritten.as_bytes())?;
        }
        return Ok(first_rowid == 0);
    }
    Ok(true)
}

struct DoclistEdit {
    start: usize,
    next: usize,
    delta: u64,
}

fn skip_delete_markers(bytes: &[u8], offset: &mut usize) -> usize {
    let initial = *offset;
    for _ in 0..2 {
        if bytes.get(*offset) == Some(&0) {
            *offset += 1;
        }
    }
    *offset - initial
}

fn locate_posting(
    cursor: &Fts5SegIter,
    detail: Fts5Detail,
    body: &[u8],
    mut start: usize,
) -> DbResult<DoclistEdit> {
    let doc_end = body.len().min(cursor.end_of_doclist);
    if !(HEADER..doc_end).contains(&start) || cursor.leaf_offset > doc_end {
        return Err(corrupt());
    }
    let bytes = &body[..doc_end];
    loop {
        let mut offset = start;
        let delta = read_varint(bytes, &mut offset)?;
        let next = if detail == Fts5Detail::None {
            skip_delete_markers(bytes, &mut offset);
            offset
        } else {
            let size = read_varint32(bytes, &mut offset)? / 2;
            offset.checked_add(size).ok_or_else(corrupt)?
        };
        if offset == cursor.leaf_offset {
            return Ok(DoclistEdit {
                start,
                next: next.min(body.len()),
                delta,
            });
        }
        if next >= cursor.leaf_offset || next >= doc_end {
            return Err(corrupt());
        }
        start = next;
    }
}

fn footer_keys(footer: &[u8], body_len: usize) -> DbResult<Vec<usize>> {
    let mut keys = Vec::new();
    let mut offset = 0;
    let mut key = 0usize;
    while offset < footer.len() {
        let delta = read_varint32(footer, &mut offset)?;
        key = key.checked_add(delta).ok_or_else(corrupt)?;
        if delta == 0 || !(HEADER..body_len).contains(&key) {
            return Err(corrupt());
        }
        keys.try_reserve(1)?;
        keys.push(key);
    }
    Ok(keys)
}

fn secure_remove_term_on_prior_leaf(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    cursor: &Fts5SegIter,
    segment: u32,
) -> DbResult<()> {
    for page in (cursor.term_leaf_page + 1..cursor.leaf_page).rev() {
        let leaf = index.leaf_read(host, config, fts5_segment_rowid(segment, page))?;
        if leaf.len() != HEADER {
            return Ok(());
        }
    }
    let page = cursor.term_leaf_page;
    let id = fts5_segment_rowid(segment, page);
    let leaf = index.leaf_read(host, config, id)?;
    if leaf.leaf_size() != cursor.term_leaf_offset {
        return Ok(());
    }
    let (body, footer) = leaf.as_bytes().split_at(leaf.leaf_size());
    let keys = footer_keys(footer, body.len())?;
    let &last = keys.last().ok_or_else(corrupt)?;
    let mut offset = 0;
    for _ in 1..keys.len() {
        read_varint32(footer, &mut offset)?;
    }
    let mut rewritten = Fts5Buffer::default();
    append_bytes(&mut rewritten, &body[..last])?;
    put_offset(&mut rewritten.bytes[2..], last)?;
    append_bytes(&mut rewritten, &footer[..offset])?;
    index.data_write(host, config, id, rewritten.as_bytes())?;
    if cursor.doclist_index.is_some() {
        secure_clear_dlidx_flag(index, host, config, segment, page)?;
    }
    if offset == 0 {
        secure_delete_idx_entry(index, host, config, segment, page)?;
    }
    Ok(())
}

fn do_secure_delete(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    cursor: &Fts5SegIter,
) -> DbResult<()> {
    let segment = cursor.segment.ok_or_else(corrupt)?;
    let leaf = cursor.leaf.as_ref().ok_or_else(corrupt)?;
    let id = segment.segment_id;
    let page = cursor.leaf_page;
    let (body, footer) = leaf.as_bytes().split_at(leaf.leaf_size());
    let first_rowid = usize::from(leaf.leaf_first_rowid_off()?);
    let term_on_page = page == cursor.term_leaf_page;
    let doc_start = if term_on_page {
        cursor.term_leaf_offset
    } else {
        first_rowid
    };
    let DoclistEdit {
        mut start,
        mut next,
        delta,
    } = locate_posting(cursor, config.detail, body, doc_start)
        .map_err(|_| index.corrupt_index(config))?;
    let keys = footer_keys(footer, body.len())?;
    let last = if next == body.len() {
        secure_delete_overflow(index, host, config, segment, page + 1)?
    } else {
        keys.binary_search(&next).is_ok()
    };
    let first_rowid = if !cursor.deleted && first_rowid == start && (last || next == body.len()) {
        0
    } else {
        first_rowid
    };
    let mut removed_key = None;
    let mut replacement = Fts5Buffer::default();
    if cursor.deleted {
        append_varint(&mut replacement, delta)?;
        append_varint(
            &mut replacement,
            u64::from(config.detail != Fts5Detail::None),
        )?;
    } else if !last {
        if next != body.len() {
            let next_delta = read_varint(body, &mut next)?;
            append_varint(&mut replacement, delta.wrapping_add(next_delta))?;
        }
    } else if term_on_page && start == doc_start {
        let key = keys
            .partition_point(|&key| key < start)
            .checked_sub(1)
            .ok_or_else(|| index.corrupt_index(config))?;
        start = keys[key];
        removed_key = Some(start);
        if cursor.doclist_index.is_some() {
            secure_clear_dlidx_flag(index, host, config, id, cursor.term_leaf_page)?;
        }
        if next != body.len() {
            removed_key = Some(next);
            let prefix2 = read_varint(body, &mut next)?;
            let suffix2 = read_varint(body, &mut next)?;
            let term = cursor.term.as_bytes();
            let prefix2 = usize::try_from(prefix2)
                .ok()
                .filter(|&n| n <= term.len())
                .ok_or_else(|| index.corrupt_index(config))?;
            let suffix2 = usize::try_from(suffix2)
                .ok()
                .filter(|&n| n <= body.len() - next)
                .ok_or_else(|| index.corrupt_index(config))?;
            let mut key_fields = start;
            let prefix = if key == 0 {
                0
            } else {
                read_varint(body, &mut key_fields)?
            };
            read_varint(body, &mut key_fields)?;
            let prefix = prefix.min(prefix2 as u64) as usize;
            let suffix = prefix2 - prefix + suffix2;
            if suffix > body.len() - key_fields {
                return Err(index.corrupt_index(config));
            }
            if key != 0 {
                append_varint(&mut replacement, prefix as u64)?;
            }
            append_varint(&mut replacement, suffix as u64)?;
            append_bytes(&mut replacement, &term[prefix..prefix2])?;
            if replacement.bytes.len() > next - start {
                return Err(index.corrupt_index(config));
            }
            if key == 0 && page != 1 && suffix2 != 0 {
                let mut split = Fts5Buffer::default();
                append_bytes(&mut split, &term[..prefix2])?;
                append_bytes(&mut split, &body[next..next + 1])?;
                secure_update_idx_entry(index, host, config, id, page, split.as_bytes())?;
            }
            append_bytes(&mut replacement, &body[next..next + suffix2])?;
            next += suffix2;
        }
    } else if start == HEADER && !term_on_page {
        secure_remove_term_on_prior_leaf(index, host, config, cursor, id)?;
    }

    let shift = next
        .checked_sub(start)
        .and_then(|span| span.checked_sub(replacement.bytes.len()))
        .ok_or_else(|| index.corrupt_index(config))?;
    let mut rewritten = Fts5Buffer::default();
    append_bytes(&mut rewritten, &body[..start])?;
    append_bytes(&mut rewritten, replacement.as_bytes())?;
    append_bytes(&mut rewritten, &body[next..])?;
    let size = rewritten.bytes.len();
    put_offset(&mut rewritten.bytes, first_rowid)?;
    put_offset(&mut rewritten.bytes[2..], size)?;
    let mut previous = 0;
    for key in keys {
        if Some(key) != removed_key {
            let output = if key > start {
                key.checked_sub(shift).ok_or_else(corrupt)?
            } else {
                key
            };
            let delta = output.checked_sub(previous).ok_or_else(corrupt)?;
            append_varint(&mut rewritten, delta as u64)?;
            previous = output;
        }
    }
    if size == rewritten.bytes.len() && !footer.is_empty() {
        secure_delete_idx_entry(index, host, config, id, page)?;
    }
    index.data_write(
        host,
        config,
        fts5_segment_rowid(id, page),
        rewritten.as_bytes(),
    )
}

fn flush_secure_delete(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    structure: &Fts5Structure,
    term: &[u8],
    rowid: i64,
) -> DbResult<()> {
    if config.settings.version != Some(FTS5_CURRENT_VERSION_SECUREDELETE) {
        let sql = fts5_mprintf(
            b"REPLACE INTO %Q.'%q_config' VALUES ('version', %d)",
            &[
                Text(Some(&config.database)),
                Text(Some(&config.table)),
                Integer(i64::from(FTS5_CURRENT_VERSION_SECUREDELETE)),
            ],
        )?;
        let stmt = fts5_index_prepare_stmt(host, sql.as_ref())?;
        let stepped = host.step(stmt);
        let finalized = host.finalize(stmt);
        config.settings.cookie = config.settings.cookie.wrapping_add(1);
        config.settings.version = Some(FTS5_CURRENT_VERSION_SECUREDELETE);
        finalized?;
        stepped?;
    }
    let mut iter = fts5_multi_iter_new::<()>(
        index,
        host,
        config,
        structure,
        Fts5MergeOptions {
            flags: FTS5INDEX_QUERY_SKIPHASH,
            term: Some(term),
            ..Fts5MergeOptions::default()
        },
    )?;
    if !fts5_multi_iter_eof(index, &iter) && fts5_multi_iter_rowid(&iter) < rowid {
        fts5_multi_iter_next_from(index, host, config, &mut iter, rowid)?;
    }
    if !fts5_multi_iter_eof(index, &iter) && fts5_multi_iter_rowid(&iter) == rowid {
        let winner = &iter.segments[usize::from(iter.first[1].first)];
        do_secure_delete(index, host, config, winner)?;
    }
    Ok(())
}

fn poslist_prefix(bytes: &[u8], max: usize) -> DbResult<usize> {
    let mut end = 0;
    read_varint32(bytes, &mut end)?;
    while end < max && end < bytes.len() {
        let mut next = end;
        read_varint32(bytes, &mut next)?;
        if next > max {
            break;
        }
        end = next;
    }
    Ok(end)
}

impl Fts5FlushCtx<'_> {
    fn hash_postings(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        structure: &Fts5Structure,
        term: &[u8],
        doclist: &[u8],
    ) -> DbResult<()> {
        let size = page_size(config)?;
        let secure = config.settings.secure_delete;
        let mut term_written = !secure;
        if term_written {
            self.writer
                .write_append_term(self.p_idx, host, config, term)?;
            if self.writer.used() + doclist.len() < size {
                return append_bytes(&mut self.writer.writer.data, doclist);
            }
        }
        let mut offset = 0;
        let mut rowid = 0i64;
        while offset < doclist.len() {
            rowid = rowid.wrapping_add(read_varint(doclist, &mut offset)? as i64);
            let start = offset;
            let (deleted, content, payload) = if config.detail == Fts5Detail::None {
                let markers = skip_delete_markers(doclist, &mut offset);
                (markers != 0, markers != 1, offset)
            } else {
                let (size, deleted, width) = fts5_get_poslist_size(&doclist[offset..])?;
                let payload = offset + usize::from(width);
                offset = payload
                    .checked_add(size)
                    .filter(|&end| end <= doclist.len())
                    .ok_or_else(corrupt)?;
                (deleted, size != 0, payload)
            };
            if secure && deleted {
                flush_secure_delete(self.p_idx, host, config, structure, term, rowid)?;
                if !content {
                    continue;
                }
            }
            if !term_written {
                self.writer
                    .write_append_term(self.p_idx, host, config, term)?;
                term_written = true;
            }
            self.writer.append_rowid(self.p_idx, host, config, rowid)?;
            if config.detail == Fts5Detail::None {
                if !secure {
                    append_bytes(&mut self.writer.writer.data, &doclist[start..offset])?;
                }
                if self.writer.used() >= size {
                    self.writer.write_flush_leaf(self.p_idx, host, config)?;
                }
                continue;
            }
            let data = if secure && deleted {
                append_varint(
                    &mut self.writer.writer.data,
                    ((offset - payload) * 2) as u64,
                )?;
                &doclist[payload..offset]
            } else {
                &doclist[start..offset]
            };
            if self.writer.used() + data.len() <= size {
                append_bytes(&mut self.writer.writer.data, data)?;
            } else {
                let mut remainder = data;
                while !remainder.is_empty() {
                    let space = size.saturating_sub(self.writer.used());
                    let count = if remainder.len() <= space {
                        remainder.len()
                    } else {
                        poslist_prefix(remainder, space)?
                    };
                    append_bytes(&mut self.writer.writer.data, &remainder[..count])?;
                    remainder = &remainder[count..];
                    if self.writer.used() >= size {
                        self.writer.write_flush_leaf(self.p_idx, host, config)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn flush_one_hash(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
    hash: &mut Fts5Hash,
) -> DbResult<()> {
    let structure = index.read_structure(host, config, encoding);
    index.invalidate_structure();
    let mut structure = structure?;
    let mut pages = 0;
    if !hash.is_empty() {
        let id = fts5_allocate_segid(index, &structure)?;
        let writer = Fts5SegWriter::write_init(index, host, config, id)?;
        let mut flush = Fts5FlushCtx {
            p_idx: index,
            writer,
        };
        hash.scan_init(None);
        while let Some((term, doclist)) = hash.scan_entry()? {
            flush.hash_postings(host, config, &structure, term, doclist)?;
            hash.scan_next();
        }
        let (last_page, written) = flush.writer.write_finish(index, host, config)?;
        pages = written;
        if last_page > 0 {
            if structure.levels.is_empty() {
                Fts5Structure::add_level(&mut structure)?;
            }
            let writable = Fts5Structure::make_writable(&mut structure)?;
            let origin = writable.next_origin;
            let segment = &mut writable.extend_level(0, 1, false)?[0];
            *segment = Fts5StructureSegment {
                segment_id: id,
                first_page: 1,
                last_page,
                first_origin: origin,
                last_origin: origin,
                entries: if origin == 0 {
                    0
                } else {
                    index.pending_rows as u64
                },
                ..Fts5StructureSegment::default()
            };
            if origin != 0 {
                writable.next_origin = origin.wrapping_add(1);
            }
            writable.promote(0)?;
        }
    }
    index_automerge(
        index,
        host,
        config,
        &mut structure,
        pages + index.contentless_deletes,
    )?;
    index_crisismerge(index, host, config, &mut structure)?;
    index.write_structure(host, config, &structure)
}

pub fn fts5_index_flush(
    index: &mut Fts5Index,
    host: &mut dyn SqlHost,
    config: &mut Fts5Config,
    encoding: Encoding,
) -> DbResult<()> {
    if let Some(error) = &index.flush_error {
        index.error = Some(error.clone());
        return Err(error.clone());
    }
    let pending = index.pending_bytes != 0 || index.contentless_deletes != 0;
    if pending && index.error.is_some() {
        // flush_one_hash invalidates the snapshot even when the structure read fails.
        index.invalidate_structure();
    }
    let result = with_index(index, |index| {
        if pending {
            let mut hash = index.hash.take().ok_or_else(|| {
                DbError::new(ResultCode::INTERNAL, "pending FTS5 data has no hash")
            })?;
            let result = flush_one_hash(index, host, config, encoding, &mut hash);
            if result.is_ok() {
                hash.clear();
                index.pending_bytes = 0;
                index.pending_rows = 0;
                index.contentless_deletes = 0;
            }
            index.hash = Some(hash);
            result?;
        }
        Ok(())
    });
    if pending {
        index.flush_error = result.as_ref().err().cloned();
    }
    result
}

#[cfg(test)]
mod tests {
    use super::super::format::{fts5_tombstone_rowid, FTS5_STRUCTURE_ROWID};
    use super::*;
    use core::sqliteint::{BlobId, BlobMode, PrepareFlags, StepOutcome};
    use core::vdbemem::Mem;
    use std::collections::BTreeMap;

    const VERSION_UPDATE_SUFFIX: &[u8] = b"_config' VALUES ('version', 5)";

    struct Statement {
        sql: Vec<u8>,
        args: [Value; 3],
    }

    #[derive(Default)]
    struct Host {
        statements: Vec<Option<Statement>>,
        blocks: BTreeMap<i64, Vec<u8>>,
        splits: BTreeMap<u32, BTreeMap<Vec<u8>, i64>>,
        row: Option<Value>,
        blob_cell: Mem<'static>,
        blob: Option<i64>,
        secure_version_writes: usize,
        secure_version_step_error: Option<DbError>,
        secure_version_finalize_error: Option<DbError>,
        fail_data_write: bool,
    }

    impl Host {
        fn structure(&self) -> Fts5StructureRef {
            Fts5StructureRef::new(
                Fts5Structure::decode(&self.blocks[&FTS5_STRUCTURE_ROWID])
                    .unwrap()
                    .1,
            )
        }
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            let id = StatementId(self.statements.len() as u32);
            self.statements.push(Some(Statement {
                sql: sql.to_vec(),
                args: [Value::Null, Value::Null, Value::Null],
            }));
            Ok(Some(id))
        }

        fn bind(
            &mut self,
            stmt: StatementId,
            param: VariableNumber,
            value: &Value,
        ) -> DbResult<()> {
            self.statements[stmt.0 as usize].as_mut().unwrap().args[param as usize - 1] =
                value.clone();
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<StepOutcome> {
            let Statement { sql, args } = self.statements[stmt.0 as usize].as_ref().unwrap();
            let integer = |n: usize| match args[n] {
                Value::Integer(value) => value,
                ref value => panic!("expected integer bind, got {value:?}"),
            };
            let blob = |n: usize| match &args[n] {
                Value::Blob(bytes) => bytes,
                value => panic!("expected BLOB bind, got {value:?}"),
            };
            self.row = None;
            if sql.starts_with(b"PRAGMA") {
                self.row = Some(Value::Integer(1));
            } else if sql.ends_with(b"_data'(id, block) VALUES(?,?)") {
                if self.fail_data_write {
                    return Err(DbError::new(
                        ResultCode::IOERR,
                        "injected page-write failure",
                    ));
                }
                self.blocks.insert(integer(0), blob(1).clone());
            } else if sql.ends_with(b"_data' WHERE id>=? AND id<=?") {
                self.blocks
                    .retain(|id, _| !(integer(0)..=integer(1)).contains(id));
            } else if sql.starts_with(b"INSERT") {
                let prev = self
                    .splits
                    .entry(integer(0) as u32)
                    .or_default()
                    .insert(blob(1).clone(), integer(2));
                assert!(prev.is_none());
            } else if sql.starts_with(b"SELECT pgno FROM ") {
                let row = self.splits.get(&(integer(0) as u32)).and_then(|terms| {
                    if sql.ends_with(b"ASC LIMIT 1") {
                        terms.iter().find(|&(key, _)| key > blob(1))
                    } else {
                        terms.iter().rfind(|&(key, _)| key <= blob(1))
                    }
                });
                self.row = row.map(|(_, &page)| Value::Integer(page));
            } else if sql.ends_with(b"_idx' WHERE segid=?") {
                self.splits.remove(&(integer(0) as u32));
            } else if sql.ends_with(b"= (?1, ?2)") {
                if let Some(terms) = self.splits.get_mut(&(integer(0) as u32)) {
                    if sql.starts_with(b"DELETE") {
                        terms.retain(|_, page| *page / 2 != integer(1));
                    } else {
                        for page in terms.values_mut().filter(|page| **page / 2 == integer(1)) {
                            *page &= !1;
                        }
                    }
                }
            } else if sql.starts_with(b"UPDATE OR FAIL") {
                let terms = self.splits.entry(integer(1) as u32).or_default();
                if let Some((key, &page)) = terms.iter().find(|(_, page)| **page / 2 == integer(2))
                {
                    let key = key.clone();
                    terms.remove(&key);
                    assert!(terms.insert(blob(0).clone(), page).is_none());
                }
            } else if sql.ends_with(VERSION_UPDATE_SUFFIX) {
                if let Some(error) = self.secure_version_step_error.take() {
                    return Err(error);
                }
                self.secure_version_writes += 1;
            } else {
                panic!("unexpected SQL: {}", String::from_utf8_lossy(sql));
            }
            Ok(if self.row.is_some() {
                StepOutcome::Row
            } else {
                StepOutcome::Done
            })
        }

        fn column(&self, _: StatementId, column: usize) -> DbResult<&Value> {
            assert_eq!(column, 0);
            Ok(self.row.as_ref().unwrap())
        }
        fn column_blob(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            let value = self.column(stmt, column)?.clone();
            self.blob_cell = Mem::from_value(value, Default::default());
            self.blob_cell.value_blob()
        }
        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            Ok(())
        }
        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            let stmt = self.statements[stmt.0 as usize].take().unwrap();
            if stmt.sql.ends_with(VERSION_UPDATE_SUFFIX) {
                if let Some(error) = self.secure_version_finalize_error.take() {
                    return Err(error);
                }
            }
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
            self.blob_reopen(BlobId(0), rowid)?;
            Ok(BlobId(0))
        }
        fn blob_reopen(&mut self, _: BlobId, rowid: i64) -> DbResult<()> {
            if self.blocks.contains_key(&rowid) {
                self.blob = Some(rowid);
                Ok(())
            } else {
                Err(DbError::new(ResultCode::ERROR, "missing leaf"))
            }
        }
        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(self.blocks[&self.blob.unwrap()].len())
        }
        fn blob_read(&mut self, _: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
            output.copy_from_slice(&self.blocks[&self.blob.unwrap()][offset..][..output.len()]);
            Ok(())
        }
        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            self.blob = None;
            Ok(())
        }
    }

    fn setup(detail: Fts5Detail) -> (Host, Fts5Config, Fts5Index) {
        let mut config = Fts5Config::new(b"main".to_vec(), b"do'cs".to_vec());
        config.detail = detail;
        config.settings.page_size = Some(32);
        config.settings.version = Some(4);
        config.settings.cookie = 0;
        config.settings.automerge = 0;
        let mut host = Host::default();
        host.blocks.insert(
            FTS5_STRUCTURE_ROWID,
            Fts5Structure::default()
                .encode(config.settings.cookie)
                .unwrap(),
        );
        let mut index = Fts5Index::new(&config).unwrap();
        index.hash = Some(Fts5Hash::new(detail).unwrap());
        (host, config, index)
    }

    fn add(index: &mut Fts5Index, term: &[u8], rowid: i64, column: i32, pos: i32) {
        let mut pending = index.pending_bytes as i32;
        index
            .hash
            .as_mut()
            .unwrap()
            .write(&mut pending, rowid, column, pos, b'0', term)
            .unwrap();
        index.pending_bytes = pending as usize;
    }

    fn flush(index: &mut Fts5Index, host: &mut Host, config: &mut Fts5Config) {
        fts5_index_flush(index, host, config, Encoding::Utf8).unwrap();
    }

    fn postings(
        index: &mut Fts5Index,
        host: &mut Host,
        config: &Fts5Config,
        structure: &Fts5Structure,
        term: Option<&[u8]>,
    ) -> Vec<(Vec<u8>, i64, bool, usize)> {
        let mut iter = fts5_multi_iter_new::<()>(
            index,
            host,
            config,
            structure,
            Fts5MergeOptions {
                flags: FTS5INDEX_QUERY_NOOUTPUT | FTS5INDEX_QUERY_SKIPHASH,
                term,
                ..Fts5MergeOptions::default()
            },
        )
        .unwrap();
        let mut out = Vec::new();
        while !fts5_multi_iter_eof(index, &iter) {
            let seg = &iter.segments[usize::from(iter.first[1].first)];
            out.push((
                seg.term.as_bytes().to_vec(),
                seg.rowid,
                seg.deleted,
                seg.poslist_size,
            ));
            fts5_multi_iter_next(index, host, config, &mut iter, None).unwrap();
        }
        out
    }

    #[test]
    fn writes_multilevel_doclist_index_and_signed_rowids() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
        for rowid in -80..1400 {
            add(&mut index, b"alpha", rowid, 0, 0);
        }
        add(&mut index, b"alpha", i64::MAX, 0, 0);
        add(&mut index, b"beta", 7, 0, 0);
        flush(&mut index, &mut host, &mut config);
        let structure = host.structure();
        let seg = structure.levels[0].segments[0];
        assert_eq!(host.splits[&seg.segment_id][&vec![]], 3);
        assert!(host
            .blocks
            .contains_key(&fts5_dlidx_rowid(seg.segment_id, 1, 1)));
        assert_eq!(host.blocks[&fts5_dlidx_rowid(seg.segment_id, 0, 1)][0], 1);
        let rows = postings(&mut index, &mut host, &config, &structure, Some(b"0alpha"));
        let expected = (-80..1400).chain([i64::MAX]).collect::<Vec<_>>();
        assert_eq!(rows.iter().map(|row| row.1).collect::<Vec<_>>(), expected);
    }

    #[test]
    fn termless_leaf_at_u16_boundary_matches_sqlite_write_and_read() {
        // SQLite's docs_data for rowid 1 containing 150000 repetitions of "a ".
        for (size, first_size, continuation_size, tail_size) in [
            (65535, 0xfffeu16, 0xffffu16, 18950),
            (65536, 0xffff, 0, 18948),
        ] {
            let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
            config.settings.page_size = Some(size);
            for position in 0..150_000 {
                add(&mut index, b"a", 1, 0, position);
            }
            flush(&mut index, &mut host, &mut config);

            let structure = host.structure();
            let segment = structure.levels[0].segments[0];
            assert_eq!(segment.last_page, 3);
            let block = |page| &host.blocks[&fts5_segment_rowid(segment.segment_id, page)];
            assert_eq!(block(1).len(), size);
            assert_eq!(&block(1)[2..4], &first_size.to_be_bytes());
            assert_eq!(block(2).len(), size);
            assert_eq!(&block(2)[..2], &[0, 0]);
            assert_eq!(&block(2)[2..4], &continuation_size.to_be_bytes());
            assert!(block(2)[4..].iter().all(|&byte| byte == 3));
            assert_eq!(block(3).len(), tail_size);

            let read = fts5_multi_iter_new::<()>(
                &mut index,
                &mut host,
                &config,
                &structure,
                Fts5MergeOptions {
                    term: Some(b"0a"),
                    ..Fts5MergeOptions::default()
                },
            );
            if size == 65536 {
                assert_eq!(read.err().unwrap().code, FTS5_CORRUPT);
            } else {
                let iter = read.unwrap();
                let posting = iter.posting().unwrap().unwrap();
                assert_eq!(posting.rowid, 1);
                assert_eq!(posting.poslist.len(), 150_000);
            }
        }
    }

    #[test]
    fn incremental_merge_trims_and_resumes_at_a_complete_term_boundary() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
        for start in [0, 40] {
            for rowid in start..start + 80 {
                add(&mut index, b"alpha", rowid, 0, 0);
            }
            add(&mut index, b"beta", start, 0, 0);
            add(&mut index, b"beta2", start, 0, 0);
            flush(&mut index, &mut host, &mut config);
        }
        let mut structure = host.structure();
        let snapshot = structure.clone();
        let before = postings(&mut index, &mut host, &config, &structure, None);
        let mut budget = 1;
        fts5_index_merge_level(
            &mut index,
            &mut host,
            &config,
            &mut structure,
            0,
            Some(&mut budget),
        )
        .unwrap();
        assert!(budget < 0);
        assert_eq!(structure.levels[0].merging, 2);
        assert_eq!(snapshot.levels[0].segments[0].first_page, 1);
        assert!(structure.levels[0]
            .segments
            .iter()
            .all(|seg| seg.first_page > 1));
        assert_eq!(
            postings(&mut index, &mut host, &config, &structure, None),
            before
        );

        let output = structure.levels[1].segments[0].segment_id;
        fts5_index_merge_level(&mut index, &mut host, &config, &mut structure, 0, None).unwrap();
        assert_eq!(structure.segment_count(), 1);
        assert_eq!(structure.levels[0].merging, 0);
        assert_eq!(structure.levels[1].segments[0].segment_id, output);
        assert_eq!(
            postings(&mut index, &mut host, &config, &structure, None),
            before
        );
        assert!(!host.blocks.contains_key(&fts5_segment_rowid(1, 1)));
    }

    #[test]
    fn secure_delete_erases_overflow_and_rekeys_the_first_term_on_a_leaf() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
        for pos in 0..180 {
            add(&mut index, b"alpha", 1, 0, pos);
        }
        add(&mut index, b"bake", 2, 0, 0);
        add(&mut index, b"ball", 3, 0, 0);
        flush(&mut index, &mut host, &mut config);
        let structure = host.structure();
        let seg = structure.levels[0].segments[0];
        assert!(seg.last_page > 5);
        assert!(host.splits[&1].contains_key(b"0b".as_slice()));

        config.settings.secure_delete = true;
        add(&mut index, b"alpha", 1, -1, 0);
        add(&mut index, b"bake", 2, -1, 0);
        flush(&mut index, &mut host, &mut config);
        let structure = host.structure();
        assert_eq!(host.secure_version_writes, 1);
        assert_eq!(structure.segment_count(), 1);
        assert_eq!(
            postings(&mut index, &mut host, &config, &structure, None),
            [(b"0ball".to_vec(), 3, false, 1)]
        );
        assert!(!host.splits[&1].contains_key(b"0b".as_slice()));
        assert!(host.splits[&1].contains_key(b"0bal".as_slice()));
        assert_eq!(host.blocks[&fts5_segment_rowid(1, 1)], EMPTY_LEAF);
        assert_eq!(host.blocks[&fts5_segment_rowid(1, 2)], EMPTY_LEAF);
    }

    #[test]
    fn secure_delete_in_detail_none_preserves_a_shadowing_delete() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::None);
        add(&mut index, b"alpha", 2, 0, 0);
        add(&mut index, b"alpha", 7, 0, 0);
        flush(&mut index, &mut host, &mut config);
        add(&mut index, b"alpha", 2, -1, 0);
        add(&mut index, b"alpha", 2, 0, 0);
        flush(&mut index, &mut host, &mut config);

        config.settings.secure_delete = true;
        add(&mut index, b"alpha", 2, -1, 0);
        add(&mut index, b"alpha", 7, -1, 0);
        add(&mut index, b"alpha", 7, 0, 0);
        flush(&mut index, &mut host, &mut config);
        let structure = host.structure();
        assert_eq!(
            postings(&mut index, &mut host, &config, &structure, Some(b"0alpha")),
            [
                (b"0alpha".to_vec(), 2, true, 0),
                (b"0alpha".to_vec(), 7, false, 1)
            ],
        );
    }

    #[test]
    fn secure_delete_version_update_prefers_finalize_error_and_releases_statement() {
        let step = DbError::new(ResultCode::IOERR, "secure version step failed");
        let finalize = DbError::new(ResultCode::IOERR_NOMEM, "secure version finalize failed");
        for finalize_error in [Some(finalize), None] {
            let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
            add(&mut index, b"alpha", 1, 0, 0);
            flush(&mut index, &mut host, &mut config);
            index
                .read_structure(&mut host, &mut config, Encoding::Utf8)
                .unwrap();
            let blocks = host.blocks.clone();
            let splits = host.splits.clone();
            let statements = host.statements.len();
            let reads = index.reads;

            config.settings.secure_delete = true;
            host.secure_version_step_error = Some(step.clone());
            let expected = finalize_error.clone().unwrap_or_else(|| step.clone());
            host.secure_version_finalize_error = finalize_error;
            add(&mut index, b"alpha", 1, -1, 0);

            assert_eq!(
                fts5_index_flush(&mut index, &mut host, &mut config, Encoding::Utf8),
                Err(expected.clone())
            );
            assert_eq!(index.flush_error, Some(expected.clone()));
            assert_eq!(fts5_index_return(&mut index), Err(expected));
            assert_eq!(
                config.settings.version,
                Some(FTS5_CURRENT_VERSION_SECUREDELETE)
            );
            assert_eq!(config.settings.cookie, 1);
            assert_eq!(host.statements.len(), statements + 1);
            assert!(host.statements[statements].is_none());
            assert_eq!(index.reads, reads);
            assert_eq!(host.blocks, blocks);
            assert_eq!(host.splits, splits);
        }
    }

    #[test]
    fn flush_merges_at_work_quantum_or_crisis_threshold() {
        for automatic in [false, true] {
            let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
            if automatic {
                config.settings.automerge = 2;
                index.work_unit = 2;
            } else {
                config.settings.crisis_merge = 2;
            }
            add(&mut index, b"a", 1, 0, 0);
            flush(&mut index, &mut host, &mut config);
            assert_eq!(host.structure().levels.len(), 1);
            add(&mut index, b"b", 2, 0, 0);
            flush(&mut index, &mut host, &mut config);
            let structure = host.structure();
            assert_eq!(structure.segment_count(), 1);
            assert!(structure.levels[0].segments.is_empty());
            assert_eq!(structure.write_counter, if automatic { 2 } else { 0 });
            let segment = structure.levels[1].segments[0].segment_id;
            assert_eq!(
                host.blocks[&fts5_segment_rowid(segment, 1)],
                [0, 0, 0, 16, 2, b'0', b'a', 1, 2, 2, 1, 1, b'b', 2, 2, 2, 4, 6],
            );
            assert_eq!(
                postings(&mut index, &mut host, &config, &structure, None),
                [(b"0a".to_vec(), 1, false, 1), (b"0b".to_vec(), 2, false, 1)],
            );
        }
    }

    #[test]
    fn tombstone_only_flush_merges_v2_segments_and_removes_input_blocks() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::Full);
        config.contentless_delete = true;
        config.settings.cookie = 1;
        config.settings.automerge = 8;
        config.settings.delete_merge = 50;
        index.work_unit = 2;

        // SQLite shadow records after inserting (1,2) and (3,4) into separate
        // segments of a contentless-delete table and deleting rows 2 and 3.
        host.blocks.insert(
            FTS5_STRUCTURE_ROWID,
            vec![
                0, 0, 0, 1, 0xff, 0, 0, 1, 1, 2, 0, 0, 2, // V2 and level metadata
                1, 1, 1, 1, 1, 1, 1, 2, // first segment
                2, 1, 1, 2, 2, 1, 1, 2, // second segment
            ],
        );
        for (id, first_row, deleted_row) in [(1, 1, 2u8), (2, 3, 3)] {
            host.blocks.insert(
                fts5_segment_rowid(id, 1),
                vec![
                    0, 0, 0, 17, 6, b'0', b'a', b'l', b'p', b'h', b'a', first_row, 2, 2, 1, 2, 2, 4,
                ],
            );
            host.splits.insert(id, BTreeMap::from([(Vec::new(), 2)]));
            let mut tombstone = vec![0; 136];
            tombstone[0] = 4;
            tombstone[7] = 1;
            tombstone[8 + 4 * usize::from(deleted_row) + 3] = deleted_row;
            host.blocks
                .insert(fts5_tombstone_rowid(id, 0).unwrap(), tombstone);
        }

        index.contentless_deletes = 2;
        assert_eq!(index.pending_bytes, 0);
        assert!(index.hash.as_ref().unwrap().is_empty());
        flush(&mut index, &mut host, &mut config);

        let structure = host.structure();
        assert_eq!(structure.write_counter, 2);
        assert_eq!(structure.next_origin, 3);
        assert_eq!(structure.segment_count(), 1);
        assert!(structure.levels[0].segments.is_empty());
        let output = structure.levels[1].segments[0];
        assert_eq!((output.first_origin, output.last_origin), (1, 2));
        assert_eq!((output.entries, output.tombstone_entries), (2, 0));
        assert_eq!(output.tombstone_pages, 0);
        assert_eq!(
            postings(&mut index, &mut host, &config, &structure, None),
            [
                (b"0alpha".to_vec(), 1, false, 1),
                (b"0alpha".to_vec(), 4, false, 1)
            ]
        );
        for id in [1, 2] {
            assert!(!host
                .blocks
                .contains_key(&fts5_tombstone_rowid(id, 0).unwrap()));
            assert!(!host.blocks.contains_key(&fts5_segment_rowid(id, 1)));
            assert!(!host.splits.contains_key(&id));
        }
        assert_eq!(index.contentless_deletes, 0);
    }

    #[test]
    fn flush_preserves_failure_until_pending_data_is_discarded() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::None);
        add(&mut index, b"alpha", 1, 0, 0);
        host.fail_data_write = true;
        let failure =
            fts5_index_flush(&mut index, &mut host, &mut config, Encoding::Utf8).unwrap_err();
        assert_eq!(failure.code, ResultCode::IOERR);
        assert_eq!(fts5_index_return(&mut index), Err(failure.clone()));
        host.fail_data_write = false;
        assert_eq!(
            fts5_index_flush(&mut index, &mut host, &mut config, Encoding::Utf8),
            Err(failure)
        );
        assert!(index.pending_bytes > 0);
        fts5_index_discard_data(&mut index);
        sqlite3_fts5_index_close_reader(&mut index, &mut host);
        assert!(host.blob.is_none());
        flush(&mut index, &mut host, &mut config);
        assert!(index.hash.as_ref().unwrap().is_empty());
        assert_eq!(host.structure().segment_count(), 0);
    }

    #[test]
    fn pending_flush_invalidates_snapshot_before_latching_existing_error() {
        let (mut host, mut config, mut index) = setup(Fts5Detail::None);
        let snapshot = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        index.structure_test(&snapshot).unwrap();
        let blocks = host.blocks.clone();
        let reads = index.reads;
        let statements = host.statements.len();
        let error = DbError::new(ResultCode::IOERR_NOMEM, "pre-existing index error");
        index.error = Some(error.clone());
        add(&mut index, b"alpha", 1, 0, 0);

        assert_eq!(
            fts5_index_flush(&mut index, &mut host, &mut config, Encoding::Utf8),
            Err(error.clone())
        );
        assert_eq!(
            index.structure_test(&snapshot).unwrap_err().code,
            ResultCode::ABORT
        );
        assert_eq!(host.blocks, blocks);
        assert_eq!(host.statements.len(), statements);
        assert_eq!(index.reads, reads);
        assert_eq!(fts5_index_return(&mut index), Err(error.clone()));

        let replacement = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        assert_eq!(
            fts5_index_flush(&mut index, &mut host, &mut config, Encoding::Utf8),
            Err(error)
        );
        index.structure_test(&replacement).unwrap();
        assert!(index.pending_bytes > 0);
    }

    #[test]
    fn merge_policy_preserves_segment_age_and_stops_search_at_running_merge() {
        let (_, mut config, mut index) = setup(Fts5Detail::Full);
        config.contentless_delete = true;
        let seg = |segment_id, tombstone_entries| Fts5StructureSegment {
            segment_id,
            entries: 100,
            tombstone_entries,
            ..Fts5StructureSegment::default()
        };
        let structure = Fts5StructureRef::new(Fts5Structure {
            levels: vec![
                Fts5StructureLevel {
                    merging: 0,
                    segments: vec![seg(1, 50), seg(2, 0)],
                },
                Fts5StructureLevel {
                    merging: 1,
                    segments: vec![seg(3, 25)],
                },
                Fts5StructureLevel {
                    merging: 0,
                    segments: vec![seg(4, 90)],
                },
            ],
            ..Fts5Structure::default()
        });
        assert_eq!(index_find_delete_merge(&config, &structure), Some(0));
        assert_eq!(merge_candidate(&config, &structure, 2), Some(0));
        let optimized = fts5_index_optimize_struct(&mut index, &structure)
            .unwrap()
            .unwrap();
        assert_eq!(
            optimized
                .levels
                .last()
                .unwrap()
                .segments
                .iter()
                .map(|s| s.segment_id)
                .collect::<Vec<_>>(),
            [4, 3, 1, 2]
        );
        let populated = |n| Fts5Structure {
            levels: vec![Fts5StructureLevel {
                merging: 0,
                segments: (1..=n).map(|id| seg(id, 0)).collect(),
            }],
            ..Fts5Structure::default()
        };
        assert_eq!(fts5_allocate_segid(&mut index, &populated(32)).unwrap(), 33);
        assert_eq!(
            fts5_allocate_segid(&mut index, &populated(FTS5_MAX_SEGMENT as u32))
                .unwrap_err()
                .code,
            ResultCode::FULL
        );
        assert_eq!(
            fts5_allocate_segid(&mut index, &structure)
                .unwrap_err()
                .code,
            ResultCode::FULL
        );
    }
}
