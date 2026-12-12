//! FTS3/4 pending terms, segment I/O, and full segment merges.

use crate::fts3_expr::fts3_open_tokenizer;
use crate::fts3_hash::Fts3HashElem;
use crate::fts3_tokenizer::{TokenizerCursor, TokenizerInput};
use crate::fts3int::*;
pub use crate::fts3int::{Fts3DeferredToken, Fts3SegReader};
use core::printf::{sqlite3_log, sqlite3_mprintf, FormattedString, PrintfArg};
use core::sqliteint::{DbError, DbResult, Encoding, FunctionValue, ResultCode, StatementId, Value};
use std::{cmp::Ordering, ops::Range};

pub const FTS_MAX_APPENDABLE_HEIGHT: usize = 16;
pub const FTS3_NODE_PADDING: usize = FTS3_VARINT_MAX * 2;
pub const FTS3_NODE_CHUNKSIZE: usize = 4 * 1024;
pub const FTS3_NODE_CHUNK_THRESHOLD: usize = 4 * FTS3_NODE_CHUNKSIZE;
pub const FTS3_MAX_LEAFDATA: u64 = 1 << 48;
pub const FTS_STAT_DOCTOTAL: i64 = 0;
pub const FTS_STAT_INCRMERGEHINT: i64 = 1;
pub const FTS_STAT_AUTOINCRMERGE: i64 = 2;

pub const SQL_DELETE_CONTENT: usize = 0;
pub const SQL_IS_EMPTY: usize = 1;
pub const SQL_DELETE_ALL_CONTENT: usize = 2;
pub const SQL_DELETE_ALL_SEGMENTS: usize = 3;
pub const SQL_DELETE_ALL_SEGDIR: usize = 4;
pub const SQL_DELETE_ALL_DOCSIZE: usize = 5;
pub const SQL_DELETE_ALL_STAT: usize = 6;
pub const SQL_SELECT_CONTENT_BY_ROWID: usize = 7;
pub const SQL_NEXT_SEGMENT_INDEX: usize = 8;
pub const SQL_INSERT_SEGMENTS: usize = 9;
pub const SQL_NEXT_SEGMENTS_ID: usize = 10;
pub const SQL_INSERT_SEGDIR: usize = 11;
pub const SQL_SELECT_LEVEL: usize = 12;
pub const SQL_SELECT_LEVEL_RANGE: usize = 13;
pub const SQL_SELECT_LEVEL_COUNT: usize = 14;
pub const SQL_SELECT_SEGDIR_MAX_LEVEL: usize = 15;
pub const SQL_DELETE_SEGDIR_LEVEL: usize = 16;
pub const SQL_DELETE_SEGMENTS_RANGE: usize = 17;
pub const SQL_CONTENT_INSERT: usize = 18;
pub const SQL_DELETE_DOCSIZE: usize = 19;
pub const SQL_REPLACE_DOCSIZE: usize = 20;
pub const SQL_SELECT_DOCSIZE: usize = 21;
pub const SQL_SELECT_STAT: usize = 22;
pub const SQL_REPLACE_STAT: usize = 23;
pub const SQL_SELECT_ALL_PREFIX_LEVEL: usize = 24;
pub const SQL_DELETE_ALL_TERMS_SEGDIR: usize = 25;
pub const SQL_DELETE_SEGDIR_RANGE: usize = 26;
pub const SQL_SELECT_ALL_LANGID: usize = 27;
pub const SQL_FIND_MERGE_LEVEL: usize = 28;
pub const SQL_MAX_LEAF_NODE_ESTIMATE: usize = 29;
pub const SQL_DELETE_SEGDIR_ENTRY: usize = 30;
pub const SQL_SHIFT_SEGDIR_ENTRY: usize = 31;
pub const SQL_SELECT_SEGDIR: usize = 32;
pub const SQL_CHOMP_SEGDIR: usize = 33;
pub const SQL_SEGMENT_IS_APPENDABLE: usize = 34;
pub const SQL_SELECT_INDEXES: usize = 35;
pub const SQL_SELECT_MXLEVEL: usize = 36;
pub const SQL_SELECT_LEVEL_RANGE2: usize = 37;
pub const SQL_UPDATE_LEVEL_IDX: usize = 38;
pub const SQL_UPDATE_LEVEL: usize = 39;

const SQL: [&[u8]; 40] = [
    b"DELETE FROM %Q.'%q_content' WHERE rowid = ?",
    b"SELECT NOT EXISTS(SELECT docid FROM %Q.'%q_content' WHERE rowid!=?)",
    b"DELETE FROM %Q.'%q_content'",
    b"DELETE FROM %Q.'%q_segments'",
    b"DELETE FROM %Q.'%q_segdir'",
    b"DELETE FROM %Q.'%q_docsize'",
    b"DELETE FROM %Q.'%q_stat'",
    b"SELECT %s WHERE rowid=?",
    b"SELECT (SELECT max(idx) FROM %Q.'%q_segdir' WHERE level = ?) + 1",
    b"REPLACE INTO %Q.'%q_segments'(blockid, block) VALUES(?, ?)",
    b"SELECT coalesce((SELECT max(blockid) FROM %Q.'%q_segments') + 1, 1)",
    b"REPLACE INTO %Q.'%q_segdir' VALUES(?,?,?,?,?,?)",
    b"SELECT idx, start_block, leaves_end_block, end_block, root FROM %Q.'%q_segdir' WHERE level = ? ORDER BY idx ASC",
    b"SELECT idx, start_block, leaves_end_block, end_block, root FROM %Q.'%q_segdir' WHERE level BETWEEN ? AND ? ORDER BY level DESC, idx ASC",
    b"SELECT count(*) FROM %Q.'%q_segdir' WHERE level = ?",
    b"SELECT max(level) FROM %Q.'%q_segdir' WHERE level BETWEEN ? AND ?",
    b"DELETE FROM %Q.'%q_segdir' WHERE level = ?",
    b"DELETE FROM %Q.'%q_segments' WHERE blockid BETWEEN ? AND ?",
    b"INSERT INTO %Q.'%q_content' VALUES(%s)",
    b"DELETE FROM %Q.'%q_docsize' WHERE docid = ?",
    b"REPLACE INTO %Q.'%q_docsize' VALUES(?,?)",
    b"SELECT size FROM %Q.'%q_docsize' WHERE docid=?",
    b"SELECT value FROM %Q.'%q_stat' WHERE id=?",
    b"REPLACE INTO %Q.'%q_stat' VALUES(?,?)",
    b"",
    b"",
    b"DELETE FROM %Q.'%q_segdir' WHERE level BETWEEN ? AND ?",
    b"SELECT ? UNION SELECT level / (1024 * ?) FROM %Q.'%q_segdir'",
    b"SELECT level, count(*) AS cnt FROM %Q.'%q_segdir' GROUP BY level HAVING cnt>=? ORDER BY (level %% 1024) ASC, 2 DESC LIMIT 1",
    b"SELECT 2 * total(1 + leaves_end_block - start_block) FROM (SELECT * FROM %Q.'%q_segdir' WHERE level = ? ORDER BY idx ASC LIMIT ?)",
    b"DELETE FROM %Q.'%q_segdir' WHERE level = ? AND idx = ?",
    b"UPDATE %Q.'%q_segdir' SET idx = ? WHERE level=? AND idx=?",
    b"SELECT idx, start_block, leaves_end_block, end_block, root FROM %Q.'%q_segdir' WHERE level = ? AND idx = ?",
    b"UPDATE %Q.'%q_segdir' SET start_block = ?, root = ? WHERE level = ? AND idx = ?",
    b"SELECT 1 FROM %Q.'%q_segments' WHERE blockid=? AND block IS NULL",
    b"SELECT idx FROM %Q.'%q_segdir' WHERE level=? ORDER BY 1 ASC",
    b"SELECT max( level %% 1024 ) FROM %Q.'%q_segdir'",
    b"SELECT level, idx, end_block FROM %Q.'%q_segdir' WHERE level BETWEEN ? AND ? ORDER BY level DESC, idx ASC",
    b"UPDATE OR FAIL %Q.'%q_segdir' SET level=-1,idx=? WHERE level=? AND idx=?",
    b"UPDATE OR FAIL %Q.'%q_segdir' SET level=? WHERE level=-1",
];

pub(super) fn corrupt(message: &'static str) -> DbError {
    DbError::new(FTS_CORRUPT_VTAB, message)
}

pub(super) fn oom() -> DbError {
    DbError::new(ResultCode::NOMEM, "FTS3 buffer too large")
}

pub(super) fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

pub(super) fn copy<T: Copy>(bytes: &[T]) -> DbResult<Vec<T>> {
    let mut result = Vec::new();
    result.try_reserve_exact(bytes.len())?;
    result.extend_from_slice(bytes);
    Ok(result)
}

pub(super) fn zeros<T: Copy>(len: usize, value: T) -> DbResult<Vec<T>> {
    let mut result = Vec::new();
    result.try_reserve_exact(len)?;
    result.resize(len, value);
    Ok(result)
}

pub(super) fn format_sql(fmt: &[u8], args: &[PrintfArg<'_>]) -> DbResult<FormattedString> {
    sqlite3_mprintf(fmt, args, &mut Default::default())
}

pub(super) fn text(value: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(value))
}

pub fn fts3_prepare_stmt(
    host: &mut dyn Fts3SqlHost,
    _table: &Fts3Table,
    sql: &[u8],
    lifetime: PrepareLifetime,
    vtabs: PrepareVtabs,
) -> DbResult<StatementId> {
    host.prepare_from_ddl(sql, lifetime, vtabs)
}

pub fn fts3_sql_stmt(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    id: usize,
    values: impl IntoIterator<Item = Value>,
) -> DbResult<StatementId> {
    let format = SQL
        .get(id)
        .filter(|sql| !sql.is_empty())
        .ok_or_else(|| misuse("invalid FTS3 statement index"))?;
    let stmt = if let Some(stmt) = table.statements[id] {
        stmt
    } else {
        let (sql, vtabs) = match id {
            SQL_SELECT_CONTENT_BY_ROWID => (
                format_sql(format, &[text(&table.read_expr_list)])?,
                PrepareVtabs::Allow,
            ),
            SQL_CONTENT_INSERT => (
                format_sql(
                    format,
                    &[
                        text(&table.database),
                        text(&table.name),
                        text(&table.write_expr_list),
                    ],
                )?,
                PrepareVtabs::Forbid,
            ),
            _ => (
                format_sql(format, &[text(&table.database), text(&table.name)])?,
                PrepareVtabs::Forbid,
            ),
        };
        let stmt = fts3_prepare_stmt(host, table, &sql, PrepareLifetime::Persistent, vtabs)?;
        table.statements[id] = Some(stmt);
        stmt
    };
    for (index, value) in (1..).zip(values) {
        if let Err(error) = host.bind(stmt, index, value) {
            let _ = host.reset(stmt);
            return Err(error);
        }
    }
    Ok(stmt)
}

pub(super) fn with_reset<T>(
    host: &mut dyn Fts3SqlHost,
    stmt: StatementId,
    run: impl FnOnce(&mut dyn Fts3SqlHost) -> DbResult<T>,
) -> DbResult<T> {
    let result = run(host);
    let reset = host.reset(stmt);
    result.and_then(|value| reset.map(|()| value))
}

pub fn fts3_sql_exec(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    id: usize,
    values: impl IntoIterator<Item = Value>,
) -> DbResult<()> {
    let stmt = fts3_sql_stmt(host, table, id, values)?;
    with_reset(host, stmt, |host| host.step(stmt).map(|_| ()))
}

pub(super) fn select_number(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    id: usize,
    values: impl IntoIterator<Item = Value>,
) -> DbResult<Option<i64>> {
    let stmt = fts3_sql_stmt(host, table, id, values)?;
    with_reset(host, stmt, |host| match host.step(stmt)? {
        Fts3Step::Row => Ok(Some(host.column(stmt, 0)?.int_value())),
        Fts3Step::Done => Ok(None),
    })
}

fn select_size(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    id: usize,
    key: i64,
) -> DbResult<StatementId> {
    let stmt = fts3_sql_stmt(host, table, id, [Value::Integer(key)])?;
    let row = (|| {
        Ok(host.step(stmt)? == Fts3Step::Row
            && matches!(
                host.column(stmt, 0)?.copy_cell()?.into_value()?,
                Value::Blob(_) | Value::ZeroBlob(_) | Value::BlobWithZeros { .. }
            ))
    })();
    match row {
        Ok(true) => Ok(stmt),
        Ok(false) => {
            host.reset(stmt)?;
            Err(corrupt("missing or invalid FTS3 size record"))
        }
        Err(error) => {
            let _ = host.reset(stmt);
            Err(error)
        }
    }
}

fn fts3_select_docsize_inner(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    docid: i64,
) -> DbResult<StatementId> {
    select_size(host, table, SQL_SELECT_DOCSIZE, docid)
}

pub fn fts3_select_docsize(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    docid: i64,
) -> DbResult<StatementId> {
    fts3_select_docsize_inner(host, table, docid)
}

pub fn fts3_select_doctotal(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
) -> DbResult<StatementId> {
    select_size(host, table, SQL_SELECT_STAT, FTS_STAT_DOCTOTAL)
}

pub fn fts3_writelock(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    if table.pending_data == 0 {
        fts3_sql_exec(host, table, SQL_DELETE_SEGDIR_LEVEL, [Value::Null])?;
    }
    Ok(())
}

pub fn get_absolute_level(
    table: &Fts3Table,
    language: i32,
    index: i32,
    level: i32,
) -> DbResult<i64> {
    if usize::try_from(index).map_or(true, |i| i >= table.indexes.len()) {
        return Err(misuse("invalid FTS3 index number"));
    }
    let count = i64::try_from(table.indexes.len()).map_err(|_| oom())?;
    i64::from(language)
        .checked_mul(count)
        .and_then(|n| n.checked_add(i64::from(index)))
        .and_then(|n| n.checked_mul(i64::from(FTS3_SEGDIR_MAXLEVEL)))
        .and_then(|n| n.checked_add(i64::from(level)))
        .ok_or_else(|| corrupt("FTS3 segment level out of range"))
}

fn level_bounds(table: &Fts3Table, language: i32, index: i32) -> DbResult<[Value; 2]> {
    let base = get_absolute_level(table, language, index, 0)?;
    let last = get_absolute_level(table, language, index, FTS3_SEGDIR_MAXLEVEL - 1)?;
    Ok([Value::Integer(base), Value::Integer(last)])
}

pub fn fts3_all_segdirs(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    index: i32,
    level: i32,
) -> DbResult<StatementId> {
    match level {
        FTS3_SEGCURSOR_ALL => {
            let bounds = level_bounds(table, language, index)?;
            fts3_sql_stmt(host, table, SQL_SELECT_LEVEL_RANGE, bounds)
        }
        0..FTS3_SEGDIR_MAXLEVEL => {
            let level = get_absolute_level(table, language, index, level)?;
            fts3_sql_stmt(host, table, SQL_SELECT_LEVEL, [Value::Integer(level)])
        }
        _ => Err(corrupt("invalid FTS3 relative segment level")),
    }
}

pub(super) fn varint_len(value: u64) -> usize {
    (64 - value.leading_zeros()).div_ceil(7).max(1) as usize
}

pub(super) fn put_varint(bytes: &mut Vec<u8>, mut value: u64) {
    while value >= 128 {
        bytes.push((value as u8) | 0x80);
        value >>= 7;
    }
    bytes.push(value as u8);
}

pub(super) fn read_varint(bytes: &[u8], offset: &mut usize) -> DbResult<u64> {
    let mut value = 0;
    for shift in (0..70).step_by(7) {
        let byte = *bytes
            .get(*offset)
            .ok_or_else(|| corrupt("truncated FTS3 varint"))?;
        *offset += 1;
        value |= u64::from(byte & 0x7f) << shift;
        if byte < 0x80 || shift == 63 {
            return Ok(value);
        }
    }
    Err(corrupt("invalid FTS3 varint"))
}

pub(super) fn read_size(bytes: &[u8], offset: &mut usize) -> DbResult<usize> {
    let mut value = 0;
    for shift in [0, 7, 14, 21, 28] {
        let byte = *bytes
            .get(*offset)
            .ok_or_else(|| corrupt("truncated FTS3 size varint"))?;
        *offset += 1;
        value |= usize::from(byte & if shift == 28 { 7 } else { 127 }) << shift;
        if byte < 0x80 || shift == 28 {
            break;
        }
    }
    Ok(value)
}

#[derive(Default)]
pub struct PendingList {
    data: Vec<u8>,
    last_docid: i64,
    last_column: i32,
    last_position: i32,
}

impl PendingList {
    pub fn bytes(&self) -> &[u8] {
        &self.data
    }

    fn memory(&self, key: &[u8]) -> DbResult<i64> {
        // Five eight-byte fields (including alignment) in the upstream Unix LP64 hash element.
        let len = self
            .data
            .len()
            .saturating_sub(1)
            .checked_add(key.len())
            .and_then(|n| n.checked_add(40))
            .ok_or_else(oom)?;
        i64::try_from(len).map_err(|_| oom())
    }
}

fn fts3_pending_list_append_varint(data: &mut Vec<u8>, value: u64) {
    data.pop();
    put_varint(data, value);
    data.push(POS_END);
}

pub fn fts3_pending_list_append(
    list: &mut PendingList,
    docid: i64,
    column: i32,
    pos: i32,
) -> DbResult<()> {
    let first = list.data.is_empty();
    if !first && docid < list.last_docid {
        return Err(corrupt("out-of-order FTS3 pending docid"));
    }
    list.data.try_reserve(4 * FTS3_VARINT_MAX + 2)?;
    if first || list.last_docid != docid {
        let delta = (docid as u64).wrapping_sub(list.last_docid as u64);
        // Preserve the previous entry's terminator and start a new entry.
        list.data.push(POS_END);
        fts3_pending_list_append_varint(&mut list.data, delta);
        list.last_docid = docid;
        list.last_column = -1;
        list.last_position = 0;
    }
    if column > 0 && list.last_column != column {
        fts3_pending_list_append_varint(&mut list.data, u64::from(POS_COLUMN));
        fts3_pending_list_append_varint(&mut list.data, column as u64);
        list.last_column = column;
        list.last_position = 0;
    }
    if column >= 0 {
        let delta = 2 + i64::from(pos) - i64::from(list.last_position);
        fts3_pending_list_append_varint(&mut list.data, delta as u64);
        list.last_position = pos;
    }
    Ok(())
}

pub fn fts3_pending_list_delete(list: PendingList) {
    drop(list);
}

/// Write-module data carried by the header's opaque deferred token handle.
pub struct DeferredToken {
    pub phrase: Fts3ExprId,
    pub token_index: usize,
    pub column: i32,
    pub list: Option<PendingList>,
}

fn fts3_pending_terms_add_one(
    index: &mut Fts3Index,
    pending_bytes: &mut i64,
    docid: i64,
    column: i32,
    pos: i32,
    key: &[u8],
) -> DbResult<()> {
    if let Some(handle) = index.pending.find_mut(key) {
        let list = handle
            .state_mut::<PendingList>()
            .ok_or_else(|| misuse("invalid FTS3 pending list"))?;
        let old = list.memory(key)?;
        fts3_pending_list_append(list, docid, column, pos)?;
        *pending_bytes = (*pending_bytes - old)
            .checked_add(list.memory(key)?)
            .ok_or_else(oom)?;
    } else {
        let mut list = PendingList::default();
        fts3_pending_list_append(&mut list, docid, column, pos)?;
        let size = pending_bytes
            .checked_add(list.memory(key)?)
            .ok_or_else(oom)?;
        index
            .pending
            .insert_copy(key, Some(Fts3PendingList::new(list)))?;
        *pending_bytes = size;
    }
    Ok(())
}

pub fn fts3_pending_terms_add(
    table: &mut Fts3Table,
    language: i32,
    text: Option<&[u8]>,
    column: i32,
    words: &mut u32,
) -> DbResult<()> {
    let Some(text) = text else {
        *words = 0;
        return Ok(());
    };
    let mut cursor = fts3_open_tokenizer(
        &table.tokenizer,
        language,
        TokenizerInput::from_c_string(Some(text))?,
    )?;
    let mut count = 0;
    let result = (|| {
        while let Some(token) = cursor.next()? {
            if token.position < 0 || token.text.is_empty() {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "invalid FTS3 tokenizer output",
                ));
            }
            count = count.max(token.position as u32 + 1);
            for (number, index) in table.indexes.iter_mut().enumerate() {
                let key = if number == 0 {
                    token.text
                } else {
                    let Some(prefix) = token.text.get(..index.prefix_len) else {
                        continue;
                    };
                    prefix
                };
                fts3_pending_terms_add_one(
                    index,
                    &mut table.pending_data,
                    table.previous_docid,
                    column,
                    token.position,
                    key,
                )?;
            }
        }
        Ok(())
    })();
    drop(cursor);
    *words = words.wrapping_add(count);
    result
}

pub fn fts3_pending_terms_docid(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    delete: bool,
    language: i32,
    docid: i64,
) -> DbResult<()> {
    if docid < table.previous_docid
        || (docid == table.previous_docid && !table.previous_delete)
        || language != table.previous_language_id
        || table.pending_data > table.max_pending_data
    {
        fts3_pending_terms_flush(host, table)?;
    }
    table.previous_docid = docid;
    table.previous_language_id = language;
    table.previous_delete = delete;
    Ok(())
}

pub fn fts3_pending_terms_clear(table: &mut Fts3Table) {
    for index in &mut table.indexes {
        index.pending.clear();
    }
    table.pending_data = 0;
}

fn index_value(
    table: &mut Fts3Table,
    language: i32,
    column: i32,
    value: FunctionValue<'_>,
    count: &mut u32,
) -> DbResult<u32> {
    let mut cell = value.copy_cell()?;
    let text = cell.value_text(Encoding::Utf8)?;
    fts3_pending_terms_add(table, language, text, column, count)?;
    Ok(text.map_or(0, |bytes| bytes.len() as u32))
}

pub fn fts3_insert_terms(
    table: &mut Fts3Table,
    language: i32,
    args: &[FunctionValue<'_>],
    sizes: &mut [u32],
) -> DbResult<()> {
    let columns = table.columns.len();
    if args.len() < columns + 2 || sizes.len() <= columns {
        return Err(misuse("missing FTS3 insert columns"));
    }
    for i in 0..columns {
        if !table.not_indexed[i] {
            let n = index_value(table, language, i as i32, args[i + 2], &mut sizes[i])?;
            sizes[columns] = sizes[columns].wrapping_add(n);
        }
    }
    Ok(())
}

pub fn fts3_insert_data(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    args: &[FunctionValue<'_>],
) -> DbResult<i64> {
    let columns = table.columns.len();
    if args.len() < columns + 5 {
        return Err(misuse("missing FTS3 insert arguments"));
    }
    let rowid = args[1];
    let docid = args[columns + 3];
    if table.content_table.is_some() {
        let value = if docid.is_null() { rowid } else { docid };
        return match value.copy_cell()?.into_value()? {
            Value::Integer(id) => Ok(id),
            _ => Err(DbError::new(
                ResultCode::CONSTRAINT,
                "FTS3 external content requires an integer docid",
            )),
        };
    }
    let mut bindings = Vec::new();
    bindings.try_reserve_exact(columns + 2)?;
    bindings.push(rowid.copy_cell()?.into_value()?);
    for arg in &args[2..columns + 2] {
        bindings.push(arg.copy_cell()?.into_value()?);
    }
    if table.language_id_column.is_some() {
        bindings.push(Value::Integer(i64::from(
            args[columns + 4].int_value() as i32
        )));
    }
    let stmt = fts3_sql_stmt(host, table, SQL_CONTENT_INSERT, bindings)?;
    if !docid.is_null() {
        if args[0].is_null() && !rowid.is_null() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "both FTS3 rowid and docid were supplied",
            ));
        }
        host.bind(stmt, 1, docid.copy_cell()?.into_value()?)?;
    }
    with_reset(host, stmt, |host| host.step(stmt).map(|_| ()))?;
    Ok(host.last_insert_rowid())
}

pub fn fts3_delete_all(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    content: bool,
) -> DbResult<()> {
    fts3_pending_terms_clear(table);
    if content {
        if table.content_table.is_some() {
            return Err(misuse("cannot delete FTS3 external content"));
        }
        fts3_sql_exec(host, table, SQL_DELETE_ALL_CONTENT, [])?;
    }
    fts3_sql_exec(host, table, SQL_DELETE_ALL_SEGMENTS, [])?;
    fts3_sql_exec(host, table, SQL_DELETE_ALL_SEGDIR, [])?;
    if table.has_docsize {
        fts3_sql_exec(host, table, SQL_DELETE_ALL_DOCSIZE, [])?;
    }
    if table.stat_table != StatTable::Absent {
        fts3_sql_exec(host, table, SQL_DELETE_ALL_STAT, [])?;
    }
    Ok(())
}

pub fn langid_from_select(
    host: &dyn Fts3SqlHost,
    table: &Fts3Table,
    stmt: StatementId,
) -> DbResult<i32> {
    if table.language_id_column.is_none() {
        return Ok(0);
    }
    Ok(host
        .column(stmt, table.columns.len() as i32 + 1)?
        .int_value() as i32)
}

fn index_selected_row(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    stmt: StatementId,
    delete: bool,
    sizes: &mut [u32],
) -> DbResult<()> {
    let language = langid_from_select(host, table, stmt)?;
    let docid = host.column(stmt, 0)?.int_value();
    fts3_pending_terms_docid(host, table, delete, language, docid)?;
    let columns = table.columns.len();
    for i in 0..columns {
        if !table.not_indexed[i] {
            let column = if delete { -1 } else { i as i32 };
            let n = index_value(
                table,
                language,
                column,
                host.column(stmt, i as i32 + 1)?,
                &mut sizes[i],
            )?;
            sizes[columns] = sizes[columns].wrapping_add(n);
        }
    }
    Ok(())
}

pub fn fts3_delete_terms(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    rowid: FunctionValue<'_>,
    sizes: &mut [u32],
) -> DbResult<bool> {
    if sizes.len() <= table.columns.len() {
        return Err(misuse("missing FTS3 delete size counters"));
    }
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_CONTENT_BY_ROWID,
        [rowid.copy_cell()?.into_value()?],
    )?;
    with_reset(host, stmt, |host| {
        if host.step(stmt)? == Fts3Step::Done {
            return Ok(false);
        }
        index_selected_row(host, table, stmt, true, sizes)?;
        Ok(true)
    })
}

pub fn fts3_read_block(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    block_id: i64,
    mode: Fts3BlockRead,
) -> DbResult<Fts3Block> {
    let open = if let Some(blob) = table.open_segments_blob {
        host.reopen_blob(blob, block_id).map(|()| blob)
    } else {
        if table.segments_table.is_empty() {
            table.segments_table = copy(&format_sql(b"%s_segments", &[text(&table.name)])?)?;
        }
        host.open_read_blob(&table.database, &table.segments_table, b"block", block_id)
    };
    let blob = open.map_err(|error| {
        if error.code == ResultCode::ERROR {
            corrupt("missing or invalid FTS3 segment block")
        } else {
            error
        }
    })?;
    table.open_segments_blob = Some(blob);
    let len = host.blob_len(blob)?;
    if mode == Fts3BlockRead::LengthOnly {
        return Ok(Fts3Block {
            len,
            bytes: None,
            partial_len: None,
        });
    }
    let read = if mode == Fts3BlockRead::Chunked && len > FTS3_NODE_CHUNK_THRESHOLD {
        FTS3_NODE_CHUNKSIZE
    } else {
        len
    };
    let mut bytes = zeros(len.checked_add(FTS3_NODE_PADDING).ok_or_else(oom)?, 0)?;
    host.read_blob(blob, 0, &mut bytes[..read])?;
    Ok(Fts3Block {
        len,
        bytes: Some(bytes),
        partial_len: (read < len).then_some(read),
    })
}

pub fn fts3_segments_close(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) {
    if let Some(blob) = table.open_segments_blob.take() {
        host.close_read_blob(blob);
    }
}

enum LeafSource {
    Root(Option<Vec<u8>>),
    Blocks { next: Option<i64> },
    Pending(std::vec::IntoIter<(Vec<u8>, Vec<u8>)>),
}

#[derive(Clone)]
struct DocEntry {
    id: i64,
    positions: Range<usize>,
}

pub(super) struct SegReader {
    pub(super) age: i32,
    lookup: bool,
    first_leaf: i64,
    last_leaf: i64,
    last_block: i64,
    source: LeafSource,
    node: Vec<u8>,
    node_len: usize,
    block_id: i64,
    partial: Option<usize>,
    pub(super) term: Vec<u8>,
    pub(super) doclist: Option<Range<usize>>,
    docid: i64,
    offset: Option<usize>,
    reverse: Vec<DocEntry>,
}

impl SegReader {
    fn new(
        age: i32,
        lookup: bool,
        first_leaf: i64,
        last_leaf: i64,
        last_block: i64,
        source: LeafSource,
    ) -> Self {
        Self {
            age,
            lookup,
            first_leaf,
            last_leaf,
            last_block,
            source,
            node: Vec::new(),
            node_len: 0,
            block_id: 0,
            partial: None,
            term: Vec::new(),
            doclist: None,
            docid: 0,
            offset: None,
            reverse: Vec::new(),
        }
    }

    fn is_pending(&self) -> bool {
        matches!(self.source, LeafSource::Pending(_))
    }

    fn is_root_only(&self) -> bool {
        matches!(self.source, LeafSource::Root(_))
    }
}

pub(super) fn seg(reader: &Fts3SegReader) -> DbResult<&SegReader> {
    reader
        .state()
        .ok_or_else(|| misuse("invalid FTS3 segment reader"))
}

fn seg_mut(reader: &mut Fts3SegReader) -> DbResult<&mut SegReader> {
    reader
        .state_mut()
        .ok_or_else(|| misuse("invalid FTS3 segment reader"))
}

pub fn fts3_seg_reader_is_pending(reader: &Fts3SegReader) -> DbResult<bool> {
    Ok(seg(reader)?.is_pending())
}

pub fn fts3_seg_reader_is_root_only(reader: &Fts3SegReader) -> DbResult<bool> {
    Ok(seg(reader)?.is_root_only())
}

pub fn fts3_seg_reader_new(
    index: i32,
    lookup: bool,
    first_leaf: i64,
    last_leaf: i64,
    last_block: i64,
    root: &[u8],
) -> DbResult<Fts3SegReader> {
    let source = if first_leaf == 0 {
        if last_leaf != 0 {
            return Err(corrupt("invalid FTS3 root-only block range"));
        }
        LeafSource::Root(Some(copy(root)?))
    } else {
        LeafSource::Blocks {
            next: (first_leaf <= last_leaf).then_some(first_leaf),
        }
    };
    Ok(Fts3SegReader::new(SegReader::new(
        index, lookup, first_leaf, last_leaf, last_block, source,
    )))
}

pub fn fts3_seg_reader_free(reader: Fts3SegReader) {
    drop(reader);
}

fn fts3_compare_elem_by_term(
    a: &Fts3HashElem<'_, Fts3PendingList>,
    b: &Fts3HashElem<'_, Fts3PendingList>,
) -> Ordering {
    a.key().cmp(b.key())
}

pub fn fts3_seg_reader_pending(
    table: &Fts3Table,
    index: i32,
    term: &[u8],
    prefix: bool,
) -> DbResult<Option<Fts3SegReader>> {
    let hash = &table
        .indexes
        .get(index as usize)
        .ok_or_else(|| misuse("invalid FTS3 pending index"))?
        .pending;
    let mut selected = Vec::new();
    if prefix {
        for elem in hash.iter().filter(|elem| elem.key().starts_with(term)) {
            selected.try_reserve(1)?;
            selected.push(elem);
        }
        selected.sort_unstable_by(|a, b| fts3_compare_elem_by_term(a, b));
    } else if let Some(elem) = hash.find_elem(term) {
        selected.try_reserve_exact(1)?;
        selected.push(elem);
    }
    if selected.is_empty() {
        return Ok(None);
    }
    let mut entries = Vec::new();
    entries.try_reserve_exact(selected.len())?;
    for elem in selected {
        let list = elem
            .data()
            .state::<PendingList>()
            .ok_or_else(|| misuse("invalid FTS3 pending list"))?;
        entries.push((copy(elem.key())?, copy(list.bytes())?));
    }
    Ok(Some(Fts3SegReader::new(SegReader::new(
        i32::MAX,
        false,
        0,
        0,
        0,
        LeafSource::Pending(entries.into_iter()),
    ))))
}

fn fts3_seg_reader_incr_read(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    reader: &mut SegReader,
) -> DbResult<()> {
    if let Some(start) = reader.partial {
        // Reuse the table's scoped handle, not a handle that would outlive a callback.
        fts3_read_block(host, table, reader.block_id, Fts3BlockRead::LengthOnly)?;
        let blob = table
            .open_segments_blob
            .ok_or_else(|| misuse("missing FTS3 blob handle"))?;
        let end = start
            .saturating_add(FTS3_NODE_CHUNKSIZE)
            .min(reader.node_len);
        host.read_blob(blob, start, &mut reader.node[start..end])?;
        reader.partial = (end < reader.node_len).then_some(end);
    }
    Ok(())
}

fn fts3_seg_reader_require(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    reader: &mut SegReader,
    end: usize,
) -> DbResult<()> {
    let end = end.min(reader.node_len);
    while reader.partial.is_some_and(|loaded| loaded < end) {
        fts3_seg_reader_incr_read(host, table, reader)?;
    }
    Ok(())
}

fn fts3_seg_reader_set_eof(reader: &mut SegReader) {
    reader.node.clear();
    reader.node_len = 0;
    reader.partial = None;
    reader.offset = None;
    reader.doclist = None;
    reader.reverse.clear();
}

fn replace_suffix(term: &mut Vec<u8>, prefix: usize, suffix: &[u8]) -> DbResult<()> {
    term.truncate(prefix);
    term.try_reserve(suffix.len())?;
    term.extend_from_slice(suffix);
    Ok(())
}

fn fts3_seg_reader_next(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    reader: &mut SegReader,
    incremental: bool,
) -> DbResult<()> {
    let mut at = reader.doclist.as_ref().map_or(0, |range| range.end);
    if at >= reader.node_len {
        fts3_seg_reader_set_eof(reader);
        match &mut reader.source {
            LeafSource::Root(root) => {
                if let Some(bytes) = root.take().filter(|bytes| !bytes.is_empty()) {
                    reader.node_len = bytes.len();
                    reader.node = bytes;
                } else {
                    return Ok(());
                }
            }
            LeafSource::Blocks { next } => {
                let Some(block) = *next else { return Ok(()) };
                *next = if block < reader.last_leaf {
                    block.checked_add(1)
                } else {
                    None
                };
                let mode = if incremental {
                    Fts3BlockRead::Chunked
                } else {
                    Fts3BlockRead::Full
                };
                let block_data = fts3_read_block(host, table, block, mode)?;
                reader.block_id = block;
                reader.node_len = block_data.len;
                reader.partial = block_data.partial_len;
                reader.node = block_data
                    .bytes
                    .ok_or_else(|| misuse("missing FTS3 block data"))?;
            }
            LeafSource::Pending(entries) => {
                if let Some((term, data)) = entries.next() {
                    reader.term = term;
                    reader.node_len = data.len();
                    reader.doclist = Some(0..data.len());
                    reader.node = data;
                }
                return Ok(());
            }
        }
        at = 0;
    }

    fts3_seg_reader_require(host, table, reader, at.saturating_add(FTS3_NODE_PADDING))?;
    let prefix = read_size(&reader.node[..reader.node_len], &mut at)?;
    let suffix = read_size(&reader.node[..reader.node_len], &mut at)?;
    if suffix == 0 || prefix > reader.term.len() || suffix > reader.node_len - at {
        return Err(corrupt("invalid FTS3 leaf term"));
    }
    let end_term = at + suffix;
    fts3_seg_reader_require(
        host,
        table,
        reader,
        end_term.saturating_add(FTS3_VARINT_MAX),
    )?;
    replace_suffix(&mut reader.term, prefix, &reader.node[at..end_term])?;
    at = end_term;
    let size = read_size(&reader.node[..reader.node_len], &mut at)?;
    if size == 0 || size > reader.node_len - at {
        return Err(corrupt("invalid FTS3 leaf doclist length"));
    }
    if reader.partial.is_none() && reader.node[at + size - 1] != POS_END {
        return Err(corrupt("unterminated FTS3 doclist"));
    }
    reader.doclist = Some(at..at + size);
    reader.offset = None;
    Ok(())
}

fn position_end(bytes: &[u8], mut at: usize, end: usize) -> DbResult<usize> {
    let mut continuation = false;
    while at < end {
        let byte = bytes[at];
        if byte == POS_END && !continuation {
            return Ok(at);
        }
        continuation = byte >= 0x80;
        at += 1;
    }
    Err(corrupt("unterminated FTS3 position list"))
}

fn fts3_seg_reader_first_docid(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    reader: &mut SegReader,
) -> DbResult<()> {
    let range = reader
        .doclist
        .clone()
        .ok_or_else(|| misuse("missing FTS3 doclist"))?;
    let mut at = range.start;
    if table.descending_index && reader.is_pending() {
        reader.reverse.clear();
        let mut id = 0i64;
        while at < range.end {
            id = id.wrapping_add(read_varint(&reader.node[..range.end], &mut at)? as i64);
            let end = position_end(&reader.node, at, range.end)?;
            reader.reverse.try_reserve(1)?;
            reader.reverse.push(DocEntry {
                id,
                positions: at..end,
            });
            at = end + 1;
        }
        reader.offset = reader.reverse.last().map(|entry| {
            reader.docid = entry.id;
            entry.positions.start
        });
    } else {
        fts3_seg_reader_require(host, table, reader, at.saturating_add(FTS3_VARINT_MAX))?;
        reader.docid = read_varint(&reader.node[..range.end], &mut at)? as i64;
        reader.offset = Some(at);
    }
    Ok(())
}

fn fts3_seg_reader_next_docid(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    reader: &mut SegReader,
) -> DbResult<Range<usize>> {
    let start = reader
        .offset
        .ok_or_else(|| misuse("FTS3 doclist cursor at EOF"))?;
    if table.descending_index && reader.is_pending() {
        let entry = reader
            .reverse
            .pop()
            .ok_or_else(|| corrupt("missing reverse FTS3 docid"))?;
        reader.offset = reader.reverse.last().map(|next| {
            reader.docid = next.id;
            next.positions.start
        });
        return Ok(entry.positions);
    }
    let end = reader
        .doclist
        .as_ref()
        .ok_or_else(|| misuse("missing FTS3 doclist"))?
        .end;
    let mut at = start;
    let mut continuation = false;
    loop {
        if at >= end {
            return Err(corrupt("unterminated FTS3 position list"));
        }
        fts3_seg_reader_require(host, table, reader, at + 1)?;
        let byte = reader.node[at];
        if byte == POS_END && !continuation {
            break;
        }
        continuation = byte >= 0x80;
        at += 1;
    }
    let result = start..at;
    at += 1;
    while at < end {
        fts3_seg_reader_require(host, table, reader, at + 1)?;
        if reader.node[at] != POS_END {
            break;
        }
        at += 1;
    }
    reader.offset = if at == end {
        None
    } else {
        fts3_seg_reader_require(host, table, reader, at.saturating_add(FTS3_VARINT_MAX))?;
        let delta = read_varint(&reader.node[..end], &mut at)? as i64;
        reader.docid = if table.descending_index {
            reader.docid.wrapping_sub(delta)
        } else {
            reader.docid.wrapping_add(delta)
        };
        Some(at)
    };
    Ok(result)
}

pub fn fts3_msr_ovfl(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    _cursor: &mut Fts3Cursor,
    reader: &mut Fts3MultiSegReader,
) -> DbResult<i32> {
    let page_size = usize::try_from(table.page_size)
        .ok()
        .filter(|&size| size != 0)
        .ok_or_else(|| misuse("invalid FTS3 page size"))?;
    let mut count = 0i32;
    for source in &reader.segments {
        let source = seg(source)?;
        if source.is_pending() || source.is_root_only() {
            continue;
        }
        for block in source.first_leaf..=source.last_leaf {
            let len = fts3_read_block(host, table, block, Fts3BlockRead::LengthOnly)?.len;
            if len.saturating_add(35) > page_size {
                count = count.wrapping_add((len.saturating_add(34) / page_size) as i32);
            }
        }
    }
    Ok(count)
}

fn fts3_seg_reader_cmp(a: &SegReader, b: &SegReader) -> Ordering {
    a.doclist
        .is_none()
        .cmp(&b.doclist.is_none())
        .then_with(|| {
            if a.doclist.is_some() && b.doclist.is_some() {
                a.term.cmp(&b.term)
            } else {
                Ordering::Equal
            }
        })
        .then_with(|| b.age.cmp(&a.age))
}

fn fts3_seg_reader_doclist_cmp(a: &SegReader, b: &SegReader) -> Ordering {
    a.offset
        .is_none()
        .cmp(&b.offset.is_none())
        .then_with(|| a.docid.cmp(&b.docid))
        .then_with(|| b.age.cmp(&a.age))
}

fn fts3_seg_reader_doclist_cmp_rev(a: &SegReader, b: &SegReader) -> Ordering {
    a.offset
        .is_none()
        .cmp(&b.offset.is_none())
        .then_with(|| b.docid.cmp(&a.docid))
        .then_with(|| b.age.cmp(&a.age))
}

fn fts3_seg_reader_term_cmp(reader: &SegReader, term: &[u8]) -> Ordering {
    if reader.doclist.is_none() {
        Ordering::Equal
    } else {
        reader.term.as_slice().cmp(term)
    }
}

fn fts3_seg_reader_sort(
    readers: &mut [Fts3SegReader],
    suspect: usize,
    cmp: fn(&SegReader, &SegReader) -> Ordering,
) -> DbResult<()> {
    for from in (0..suspect.min(readers.len().saturating_sub(1))).rev() {
        for i in from..readers.len() - 1 {
            if cmp(seg(&readers[i])?, seg(&readers[i + 1])?) == Ordering::Less {
                break;
            }
            readers.swap(i, i + 1);
        }
    }
    Ok(())
}

fn docid_cmp(descending: bool) -> fn(&SegReader, &SegReader) -> Ordering {
    if descending {
        fts3_seg_reader_doclist_cmp_rev
    } else {
        fts3_seg_reader_doclist_cmp
    }
}

fn column_end(bytes: &[u8], mut at: usize) -> usize {
    let mut continuation = false;
    while let Some(&byte) = bytes.get(at) {
        if byte <= POS_COLUMN && !continuation {
            break;
        }
        continuation = byte >= 0x80;
        at += 1;
    }
    at
}

fn fts3_column_filter(bytes: &mut [u8], column: i32, zero: bool) -> DbResult<Range<usize>> {
    let mut current = 0;
    let mut start = 0;
    let mut positions = 0;
    loop {
        let end = column_end(bytes, positions);
        if column == current {
            if zero {
                bytes[end..].fill(0);
            }
            return Ok(start..end);
        }
        if end == bytes.len() {
            return Ok(end..end);
        }
        if bytes[end] != POS_COLUMN {
            return Err(corrupt("invalid FTS3 column marker"));
        }
        start = end;
        positions = end + 1;
        current = read_size(bytes, &mut positions)? as i32;
    }
}

fn append_first_positions(output: &mut Vec<u8>, delta: u64, positions: &[u8]) -> DbResult<bool> {
    let init = output.len();
    let mut at = 0;
    if positions.first() == Some(&2) {
        put_varint(output, delta);
        output.push(2);
    }
    at = column_end(positions, at);
    while at < positions.len() {
        if positions[at] != POS_COLUMN {
            return Err(corrupt("invalid FTS3 column marker"));
        }
        at += 1;
        let column = read_varint(positions, &mut at)?;
        if positions.get(at) == Some(&2) {
            if output.len() == init {
                put_varint(output, delta);
            }
            output.push(POS_COLUMN);
            put_varint(output, column);
            output.push(2);
        }
        at = column_end(positions, at);
    }
    if output.len() != init {
        output.push(POS_END);
    }
    Ok(output.len() != init)
}

fn fts3_grow_seg_reader_buffer(buffer: &mut Vec<u8>, required: usize) -> DbResult<()> {
    if required > buffer.capacity() {
        let size = required.checked_mul(2).ok_or_else(oom)?;
        buffer.try_reserve_exact(size - buffer.len())?;
    }
    Ok(())
}

fn fts3_msr_buffer_data(buffer: &mut Vec<u8>, data: &[u8]) -> DbResult<()> {
    let size = data.len().checked_add(FTS3_NODE_PADDING).ok_or_else(oom)?;
    buffer.clear();
    fts3_grow_seg_reader_buffer(buffer, size)?;
    buffer.extend_from_slice(data);
    buffer.resize(size, 0);
    Ok(())
}

fn read_latest_docid(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    readers: &mut [Fts3SegReader],
) -> DbResult<(i64, Range<usize>, usize)> {
    let reader = seg_mut(&mut readers[0])?;
    let id = reader.docid;
    let positions = fts3_seg_reader_next_docid(host, table, reader)?;
    let mut advanced = 1;
    for next in &mut readers[1..] {
        let reader = seg_mut(next)?;
        if reader.offset.is_none() || reader.docid != id {
            break;
        }
        fts3_seg_reader_next_docid(host, table, reader)?;
        advanced += 1;
    }
    Ok((id, positions, advanced))
}

pub fn fts3_msr_incr_next<'a>(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &'a mut Fts3MultiSegReader,
) -> DbResult<Option<(i64, &'a [u8])>> {
    Ok(fts3_msr_incr_next_with_source(host, table, cursor)?.map(|(id, bytes, _)| (id, bytes)))
}

type IncrPosting<'a> = (i64, &'a [u8], Option<SegmentPosition>);

pub(crate) fn fts3_msr_incr_next_with_source<'a>(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &'a mut Fts3MultiSegReader,
) -> DbResult<Option<IncrPosting<'a>>> {
    let readers = cursor
        .segments
        .get_mut(..cursor.advance_count)
        .ok_or_else(|| misuse("invalid FTS3 advance count"))?;
    if readers.is_empty() {
        return Ok(None);
    }
    while seg(&readers[0])?.offset.is_some() {
        let (id, positions, advanced) = read_latest_docid(host, table, readers)?;
        let reader = seg(&readers[0])?;
        let age = (!reader.is_pending()).then_some(reader.age);
        fts3_msr_buffer_data(&mut cursor.buffer, &reader.node[positions.clone()])?;
        fts3_seg_reader_sort(readers, advanced, docid_cmp(table.descending_index))?;
        let filtered = if cursor.column_filter >= 0 {
            fts3_column_filter(
                &mut cursor.buffer[..positions.len()],
                cursor.column_filter,
                true,
            )?
        } else {
            0..positions.len()
        };
        if !filtered.is_empty() {
            // SQLite copies to the transient buffer if the first reader after sorting is pending.
            let source = if seg(&readers[0])?.is_pending() {
                None
            } else {
                age.map(|age| SegmentPosition {
                    age,
                    range: positions.start + filtered.start..positions.end + 1,
                })
            };
            return Ok(Some((id, &cursor.buffer[filtered], source)));
        }
    }
    Ok(None)
}

pub(crate) fn fts3_msr_trim_posting(
    cursor: &mut Fts3MultiSegReader,
    source: &SegmentPosition,
    selected: &[u8],
) -> DbResult<()> {
    // The segment sort may have moved the reader since it supplied this posting.
    for reader in &mut cursor.segments {
        let reader = seg_mut(reader)?;
        if reader.age == source.age {
            let positions = reader
                .node
                .get_mut(source.range.clone())
                .filter(|positions| positions.len() >= selected.len())
                .ok_or_else(|| corrupt("invalid FTS3 segment posting range"))?;
            positions[..selected.len()].copy_from_slice(selected);
            positions[selected.len()..].fill(POS_END);
            return Ok(());
        }
    }
    Err(corrupt("missing FTS3 segment posting reader"))
}

fn fts3_seg_reader_start_at(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    readers: &mut [Fts3SegReader],
    restart: bool,
    term: Option<&[u8]>,
) -> DbResult<()> {
    if !restart {
        for reader in readers.iter_mut() {
            let reader = seg_mut(reader)?;
            loop {
                fts3_seg_reader_next(host, table, reader, false)?;
                if let Some(term) = term {
                    match fts3_seg_reader_term_cmp(reader, term) {
                        Ordering::Less => continue,
                        Ordering::Greater if reader.lookup => fts3_seg_reader_set_eof(reader),
                        _ => {}
                    }
                }
                break;
            }
        }
    }
    fts3_seg_reader_sort(readers, readers.len(), fts3_seg_reader_cmp)
}

pub fn fts3_seg_reader_start(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3MultiSegReader,
    filter: Fts3SegFilter,
) -> DbResult<()> {
    cursor.filter = Some(filter);
    let term = cursor.filter.as_ref().and_then(|f| f.term.as_deref());
    fts3_seg_reader_start_at(host, table, &mut cursor.segments, cursor.restart, term)
}

pub fn fts3_msr_incr_start(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3MultiSegReader,
    column: i32,
    term: &[u8],
) -> DbResult<()> {
    fts3_seg_reader_start_at(
        host,
        table,
        &mut cursor.segments,
        cursor.restart,
        Some(term),
    )?;
    let mut count = 0;
    for reader in &mut cursor.segments {
        let reader = seg_mut(reader)?;
        if reader.doclist.is_none() || reader.term != term {
            break;
        }
        fts3_seg_reader_first_docid(host, table, reader)?;
        count += 1;
    }
    cursor.advance_count = count;
    cursor.column_filter = column;
    fts3_seg_reader_sort(
        &mut cursor.segments[..count],
        count,
        docid_cmp(table.descending_index),
    )
}

pub fn fts3_msr_incr_restart(cursor: &mut Fts3MultiSegReader) -> DbResult<()> {
    cursor.advance_count = 0;
    cursor.restart = true;
    for reader in &mut cursor.segments {
        let reader = seg_mut(reader)?;
        reader.offset = None;
        reader.docid = 0;
        reader.reverse.clear();
    }
    Ok(())
}

pub fn fts3_seg_reader_step(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    cursor: &mut Fts3MultiSegReader,
) -> DbResult<Fts3Step> {
    let filter = cursor
        .filter
        .as_ref()
        .ok_or_else(|| misuse("FTS3 reader has no filter"))?;
    let flags = filter.flags;
    let ignore_empty = flags & FTS3_SEGMENT_IGNORE_EMPTY != 0;
    let require_pos = flags & FTS3_SEGMENT_REQUIRE_POS != 0;
    let first = flags & FTS3_SEGMENT_FIRST != 0;
    let readers = &mut cursor.segments;
    loop {
        let advance = readers
            .get_mut(..cursor.advance_count)
            .ok_or_else(|| misuse("invalid FTS3 advance count"))?;
        for reader in advance {
            let reader = seg_mut(reader)?;
            if reader.lookup {
                fts3_seg_reader_set_eof(reader);
            } else {
                fts3_seg_reader_next(host, table, reader, false)?;
            }
        }
        fts3_seg_reader_sort(readers, cursor.advance_count, fts3_seg_reader_cmp)?;
        cursor.advance_count = 0;
        let Some(reader) = readers.first() else {
            return Ok(Fts3Step::Done);
        };
        let reader = seg(reader)?;
        let Some(doclist) = reader.doclist.clone() else {
            return Ok(Fts3Step::Done);
        };
        cursor.term.clear();
        cursor.term.try_reserve(reader.term.len())?;
        cursor.term.extend_from_slice(&reader.term);
        if let Some(term) = filter.term.as_deref() {
            if flags & FTS3_SEGMENT_SCAN == 0
                && (!cursor.term.starts_with(term)
                    || (flags & FTS3_SEGMENT_PREFIX == 0 && cursor.term != term))
            {
                return Ok(Fts3Step::Done);
            }
        }
        let mut count = 1;
        for next in &readers[1..] {
            let next = seg(next)?;
            if next.doclist.is_none() || next.term != cursor.term {
                break;
            }
            count += 1;
        }
        cursor.advance_count = count;
        cursor.doclist.clear();
        if count == 1
            && require_pos
            && !ignore_empty
            && !first
            && flags & FTS3_SEGMENT_COLUMN_FILTER == 0
            && (!table.descending_index || !reader.is_pending())
        {
            cursor.doclist.try_reserve(doclist.len())?;
            cursor.doclist.extend_from_slice(&reader.node[doclist]);
            return Ok(Fts3Step::Row);
        }
        let matching = &mut readers[..count];
        for reader in matching.iter_mut() {
            fts3_seg_reader_first_docid(host, table, seg_mut(reader)?)?;
        }
        let cmp = docid_cmp(table.descending_index);
        fts3_seg_reader_sort(matching, count, cmp)?;
        let mut previous = 0i64;
        while seg(&matching[0])?.offset.is_some() {
            let (id, positions, advanced) = read_latest_docid(host, table, matching)?;
            let bytes = &mut seg_mut(&mut matching[0])?.node[positions];
            let bytes = if flags & FTS3_SEGMENT_COLUMN_FILTER != 0 {
                let filtered = fts3_column_filter(bytes, filter.column, false)?;
                &bytes[filtered]
            } else {
                bytes
            };
            if !ignore_empty || !bytes.is_empty() {
                let delta = if !cursor.doclist.is_empty() && table.descending_index {
                    if previous <= id {
                        return Err(corrupt("out-of-order descending FTS3 docid"));
                    }
                    previous.wrapping_sub(id)
                } else {
                    if !cursor.doclist.is_empty() && previous >= id {
                        return Err(corrupt("out-of-order FTS3 docid"));
                    }
                    id.wrapping_sub(previous)
                } as u64;
                let need = bytes
                    .len()
                    .checked_add(FTS3_VARINT_MAX + 1 + FTS3_NODE_PADDING)
                    .and_then(|n| n.checked_add(cursor.doclist.len()))
                    .ok_or_else(oom)?;
                fts3_grow_seg_reader_buffer(&mut cursor.doclist, need)?;
                if first {
                    if append_first_positions(&mut cursor.doclist, delta, bytes)? {
                        previous = id;
                    }
                } else {
                    put_varint(&mut cursor.doclist, delta);
                    previous = id;
                    if require_pos {
                        cursor.doclist.extend_from_slice(bytes);
                        cursor.doclist.push(POS_END);
                    }
                }
            }
            fts3_seg_reader_sort(matching, advanced, cmp)?;
        }
        if !cursor.doclist.is_empty() {
            return Ok(Fts3Step::Row);
        }
    }
}

pub fn fts3_seg_reader_finish(cursor: &mut Fts3MultiSegReader) {
    cursor.segments = Vec::new();
    cursor.buffer = Vec::new();
    cursor.doclist = Vec::new();
    cursor.term = Vec::new();
    cursor.filter = None;
    cursor.advance_count = 0;
    cursor.restart = false;
}

pub fn fts3_write_segment(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    block: i64,
    data: Option<&[u8]>,
) -> DbResult<()> {
    let blob = match data {
        Some(data) => Value::Blob(copy(data)?),
        None => Value::Null,
    };
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_INSERT_SEGMENTS,
        [Value::Integer(block), blob],
    )?;
    let result = with_reset(host, stmt, |host| host.step(stmt).map(|_| ()));
    let clear = host.bind(stmt, 2, Value::Null);
    result.and(clear)
}

pub fn fts3_max_level(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<i32> {
    Ok(select_number(host, table, SQL_SELECT_MXLEVEL, [])?.unwrap_or(0) as i32)
}

#[derive(Debug)]
pub struct SegdirEntry<'a> {
    pub level: i64,
    pub index: i32,
    pub first: i64,
    pub last_leaf: i64,
    pub last: i64,
    pub leaf_bytes: i64,
    pub root: &'a [u8],
}

pub fn fts3_write_segdir(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    entry: SegdirEntry<'_>,
) -> DbResult<()> {
    let end = if entry.leaf_bytes == 0 {
        Value::Integer(entry.last)
    } else {
        let sql = format_sql(
            b"%lld %lld",
            &[
                PrintfArg::Integer(entry.last),
                PrintfArg::Integer(entry.leaf_bytes),
            ],
        )?;
        Value::Text {
            bytes: copy(&sql)?,
            encoding: Encoding::Utf8,
        }
    };
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_INSERT_SEGDIR,
        [
            Value::Integer(entry.level),
            Value::Integer(i64::from(entry.index)),
            Value::Integer(entry.first),
            Value::Integer(entry.last_leaf),
            end,
            Value::Blob(copy(entry.root)?),
        ],
    )?;
    let result = with_reset(host, stmt, |host| host.step(stmt).map(|_| ()));
    let clear = host.bind(stmt, 6, Value::Null);
    result.and(clear)
}

pub fn fts3_prefix_compress(previous: &[u8], next: &[u8]) -> usize {
    previous
        .iter()
        .zip(next)
        .take_while(|(a, b)| a == b)
        .count()
}

const INTERIOR_HEADER: usize = 1 + FTS3_VARINT_MAX;

#[derive(Default)]
pub struct SegmentNode {
    entries: usize,
    terms: Vec<u8>,
    last_term: Vec<u8>,
}

fn fts3_node_add_term(
    tree: &mut Vec<Vec<SegmentNode>>,
    node_size: usize,
    term: &[u8],
) -> DbResult<()> {
    for height in 0.. {
        if height == 127 {
            return Err(corrupt("FTS3 segment tree is too tall"));
        }
        if height == tree.len() {
            tree.try_reserve(1)?;
            tree.push(Vec::new());
        }
        let layer = &mut tree[height];
        if layer.is_empty() {
            layer.try_reserve(1)?;
            layer.push(SegmentNode::default());
        }
        let node = layer.last_mut().expect("layer initialized above");
        let prefix = fts3_prefix_compress(&node.last_term, term);
        let suffix = &term[prefix..];
        if suffix.is_empty() {
            return Err(corrupt("invalid FTS3 interior separator"));
        }
        let extra = varint_len(prefix as u64) + varint_len(suffix.len() as u64) + suffix.len();
        if node.entries == 0
            || INTERIOR_HEADER
                .saturating_add(node.terms.len())
                .saturating_add(extra)
                <= node_size
        {
            node.terms.try_reserve(extra)?;
            if node.entries != 0 {
                put_varint(&mut node.terms, prefix as u64);
            }
            put_varint(&mut node.terms, suffix.len() as u64);
            node.terms.extend_from_slice(suffix);
            node.entries += 1;
            replace_suffix(&mut node.last_term, prefix, suffix)?;
            return Ok(());
        }
        // A split key belongs to the parent, not to the new right sibling.
        layer.try_reserve(1)?;
        layer.push(SegmentNode::default());
    }
    unreachable!()
}

fn fts3_tree_finish_node(node: &SegmentNode, height: u8, left: i64) -> DbResult<Vec<u8>> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(
        INTERIOR_HEADER
            .checked_add(node.terms.len())
            .ok_or_else(oom)?,
    )?;
    bytes.push(height);
    put_varint(&mut bytes, left as u64);
    bytes.extend_from_slice(&node.terms);
    Ok(bytes)
}

pub(super) fn next_block(block: i64) -> DbResult<i64> {
    block
        .checked_add(1)
        .ok_or_else(|| corrupt("FTS3 block number overflow"))
}

fn fts3_node_write(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    tree: &[Vec<SegmentNode>],
    mut left: i64,
    mut free: i64,
) -> DbResult<(i64, Vec<u8>)> {
    for (layer, nodes) in tree.iter().enumerate() {
        let height = (layer + 1) as u8;
        if layer + 1 == tree.len() {
            if let [root] = nodes.as_slice() {
                return Ok((free - 1, fts3_tree_finish_node(root, height, left)?));
            }
            break;
        }
        let next_layer = free;
        for node in nodes {
            let bytes = fts3_tree_finish_node(node, height, left)?;
            fts3_write_segment(host, table, free, Some(&bytes))?;
            free = next_block(free)?;
            left = left
                .checked_add(node.entries as i64 + 1)
                .ok_or_else(|| corrupt("FTS3 child block overflow"))?;
        }
        if left != next_layer {
            return Err(corrupt("invalid FTS3 interior child count"));
        }
        left = next_layer;
    }
    Err(corrupt("invalid FTS3 interior tree"))
}

fn fts3_node_free(tree: Vec<Vec<SegmentNode>>) {
    drop(tree);
}

pub struct SegmentWriter {
    tree: Vec<Vec<SegmentNode>>,
    first: i64,
    free: i64,
    last_term: Vec<u8>,
    leaf: Vec<u8>,
    leaf_bytes: i64,
}

pub(super) fn leaf_entry_size(prefix: usize, suffix: usize, doclist: usize) -> DbResult<usize> {
    suffix
        .checked_add(doclist)
        .and_then(|n| {
            n.checked_add(
                varint_len(prefix as u64) + varint_len(suffix as u64) + varint_len(doclist as u64),
            )
        })
        .ok_or_else(oom)
}

pub fn fts3_seg_writer_add(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    writer: &mut Option<SegmentWriter>,
    term: &[u8],
    doclist: &[u8],
) -> DbResult<()> {
    let node_size = usize::try_from(table.node_size)
        .ok()
        .filter(|&size| size > 0)
        .ok_or_else(|| misuse("invalid FTS3 segment node size"))?;
    let writer = if let Some(writer) = writer {
        writer
    } else {
        let mut leaf = Vec::new();
        leaf.try_reserve_exact(node_size)?;
        let first = select_number(host, table, SQL_NEXT_SEGMENTS_ID, [])?
            .ok_or_else(|| corrupt("missing FTS3 next block id"))?;
        writer.insert(SegmentWriter {
            tree: Vec::new(),
            first,
            free: first,
            last_term: Vec::new(),
            leaf,
            leaf_bytes: 0,
        })
    };
    let mut prefix = fts3_prefix_compress(&writer.last_term, term);
    if prefix == term.len() || doclist.is_empty() {
        return Err(corrupt("invalid FTS3 segment leaf entry"));
    }
    let mut need = leaf_entry_size(prefix, term.len() - prefix, doclist.len())?;
    if !writer.leaf.is_empty() && writer.leaf.len().saturating_add(need) > node_size {
        let block = writer.free;
        writer.free = next_block(block)?;
        fts3_write_segment(host, table, block, Some(&writer.leaf))?;
        table.leaf_blocks_added = table.leaf_blocks_added.wrapping_add(1);
        fts3_node_add_term(&mut writer.tree, node_size, &term[..prefix + 1])?;
        writer.leaf.clear();
        prefix = 0;
        need = leaf_entry_size(0, term.len(), doclist.len())?;
    }
    writer.leaf.try_reserve(need)?;
    put_varint(&mut writer.leaf, prefix as u64);
    put_varint(&mut writer.leaf, (term.len() - prefix) as u64);
    writer.leaf.extend_from_slice(&term[prefix..]);
    put_varint(&mut writer.leaf, doclist.len() as u64);
    writer.leaf.extend_from_slice(doclist);
    writer.leaf_bytes = writer
        .leaf_bytes
        .checked_add(i64::try_from(need).map_err(|_| oom())?)
        .ok_or_else(oom)?;
    replace_suffix(&mut writer.last_term, prefix, &term[prefix..])
}

pub fn fts3_seg_writer_flush(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    writer: &SegmentWriter,
    level: i64,
    index: i32,
) -> DbResult<()> {
    let result = (|| {
        let entry = SegdirEntry {
            level,
            index,
            first: 0,
            last_leaf: 0,
            last: 0,
            leaf_bytes: writer.leaf_bytes,
            root: &writer.leaf,
        };
        if writer.tree.is_empty() {
            fts3_write_segdir(host, table, entry)
        } else {
            let free = next_block(writer.free)?;
            fts3_write_segment(host, table, writer.free, Some(&writer.leaf))?;
            let (last, root) = fts3_node_write(host, table, &writer.tree, writer.first, free)?;
            fts3_write_segdir(
                host,
                table,
                SegdirEntry {
                    first: writer.first,
                    last_leaf: writer.free,
                    last,
                    root: &root,
                    ..entry
                },
            )
        }
    })();
    table.leaf_blocks_added = table.leaf_blocks_added.wrapping_add(1);
    result
}

pub fn fts3_seg_writer_free(writer: SegmentWriter) {
    fts3_node_free(writer.tree);
}

pub fn fts3_is_empty(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    rowid: FunctionValue<'_>,
) -> DbResult<bool> {
    if table.content_table.is_some() {
        return Ok(false);
    }
    Ok(select_number(
        host,
        table,
        SQL_IS_EMPTY,
        [rowid.copy_cell()?.into_value()?],
    )?
    .unwrap_or(0)
        != 0)
}

fn fts3_segment_max_level(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    index: i32,
) -> DbResult<i64> {
    let bounds = level_bounds(table, language, index)?;
    Ok(select_number(host, table, SQL_SELECT_SEGDIR_MAX_LEVEL, bounds)?.unwrap_or(0))
}

pub fn fts3_segment_is_max_level(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
) -> DbResult<bool> {
    let span = u64::from(FTS3_SEGDIR_MAXLEVEL as u32);
    let last = ((level as u64 / span) + 1).wrapping_mul(span) as i64;
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_SEGDIR_MAX_LEVEL,
        [Value::Integer(next_block(level)?), Value::Integer(last)],
    )?;
    with_reset(host, stmt, |host| {
        Ok(host.step(stmt)? == Fts3Step::Row && host.column(stmt, 0)?.is_null())
    })
}

pub fn fts3_delete_segment(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    reader: &Fts3SegReader,
) -> DbResult<()> {
    let reader = seg(reader)?;
    if reader.first_leaf != 0 {
        fts3_sql_exec(
            host,
            table,
            SQL_DELETE_SEGMENTS_RANGE,
            [
                Value::Integer(reader.first_leaf),
                Value::Integer(reader.last_block),
            ],
        )?;
    }
    Ok(())
}

fn fts3_delete_segdir(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    index: i32,
    level: i32,
    readers: &[Fts3SegReader],
) -> DbResult<()> {
    for reader in readers {
        fts3_delete_segment(host, table, reader)?;
    }
    if level == FTS3_SEGCURSOR_ALL {
        let bounds = level_bounds(table, language, index)?;
        fts3_sql_exec(host, table, SQL_DELETE_SEGDIR_RANGE, bounds)
    } else {
        let level = get_absolute_level(table, language, index, level)?;
        fts3_sql_exec(
            host,
            table,
            SQL_DELETE_SEGDIR_LEVEL,
            [Value::Integer(level)],
        )
    }
}

fn decimal(bytes: &[u8], offset: &mut usize, limit: Option<u64>) -> Option<u64> {
    let mut value = 0u64;
    while let Some(&byte @ b'0'..=b'9') = bytes.get(*offset) {
        value = value.wrapping_mul(10).wrapping_add(u64::from(byte - b'0'));
        if limit.is_some_and(|limit| value > limit) {
            return None;
        }
        *offset += 1;
    }
    Some(value)
}

pub fn fts3_read_end_block_field(value: FunctionValue<'_>) -> DbResult<Option<(i64, i64)>> {
    let mut cell = value.copy_cell()?;
    let Some(bytes) = cell.value_text(Encoding::Utf8)? else {
        return Ok(None);
    };
    let mut at = 0;
    let block = decimal(bytes, &mut at, None).unwrap_or(0) as i64;
    while bytes.get(at) == Some(&b' ') {
        at += 1;
    }
    let negative = bytes.get(at) == Some(&b'-');
    at += usize::from(negative);
    let size = match decimal(bytes, &mut at, Some(FTS3_MAX_LEAFDATA)) {
        Some(size) if negative => -(size as i64),
        Some(size) => size as i64,
        None => i64::MIN,
    };
    Ok(Some((block, size)))
}

pub fn fts3_promote_segments(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    size: i64,
) -> DbResult<()> {
    let span = i64::from(FTS3_SEGDIR_MAXLEVEL);
    let last = level - level % span + span - 1;
    let limit = size
        .checked_mul(3)
        .ok_or_else(|| corrupt("invalid FTS3 segment size"))?
        / 2;
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_LEVEL_RANGE2,
        [Value::Integer(next_block(level)?), Value::Integer(last)],
    )?;
    let promote = with_reset(host, stmt, |host| {
        let mut seen = false;
        while host.step(stmt)? == Fts3Step::Row {
            if !fts3_read_end_block_field(host.column(stmt, 2)?)?
                .is_some_and(|(_, count)| count > 0 && count <= limit)
            {
                return Ok(false);
            }
            seen = true;
        }
        Ok(seen)
    })?;
    if !promote {
        return Ok(());
    }
    let update = fts3_sql_stmt(host, table, SQL_UPDATE_LEVEL_IDX, [])?;
    let move_back = fts3_sql_stmt(host, table, SQL_UPDATE_LEVEL, [])?;
    with_reset(host, stmt, |host| {
        host.bind(stmt, 1, Value::Integer(level))?;
        let mut index = 0i64;
        while host.step(stmt)? == Fts3Step::Row {
            let old_level = host.column(stmt, 0)?.int_value() as i32;
            let old_index = host.column(stmt, 1)?.int_value() as i32;
            with_reset(host, update, |host| {
                host.bind(update, 1, Value::Integer(index))?;
                host.bind(update, 2, Value::Integer(i64::from(old_level)))?;
                host.bind(update, 3, Value::Integer(i64::from(old_index)))?;
                host.step(update).map(|_| ())
            })?;
            index += 1;
        }
        Ok(())
    })?;
    with_reset(host, move_back, |host| {
        host.bind(move_back, 1, Value::Integer(level))?;
        host.step(move_back).map(|_| ())
    })
}

pub(super) fn new_multi_reader() -> Fts3MultiSegReader {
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

pub(super) fn column_blob(value: FunctionValue<'_>) -> DbResult<Vec<u8>> {
    let mut cell = value.copy_cell()?;
    cell.expand_blob()?;
    match cell.into_value()? {
        Value::Null | Value::NoChange => Ok(Vec::new()),
        Value::Blob(bytes) | Value::Text { bytes, .. } => Ok(bytes),
        _ => {
            let mut cell = value.copy_cell()?;
            copy(cell.value_text(Encoding::Utf8)?.unwrap_or_default())
        }
    }
}

pub(super) fn load_disk_readers(
    host: &mut dyn Fts3SqlHost,
    stmt: StatementId,
    cursor: &mut Fts3MultiSegReader,
    limit: Option<usize>,
) -> DbResult<()> {
    with_reset(host, stmt, |host| {
        let mut n = 0;
        while host.step(stmt)? == Fts3Step::Row && limit != Some(n) {
            let first = host.column(stmt, 1)?.int_value();
            let last_leaf = host.column(stmt, 2)?.int_value();
            let last = host.column(stmt, 3)?.int_value();
            let root = if first == 0 {
                column_blob(host.column(stmt, 4)?)?
            } else {
                Vec::new()
            };
            let age = if limit.is_some() {
                n
            } else {
                cursor.segments.len() + 1
            };
            let age = i32::try_from(age).map_err(|_| corrupt("too many FTS3 segments"))?;
            cursor.segments.try_reserve(1)?;
            cursor.segments.push(fts3_seg_reader_new(
                age, false, first, last_leaf, last, &root,
            )?);
            n += 1;
        }
        Ok(())
    })
}

pub fn fts3_incrmerge_csr(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    level: i64,
    count: usize,
) -> DbResult<Fts3MultiSegReader> {
    let mut cursor = new_multi_reader();
    cursor.segments.try_reserve_exact(count)?;
    let stmt = fts3_sql_stmt(host, table, SQL_SELECT_LEVEL, [Value::Integer(level)])?;
    load_disk_readers(host, stmt, &mut cursor, Some(count))?;
    Ok(cursor)
}

/// Optional diagnostic; normal builds do not call it.
pub fn fts3_log_merge(segments: i32, absolute_level: i64) -> DbResult<()> {
    sqlite3_log(
        ResultCode::OK,
        b"%d-way merge from level %d",
        &[
            PrintfArg::Integer(i64::from(segments)),
            PrintfArg::Integer(i64::from(absolute_level as i32)),
        ],
        &mut Default::default(),
    )
}

pub fn fts3_allocate_segdir_idx(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    index: i32,
    level: i32,
) -> DbResult<i32> {
    if !(0..FTS3_SEGDIR_MAXLEVEL).contains(&level) {
        return Err(corrupt("FTS3 segment level out of range"));
    }
    let absolute = get_absolute_level(table, language, index, level)?;
    let next = select_number(
        host,
        table,
        SQL_NEXT_SEGMENT_INDEX,
        [Value::Integer(absolute)],
    )?
    .unwrap_or(0) as i32;
    if next >= table.merge_count() as i32 {
        // The upstream merge log is disabled in the default profile.
        fts3_segment_merge(host, table, language, index, level)?;
        Ok(0)
    } else {
        Ok(next)
    }
}

fn fts3_segment_merge(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    language: i32,
    index: i32,
    level: i32,
) -> DbResult<Fts3OptimizeOutcome> {
    let pending = level == FTS3_SEGCURSOR_PENDING;
    let all = level == FTS3_SEGCURSOR_ALL;
    let mut cursor = new_multi_reader();
    // Full merges never seek inside an interior node; scan the full leaf range.
    if (pending || all) && table.previous_language_id == language {
        if let Some(reader) = fts3_seg_reader_pending(table, index, &[], true)? {
            cursor.segments.try_reserve(1)?;
            cursor.segments.push(reader);
        }
    }
    if !pending {
        let stmt = fts3_all_segdirs(host, table, language, index, level)?;
        load_disk_readers(host, stmt, &mut cursor, None)?;
    }
    if cursor.segments.is_empty() {
        return Ok(Fts3OptimizeOutcome::Optimized);
    }
    let max_level = if pending {
        0
    } else {
        fts3_segment_max_level(host, table, language, index)?
    };
    let (destination, slot, ignore_empty) = if all {
        if cursor.segments.len() == 1 && !fts3_seg_reader_is_pending(&cursor.segments[0])? {
            return Ok(Fts3OptimizeOutcome::AlreadyOptimal);
        }
        (max_level, 0, true)
    } else {
        let destination = get_absolute_level(table, language, index, level + 1)?;
        let slot = fts3_allocate_segdir_idx(host, table, language, index, level + 1)?;
        (destination, slot, !pending && destination > max_level)
    };
    let flags = FTS3_SEGMENT_REQUIRE_POS
        | if ignore_empty {
            FTS3_SEGMENT_IGNORE_EMPTY
        } else {
            0
        };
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
    let mut writer = None;
    while fts3_seg_reader_step(host, table, &mut cursor)? == Fts3Step::Row {
        fts3_seg_writer_add(host, table, &mut writer, &cursor.term, &cursor.doclist)?;
    }
    if !pending {
        fts3_delete_segdir(host, table, language, index, level, &cursor.segments)?;
    }
    if let Some(writer) = writer {
        fts3_seg_writer_flush(host, table, &writer, destination, slot)?;
        if pending || destination < max_level {
            fts3_promote_segments(host, table, destination, writer.leaf_bytes)?;
        }
        fts3_seg_writer_free(writer);
    }
    fts3_seg_reader_finish(&mut cursor);
    Ok(Fts3OptimizeOutcome::Optimized)
}

pub fn fts3_pending_terms_flush(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    for index in 0..table.indexes.len() {
        fts3_segment_merge(
            host,
            table,
            table.previous_language_id,
            index as i32,
            FTS3_SEGCURSOR_PENDING,
        )?;
    }
    if table.stat_table != StatTable::Absent
        && table.auto_incremental_merge == 0xff
        && table.leaf_blocks_added > 0
    {
        let mode = select_number(
            host,
            table,
            SQL_SELECT_STAT,
            [Value::Integer(FTS_STAT_AUTOINCRMERGE)],
        )?
        .unwrap_or(0) as i32;
        table.auto_incremental_merge = if mode == 1 { 8 } else { mode };
    }
    fts3_pending_terms_clear(table);
    Ok(())
}

pub fn fts3_encode_int_array(values: &[u32]) -> DbResult<Vec<u8>> {
    let mut encoded = Vec::new();
    encoded.try_reserve_exact(values.len().checked_mul(5).ok_or_else(oom)?)?;
    for &value in values {
        put_varint(&mut encoded, u64::from(value));
    }
    Ok(encoded)
}

pub fn fts3_decode_int_array(bytes: &[u8], output: &mut [u32]) -> DbResult<()> {
    output.fill(0);
    if !bytes.last().is_some_and(|byte| *byte < 0x80) {
        return Ok(());
    }
    let mut at = 0;
    for value in output {
        if at == bytes.len() {
            break;
        }
        *value = read_varint(bytes, &mut at)? as u32;
    }
    Ok(())
}

pub fn fts3_insert_docsize(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    sizes: &[u32],
) -> DbResult<()> {
    let sizes = sizes
        .get(..table.columns.len())
        .ok_or_else(|| misuse("missing FTS3 docsize columns"))?;
    fts3_sql_exec(
        host,
        table,
        SQL_REPLACE_DOCSIZE,
        [
            Value::Integer(table.previous_docid),
            Value::Blob(fts3_encode_int_array(sizes)?),
        ],
    )
}

pub fn fts3_update_doc_totals(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    inserted: &[u32],
    deleted: &[u32],
    delta: i32,
) -> DbResult<()> {
    let columns = table.columns.len() + 1;
    if inserted.len() < columns || deleted.len() < columns {
        return Err(misuse("missing FTS3 doctotal columns"));
    }
    let mut totals = zeros(columns + 1, 0u32)?;
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_SELECT_STAT,
        [Value::Integer(FTS_STAT_DOCTOTAL)],
    )?;
    with_reset(host, stmt, |host| {
        if host.step(stmt)? == Fts3Step::Row {
            fts3_decode_int_array(&column_blob(host.column(stmt, 0)?)?, &mut totals)?;
        }
        Ok(())
    })?;
    totals[0] = if delta < 0 {
        totals[0].saturating_sub(delta.unsigned_abs())
    } else {
        totals[0].wrapping_add(delta as u32)
    };
    for i in 0..columns {
        totals[i + 1] = totals[i + 1]
            .wrapping_add(inserted[i])
            .saturating_sub(deleted[i]);
    }
    let stmt = fts3_sql_stmt(
        host,
        table,
        SQL_REPLACE_STAT,
        [
            Value::Integer(FTS_STAT_DOCTOTAL),
            Value::Blob(fts3_encode_int_array(&totals)?),
        ],
    )?;
    let result = with_reset(host, stmt, |host| host.step(stmt).map(|_| ()));
    let clear = host.bind(stmt, 2, Value::Null);
    result.and(clear)
}

pub fn fts3_do_optimize(
    host: &mut dyn Fts3SqlHost,
    table: &mut Fts3Table,
    return_done: bool,
) -> DbResult<Fts3OptimizeOutcome> {
    let result = (|| {
        fts3_pending_terms_flush(host, table)?;
        let stmt = fts3_sql_stmt(
            host,
            table,
            SQL_SELECT_ALL_LANGID,
            [
                Value::Integer(i64::from(table.previous_language_id)),
                Value::Integer(table.indexes.len() as i64),
            ],
        )?;
        with_reset(host, stmt, |host| {
            let mut already = false;
            while host.step(stmt)? == Fts3Step::Row {
                let language = host.column(stmt, 0)?.int_value() as i32;
                for index in 0..table.indexes.len() {
                    already |= fts3_segment_merge(
                        host,
                        table,
                        language,
                        index as i32,
                        FTS3_SEGCURSOR_ALL,
                    )? == Fts3OptimizeOutcome::AlreadyOptimal;
                }
            }
            Ok(if already && return_done {
                Fts3OptimizeOutcome::AlreadyOptimal
            } else {
                Fts3OptimizeOutcome::Optimized
            })
        })
    })();
    fts3_segments_close(host, table);
    result
}

pub fn fts3_do_rebuild(host: &mut dyn Fts3SqlHost, table: &mut Fts3Table) -> DbResult<()> {
    fts3_delete_all(host, table, false)?;
    let sql = format_sql(b"SELECT %s", &[text(&table.read_expr_list)])?;
    let stmt = fts3_prepare_stmt(
        host,
        table,
        &sql,
        PrepareLifetime::Transient,
        PrepareVtabs::Allow,
    )?;
    let result = (|| {
        let len = table.columns.len() + 1;
        let mut sizes = zeros(len, 0u32)?;
        let mut inserted = zeros(len, 0u32)?;
        let deleted = zeros(len, 0u32)?;
        let mut count = 0i32;
        let scan = loop {
            match host.step(stmt) {
                Ok(Fts3Step::Row) => {}
                Ok(Fts3Step::Done) => break Ok(()),
                Err(error) => break Err(error),
            }
            sizes.fill(0);
            index_selected_row(host, table, stmt, false, &mut sizes)?;
            if table.has_docsize {
                fts3_insert_docsize(host, table, &sizes)?;
            }
            count = count.wrapping_add(1);
            for (total, size) in inserted.iter_mut().zip(&sizes) {
                *total = total.wrapping_add(*size);
            }
        };
        if table.fts4 {
            fts3_update_doc_totals(host, table, &inserted, &deleted, count)?;
        }
        scan
    })();
    let finalize = host.finalize(stmt);
    result.and(finalize)
}

#[derive(Debug, Default)]
pub struct Blob {
    pub bytes: Vec<u8>,
}

pub fn blob_grow_buffer(blob: &mut Blob, min_capacity: usize) -> DbResult<()> {
    blob.bytes
        .try_reserve_exact(min_capacity.saturating_sub(blob.bytes.len()))?;
    Ok(())
}

#[derive(Debug, Default)]
pub struct NodeWriter {
    pub block_id: i64,
    pub key: Blob,
    pub block: Blob,
}

#[derive(Debug, Default)]
pub struct IncrmergeWriter {
    pub leaf_estimate: i64,
    pub work: i64,
    pub absolute_level: i64,
    pub index: i32,
    pub first: i64,
    pub last: i64,
    pub leaf_bytes: i64,
    pub no_leaf_data: bool,
    pub nodes: [NodeWriter; FTS_MAX_APPENDABLE_HEIGHT],
}

#[derive(Debug)]
pub struct NodeReader<'a> {
    pub node: Option<&'a [u8]>,
    pub offset: usize,
    pub child: i64,
    pub term: Blob,
    pub doclist: Option<&'a [u8]>,
}

pub fn node_reader_init(node: Option<&[u8]>) -> DbResult<NodeReader<'_>> {
    let mut reader = NodeReader {
        node,
        offset: 1,
        child: 0,
        term: Blob::default(),
        doclist: None,
    };
    if let Some(node) = node {
        if node.first().is_some_and(|&height| height != 0) {
            reader.child = read_varint(node, &mut reader.offset)? as i64;
        }
        node_reader_next(&mut reader)?;
    }
    Ok(reader)
}

pub fn node_reader_next(reader: &mut NodeReader<'_>) -> DbResult<()> {
    let Some(node) = reader.node else {
        return Ok(());
    };
    let first = reader.term.bytes.is_empty();
    if reader.child != 0 && !first {
        reader.child = next_block(reader.child)?;
    }
    if reader.offset >= node.len() {
        reader.node = None;
        return Ok(());
    }
    let prefix = if first {
        0
    } else {
        read_size(node, &mut reader.offset)?
    };
    let suffix = read_size(node, &mut reader.offset)?;
    if prefix > reader.term.bytes.len() || suffix == 0 || suffix > node.len() - reader.offset {
        return Err(corrupt("invalid FTS3 node term"));
    }
    let end = reader.offset + suffix;
    blob_grow_buffer(&mut reader.term, prefix + suffix)?;
    replace_suffix(&mut reader.term.bytes, prefix, &node[reader.offset..end])?;
    reader.offset = end;
    if reader.child == 0 {
        let size = read_size(node, &mut reader.offset)?;
        if size > node.len() - reader.offset {
            return Err(corrupt("invalid FTS3 node doclist length"));
        }
        reader.doclist = Some(&node[reader.offset..reader.offset + size]);
        reader.offset += size;
    }
    Ok(())
}

pub fn node_reader_release(reader: NodeReader<'_>) {
    drop(reader);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_tokenizer::{
        ConfiguredTokenizer, Token, Tokenizer, TokenizerInstance, TokenizerModule,
    };
    use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
    use core::sqliteint::{ConnectionId, VirtualTableId};
    use core::vdbemem::Mem;
    use std::cmp::Reverse;
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex};

    type SegmentKey = (i64, i64);

    struct TestStmt {
        sql: Vec<u8>,
        params: [Value; 6],
        row: Vec<Mem<'static>>,
        rows: Option<std::vec::IntoIter<Vec<Value>>>,
    }

    #[derive(Default)]
    struct TestHost {
        stmts: Vec<TestStmt>,
        blocks: BTreeMap<i64, Vec<u8>>,
        segdir: BTreeMap<SegmentKey, [Value; 4]>,
        staged: Vec<(SegmentKey, SegmentKey)>,
        fail_on: Option<ResultCode>,
        blob_at: Option<i64>,
        reads: Vec<(usize, usize)>,
        resets: usize,
        deny_content_docid_read: bool,
        last_insert_rowid: i64,
    }

    impl Fts3SqlHost for TestHost {
        fn prepare_from_ddl(
            &mut self,
            sql: &[u8],
            _: PrepareLifetime,
            _: PrepareVtabs,
        ) -> DbResult<StatementId> {
            if self.deny_content_docid_read && sql.ends_with(b" RETURNING docid") {
                return Err(DbError::new(ResultCode::AUTH, "shadow docid read denied"));
            }
            let id = StatementId(self.stmts.len() as u32);
            self.stmts.push(TestStmt {
                sql: sql.to_vec(),
                params: std::array::from_fn(|_| Value::Null),
                row: Vec::new(),
                rows: None,
            });
            Ok(id)
        }

        fn bind(&mut self, stmt: StatementId, param: i32, value: Value) -> DbResult<()> {
            self.stmts[stmt.0 as usize].params[param as usize - 1] = value;
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<Fts3Step> {
            if let Some(code) = self.fail_on.take() {
                return Err(DbError::new(code, "injected step error"));
            }
            let stmt = &mut self.stmts[stmt.0 as usize];
            if stmt.rows.is_none() {
                let sql = stmt.sql.as_slice();
                let integer = |param| match stmt.params[param] {
                    Value::Integer(value) => value,
                    _ => panic!("missing integer binding at {param}"),
                };
                let rows = if sql.starts_with(b"SELECT coalesce(") {
                    vec![vec![Value::Integer(
                        self.blocks.keys().next_back().map_or(1, |k| k + 1),
                    )]]
                } else if sql.starts_with(b"SELECT (SELECT max(idx)") {
                    let level = integer(0);
                    let next = self
                        .segdir
                        .range((level, i64::MIN)..=(level, i64::MAX))
                        .next_back()
                        .map_or(Value::Null, |(&(_, idx), _)| Value::Integer(idx + 1));
                    vec![vec![next]]
                } else if sql.starts_with(b"SELECT idx, start_block")
                    && sql.ends_with(b"WHERE level = ? ORDER BY idx ASC")
                {
                    let level = integer(0);
                    self.segdir
                        .range((level, i64::MIN)..=(level, i64::MAX))
                        .map(|(&(_, idx), segment)| {
                            std::iter::once(Value::Integer(idx))
                                .chain(segment.iter().cloned())
                                .collect()
                        })
                        .collect()
                } else if sql.starts_with(b"SELECT max(level)") {
                    let bounds = integer(0)..=integer(1);
                    let max = self
                        .segdir
                        .keys()
                        .rev()
                        .find(|(level, _)| bounds.contains(level))
                        .map_or(Value::Null, |&(level, _)| Value::Integer(level));
                    vec![vec![max]]
                } else if sql.starts_with(b"SELECT level, idx, end_block")
                    && sql.ends_with(b"WHERE level BETWEEN ? AND ? ORDER BY level DESC, idx ASC")
                {
                    let bounds = integer(0)..=integer(1);
                    let mut segments: Vec<_> = self
                        .segdir
                        .iter()
                        .filter(|((level, _), _)| bounds.contains(level))
                        .collect();
                    segments.sort_by_key(|(&key, _)| (Reverse(key.0), key.1));
                    segments
                        .into_iter()
                        .map(|(&(level, idx), segment)| {
                            vec![
                                Value::Integer(level),
                                Value::Integer(idx),
                                segment[2].clone(),
                            ]
                        })
                        .collect()
                } else if sql.starts_with(b"INSERT INTO") && sql.ends_with(b"_content' VALUES(?,?)")
                {
                    self.last_insert_rowid = match stmt.params[0] {
                        Value::Null => 123,
                        Value::Integer(id) => id,
                        _ => panic!("unexpected content docid binding"),
                    };
                    Vec::new()
                } else if sql.starts_with(b"SELECT size FROM") {
                    Vec::new()
                } else if sql.starts_with(b"REPLACE INTO")
                    && sql.ends_with(b"'(blockid, block) VALUES(?, ?)")
                {
                    let Value::Blob(bytes) = &stmt.params[1] else {
                        panic!("invalid segment block binding")
                    };
                    self.blocks.insert(integer(0), bytes.clone());
                    Vec::new()
                } else if sql.starts_with(b"REPLACE INTO")
                    && sql.ends_with(b"_segdir' VALUES(?,?,?,?,?,?)")
                {
                    let [_, _, first, last_leaf, end, root] = &stmt.params;
                    self.segdir.insert(
                        (integer(0), integer(1)),
                        [first.clone(), last_leaf.clone(), end.clone(), root.clone()],
                    );
                    Vec::new()
                } else if sql.starts_with(b"DELETE FROM")
                    && sql.ends_with(b"_segdir' WHERE level = ?")
                {
                    self.segdir.retain(|&(level, _), _| level != integer(0));
                    Vec::new()
                } else if sql.starts_with(b"UPDATE OR FAIL")
                    && sql.ends_with(b"SET level=-1,idx=? WHERE level=? AND idx=?")
                {
                    let from = (integer(1), integer(2));
                    let to = (-1, integer(0));
                    if let Some(segment) = self.segdir.remove(&from) {
                        assert!(self.segdir.insert(to, segment).is_none());
                        self.staged.push((from, to));
                    }
                    Vec::new()
                } else if sql.starts_with(b"UPDATE OR FAIL")
                    && sql.ends_with(b"SET level=? WHERE level=-1")
                {
                    let staged: Vec<_> = self
                        .segdir
                        .range((-1, i64::MIN)..=(-1, i64::MAX))
                        .map(|(&key, _)| key)
                        .collect();
                    for from in staged {
                        let segment = self.segdir.remove(&from).unwrap();
                        assert!(self.segdir.insert((integer(0), from.1), segment).is_none());
                    }
                    Vec::new()
                } else {
                    panic!("unexpected SQL: {}", String::from_utf8_lossy(sql));
                };
                stmt.rows = Some(rows.into_iter());
            }
            let Some(row) = stmt.rows.as_mut().unwrap().next() else {
                stmt.row.clear();
                return Ok(Fts3Step::Done);
            };
            stmt.row = row
                .into_iter()
                .map(|value| Mem::from_value(value, Default::default()))
                .collect();
            Ok(Fts3Step::Row)
        }

        fn column(&self, stmt: StatementId, column: i32) -> DbResult<FunctionValue<'_>> {
            Ok(self.stmts[stmt.0 as usize].row[column as usize].callback_value())
        }

        fn reset(&mut self, stmt: StatementId) -> DbResult<()> {
            self.resets += 1;
            let stmt = &mut self.stmts[stmt.0 as usize];
            stmt.rows = None;
            stmt.row.clear();
            Ok(())
        }

        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            self.reset(stmt)
        }

        fn last_insert_rowid(&self) -> i64 {
            self.last_insert_rowid
        }

        fn open_read_blob(
            &mut self,
            _: &[u8],
            _: &[u8],
            column: &[u8],
            rowid: i64,
        ) -> DbResult<SegmentBlobId> {
            assert_eq!(column, b"block");
            assert!(self.blob_at.is_none());
            let blob = SegmentBlobId(0);
            self.reopen_blob(blob, rowid)?;
            Ok(blob)
        }

        fn reopen_blob(&mut self, _: SegmentBlobId, rowid: i64) -> DbResult<()> {
            if !self.blocks.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "no such block"));
            }
            self.blob_at = Some(rowid);
            Ok(())
        }

        fn blob_len(&self, _: SegmentBlobId) -> DbResult<usize> {
            Ok(self.blocks[&self.blob_at.unwrap()].len())
        }

        fn read_blob(&mut self, _: SegmentBlobId, offset: usize, out: &mut [u8]) -> DbResult<()> {
            self.reads.push((offset, out.len()));
            out.copy_from_slice(&self.blocks[&self.blob_at.unwrap()][offset..offset + out.len()]);
            Ok(())
        }

        fn close_read_blob(&mut self, _: SegmentBlobId) {
            self.blob_at = None;
        }
    }

    fn table() -> Fts3Table {
        Fts3Table {
            connection: ConnectionId(0),
            handle: VirtualTableId(0),
            name: b"lib'index".to_vec(),
            database: b"main".to_vec(),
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
            read_expr_list: Vec::new(),
            write_expr_list: b"?,?".to_vec(),
            node_size: 22,
            fts4: true,
            stat_table: StatTable::Absent,
            has_docsize: false,
            descending_index: false,
            ignore_savepoint: false,
            page_size: 4096,
            segments_table: Vec::new(),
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

    fn leaf(term: &[u8], doclist: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0, term.len() as u8];
        bytes.extend_from_slice(term);
        put_varint(&mut bytes, doclist.len() as u64);
        bytes.extend_from_slice(doclist);
        bytes
    }

    fn root_segment(term: &[u8], doclist: &[u8]) -> [Value; 4] {
        let root = leaf(term, doclist);
        [
            Value::Integer(0),
            Value::Integer(0),
            Value::Text {
                bytes: format!("0 {}", root.len()).into_bytes(),
                encoding: Encoding::Utf8,
            },
            Value::Blob(root),
        ]
    }

    fn flush_document(host: &mut TestHost, table: &mut Fts3Table, docid: u8, text: &[u8]) {
        fts3_pending_terms_docid(host, table, false, 0, i64::from(docid)).unwrap();
        fts3_pending_terms_add(table, 0, Some(text), 0, &mut 0).unwrap();
        fts3_pending_terms_flush(host, table).unwrap();
    }

    #[test]
    fn segdir_lookup_binds_the_full_64_bit_prefix_index_range() {
        let mut host = TestHost::default();
        let mut table = table();
        table.indexes.push(Fts3Index::new(3));
        let range =
            fts3_all_segdirs(&mut host, &mut table, i32::MAX, 1, FTS3_SEGCURSOR_ALL).unwrap();
        let stmt = &host.stmts[range.0 as usize];
        assert_eq!(
            stmt.params[..2],
            [
                Value::Integer(4_398_046_510_080),
                Value::Integer(4_398_046_511_103),
            ]
        );
        assert!(stmt.sql.ends_with(b"ORDER BY level DESC, idx ASC"));
        assert_eq!(
            fts3_all_segdirs(&mut host, &mut table, i32::MAX, 1, FTS3_SEGDIR_MAXLEVEL)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        assert_eq!(host.stmts.len(), 1);
    }

    #[test]
    fn content_insert_does_not_authorize_a_docid_read() {
        let mut table = table();
        let mut host = TestHost {
            deny_content_docid_read: true,
            ..TestHost::default()
        };
        let null = Mem::default();
        assert_eq!(
            fts3_insert_data(&mut host, &mut table, &[null.callback_value(); 6]).unwrap(),
            123
        );
        assert_eq!((host.stmts.len(), host.resets), (1, 1));
        assert_eq!(
            host.stmts[0].sql,
            b"INSERT INTO 'main'.'lib''index_content' VALUES(?,?)"
        );
    }

    #[test]
    fn internal_content_returns_the_inserted_docid_and_rejects_conflicting_aliases() {
        let mut table = table();
        let mut host = TestHost::default();
        let null = Mem::default();
        let explicit = Mem::from_value(Value::Integer(-31), Default::default());
        let mut args = [null.callback_value(); 6];
        assert_eq!(fts3_insert_data(&mut host, &mut table, &args).unwrap(), 123);
        args[4] = explicit.callback_value();
        assert_eq!(fts3_insert_data(&mut host, &mut table, &args).unwrap(), -31);
        args[1] = explicit.callback_value();
        assert_eq!(
            fts3_insert_data(&mut host, &mut table, &args)
                .unwrap_err()
                .code,
            ResultCode::ERROR
        );
        assert_eq!((host.stmts.len(), host.resets), (1, 2));
        table.content_table = Some(b"external".to_vec());
        assert_eq!(fts3_insert_data(&mut host, &mut table, &args).unwrap(), -31);
        assert_eq!(
            fts3_insert_data(&mut host, &mut table, &[null.callback_value(); 6])
                .unwrap_err()
                .code,
            ResultCode::CONSTRAINT
        );
    }

    #[derive(Clone, Default)]
    struct RecordingTokenizer {
        opened: Arc<Mutex<Vec<TokenizerInput>>>,
    }

    impl TokenizerModule for RecordingTokenizer {
        fn create(&self, _: &[&[u8]]) -> DbResult<TokenizerInstance> {
            Ok(Box::new(self.clone()))
        }
    }

    impl Tokenizer for RecordingTokenizer {
        fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
            self.opened.lock().unwrap().push(input);
            Ok(Box::new(EmptyCursor))
        }
    }

    struct EmptyCursor;

    impl TokenizerCursor for EmptyCursor {
        fn next(&mut self) -> DbResult<Option<Token<'_>>> {
            Ok(None)
        }
    }

    #[test]
    fn pending_terms_preserve_the_legacy_nul_terminated_open_mode() {
        let mut table = table();
        let module = Arc::new(RecordingTokenizer::default());
        table.tokenizer = ConfiguredTokenizer::create(module.clone(), &[]).unwrap();
        let input = b"first\0second";
        fts3_pending_terms_add(&mut table, 0, Some(input), 0, &mut 0).unwrap();
        fts3_open_tokenizer(
            &table.tokenizer,
            0,
            TokenizerInput::from_bytes(Some(input)).unwrap(),
        )
        .unwrap();
        let opened = module.opened.lock().unwrap();
        assert_eq!(opened.len(), 2);
        assert_eq!(opened[0].legacy_len(), -1);
        assert_eq!(opened[0].bytes(), Some(&b"first"[..]));
        assert_eq!(opened[1].legacy_len(), input.len() as i32);
        assert_eq!(opened[1].bytes(), Some(input.as_slice()));
    }

    #[test]
    fn pending_tombstone_overrides_disk_and_descending_docids_wrap() {
        let mut table = table();
        table.descending_index = true;
        let mut host = TestHost::default();
        for (id, column) in [(i64::MIN, 0), (3, -1), (i64::MAX, 0)] {
            table.previous_docid = id;
            fts3_pending_terms_add(&mut table, 0, Some(b"Token\0not indexed"), column, &mut 0)
                .unwrap();
        }
        let mut cursor = new_multi_reader();
        cursor
            .segments
            .push(fts3_seg_reader_new(1, false, 0, 0, 0, &leaf(b"token", &[3, 2, 0])).unwrap());
        cursor.segments.push(
            fts3_seg_reader_pending(&table, 0, b"token", false)
                .unwrap()
                .unwrap(),
        );
        fts3_seg_reader_start(
            &mut host,
            &mut table,
            &mut cursor,
            Fts3SegFilter {
                term: None,
                column: -1,
                flags: FTS3_SEGMENT_IGNORE_EMPTY | FTS3_SEGMENT_REQUIRE_POS,
            },
        )
        .unwrap();
        assert_eq!(
            fts3_seg_reader_step(&mut host, &mut table, &mut cursor).unwrap(),
            Fts3Step::Row
        );
        assert_eq!(cursor.term, b"token");
        let mut at = 0;
        assert_eq!(
            read_varint(&cursor.doclist, &mut at).unwrap(),
            i64::MAX as u64
        );
        assert_eq!(&cursor.doclist[at..at + 2], &[2, 0]);
        at += 2;
        assert_eq!(read_varint(&cursor.doclist, &mut at).unwrap(), u64::MAX);
        assert_eq!(&cursor.doclist[at..], &[2, 0]);
        assert_eq!(
            fts3_seg_reader_step(&mut host, &mut table, &mut cursor).unwrap(),
            Fts3Step::Done
        );
    }

    #[test]
    fn incremental_filter_and_restart_return_the_selected_columns() {
        let mut table = table();
        let mut host = TestHost::default();
        let mut cursor = new_multi_reader();
        let root = leaf(b"cat", &[1, 2, 1, 2, 3, 0, 2, 1, 2, 2, 0]);
        cursor
            .segments
            .push(fts3_seg_reader_new(1, true, 0, 0, 0, &root).unwrap());
        fts3_msr_incr_start(&mut host, &mut table, &mut cursor, 2, b"cat").unwrap();
        assert_eq!(
            fts3_msr_incr_next(&mut host, &mut table, &mut cursor).unwrap(),
            Some((1, &[1, 2, 3][..]))
        );
        fts3_msr_incr_restart(&mut cursor).unwrap();
        fts3_seg_reader_start(
            &mut host,
            &mut table,
            &mut cursor,
            Fts3SegFilter {
                term: Some(b"cat".to_vec()),
                column: 2,
                flags: FTS3_SEGMENT_IGNORE_EMPTY
                    | FTS3_SEGMENT_REQUIRE_POS
                    | FTS3_SEGMENT_COLUMN_FILTER
                    | FTS3_SEGMENT_FIRST,
            },
        )
        .unwrap();
        assert_eq!(
            fts3_seg_reader_step(&mut host, &mut table, &mut cursor).unwrap(),
            Fts3Step::Row
        );
        assert_eq!(cursor.doclist, [3, 1, 2, 2, 0]);
        assert_eq!(
            fts3_seg_reader_step(&mut host, &mut table, &mut cursor).unwrap(),
            Fts3Step::Done
        );
    }

    #[test]
    fn pending_flush_matches_reference_interior_nodes_and_split_lookups() {
        let mut table = table();
        table.page_size = 512;
        table.node_size = 512 - 35;
        let mut host = TestHost::default();
        // SQLite 3.51 FTS4, page_size=512, with these four terms in docid 7.
        let terms = [
            vec![b'a'; 478],
            [&[b'a'; 477][..], b"b"].concat(),
            vec![b'b'],
            vec![b'c'; 477],
        ];
        let mut words = 0;
        fts3_pending_terms_docid(&mut host, &mut table, false, 0, 7).unwrap();
        fts3_pending_terms_add(&mut table, 0, Some(&terms.join(&b' ')), 0, &mut words).unwrap();
        assert_eq!(words as usize, terms.len());
        fts3_pending_terms_flush(&mut host, &mut table).unwrap();
        assert_eq!(table.pending_data, 0);
        assert!(table.indexes[0].pending.iter().next().is_none());
        assert_eq!(host.segdir.len(), 1);
        let segdir = host.segdir.remove(&(0, 0)).unwrap();
        let [Value::Integer(1), Value::Integer(4), Value::Text { bytes: end, .. }, Value::Blob(root)] =
            segdir.as_slice()
        else {
            panic!("invalid segdir record")
        };
        assert_eq!(end, b"6 1461");
        assert_eq!(root, b"\x02\x05\x01b");
        assert_eq!(
            host.blocks[&5],
            [&b"\x01\x01\xde\x03"[..], &[b'a'; 477], b"b"].concat()
        );
        assert_eq!(host.blocks[&6], b"\x01\x03\x01c");
        assert!(host.stmts.iter().any(|stmt| stmt
            .sql
            .starts_with(b"REPLACE INTO 'main'.'lib''index_segdir'")));

        let select_child = |node: &[u8], term: &[u8]| {
            let mut reader = node_reader_init(Some(node)).unwrap();
            while reader.node.is_some() && reader.term.bytes.as_slice() <= term {
                node_reader_next(&mut reader).unwrap();
            }
            reader.child
        };
        for (position, (term, (interior, leaf))) in terms
            .into_iter()
            .zip([(5, 1), (5, 2), (6, 3), (6, 4)])
            .enumerate()
        {
            assert_eq!(select_child(root, &term), interior);
            assert_eq!(select_child(&host.blocks[&interior], &term), leaf);
            let reader = fts3_seg_reader_new(1, true, leaf, leaf, 6, root).unwrap();
            let mut cursor = new_multi_reader();
            cursor.segments.push(reader);
            fts3_seg_reader_start(
                &mut host,
                &mut table,
                &mut cursor,
                Fts3SegFilter {
                    term: Some(term.clone()),
                    column: -1,
                    flags: FTS3_SEGMENT_REQUIRE_POS,
                },
            )
            .unwrap();
            assert_eq!(
                fts3_seg_reader_step(&mut host, &mut table, &mut cursor).unwrap(),
                Fts3Step::Row
            );
            assert_eq!(cursor.term, term);
            assert_eq!(cursor.doclist, [7, position as u8 + 2, 0]);
            assert_eq!(
                fts3_seg_reader_step(&mut host, &mut table, &mut cursor).unwrap(),
                Fts3Step::Done
            );
        }
        fts3_segments_close(&mut host, &mut table);
        assert_eq!(host.blob_at, None);
    }

    #[test]
    fn pending_flush_merges_a_full_level_and_reuses_slot_zero() {
        let mut table = table();
        let mut host = TestHost::default();
        let count = table.merge_count();
        let next = u8::try_from(count + 1).unwrap();
        for docid in 1..next {
            flush_document(&mut host, &mut table, docid, b"token");
        }
        assert!(host
            .segdir
            .keys()
            .copied()
            .eq((0..count as i64).map(|idx| (0, idx))));

        flush_document(&mut host, &mut table, next, b"token");
        assert_eq!(
            host.segdir,
            BTreeMap::from([
                ((0, 0), root_segment(b"token", &[next, 2, 0])),
                ((1, 0), root_segment(b"token", &[1, 2, 0].repeat(count))),
            ])
        );
    }

    #[test]
    fn pending_flush_promotes_eligible_segments_without_reordering_age() {
        let oldest = root_segment(b"a", &[1, 2, 0]);
        let same_level = root_segment(b"b", &[2, 2, 0]);
        let younger = root_segment(b"c", &[3, 2, 0]);
        let destination = root_segment(b"d", &[4, 2, 0]);
        let other_index = root_segment(b"e", &[1, 2, 0]);
        let other_level = i64::from(FTS3_SEGDIR_MAXLEVEL);
        let mut table = table();
        table.indexes.push(Fts3Index::new(2));
        let mut host = TestHost {
            segdir: BTreeMap::from([
                ((2, 2), oldest.clone()),
                ((2, 4), same_level.clone()),
                ((1, 3), younger.clone()),
                ((0, 0), destination.clone()),
                ((other_level, 0), other_index.clone()),
            ]),
            ..TestHost::default()
        };

        // Use a token shorter than the configured prefix index.
        flush_document(&mut host, &mut table, 5, b"f");
        assert_eq!(
            host.staged,
            [
                ((2, 2), (-1, 0)),
                ((2, 4), (-1, 1)),
                ((1, 3), (-1, 2)),
                ((0, 0), (-1, 3)),
                ((0, 1), (-1, 4)),
            ]
        );
        assert_eq!(
            host.segdir,
            BTreeMap::from([
                ((0, 0), oldest),
                ((0, 1), same_level),
                ((0, 2), younger),
                ((0, 3), destination),
                ((0, 4), root_segment(b"f", &[5, 2, 0])),
                ((other_level, 0), other_index),
            ])
        );
    }

    #[test]
    fn empty_root_only_segment_is_eof_but_truncated_nodes_are_corrupt() {
        let mut host = TestHost::default();
        let mut table = table();
        host.blocks.insert(1, Vec::new());
        for (block, root, expected) in [
            (0, &[][..], Ok(Fts3Step::Done)),
            (0, &[0x80][..], Err(FTS_CORRUPT_VTAB)),
            (1, &[][..], Err(FTS_CORRUPT_VTAB)),
        ] {
            let mut cursor = new_multi_reader();
            cursor
                .segments
                .push(fts3_seg_reader_new(0, false, block, block, block, root).unwrap());
            let result = fts3_seg_reader_start(
                &mut host,
                &mut table,
                &mut cursor,
                Fts3SegFilter {
                    term: None,
                    column: -1,
                    flags: FTS3_SEGMENT_REQUIRE_POS,
                },
            )
            .and_then(|()| fts3_seg_reader_step(&mut host, &mut table, &mut cursor));
            assert_eq!(result.map_err(|error| error.code), expected);
        }
        fts3_segments_close(&mut host, &mut table);
    }

    #[test]
    fn chunked_reads_and_bad_nodes_report_real_boundaries() {
        let mut host = TestHost::default();
        let mut table = table();
        let size = FTS3_NODE_CHUNK_THRESHOLD + 1;
        host.blocks.insert(1, vec![0x42; size]);
        let result = fts3_read_block(&mut host, &mut table, 1, Fts3BlockRead::Chunked).unwrap();
        assert_eq!(
            (result.len, result.partial_len),
            (size, Some(FTS3_NODE_CHUNKSIZE))
        );
        assert_eq!(host.reads, [(0, FTS3_NODE_CHUNKSIZE)]);
        let bytes = result.bytes.unwrap();
        assert_eq!(bytes[FTS3_NODE_CHUNKSIZE - 1], 0x42);
        assert_eq!(
            &bytes[FTS3_NODE_CHUNKSIZE..][..FTS3_NODE_PADDING],
            &[0; FTS3_NODE_PADDING]
        );
        assert_eq!(
            fts3_read_block(&mut host, &mut table, 2, Fts3BlockRead::LengthOnly)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        fts3_segments_close(&mut host, &mut table);
        let mut doclist = vec![2; size];
        doclist[0] = 1;
        doclist[size - 1] = 0;
        host.blocks.insert(3, leaf(b"big", &doclist));
        host.reads.clear();
        let mut reader = fts3_seg_reader_new(1, false, 3, 3, 3, &[]).unwrap();
        let reader = seg_mut(&mut reader).unwrap();
        fts3_seg_reader_next(&mut host, &mut table, reader, true).unwrap();
        fts3_seg_reader_first_docid(&mut host, &mut table, reader).unwrap();
        assert_eq!(host.reads, [(0, FTS3_NODE_CHUNKSIZE)]);
        let positions = fts3_seg_reader_next_docid(&mut host, &mut table, reader).unwrap();
        assert_eq!(positions.len(), size - 2);
        assert!(reader.partial.is_none());
        assert!(host.reads.len() > 1);
        fts3_segments_close(&mut host, &mut table);
        assert_eq!(
            node_reader_init(Some(&[0, 2, b'a'])).unwrap_err().code,
            FTS_CORRUPT_VTAB
        );
        let mut cursor = new_multi_reader();
        cursor
            .segments
            .push(fts3_seg_reader_new(0, false, 0, 0, 0, &leaf(b"x", &[1, 2])).unwrap());
        assert_eq!(
            fts3_seg_reader_start(
                &mut host,
                &mut table,
                &mut cursor,
                Fts3SegFilter {
                    term: None,
                    column: -1,
                    flags: FTS3_SEGMENT_REQUIRE_POS,
                }
            )
            .unwrap_err()
            .code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn stat_encodings_and_failed_selects_preserve_boundaries() {
        let mut values = [99; 4];
        fts3_decode_int_array(
            &fts3_encode_int_array(&[127, 128, u32::MAX]).unwrap(),
            &mut values,
        )
        .unwrap();
        assert_eq!(values, [127, 128, u32::MAX, 0]);
        fts3_decode_int_array(&[127, 128], &mut values).unwrap();
        assert_eq!(values, [0; 4]);
        for (bytes, expected) in [
            (&b"41  -281474976710656"[..], (41, -281474976710656)),
            (&b"41 281474976710657"[..], (41, i64::MIN)),
            (&b"7"[..], (7, 0)),
        ] {
            let cell = Mem::from_value(
                Value::Text {
                    bytes: bytes.to_vec(),
                    encoding: Encoding::Utf8,
                },
                Default::default(),
            );
            assert_eq!(
                fts3_read_end_block_field(cell.callback_value()).unwrap(),
                Some(expected)
            );
        }
        let mut table = table();
        let mut host = TestHost {
            fail_on: Some(ResultCode::IOERR),
            ..TestHost::default()
        };
        assert_eq!(
            fts3_select_docsize(&mut host, &mut table, 9)
                .unwrap_err()
                .code,
            ResultCode::IOERR
        );
        assert_eq!(
            fts3_select_docsize(&mut host, &mut table, 10)
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
        assert_eq!((host.stmts.len(), host.resets), (1, 2));
        assert_eq!(host.stmts[0].params[0], Value::Integer(10));
    }
}
