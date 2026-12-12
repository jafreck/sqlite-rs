//! Changeset iteration, application, concatenation and rebasing.
//!
//! Start an iterator in [`super::part_01`] and advance it here:
//!
//! ```
//! use core::sqliteint::Value;
//! use session::sqlite3session::{
//!     part_01::sqlite3changeset_start,
//!     part_02::{sqlite3changeset_finalize, sqlite3changeset_new, sqlite3changeset_next},
//!     ChangesetStep,
//! };
//!
//! // A changeset containing INSERT INTO t VALUES (42).
//! let data = b"T\x01\x01t\0\x12\0\x01\0\0\0\0\0\0\0\x2a";
//! let mut iter = sqlite3changeset_start(data).unwrap();
//! assert_eq!(sqlite3changeset_next(&mut iter).unwrap(), ChangesetStep::Row);
//! assert_eq!(sqlite3changeset_new(&iter, 0).unwrap(), Some(&Value::Integer(42)));
//! assert_eq!(sqlite3changeset_next(&mut iter).unwrap(), ChangesetStep::Done);
//! sqlite3changeset_finalize(iter).unwrap();
//! ```

#![forbid(unsafe_code)]

use super::part_01::{
    session_change_equal, session_change_hash, session_changeset_start, session_finalize_stmt,
    session_merge_record, session_merge_update, session_prepare_defaults, session_select_stmt,
    session_serial_len, session_skip_record, session_table_info, session_text_utf8,
    stream_chunk_size, ChangesetIterator, ChangesetSource, ChangesetTable, SessionBuffer,
    SessionHost, SessionInput, SessionStatement, TableMetadata, DELETE, INSERT, UPDATE,
};
use super::{
    ChangesetApplyFlags, ChangesetIndirect, ChangesetInput, ChangesetOp, ChangesetOutput,
    ChangesetStartFlags, ChangesetStep, ConflictAction, ConflictKind, RebaseOutcome, TableFilter,
    SQLITE_CHANGEGROUP_CONFIG_PATCHSET, SQLITE_SESSION_CONFIG_STRMSIZE,
};
use core::sqliteint::{ChangeOp, DbError, DbResult, ResultCode, Value};
use std::{mem, sync::Arc};

const UNDEFINED: u8 = 0;
const REPLACED: u8 = 0xff;

fn corrupt() -> DbError {
    DbError::new(ResultCode::CORRUPT, "malformed changeset")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn range() -> DbError {
    DbError::new(ResultCode::RANGE, "column index out of range")
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn name_bytes(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

fn op_byte(op: ChangeOp) -> u8 {
    match op {
        ChangeOp::Insert => INSERT,
        ChangeOp::Delete => DELETE,
        ChangeOp::Update => UPDATE,
    }
}

fn borrowed_stream<'a>(input: &'a mut ChangesetInput<'_>) -> ChangesetSource<'a> {
    ChangesetSource::Stream(Box::new(input))
}

enum ReadMode {
    Values,
    Raw,
}

fn session_changeset_next_one(
    iter: &mut ChangesetIterator<'_>,
    mode: &ReadMode,
    new_table: &mut bool,
    empty: &mut bool,
) -> DbResult<ChangesetStep> {
    if let Some(error) = &iter.error {
        return Err(error.clone());
    }
    if iter.foreign_key_conflicts.is_some() || iter.conflict.is_some() {
        return Err(misuse("cannot advance a conflict iterator"));
    }

    iter.operation = None;
    iter.old.fill(None);
    iter.new.fill(None);
    let result: DbResult<_> = (|| {
        iter.input.input_buffer(2)?;
        loop {
            iter.input.current = iter.input.next;
            iter.input.discard_data();
            let Some(&byte) = iter.input.remaining().first() else {
                return Ok(ChangesetStep::Done);
            };
            iter.input.next += 1;
            if matches!(byte, b'T' | b'P') {
                let patchset = byte == b'P';
                if iter.table.is_some() && iter.patchset != patchset {
                    return Err(corrupt());
                }
                *new_table = true;
                iter.patchset = patchset;
                iter.read_table_header()?;
                iter.input.input_buffer(2)?;
                continue;
            }

            let table = iter.table.as_ref().ok_or_else(corrupt)?;
            if iter.patchset && iter.invert {
                return Err(corrupt());
            }
            let op = match byte {
                INSERT => ChangeOp::Insert,
                DELETE => ChangeOp::Delete,
                UPDATE => ChangeOp::Update,
                _ => return Err(corrupt()),
            };
            iter.indirect = ChangesetIndirect(*iter.input.remaining().first().ok_or_else(corrupt)?);
            iter.input.next += 1;
            let pk = &table.primary_key;
            let n = pk.len();

            if matches!(mode, ReadMode::Raw) {
                let fields = match (op, iter.patchset) {
                    (ChangeOp::Update, false) => 2 * n,
                    (ChangeOp::Delete, true) => pk.iter().filter(|&&key| key != 0).count(),
                    _ => n,
                };
                let length = iter.input.buffer_record(fields)?;
                iter.input.next += length;
                iter.operation = Some(op);
                return Ok(ChangesetStep::Row);
            }

            if op == ChangeOp::Delete || (op == ChangeOp::Update && !iter.patchset) {
                let record = if iter.invert {
                    &mut iter.new
                } else {
                    &mut iter.old
                };
                iter.input
                    .read_record_into(n, iter.patchset.then_some(pk), record)?;
            }
            if op != ChangeOp::Delete {
                let record = if iter.invert {
                    &mut iter.old
                } else {
                    &mut iter.new
                };
                iter.input.read_record_into(n, None, record)?;
                *empty = record.iter().all(Option::is_none);
            }
            if (iter.patchset || iter.invert) && op == ChangeOp::Update {
                for (i, &key) in pk.iter().enumerate() {
                    if key != 0 {
                        iter.old[i] = Some(iter.new[i].take().ok_or_else(corrupt)?);
                    }
                }
            }
            if !iter.patchset && op == ChangeOp::Update {
                for (i, &key) in pk.iter().enumerate() {
                    if key != 0 {
                        if iter.old[i].is_none() {
                            return Err(corrupt());
                        }
                    } else if iter.new[i].is_none() {
                        // Older rebasers sometimes emitted orphaned old.* fields.
                        iter.old[i] = None;
                    }
                }
            }
            iter.operation = Some(match (iter.invert, op) {
                (true, ChangeOp::Insert) => ChangeOp::Delete,
                (true, ChangeOp::Delete) => ChangeOp::Insert,
                _ => op,
            });
            return Ok(ChangesetStep::Row);
        }
    })();
    if let Err(error) = &result {
        iter.error = Some(error.clone());
    }
    result
}

fn session_changeset_next(
    iter: &mut ChangesetIterator<'_>,
    mode: ReadMode,
    new_table: &mut bool,
) -> DbResult<ChangesetStep> {
    loop {
        let mut empty = false;
        let step = session_changeset_next_one(iter, &mode, new_table, &mut empty)?;
        if step == ChangesetStep::Done || !iter.skip_empty || !empty {
            return Ok(step);
        }
    }
}

pub fn sqlite3changeset_next(iter: &mut ChangesetIterator<'_>) -> DbResult<ChangesetStep> {
    session_changeset_next(iter, ReadMode::Values, &mut false)
}

pub fn sqlite3changeset_op<'row>(iter: &'row ChangesetIterator<'_>) -> DbResult<ChangesetOp<'row>> {
    iter.operation()
        .ok_or_else(|| misuse("iterator is not on a change"))
}

pub fn sqlite3changeset_pk<'row>(iter: &'row ChangesetIterator<'_>) -> DbResult<&'row [u8]> {
    iter.primary_key()
        .ok_or_else(|| misuse("iterator is not on a change"))
}

fn session_changeset_old<'row>(iter: &'row ChangesetIterator<'_>) -> &'row [Option<Value>] {
    &iter.old
}

fn session_changeset_new<'row>(iter: &'row ChangesetIterator<'_>) -> &'row [Option<Value>] {
    &iter.new
}

fn column_index(column: i32, len: usize) -> DbResult<usize> {
    usize::try_from(column)
        .ok()
        .filter(|&column| column < len)
        .ok_or_else(range)
}

pub fn sqlite3changeset_old<'row>(
    iter: &'row ChangesetIterator<'_>,
    column: i32,
) -> DbResult<Option<&'row Value>> {
    let values = iter
        .old_values()
        .ok_or_else(|| misuse("old values require a delete or update"))?;
    Ok(values[column_index(column, values.len())?].as_ref())
}

pub fn sqlite3changeset_new<'row>(
    iter: &'row ChangesetIterator<'_>,
    column: i32,
) -> DbResult<Option<&'row Value>> {
    let values = iter
        .new_values()
        .ok_or_else(|| misuse("new values require an insert or update"))?;
    Ok(values[column_index(column, values.len())?].as_ref())
}

pub fn sqlite3changeset_conflict<'row>(
    iter: &'row ChangesetIterator<'_>,
    column: i32,
) -> DbResult<&'row Value> {
    let values = iter
        .conflict_values()
        .ok_or_else(|| misuse("no conflicting row"))?;
    Ok(&values[column_index(column, values.len())?])
}

pub fn sqlite3changeset_fk_conflicts(iter: &ChangesetIterator<'_>) -> DbResult<i32> {
    iter.foreign_key_conflicts()
        .ok_or_else(|| misuse("not a foreign key conflict"))
}

pub fn sqlite3changeset_finalize(iter: ChangesetIterator<'_>) -> DbResult<()> {
    iter.error.map_or(Ok(()), Err)
}

fn flush(buffer: &mut SessionBuffer, output: &mut ChangesetOutput<'_>) -> DbResult<()> {
    if !buffer.0.is_empty() {
        output(&buffer.0)?;
        buffer.0.clear();
    }
    Ok(())
}

fn session_changeset_invert(
    mut input: SessionInput<'_>,
    mut output: Option<&mut ChangesetOutput<'_>>,
) -> DbResult<Vec<u8>> {
    let mut buffer = SessionBuffer::default();
    let mut pk = Vec::new();
    loop {
        input.input_buffer(2)?;
        input.current = input.next;
        match input.remaining() {
            [] => break,
            [_] => return Err(corrupt()),
            _ => {}
        }
        let op = input.remaining()[0];
        input.next += 1;
        if op == b'T' {
            let (columns, width, len) = input.buffer_table_header()?;
            let header = &input.remaining()[..len];
            pk.clear();
            pk.try_reserve_exact(columns)?;
            pk.extend_from_slice(&header[width..width + columns]);
            buffer.append_byte(op)?;
            buffer.append_blob(header)?;
            input.next += len;
        } else if matches!(op, INSERT | DELETE | UPDATE) {
            let indirect = input.remaining()[0];
            input.next += 1;
            buffer.append_byte(match op {
                INSERT => DELETE,
                DELETE => INSERT,
                _ => UPDATE,
            })?;
            buffer.append_byte(indirect)?;
            if op == UPDATE {
                if pk.is_empty() {
                    return Err(DbError::new(ResultCode::NOMEM, "missing update layout"));
                }
                let old = input.read_record(pk.len(), None)?;
                let new = input.read_record(pk.len(), None)?;
                for (i, &key) in pk.iter().enumerate() {
                    buffer.append_value(if key != 0 {
                        old[i].as_ref()
                    } else {
                        new[i].as_ref()
                    })?;
                }
                for (i, &key) in pk.iter().enumerate() {
                    buffer.append_value(if key != 0 { None } else { old[i].as_ref() })?;
                }
            } else {
                let len = input.buffer_record(pk.len())?;
                buffer.append_blob(&input.remaining()[..len])?;
                input.next += len;
            }
        } else {
            return Err(corrupt());
        }
        if let Some(output) = output.as_deref_mut() {
            if buffer.0.len() >= stream_chunk_size(0) {
                flush(&mut buffer, output)?;
            }
        }
    }
    if let Some(output) = output {
        flush(&mut buffer, output)?;
    }
    Ok(buffer.0)
}

pub fn sqlite3changeset_invert(data: &[u8]) -> DbResult<Vec<u8>> {
    session_changeset_invert(SessionInput::new(ChangesetSource::Buffer(data)), None)
}

pub fn sqlite3changeset_invert_strm(
    input: &mut ChangesetInput<'_>,
    output: &mut ChangesetOutput<'_>,
) -> DbResult<()> {
    session_changeset_invert(SessionInput::new(borrowed_stream(input)), Some(output)).map(drop)
}

pub fn sqlite3session_config(op: i32, setting: &mut i32) -> DbResult<()> {
    if op != SQLITE_SESSION_CONFIG_STRMSIZE {
        return Err(misuse("unknown session configuration option"));
    }
    *setting = stream_chunk_size(*setting) as i32;
    Ok(())
}

fn raw_change<'row>(iter: &'row ChangesetIterator<'_>) -> DbResult<&'row [u8]> {
    iter.input
        .data()
        .get(iter.input.current..iter.input.next)
        .filter(|bytes| bytes.len() >= 2)
        .ok_or_else(corrupt)
}

fn take_field<'a>(record: &mut &'a [u8]) -> DbResult<&'a [u8]> {
    let size = session_serial_len(record)?;
    let (field, rest) = record.split_at_checked(size).ok_or_else(corrupt)?;
    *record = rest;
    Ok(field)
}

fn take_optional_field<'a>(record: &mut &'a [u8]) -> DbResult<&'a [u8]> {
    if record.is_empty() {
        Ok(&[])
    } else {
        take_field(record)
    }
}

struct GroupChange {
    op: ChangeOp,
    indirect: u8,
    record: Vec<u8>,
    hash: u32,
}

pub(super) struct GroupTable {
    name: Vec<u8>,
    pub(super) pk: Vec<u8>,
    schema: Option<TableMetadata>,
    defaults: Option<Vec<u8>>,
    buckets: Vec<Vec<GroupChange>>,
    entries: usize,
}

impl GroupTable {
    fn grow(&mut self) -> DbResult<()> {
        let old_size = self.buckets.len();
        if old_size != 0 && self.entries < old_size / 2 {
            return Ok(());
        }
        let size = old_size
            .max(128)
            .checked_mul(2)
            .ok_or_else(|| DbError::new(ResultCode::NOMEM, "changegroup hash is too large"))?;
        let mut buckets = Vec::new();
        if let Err(error) = buckets.try_reserve_exact(size) {
            return if old_size == 0 {
                Err(error.into())
            } else {
                Ok(())
            };
        }
        buckets.resize_with(size, Vec::new);
        for (i, bucket) in self.buckets.iter().enumerate() {
            let low = bucket
                .iter()
                .filter(|change| change.hash as usize % size == i)
                .count();
            if buckets[i].try_reserve_exact(low).is_err()
                || buckets[i + old_size]
                    .try_reserve_exact(bucket.len() - low)
                    .is_err()
            {
                // Resizing an existing hash table is only an optimization.
                return Ok(());
            }
        }
        for bucket in &mut self.buckets {
            while let Some(change) = bucket.pop() {
                buckets[change.hash as usize % size].push(change);
            }
        }
        self.buckets = buckets;
        Ok(())
    }

    fn find(&self, pk_only: bool, record: &[u8], patchset: bool) -> DbResult<(u32, Option<usize>)> {
        let hash = session_change_hash(&self.pk, pk_only, record)?;
        if self.buckets.is_empty() {
            return Ok((hash, None));
        }
        let bucket = &self.buckets[hash as usize % self.buckets.len()];
        for (i, change) in bucket.iter().enumerate().rev() {
            if session_change_equal(
                &self.pk,
                patchset && change.op == ChangeOp::Delete,
                &change.record,
                pk_only,
                record,
            )? {
                return Ok((hash, Some(i)));
            }
        }
        Ok((hash, None))
    }
}

#[derive(Clone, Copy)]
pub(super) struct ChangeHeader {
    pub(super) op: ChangeOp,
    pub(super) indirect: i32,
}

pub(super) struct ChangeData {
    pub(super) table: usize,
    pub(super) header: ChangeHeader,
    pub(super) fields: Vec<SessionBuffer>,
}

/// Opaque handle for grouping changesets or patchsets.
#[derive(Default)]
pub struct Changegroup {
    pub(super) tables: Vec<GroupTable>,
    pub(super) patchset: bool,
    schema: Option<(Arc<dyn SessionHost>, Vec<u8>)>,
    pub(super) pending: Option<ChangeData>,
}

/// Opaque handle for accumulating conflict resolutions.
#[derive(Default)]
pub struct Rebaser {
    group: Changegroup,
}

pub use Changegroup as sqlite3_changegroup;
pub use Rebaser as sqlite3_rebaser;

fn session_change_merge(
    pk: &[u8],
    patchset: bool,
    rebase: bool,
    previous: Option<GroupChange>,
    header: ChangeHeader,
    record: &[u8],
    hash: u32,
) -> DbResult<Option<GroupChange>> {
    let ChangeHeader { op, indirect } = header;
    let make = |op, indirect, record| {
        Some(GroupChange {
            op,
            indirect,
            record,
            hash,
        })
    };
    let mut buffer = SessionBuffer::default();
    let Some(previous) = previous else {
        if rebase && indirect != 0 {
            let mut rest = record;
            for &key in pk {
                let field = take_field(&mut rest)?;
                if key == 0 && field[0] != UNDEFINED {
                    buffer.append_byte(REPLACED)?;
                } else {
                    buffer.append_blob(field)?;
                }
            }
        } else {
            buffer.append_blob(record)?;
        }
        return Ok(make(
            op,
            ChangesetIndirect::from_unmerged_builder_value(indirect).0,
            buffer.0,
        ));
    };
    if rebase {
        if previous.op == ChangeOp::Delete && previous.indirect != 0 {
            return Ok(Some(previous));
        }
        let (mut first, mut second) = (previous.record.as_slice(), record);
        for &key in pk {
            let old = take_field(&mut first)?;
            let new = take_field(&mut second)?;
            if old[0] == REPLACED || (key == 0 && indirect != 0) {
                buffer.append_byte(REPLACED)?;
            } else {
                buffer.append_blob(if new[0] == UNDEFINED { old } else { new })?;
            }
        }
        return Ok(make(
            op,
            u8::from(indirect != 0 || previous.indirect != 0),
            buffer.0,
        ));
    }

    let old = previous.record.as_slice();
    let new_record = |mut update| {
        if !patchset {
            session_skip_record(&mut update, pk.len())?;
        }
        Ok::<_, DbError>(update)
    };
    let op = match (previous.op, op) {
        (ChangeOp::Insert | ChangeOp::Update, ChangeOp::Insert)
        | (ChangeOp::Delete, ChangeOp::Update | ChangeOp::Delete) => return Ok(Some(previous)),
        (ChangeOp::Insert, ChangeOp::Delete) => return Ok(None),
        (ChangeOp::Insert, ChangeOp::Update) => {
            session_merge_record(&mut buffer, pk.len(), old, new_record(record)?)?;
            ChangeOp::Insert
        }
        (ChangeOp::Delete, ChangeOp::Insert) => {
            if patchset {
                buffer.append_blob(record)?;
            } else if !session_merge_update(&mut buffer, pk, false, (old, None), (record, None))? {
                return Ok(None);
            }
            ChangeOp::Update
        }
        (ChangeOp::Update, ChangeOp::Update) => {
            if !session_merge_update(
                &mut buffer,
                pk,
                patchset,
                (record, Some(old)),
                (new_record(old)?, Some(new_record(record)?)),
            )? {
                return Ok(None);
            }
            ChangeOp::Update
        }
        (ChangeOp::Update, ChangeOp::Delete) => {
            if patchset {
                buffer.append_blob(record)?;
            } else {
                session_merge_record(&mut buffer, pk.len(), record, old)?;
            }
            ChangeOp::Delete
        }
    };
    Ok(make(
        op,
        u8::from(indirect != 0 && previous.indirect != 0),
        buffer.0,
    ))
}

fn session_changeset_check_compat(table: &GroupTable, pk: &[u8]) -> bool {
    table.pk == pk
        || (table.schema.is_some()
            && table.pk.starts_with(pk)
            && table.pk[pk.len()..].iter().all(|&key| key == 0))
}

fn with_scope<T>(host: &dyn SessionHost, work: impl FnOnce() -> T) -> T {
    let mut work = Some(work);
    let mut result = None;
    host.with_session_scope(&mut || {
        result = Some(work.take().expect("session host invoked scoped work twice")());
    });
    result.expect("session host must invoke scoped work exactly once")
}

fn session_changeset_find_table(
    group: &mut Changegroup,
    name: &[u8],
    pk: Option<&[u8]>,
) -> DbResult<usize> {
    let index = if let Some(i) = group
        .tables
        .iter()
        .position(|t| t.name.eq_ignore_ascii_case(name))
    {
        i
    } else {
        let (schema, table_pk) = if let Some((host, database)) = &group.schema {
            let schema = with_scope(host.as_ref(), || {
                session_table_info(host.as_ref(), database, name, true)
            })?;
            if schema.pk.is_empty() {
                return Err(no_such_table(name));
            }
            let table_pk = copy_bytes(&schema.pk)?;
            (Some(schema), table_pk)
        } else {
            let pk = match pk {
                Some(pk) => pk,
                None => return Err(no_such_table(name)),
            };
            (None, copy_bytes(pk)?)
        };
        let index = group.tables.len();
        group.tables.try_reserve(1)?;
        group.tables.push(GroupTable {
            name: copy_bytes(name)?,
            pk: table_pk,
            schema,
            defaults: None,
            buckets: Vec::new(),
            entries: 0,
        });
        index
    };
    if pk.is_some_and(|pk| !session_changeset_check_compat(&group.tables[index], pk)) {
        return Err(DbError::new(
            ResultCode::SCHEMA,
            "changegroup table schema mismatch",
        ));
    }
    Ok(index)
}

fn no_such_table_diagnostic(name: &[u8]) -> DbResult<Vec<u8>> {
    let mut message = SessionBuffer::default();
    message.append_blob(b"no such table: ")?;
    message.append_blob(name)?;
    Ok(message.0)
}

fn no_such_table(name: &[u8]) -> DbError {
    match no_such_table_diagnostic(name) {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message),
        Err(_) => DbError::new(ResultCode::ERROR, "no such table"),
    }
}

fn session_changeset_extend_record(
    table: &mut GroupTable,
    host: &dyn SessionHost,
    patchset: bool,
    columns: usize,
    op: ChangeOp,
    record: &[u8],
) -> DbResult<Vec<u8>> {
    let mut buffer = SessionBuffer::default();
    let extra = table.pk.len() - columns;
    match op {
        ChangeOp::Delete if patchset => buffer.append_blob(record)?,
        ChangeOp::Insert | ChangeOp::Delete => {
            if table.defaults.is_none() {
                let metadata = table.schema.as_ref().ok_or_else(corrupt)?;
                table.defaults = Some(with_scope(host, || {
                    let mut stmt = session_prepare_defaults(host, metadata)?;
                    let result = (|| {
                        let row = stmt
                            .step()?
                            .filter(|row| row.len() == metadata.pk.len())
                            .ok_or_else(|| {
                                DbError::new(ResultCode::ERROR, "missing default values")
                            })?;
                        let mut defaults = SessionBuffer::default();
                        for value in row {
                            defaults.append_value(Some(value))?;
                        }
                        Ok(defaults.0)
                    })();
                    session_finalize_stmt(stmt, result)
                })?);
            }
            let mut defaults = table.defaults.as_deref().ok_or_else(corrupt)?;
            session_skip_record(&mut defaults, columns)?;
            buffer.append_blob(record)?;
            buffer.append_blob(defaults)?;
        }
        ChangeOp::Update => {
            let mut new = record;
            if !patchset {
                session_skip_record(&mut new, columns)?;
                buffer.append_blob(&record[..record.len() - new.len()])?;
                buffer.grow(extra)?;
                buffer.0.resize(buffer.0.len() + extra, UNDEFINED);
            }
            buffer.append_blob(new)?;
            buffer.grow(extra)?;
            buffer.0.resize(buffer.0.len() + extra, UNDEFINED);
        }
    }
    Ok(buffer.0)
}

impl Changegroup {
    pub(super) fn merge_change(
        &mut self,
        table: usize,
        header: ChangeHeader,
        columns: usize,
        record: &[u8],
        rebase: bool,
    ) -> DbResult<()> {
        let table = &mut self.tables[table];
        let extended;
        let record = if columns < table.pk.len() {
            let host = self.schema.as_ref().ok_or_else(corrupt)?.0.as_ref();
            extended = session_changeset_extend_record(
                table,
                host,
                self.patchset,
                columns,
                header.op,
                record,
            )?;
            &extended
        } else {
            record
        };
        table.grow()?;
        let (hash, existing) = table.find(
            self.patchset && header.op == ChangeOp::Delete,
            record,
            self.patchset,
        )?;
        let index = hash as usize % table.buckets.len();
        let bucket = &mut table.buckets[index];
        let previous = existing.map(|i| {
            table.entries -= 1;
            bucket.remove(i)
        });
        if let Some(change) = session_change_merge(
            &table.pk,
            self.patchset,
            rebase,
            previous,
            header,
            record,
            hash,
        )? {
            bucket.try_reserve(1)?;
            bucket.push(change);
            table.entries += 1;
        }
        Ok(())
    }
}

fn session_one_change_iter_to_hash(
    group: &mut Changegroup,
    iter: &ChangesetIterator<'_>,
    rebase: bool,
) -> DbResult<()> {
    if group.tables.is_empty() {
        group.patchset = iter.patchset;
    } else if group.patchset != iter.patchset {
        return Err(DbError::new(
            ResultCode::ERROR,
            "cannot mix changesets and patchsets",
        ));
    }
    let op = sqlite3changeset_op(iter)?;
    let index = session_changeset_find_table(group, op.table, Some(sqlite3changeset_pk(iter)?))?;
    group.merge_change(
        index,
        ChangeHeader {
            op: op.operation,
            indirect: op.indirect.as_raw(),
        },
        op.columns,
        &raw_change(iter)?[2..],
        rebase,
    )
}

fn session_changeset_to_hash(
    mut iter: ChangesetIterator<'_>,
    group: &mut Changegroup,
    rebase: bool,
) -> DbResult<()> {
    iter.input.no_discard = true;
    while session_changeset_next(&mut iter, ReadMode::Raw, &mut false)? == ChangesetStep::Row {
        if rebase && iter.patchset {
            return Err(DbError::new(
                ResultCode::ERROR,
                "patchset cannot configure a rebaser",
            ));
        }
        session_one_change_iter_to_hash(group, &iter, rebase)?;
    }
    Ok(())
}

fn session_changegroup_output(
    group: &Changegroup,
    mut output: Option<&mut ChangesetOutput<'_>>,
) -> DbResult<Vec<u8>> {
    let mut buffer = SessionBuffer::default();
    for table in group.tables.iter().filter(|table| table.entries != 0) {
        buffer.append_table_header(group.patchset, &table.name, &table.pk)?;
        for change in table.buckets.iter().flat_map(|bucket| bucket.iter().rev()) {
            buffer.append_byte(op_byte(change.op))?;
            buffer.append_byte(change.indirect)?;
            buffer.append_blob(&change.record)?;
            if let Some(output) = output.as_deref_mut() {
                if buffer.0.len() >= stream_chunk_size(0) {
                    flush(&mut buffer, output)?;
                }
            }
        }
    }
    if let Some(output) = output {
        flush(&mut buffer, output)?;
    }
    Ok(buffer.0)
}

pub fn sqlite3changegroup_new() -> DbResult<Changegroup> {
    Ok(Changegroup::default())
}

pub fn sqlite3changegroup_schema(
    group: &mut Changegroup,
    host: &Arc<dyn SessionHost>,
    database: &[u8],
) -> DbResult<()> {
    if !group.tables.is_empty() || group.schema.is_some() {
        return Err(misuse("changegroup schema is already fixed"));
    }
    group.schema = Some((Arc::clone(host), copy_bytes(name_bytes(database))?));
    Ok(())
}

pub fn sqlite3changegroup_add(group: &mut Changegroup, data: &[u8]) -> DbResult<()> {
    session_changeset_to_hash(
        session_changeset_start(
            ChangesetSource::Buffer(data),
            ChangesetStartFlags::default(),
            false,
        ),
        group,
        false,
    )
}

pub fn sqlite3changegroup_add_change(
    group: &mut Changegroup,
    iter: &ChangesetIterator<'_>,
) -> DbResult<()> {
    if iter.operation.is_none() || iter.error.is_some() || iter.invert {
        return Err(DbError::new(
            ResultCode::ERROR,
            "iterator is not on a valid forward change",
        ));
    }
    session_one_change_iter_to_hash(group, iter, false)
}

pub fn sqlite3changegroup_add_strm(
    group: &mut Changegroup,
    input: &mut ChangesetInput<'_>,
) -> DbResult<()> {
    session_changeset_to_hash(
        session_changeset_start(
            borrowed_stream(input),
            ChangesetStartFlags::default(),
            false,
        ),
        group,
        false,
    )
}

pub fn sqlite3changegroup_output(group: &mut Changegroup) -> DbResult<Vec<u8>> {
    session_changegroup_output(group, None)
}

pub fn sqlite3changegroup_output_strm(
    group: &mut Changegroup,
    output: &mut ChangesetOutput<'_>,
) -> DbResult<()> {
    session_changegroup_output(group, Some(output)).map(drop)
}

pub fn sqlite3changegroup_delete(group: Changegroup) {
    drop(group);
}

pub fn sqlite3changegroup_config(
    group: &mut Changegroup,
    op: i32,
    setting: &mut i32,
) -> DbResult<()> {
    if op != SQLITE_CHANGEGROUP_CONFIG_PATCHSET {
        return Err(misuse("unknown changegroup configuration option"));
    }
    if group.tables.is_empty() && *setting >= 0 {
        group.patchset = *setting > 0;
    }
    *setting = i32::from(group.patchset);
    Ok(())
}

pub fn sqlite3changegroup_change_begin(
    group: &mut Changegroup,
    operation: ChangeOp,
    table: &[u8],
    indirect: i32,
) -> DbResult<()> {
    sqlite3changegroup_change_begin_with_diagnostic(group, operation, table, indirect, None)
}

/// When table lookup fails, report its result unchanged and write the optional
/// builder diagnostic separately. Like SQLite's `pzErr`, it is untouched if
/// table lookup is not attempted or succeeds, and is `None` on allocation failure.
pub fn sqlite3changegroup_change_begin_with_diagnostic(
    group: &mut Changegroup,
    operation: ChangeOp,
    table: &[u8],
    indirect: i32,
    diagnostic: Option<&mut Option<Vec<u8>>>,
) -> DbResult<()> {
    if group.pending.is_some() {
        return Err(misuse("a change is already under construction"));
    }
    let name = name_bytes(table);
    let table = session_changeset_find_table(group, name, None).inspect_err(|_| {
        if let Some(diagnostic) = diagnostic {
            *diagnostic = no_such_table_diagnostic(name).ok();
        }
    })?;
    let n = group.tables[table].pk.len() * if operation == ChangeOp::Update { 2 } else { 1 };
    let mut fields = Vec::new();
    fields.try_reserve_exact(n)?;
    fields.resize_with(n, SessionBuffer::default);
    group.pending = Some(ChangeData {
        table,
        header: ChangeHeader {
            op: operation,
            indirect,
        },
        fields,
    });
    Ok(())
}

pub(super) fn check_change_params(
    group: &mut Changegroup,
    new: bool,
    column: i32,
    size: usize,
) -> DbResult<&mut SessionBuffer> {
    let change = group
        .pending
        .as_mut()
        .ok_or_else(|| misuse("no change under construction"))?;
    let n = group.tables[change.table].pk.len();
    let mut i = column_index(column, n)?;
    match (change.header.op, new) {
        (ChangeOp::Delete, true) | (ChangeOp::Insert, false) => {
            return Err(DbError::new(
                ResultCode::ERROR,
                "record does not exist for this operation",
            ));
        }
        (ChangeOp::Update, true) => i += n,
        _ => {}
    }
    let field = &mut change.fields[i];
    field.0.clear();
    field.grow(size)?;
    Ok(field)
}

pub fn sqlite3changegroup_change_int64(
    group: &mut Changegroup,
    new: bool,
    column: i32,
    value: i64,
) -> DbResult<()> {
    check_change_params(group, new, column, 9)?.append_value(Some(&Value::Integer(value)))
}

pub fn sqlite3changegroup_change_double(
    group: &mut Changegroup,
    new: bool,
    column: i32,
    value: f64,
) -> DbResult<()> {
    let field = check_change_params(group, new, column, 9)?;
    field.append_byte(2)?;
    field.append_blob(&value.to_bits().to_be_bytes())
}

pub fn sqlite3changegroup_change_null(
    group: &mut Changegroup,
    new: bool,
    column: i32,
) -> DbResult<()> {
    check_change_params(group, new, column, 1)?.append_value(Some(&Value::Null))
}

pub fn sqlite3changegroup_change_text(
    group: &mut Changegroup,
    new: bool,
    column: i32,
    value: &[u8],
) -> DbResult<()> {
    changegroup_change_bytes(group, new, column, 3, value)
}

pub(super) fn changegroup_change_bytes(
    group: &mut Changegroup,
    new: bool,
    column: i32,
    tag: u8,
    value: &[u8],
) -> DbResult<()> {
    let size = u32::try_from(value.len())
        .map_err(|_| DbError::new(ResultCode::NOMEM, "change value is too large"))?;
    let mut varint = [0; 9];
    let width = usize::from(core::util::put_varint(&mut varint, u64::from(size))?);
    let size = value
        .len()
        .checked_add(1 + width)
        .ok_or_else(|| DbError::new(ResultCode::NOMEM, "change value is too large"))?;
    let field = check_change_params(group, new, column, size)?;
    field.append_byte(tag)?;
    field.append_blob(&varint[..width])?;
    field.append_blob(value)
}

pub fn sqlite3changeset_concat(first: &[u8], second: &[u8]) -> DbResult<Vec<u8>> {
    let mut group = sqlite3changegroup_new()?;
    sqlite3changegroup_add(&mut group, first)?;
    sqlite3changegroup_add(&mut group, second)?;
    sqlite3changegroup_output(&mut group)
}

pub fn sqlite3changeset_concat_strm(
    first: &mut ChangesetInput<'_>,
    second: &mut ChangesetInput<'_>,
    output: &mut ChangesetOutput<'_>,
) -> DbResult<()> {
    let mut group = sqlite3changegroup_new()?;
    sqlite3changegroup_add_strm(&mut group, first)?;
    sqlite3changegroup_add_strm(&mut group, second)?;
    sqlite3changegroup_output_strm(&mut group, output)
}

fn session_append_record_merge(
    buffer: &mut SessionBuffer,
    columns: usize,
    mut first: &[u8],
    mut second: &[u8],
) -> DbResult<()> {
    for _ in 0..columns {
        let first = take_optional_field(&mut first)?;
        let second = take_optional_field(&mut second)?;
        buffer.append_blob(
            if first.is_empty() || (!second.is_empty() && matches!(first[0], UNDEFINED | REPLACED))
            {
                second
            } else {
                first
            },
        )?;
    }
    Ok(())
}

fn session_append_partial_update(
    buffer: &mut SessionBuffer,
    pk: &[u8],
    indirect: u8,
    mut local: &[u8],
    remote: &[u8],
) -> DbResult<()> {
    let start = buffer.0.len();
    buffer.append_byte(UPDATE)?;
    buffer.append_byte(indirect)?;
    let mut cursor = remote;
    let mut has_data = false;
    for &key in pk {
        let old = take_field(&mut local)?;
        let resolution = take_optional_field(&mut cursor)?;
        if key != 0 || resolution.is_empty() || resolution[0] == UNDEFINED {
            has_data |= key == 0 && old[0] != UNDEFINED;
            buffer.append_blob(old)?;
        } else if resolution[0] != REPLACED && old[0] != UNDEFINED {
            has_data = true;
            buffer.append_blob(resolution)?;
        } else {
            buffer.append_byte(UNDEFINED)?;
        }
    }
    if !has_data {
        buffer.0.truncate(start);
        return Ok(());
    }
    let mut cursor = remote;
    for &key in pk {
        let new = take_field(&mut local)?;
        let resolution = take_optional_field(&mut cursor)?;
        buffer.append_blob(if key == 0 && resolution.first() == Some(&REPLACED) {
            &[UNDEFINED]
        } else {
            new
        })?;
    }
    Ok(())
}

fn session_rebase(
    rebaser: &Rebaser,
    mut iter: ChangesetIterator<'_>,
    mut output: Option<&mut ChangesetOutput<'_>>,
) -> DbResult<Vec<u8>> {
    let mut buffer = SessionBuffer::default();
    let mut target = None;
    let iter_result = loop {
        let mut new_table = false;
        match session_changeset_next(&mut iter, ReadMode::Raw, &mut new_table) {
            Ok(ChangesetStep::Row) => {}
            Ok(ChangesetStep::Done) => break Ok(()),
            Err(error) => break Err(error),
        }
        let op = sqlite3changeset_op(&iter)?;
        let pk = sqlite3changeset_pk(&iter)?;
        if new_table {
            target = rebaser
                .group
                .tables
                .iter()
                .find(|table| table.name.eq_ignore_ascii_case(op.table));
            if target.is_some_and(|table| table.pk.len() > pk.len()) {
                return Err(DbError::new(
                    ResultCode::SCHEMA,
                    "rebaser table has more columns than the changeset",
                ));
            }
            if iter.patchset {
                return Err(DbError::new(ResultCode::ERROR, "cannot rebase a patchset"));
            }
            buffer.append_table_header(false, op.table, pk)?;
        }
        let raw = raw_change(&iter)?;
        let record = &raw[2..];
        let change = if let Some(table) = target {
            let (hash, index) = table.find(false, record, false)?;
            index.map(|index| &table.buckets[hash as usize % table.buckets.len()][index])
        } else {
            None
        };
        if let Some(change) = change {
            let indirect = op.indirect.0;
            match (op.operation, change.op) {
                (ChangeOp::Insert, ChangeOp::Insert) => {
                    if change.indirect == 0 {
                        buffer.append_byte(UPDATE)?;
                        buffer.append_byte(indirect)?;
                        buffer.append_blob(&change.record)?;
                        buffer.append_blob(record)?;
                    }
                }
                (ChangeOp::Insert, ChangeOp::Delete) => buffer.append_blob(raw)?,
                (ChangeOp::Update, ChangeOp::Delete) => {
                    if change.indirect == 0 {
                        let mut new = record;
                        session_skip_record(&mut new, pk.len())?;
                        buffer.append_byte(INSERT)?;
                        buffer.append_byte(indirect)?;
                        session_append_record_merge(&mut buffer, pk.len(), new, &change.record)?;
                    }
                }
                (ChangeOp::Update, ChangeOp::Insert) => {
                    session_append_partial_update(
                        &mut buffer,
                        pk,
                        indirect,
                        record,
                        &change.record,
                    )?;
                }
                (ChangeOp::Delete, ChangeOp::Insert) => {
                    buffer.append_byte(DELETE)?;
                    buffer.append_byte(indirect)?;
                    session_append_record_merge(&mut buffer, pk.len(), &change.record, record)?;
                }
                (ChangeOp::Delete, ChangeOp::Delete) => {}
                (_, ChangeOp::Update) => return Err(corrupt()),
            }
        } else {
            buffer.append_blob(raw)?;
        }
        if let Some(output) = output.as_deref_mut() {
            if buffer.0.len() > stream_chunk_size(0) {
                flush(&mut buffer, output)?;
            }
        }
    };
    if let Some(output) = output {
        flush(&mut buffer, output)?;
    }
    iter_result?;
    Ok(buffer.0)
}

pub fn sqlite3rebaser_create() -> DbResult<Rebaser> {
    Ok(Rebaser::default())
}

pub fn sqlite3rebaser_configure(rebaser: &mut Rebaser, rebase: &[u8]) -> DbResult<()> {
    session_changeset_to_hash(
        session_changeset_start(
            ChangesetSource::Buffer(rebase),
            ChangesetStartFlags::default(),
            false,
        ),
        &mut rebaser.group,
        true,
    )
}

pub fn sqlite3rebaser_rebase(rebaser: &mut Rebaser, data: &[u8]) -> DbResult<Vec<u8>> {
    session_rebase(
        rebaser,
        session_changeset_start(
            ChangesetSource::Buffer(data),
            ChangesetStartFlags::default(),
            false,
        ),
        None,
    )
}

pub fn sqlite3rebaser_rebase_strm(
    rebaser: &mut Rebaser,
    input: &mut ChangesetInput<'_>,
    output: &mut ChangesetOutput<'_>,
) -> DbResult<()> {
    session_rebase(
        rebaser,
        session_changeset_start(
            borrowed_stream(input),
            ChangesetStartFlags::default(),
            false,
        ),
        Some(output),
    )
    .map(drop)
}

pub fn sqlite3rebaser_delete(rebaser: Rebaser) {
    drop(rebaser);
}

/// Connection services for apply operations that must not execute extra SQL
/// or run authorizer/trace callbacks. Methods run under session admission.
pub trait SessionApplyHost: SessionHost {
    fn changes(&self) -> i64;
    /// The current value of `SQLITE_DBSTATUS_DEFERRED_FKS`.
    fn deferred_foreign_keys(&self) -> DbResult<i32>;
    /// Enable FK NO ACTION and invalidate main-schema statements, returning the old flag.
    fn enter_fk_no_action(&self) -> DbResult<bool>;
    /// Restore FK NO ACTION and invalidate main-schema statements if the flag changes.
    fn leave_fk_no_action(&self, was_enabled: bool) -> DbResult<()>;
    fn log_schema_mismatch(&self, error: &DbError);
    fn set_apply_error(&self, error: Option<&DbError>);
}

pub type ApplyConflict<'a> =
    dyn for<'input> FnMut(ConflictKind, &ChangesetIterator<'input>) -> ConflictAction + 'a;
pub type ApplyFilter<'a> = dyn for<'input> FnMut(&ChangesetIterator<'input>) -> bool + 'a;

enum Filter<'a, 'callback> {
    Table(Option<&'a mut TableFilter<'callback>>),
    Change(Option<&'a mut ApplyFilter<'callback>>),
}

struct ApplyState<'a, 'callback> {
    conflict: &'a mut ApplyConflict<'callback>,
    rebase: Option<SessionBuffer>,
    prepare_error: Option<DbError>,
}

fn capture_prepare_error<T>(
    result: DbResult<T>,
    prepare_error: &mut Option<DbError>,
) -> DbResult<T> {
    result.inspect_err(|error| {
        // SQL construction can also fail with NOMEM, which uses the standard message.
        if error.code != ResultCode::NOMEM {
            // SQLite keeps the original code even if copying the optional message fails.
            *prepare_error = copy_bytes(error.message_bytes())
                .map(|message| DbError::from_bytes(error.code, message))
                .ok();
        }
    })
}

fn apply_error_message(code: ResultCode) -> &'static str {
    const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));
    match code {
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
    }
}

const SESSION_UPDATE_CACHE_SZ: usize = 12;

struct SessionUpdate<'host> {
    mask: Vec<u32>,
    statement: Box<dyn SessionStatement + 'host>,
}

struct SessionApplyCtx<'host> {
    host: &'host dyn SessionApplyHost,
    table: Vec<u8>,
    metadata: TableMetadata,
    select: Box<dyn SessionStatement + 'host>,
    delete: Box<dyn SessionStatement + 'host>,
    insert: Box<dyn SessionStatement + 'host>,
    updates: Vec<SessionUpdate<'host>>,
    update_mask: Vec<u32>,
    constraints: SessionBuffer,
    defer_constraints: bool,
    rebase_started: bool,
    flags: ChangesetApplyFlags,
}

fn table_sql(prefix: &[u8], table: &[u8]) -> DbResult<SessionBuffer> {
    let mut sql = SessionBuffer::default();
    sql.append_str(prefix)?;
    sql.append_ident(table, b'"')?;
    Ok(sql)
}

fn session_select_row<'a>(
    host: &'a dyn SessionHost,
    table: &[u8],
    metadata: &TableMetadata,
    flags: ChangesetApplyFlags,
) -> DbResult<Box<dyn SessionStatement + 'a>> {
    session_select_stmt(
        host,
        b"main",
        table,
        metadata,
        flags.contains(ChangesetApplyFlags::IGNORENOOP),
        false,
    )
}

fn session_delete_row<'a>(
    host: &'a dyn SessionHost,
    table: &[u8],
    metadata: &TableMetadata,
) -> DbResult<Box<dyn SessionStatement + 'a>> {
    let mut sql = table_sql(b"DELETE FROM main.", table)?;
    sql.append_str(b" WHERE ")?;
    let mut sep: &[u8] = b"";
    for (i, &key) in metadata.pk.iter().enumerate() {
        if key != 0 {
            sql.append_str(sep)?;
            sql.append_ident(&metadata.columns[i].name, b'"')?;
            sql.append_printf(format_args!(" = ?{}", i + 1))?;
            sep = b" AND ";
        }
    }
    if metadata.pk.contains(&0) {
        sql.append_printf(format_args!(" AND (?{} OR ", metadata.pk.len() + 1))?;
        sep = b"";
        for (i, &key) in metadata.pk.iter().enumerate() {
            if key == 0 {
                sql.append_str(sep)?;
                sql.append_ident(&metadata.columns[i].name, b'"')?;
                sql.append_printf(format_args!(" IS ?{}", i + 1))?;
                sep = b" AND ";
            }
        }
        sql.append_byte(b')')?;
    }
    host.prepare(&sql.0)
}

fn session_insert_row<'a>(
    host: &'a dyn SessionHost,
    table: &[u8],
    metadata: &TableMetadata,
) -> DbResult<Box<dyn SessionStatement + 'a>> {
    let mut sql = table_sql(b"INSERT INTO main.", table)?;
    sql.append_byte(b'(')?;
    for (i, column) in metadata.columns.iter().enumerate() {
        if i != 0 {
            sql.append_str(b", ")?;
        }
        sql.append_ident(&column.name, b'"')?;
    }
    sql.append_str(b") VALUES(?")?;
    for _ in 1..metadata.pk.len() {
        sql.append_str(b", ?")?;
    }
    sql.append_byte(b')')?;
    host.prepare(&sql.0)
}

type ApplyStatement<'host> = Box<dyn SessionStatement + 'host>;

fn session_stat1_sql<'a>(
    host: &'a dyn SessionHost,
) -> DbResult<(ApplyStatement<'a>, ApplyStatement<'a>)> {
    let insert = host.prepare(
        b"INSERT INTO main.sqlite_stat1 VALUES(?1, \
          CASE WHEN length(?2)=0 AND typeof(?2)='blob' THEN NULL ELSE ?2 END, ?3)",
    )?;
    match host.prepare(
        b"DELETE FROM main.sqlite_stat1 WHERE tbl=?1 AND idx IS \
          CASE WHEN length(?2)=0 AND typeof(?2)='blob' THEN NULL ELSE ?2 END \
          AND (?4 OR stat IS ?3)",
    ) {
        Ok(delete) => Ok((insert, delete)),
        Err(error) => session_finalize_stmt(insert, Err(error)),
    }
}

fn session_select_and_write<'a>(
    host: &'a dyn SessionHost,
    table: &[u8],
    metadata: &TableMetadata,
    flags: ChangesetApplyFlags,
    prepare_error: &mut Option<DbError>,
) -> DbResult<(ApplyStatement<'a>, ApplyStatement<'a>, ApplyStatement<'a>)> {
    let select_table = if metadata.stat1 {
        b"sqlite_stat1"
    } else {
        table
    };
    let select = capture_prepare_error(
        session_select_row(host, select_table, metadata, flags),
        prepare_error,
    )?;
    let writes = if metadata.stat1 {
        session_stat1_sql(host)
    } else {
        capture_prepare_error(session_delete_row(host, table, metadata), prepare_error).and_then(
            |delete| match capture_prepare_error(
                session_insert_row(host, table, metadata),
                prepare_error,
            ) {
                Ok(insert) => Ok((insert, delete)),
                Err(error) => session_finalize_stmt(delete, Err(error)),
            },
        )
    };
    match writes {
        Ok((insert, delete)) => Ok((select, insert, delete)),
        Err(error) => session_finalize_stmt(select, Err(error)),
    }
}

impl<'host> SessionApplyCtx<'host> {
    fn new(
        host: &'host dyn SessionApplyHost,
        table: &[u8],
        metadata: TableMetadata,
        flags: ChangesetApplyFlags,
        prepare_error: &mut Option<DbError>,
    ) -> DbResult<Self> {
        let table = copy_bytes(table)?;
        let (select, insert, delete) =
            session_select_and_write(host, &table, &metadata, flags, prepare_error)?;
        Ok(Self {
            host,
            table,
            metadata,
            select,
            insert,
            delete,
            flags,
            updates: Vec::new(),
            update_mask: Vec::new(),
            constraints: SessionBuffer::default(),
            defer_constraints: true,
            rebase_started: false,
        })
    }

    fn bind_delete_control(&mut self, pk_only: bool) -> DbResult<()> {
        let columns = self.metadata.pk.len();
        // The stat1 DELETE always has four parameters, even for a two-column change.
        let parameters = if self.metadata.stat1 {
            4
        } else {
            columns + usize::from(self.metadata.pk.contains(&0))
        };
        if parameters > columns {
            session_bind_value(
                self.delete.as_mut(),
                columns + 1,
                &Value::Integer(i64::from(pk_only)),
            )?;
        }
        Ok(())
    }

    fn close(mut self, result: DbResult<()>) -> DbResult<()> {
        let result = session_update_free(&mut self.updates, result);
        let result = session_finalize_stmt(self.delete, result);
        let result = session_finalize_stmt(self.insert, result);
        session_finalize_stmt(self.select, result)
    }
}

fn session_update_find<'ctx, 'host>(
    ctx: &'ctx mut SessionApplyCtx<'host>,
    iter: &ChangesetIterator<'_>,
    pk_only: bool,
) -> DbResult<&'ctx mut (dyn SessionStatement + 'host)> {
    let new = session_changeset_new(iter);
    if new.iter().all(Option::is_none) {
        return Err(corrupt());
    }
    let mask = &mut ctx.update_mask;
    if mask.is_empty() {
        let len = (new.len() + 33) / 32;
        mask.try_reserve_exact(len)?;
        mask.resize(len, 0);
    } else {
        mask.fill(0);
    }
    for (i, value) in new.iter().enumerate() {
        if value.is_some() {
            mask[i / 32] |= 1 << (i % 32);
        }
    }
    if pk_only {
        mask[new.len() / 32] |= 1 << (new.len() % 32);
    }
    if let Some(index) = ctx.updates.iter().position(|up| up.mask == *mask) {
        ctx.updates[..=index].rotate_right(1);
    } else {
        if ctx.updates.len() == SESSION_UPDATE_CACHE_SZ {
            if let Some(old) = ctx.updates.pop() {
                old.statement.finalize()?;
            }
        }
        let mut sql = table_sql(b"UPDATE main.", &ctx.table)?;
        sql.append_str(b" SET ")?;
        let mut sep: &[u8] = b"";
        for (i, &key) in ctx.metadata.pk.iter().enumerate() {
            if key == 0 && new[i].is_some() {
                sql.append_str(sep)?;
                sql.append_ident(&ctx.metadata.columns[i].name, b'"')?;
                sql.append_printf(format_args!(" = ?{}", i * 2 + 1))?;
                sep = b", ";
            }
        }
        sql.append_str(b" WHERE ")?;
        sep = b"";
        let old = session_changeset_old(iter);
        for (i, &key) in ctx.metadata.pk.iter().enumerate() {
            if key != 0 || (!pk_only && old[i].is_some()) {
                sql.append_str(sep)?;
                if ctx.metadata.stat1 && i == 1 {
                    sql.append_str(b"idx IS CASE WHEN length(?4)=0 AND typeof(?4)='blob' THEN NULL ELSE ?4 END")?;
                } else {
                    sql.append_ident(&ctx.metadata.columns[i].name, b'"')?;
                    sql.append_printf(format_args!(" IS ?{}", i * 2 + 2))?;
                }
                sep = b" AND ";
            }
        }
        ctx.updates.try_reserve(1)?;
        let mut entry_mask = Vec::new();
        entry_mask.try_reserve_exact(mask.len())?;
        entry_mask.extend_from_slice(mask);
        let statement = ctx.host.prepare(&sql.0)?;
        ctx.updates.insert(
            0,
            SessionUpdate {
                mask: entry_mask,
                statement,
            },
        );
    }
    Ok(ctx.updates[0].statement.as_mut())
}

fn session_update_free(
    updates: &mut Vec<SessionUpdate<'_>>,
    mut result: DbResult<()>,
) -> DbResult<()> {
    for update in updates.drain(..) {
        result = session_finalize_stmt(update.statement, result);
    }
    result
}

fn session_bind_value(
    statement: &mut dyn SessionStatement,
    parameter: usize,
    value: &Value,
) -> DbResult<()> {
    statement.bind(parameter, value)
}

fn session_bind_row(
    statement: &mut dyn SessionStatement,
    values: &[Option<Value>],
    pk_only: Option<&[u8]>,
) -> DbResult<()> {
    for (i, value) in values.iter().enumerate() {
        if !pk_only.is_some_and(|pk| pk[i] == 0) {
            session_bind_value(statement, i + 1, value.as_ref().ok_or_else(corrupt)?)?;
        }
    }
    Ok(())
}

fn copy_value(value: &Value) -> DbResult<Value> {
    Ok(match value {
        Value::Text { bytes, encoding } => Value::Text {
            bytes: copy_bytes(bytes)?,
            encoding: *encoding,
        },
        Value::Blob(bytes) => Value::Blob(copy_bytes(bytes)?),
        Value::BlobWithZeros { prefix, tail } => Value::BlobWithZeros {
            prefix: copy_bytes(prefix)?,
            tail: *tail,
        },
        other => other.clone(),
    })
}

type SoughtRow = (Vec<Value>, bool);

fn session_seek_to_row(
    iter: &ChangesetIterator<'_>,
    ctx: &mut SessionApplyCtx<'_>,
) -> DbResult<Option<SoughtRow>> {
    let op = sqlite3changeset_op(iter)?.operation;
    let record = if op == ChangeOp::Insert {
        &iter.new
    } else {
        &iter.old
    };
    let pk = &ctx.metadata.pk;
    let statement = ctx.select.as_mut();
    session_bind_row(statement, record, Some(pk))?;
    let ignore_noop = ctx.flags.contains(ChangesetApplyFlags::IGNORENOOP);
    if ignore_noop {
        for (i, &key) in pk.iter().enumerate() {
            if key == 0 {
                let (value, undefined) = if op == ChangeOp::Delete {
                    (&Value::Null, Value::Null)
                } else {
                    (
                        iter.new[i].as_ref().unwrap_or(&Value::Null),
                        Value::Integer(i64::from(iter.new[i].is_none())),
                    )
                };
                session_bind_value(statement, i + 1 + pk.len(), &undefined)?;
                session_bind_value(statement, i + 1, value)?;
            }
        }
    }
    let result = (|| {
        let row = if ignore_noop {
            let noop_column = if ctx.metadata.stat1 { 3 } else { pk.len() };
            statement.step_with_int64(noop_column)?
        } else {
            statement.step()?.map(|row| (row, 0))
        };
        row.map(|(row, noop)| {
            let row = row
                .get(..pk.len())
                .ok_or_else(|| DbError::new(ResultCode::ERROR, "incomplete conflict row"))?;
            let mut owned = Vec::new();
            owned.try_reserve_exact(row.len())?;
            for value in row {
                owned.push(copy_value(value)?);
            }
            Ok((owned, noop != 0))
        })
        .transpose()
    })();
    if matches!(result, Ok(Some(_))) {
        result
    } else {
        let reset = statement.reset();
        result.and_then(|value| reset.map(|()| value))
    }
}

fn session_rebase_add(
    ctx: &mut SessionApplyCtx<'_>,
    callbacks: &mut ApplyState<'_, '_>,
    iter: &ChangesetIterator<'_>,
    replace: bool,
) -> DbResult<()> {
    let Some(buffer) = &mut callbacks.rebase else {
        return Ok(());
    };
    let op = sqlite3changeset_op(iter)?.operation;
    if !ctx.rebase_started {
        let table = iter.table.as_ref().ok_or_else(corrupt)?;
        buffer.append_table_header(false, &table.name, &ctx.metadata.pk)?;
        ctx.rebase_started = true;
    }
    buffer.append_byte(if op == ChangeOp::Delete {
        DELETE
    } else {
        INSERT
    })?;
    buffer.append_byte(u8::from(replace))?;
    for (i, &key) in ctx.metadata.pk.iter().enumerate() {
        let value = if op == ChangeOp::Delete || (op == ChangeOp::Update && key != 0) {
            &iter.old[i]
        } else {
            &iter.new[i]
        };
        buffer.append_value(value.as_ref())?;
    }
    Ok(())
}

fn session_conflict_handler(
    kind: ConflictKind,
    ctx: &mut SessionApplyCtx<'_>,
    iter: &mut ChangesetIterator<'_>,
    callbacks: &mut ApplyState<'_, '_>,
    seek: bool,
) -> DbResult<bool> {
    if ctx.defer_constraints && kind == ConflictKind::Conflict {
        ctx.constraints.append_blob(raw_change(iter)?)?;
        return Ok(false);
    }
    let op = sqlite3changeset_op(iter)?.operation;
    let row = if seek {
        session_seek_to_row(iter, ctx)?
    } else {
        None
    };
    let (found, action) = if let Some((row, noop)) = row {
        let action = if noop {
            ConflictAction::Omit
        } else {
            iter.conflict = Some(row);
            let action = (callbacks.conflict)(kind, iter);
            iter.conflict = None;
            action
        };
        ctx.select.reset()?;
        (true, action)
    } else {
        let action = if op == ChangeOp::Delete
            && kind == ConflictKind::Data
            && ctx.flags.contains(ChangesetApplyFlags::IGNORENOOP)
        {
            ConflictAction::Omit
        } else {
            let missing = if kind == ConflictKind::Data {
                ConflictKind::NotFound
            } else {
                ConflictKind::Constraint
            };
            (callbacks.conflict)(missing, iter)
        };
        (false, action)
    };
    let replace = match action {
        ConflictAction::Omit => false,
        ConflictAction::Replace if found => true,
        ConflictAction::Abort => {
            return Err(DbError::new(ResultCode::ABORT, "changeset apply aborted"))
        }
        _ => return Err(misuse("invalid changeset conflict action")),
    };
    session_rebase_add(ctx, callbacks, iter, replace)?;
    Ok(replace)
}

fn session_step_reset(statement: &mut dyn SessionStatement) -> DbResult<()> {
    let result = statement.step().map(|_| ());
    let reset = statement.reset();
    result.and(reset)
}

fn is_constraint(error: &DbError) -> bool {
    error.code.primary() == ResultCode::CONSTRAINT
}

enum Retry {
    None,
    WithoutOldValues,
    ReplaceInsert,
}

fn session_apply_one_op(
    iter: &mut ChangesetIterator<'_>,
    ctx: &mut SessionApplyCtx<'_>,
    callbacks: &mut ApplyState<'_, '_>,
    first_attempt: bool,
) -> DbResult<Retry> {
    let op = sqlite3changeset_op(iter)?.operation;
    let result = match op {
        ChangeOp::Delete => {
            let use_pk = iter.patchset.then_some(ctx.metadata.pk.as_slice());
            session_bind_row(ctx.delete.as_mut(), &iter.old, use_pk)?;
            ctx.bind_delete_control(iter.patchset || !first_attempt)?;
            session_step_reset(ctx.delete.as_mut())
        }
        ChangeOp::Update => {
            let pk_only = iter.patchset || !first_attempt;
            // Bind against the cache entry without reborrowing the context.
            let stmt = session_update_find(ctx, iter, pk_only)?;
            for (i, &key) in sqlite3changeset_pk(iter)?.iter().enumerate() {
                if let Some(old) = iter.old[i].as_ref().filter(|_| !pk_only || key != 0) {
                    session_bind_value(stmt, i * 2 + 2, old)?;
                }
                if let Some(new) = &iter.new[i] {
                    session_bind_value(stmt, i * 2 + 1, new)?;
                }
            }
            session_step_reset(stmt)
        }
        ChangeOp::Insert => {
            let existing = if ctx.metadata.stat1 {
                session_seek_to_row(iter, ctx)
            } else {
                Ok(None)
            };
            match existing {
                Ok(Some(_)) => {
                    // The stat1 table has no declared key, so detect duplicates here.
                    ctx.select.reset()?;
                    Err(DbError::new(
                        ResultCode::CONSTRAINT,
                        "duplicate sqlite_stat1 row",
                    ))
                }
                Ok(None) => {
                    session_bind_row(ctx.insert.as_mut(), &iter.new, None)?;
                    session_step_reset(ctx.insert.as_mut())
                }
                Err(error) => Err(error),
            }
        }
    };
    match result {
        Ok(()) if op != ChangeOp::Insert && ctx.host.changes() == 0 => {
            let replace =
                session_conflict_handler(ConflictKind::Data, ctx, iter, callbacks, first_attempt)?;
            Ok(if replace {
                Retry::WithoutOldValues
            } else {
                Retry::None
            })
        }
        Err(error) if is_constraint(&error) => {
            let replace = session_conflict_handler(
                ConflictKind::Conflict,
                ctx,
                iter,
                callbacks,
                first_attempt && op == ChangeOp::Insert,
            )?;
            Ok(if replace {
                Retry::ReplaceInsert
            } else {
                Retry::None
            })
        }
        result => result.map(|()| Retry::None),
    }
}

fn session_exec(host: &dyn SessionHost, sql: &[u8]) -> DbResult<()> {
    let mut statement = host.prepare(sql)?;
    let result = (|| {
        while statement.step()?.is_some() {}
        Ok(())
    })();
    session_finalize_stmt(statement, result)
}

#[derive(Clone, Copy)]
enum Savepoint {
    Apply,
    Replace,
    Update,
}

impl Savepoint {
    fn begin(self, host: &dyn SessionHost) -> DbResult<()> {
        session_exec(
            host,
            match self {
                Self::Apply => b"SAVEPOINT changeset_apply",
                Self::Replace => b"SAVEPOINT replace_op",
                Self::Update => b"SAVEPOINT update_op",
            },
        )
    }

    fn release(self, host: &dyn SessionHost) -> DbResult<()> {
        session_exec(
            host,
            match self {
                Self::Apply => b"RELEASE changeset_apply",
                Self::Replace => b"RELEASE replace_op",
                Self::Update => b"RELEASE update_op",
            },
        )
    }

    fn rollback(self, host: &dyn SessionHost) -> DbResult<()> {
        session_exec(
            host,
            match self {
                Self::Apply => b"ROLLBACK TO changeset_apply",
                Self::Replace => b"ROLLBACK TO replace_op",
                Self::Update => b"ROLLBACK TO update_op",
            },
        )
    }

    fn finish<T>(self, host: &dyn SessionHost, result: DbResult<T>) -> DbResult<T> {
        if let Ok(value) = result {
            match self.release(host) {
                Ok(()) => return Ok(value),
                Err(error) if matches!(self, Self::Replace) => return Err(error),
                Err(error) => {
                    let _ = self.rollback(host);
                    let _ = self.release(host);
                    return Err(error);
                }
            }
        }
        // Preserve the original failure even if cleanup also fails.
        let _ = self.rollback(host);
        let _ = self.release(host);
        result
    }
}

fn session_apply_one_with_retry(
    iter: &mut ChangesetIterator<'_>,
    ctx: &mut SessionApplyCtx<'_>,
    callbacks: &mut ApplyState<'_, '_>,
) -> DbResult<()> {
    match session_apply_one_op(iter, ctx, callbacks, true)? {
        Retry::None => Ok(()),
        Retry::WithoutOldValues => session_apply_one_op(iter, ctx, callbacks, false).map(drop),
        Retry::ReplaceInsert => {
            Savepoint::Replace.begin(ctx.host)?;
            let result = (|| {
                session_bind_row(ctx.delete.as_mut(), &iter.new, Some(&ctx.metadata.pk))?;
                ctx.bind_delete_control(true)?;
                session_step_reset(ctx.delete.as_mut())?;
                session_apply_one_op(iter, ctx, callbacks, false).map(drop)
            })();
            Savepoint::Replace.finish(ctx.host, result)
        }
    }
}

fn session_retry_iter_init<'a>(
    data: &'a [u8],
    patchset: bool,
    ctx: &SessionApplyCtx<'_>,
) -> DbResult<ChangesetIterator<'a>> {
    let mut iter = session_changeset_start(
        ChangesetSource::Buffer(data),
        ChangesetStartFlags(ctx.flags.0 & ChangesetApplyFlags::INVERT.0),
        true,
    );
    iter.patchset = patchset;
    iter.table = Some(ChangesetTable {
        name: copy_bytes(&ctx.table)?,
        primary_key: copy_bytes(&ctx.metadata.pk)?,
    });
    for values in [&mut iter.old, &mut iter.new] {
        values.try_reserve_exact(ctx.metadata.pk.len())?;
        values.resize_with(ctx.metadata.pk.len(), || None);
    }
    Ok(iter)
}

fn session_apply_retry_buffer(
    data: &[u8],
    skip: Option<usize>,
    patchset: bool,
    ctx: &mut SessionApplyCtx<'_>,
    callbacks: &mut ApplyState<'_, '_>,
) -> DbResult<()> {
    let mut iter = session_retry_iter_init(data, patchset, ctx)?;
    let mut index = 0;
    while sqlite3changeset_next(&mut iter)? == ChangesetStep::Row {
        if skip != Some(index) {
            session_apply_one_with_retry(&mut iter, ctx, callbacks)?;
        }
        index += 1;
    }
    Ok(())
}

fn index_pragma<'a>(
    host: &'a dyn SessionHost,
    prefix: &[u8],
    name: &[u8],
    prepare_error: &mut Option<DbError>,
) -> DbResult<ApplyStatement<'a>> {
    let mut sql = SessionBuffer::default();
    sql.append_str(prefix)?;
    sql.append_ident(name, b'\'')?;
    sql.append_byte(b')')?;
    capture_prepare_error(host.prepare(&sql.0), prepare_error)
}

fn metadata_error() -> DbError {
    DbError::new(ResultCode::ERROR, "invalid index metadata")
}

fn pragma_int(row: &[Value], column: usize) -> DbResult<i64> {
    match row.get(column) {
        Some(Value::Integer(value)) => Ok(*value),
        _ => Err(metadata_error()),
    }
}

fn session_unique_columns(
    ctx: &SessionApplyCtx<'_>,
    prepare_error: &mut Option<DbError>,
) -> DbResult<Vec<bool>> {
    let host = ctx.host;
    let mut unique = Vec::new();
    unique.try_reserve_exact(ctx.metadata.pk.len())?;
    unique.resize(ctx.metadata.pk.len(), false);
    let mut list = index_pragma(host, b"PRAGMA main.index_list(", &ctx.table, prepare_error)?;
    let result = (|| {
        while let Some(row) = list.step()? {
            if pragma_int(row, 2)? == 0 {
                continue;
            }
            let partial = pragma_int(row, 4)? != 0;
            let Some(Value::Text { bytes, encoding }) = row.get(1) else {
                return Err(metadata_error());
            };
            let name = session_text_utf8(bytes, *encoding)?;
            let mut info = index_pragma(host, b"PRAGMA main.index_xinfo(", &name, prepare_error)?;
            let result = (|| {
                while let Some(row) = info.step()? {
                    if pragma_int(row, 5)? == 0 {
                        continue;
                    }
                    if partial || pragma_int(row, 1)? == -2 {
                        unique.fill(true);
                    } else if let Some(Value::Text { bytes, encoding }) = row.get(2) {
                        let name = session_text_utf8(bytes, *encoding)?;
                        for (flag, column) in unique.iter_mut().zip(&ctx.metadata.columns) {
                            *flag |= column.name.eq_ignore_ascii_case(&name);
                        }
                    }
                }
                Ok(())
            })();
            session_finalize_stmt(info, result)?;
        }
        Ok(unique)
    })();
    session_finalize_stmt(list, result)
}

fn update_sql(table: &[u8], assignments: &[u8], predicate: &[u8]) -> DbResult<SessionBuffer> {
    let mut sql = table_sql(b"UPDATE main.", table)?;
    sql.append_str(b" SET ")?;
    sql.append_blob(assignments)?;
    sql.append_str(b" WHERE ")?;
    sql.append_blob(predicate)?;
    Ok(sql)
}

fn session_update_to_update<'host>(
    ctx: &SessionApplyCtx<'host>,
    iter: &ChangesetIterator<'_>,
    prepare_error: &mut Option<DbError>,
) -> DbResult<ApplyStatement<'host>> {
    let unique = session_unique_columns(ctx, prepare_error)?;
    let mut random = SessionBuffer::default();
    let mut final_set = SessionBuffer::default();
    let mut predicate = SessionBuffer::default();
    let pk = &ctx.metadata.pk;
    for (i, column) in ctx.metadata.columns.iter().enumerate() {
        if pk[i] != 0 {
            if !predicate.0.is_empty() {
                predicate.append_str(b" AND ")?;
            }
            predicate.append_ident(&column.name, b'"')?;
            predicate.append_printf(format_args!(" IS ?{}", i + 1))?;
        } else if let Some(value) = &iter.new[i] {
            if unique[i] {
                if !random.0.is_empty() {
                    random.append_str(b", ")?;
                }
                random.append_ident(&column.name, b'"')?;
                random.append_str(b" = ")?;
                random.append_str(match value {
                    Value::Null => b"NULL",
                    Value::Text { .. } => b"CAST(random() AS TEXT)",
                    Value::Blob(_) | Value::ZeroBlob(_) | Value::BlobWithZeros { .. } => {
                        b"unhex(hex(random()))"
                    }
                    _ => b"random()",
                })?;
            }
            if !final_set.0.is_empty() {
                final_set.append_str(b", ")?;
            }
            final_set.append_ident(&column.name, b'"')?;
            final_set.append_printf(format_args!(" = ?{}", i + 1))?;
        }
    }
    if random.0.is_empty() {
        return Err(DbError::new(
            ResultCode::CONSTRAINT,
            "no unique column to retry",
        ));
    }
    let random_sql = update_sql(&ctx.table, &random.0, &predicate.0)?;
    let final_sql = update_sql(&ctx.table, &final_set.0, &predicate.0)?;
    let mut random = capture_prepare_error(ctx.host.prepare(&random_sql.0), prepare_error)?;
    let mut final_stmt = match capture_prepare_error(ctx.host.prepare(&final_sql.0), prepare_error)
    {
        Ok(stmt) => stmt,
        Err(error) => return session_finalize_stmt(random, Err(error)),
    };
    let result = (|| {
        session_bind_row(random.as_mut(), &iter.old, Some(pk))?;
        session_bind_row(final_stmt.as_mut(), &iter.old, Some(pk))?;
        for (i, value) in iter.new.iter().enumerate() {
            if let Some(value) = value.as_ref().filter(|_| pk[i] == 0) {
                session_bind_value(final_stmt.as_mut(), i + 1, value)?;
            }
        }
        session_step_reset(random.as_mut())
    })();
    match session_finalize_stmt(random, result) {
        Ok(()) => Ok(final_stmt),
        Err(error) => session_finalize_stmt(final_stmt, Err(error)),
    }
}

fn retry_until_stalled(
    initial: Option<&[u8]>,
    mut skip: Option<usize>,
    patchset: bool,
    ctx: &mut SessionApplyCtx<'_>,
    callbacks: &mut ApplyState<'_, '_>,
) -> DbResult<()> {
    let mut initial = initial;
    while initial.is_some() || !ctx.constraints.0.is_empty() {
        let owned;
        let data = if let Some(data) = initial.take() {
            data
        } else {
            owned = mem::take(&mut ctx.constraints);
            &owned.0
        };
        session_apply_retry_buffer(data, skip.take(), patchset, ctx, callbacks)?;
        if ctx.constraints.0.len() >= data.len() {
            break;
        }
    }
    Ok(())
}

fn session_retry_constraints(
    patchset: bool,
    ctx: &mut SessionApplyCtx<'_>,
    callbacks: &mut ApplyState<'_, '_>,
) -> DbResult<()> {
    retry_until_stalled(None, None, patchset, ctx, callbacks)?;
    let mut update_index = 0;
    while !ctx.constraints.0.is_empty() && !ctx.flags.contains(ChangesetApplyFlags::NOUPDATELOOP) {
        let original = mem::take(&mut ctx.constraints);
        let mut iter = session_retry_iter_init(&original.0, patchset, ctx)?;
        let mut seen = 0;
        let mut skip = 0;
        let found = loop {
            if sqlite3changeset_next(&mut iter)? == ChangesetStep::Done {
                break false;
            }
            if iter.operation == Some(ChangeOp::Update) {
                if seen == update_index {
                    break true;
                }
                seen += 1;
            }
            skip += 1;
        };
        if !found {
            drop(iter);
            ctx.constraints = original;
            break;
        }
        Savepoint::Update.begin(ctx.host)?;
        let attempted = (|| {
            let mut final_stmt =
                match session_update_to_update(ctx, &iter, &mut callbacks.prepare_error) {
                    Ok(stmt) => stmt,
                    Err(error) if is_constraint(&error) => return Ok(false),
                    Err(error) => return Err(error),
                };
            if let Err(error) =
                retry_until_stalled(Some(&original.0), Some(skip), patchset, ctx, callbacks)
            {
                return session_finalize_stmt(final_stmt, Err(error));
            }
            let result = final_stmt.step().map(|_| ());
            match session_finalize_stmt(final_stmt, result) {
                Err(error) if is_constraint(&error) => Ok(false),
                result => result.map(|()| true),
            }
        })();
        drop(iter);
        if attempted? {
            update_index = 0;
        } else {
            let rollback = Savepoint::Update.rollback(ctx.host);
            ctx.constraints = original;
            rollback?;
            update_index += 1;
        }
        Savepoint::Update.release(ctx.host)?;
    }
    if !ctx.constraints.0.is_empty() {
        let left = mem::take(&mut ctx.constraints);
        ctx.defer_constraints = false;
        session_apply_retry_buffer(&left.0, None, patchset, ctx, callbacks)?;
    }
    Ok(())
}

fn apply_table_metadata(
    host: &dyn SessionApplyHost,
    table: &[u8],
    pk: &[u8],
) -> DbResult<Option<TableMetadata>> {
    let mut metadata = session_table_info(host, b"main", table, true)?;
    let mut message = SessionBuffer::default();
    if metadata.pk.is_empty() {
        message.append_blob(b"sqlite3changeset_apply(): no such table: ")?;
        message.append_blob(table)?;
    } else if metadata.pk.len() < pk.len() {
        message.append_blob(b"sqlite3changeset_apply(): table ")?;
        message.append_blob(table)?;
        message.append_printf(format_args!(
            " has {} columns, expected {} or more",
            metadata.pk.len(),
            pk.len()
        ))?;
    } else if !metadata.pk.starts_with(pk) || metadata.pk[pk.len()..].iter().any(|&key| key != 0) {
        message.append_blob(b"sqlite3changeset_apply(): primary key mismatch for table ")?;
        message.append_blob(table)?;
    } else {
        metadata.pk.truncate(pk.len());
        metadata.columns.truncate(pk.len());
        return Ok(Some(metadata));
    }
    host.log_schema_mismatch(&DbError::from_bytes(ResultCode::SCHEMA, message.0));
    Ok(None)
}

fn apply_rows(
    host: &dyn SessionApplyHost,
    iter: &mut ChangesetIterator<'_>,
    filter: &mut Filter<'_, '_>,
    callbacks: &mut ApplyState<'_, '_>,
    flags: ChangesetApplyFlags,
) -> DbResult<()> {
    let mut table = None;
    let result = (|| {
        let mut new_table = false;
        while session_changeset_next(iter, ReadMode::Values, &mut new_table)? == ChangesetStep::Row
        {
            if mem::take(&mut new_table) {
                if let Some(mut previous) = table.take() {
                    let result = session_retry_constraints(iter.patchset, &mut previous, callbacks);
                    previous.close(result)?;
                }
                let op = sqlite3changeset_op(iter)?;
                if let Filter::Table(Some(filter)) = filter {
                    if !filter(op.table) {
                        continue;
                    }
                }
                if let Some(metadata) =
                    apply_table_metadata(host, op.table, sqlite3changeset_pk(iter)?)?
                {
                    table = Some(SessionApplyCtx::new(
                        host,
                        op.table,
                        metadata,
                        flags,
                        &mut callbacks.prepare_error,
                    )?);
                }
            }
            if let Some(table) = &mut table {
                if let Filter::Change(Some(filter)) = filter {
                    if !filter(iter) {
                        continue;
                    }
                }
                session_apply_one_with_retry(iter, table, callbacks)?;
            }
        }
        if let Some(table) = &mut table {
            session_retry_constraints(iter.patchset, table, callbacks)?;
        }
        let fk = host.deferred_foreign_keys()?;
        if fk != 0 {
            let mut conflict = session_changeset_start(
                ChangesetSource::Buffer(&[]),
                ChangesetStartFlags::default(),
                false,
            );
            conflict.foreign_key_conflicts = Some(fk);
            if (callbacks.conflict)(ConflictKind::ForeignKey, &conflict) != ConflictAction::Omit {
                return Err(DbError::new(
                    ResultCode::CONSTRAINT,
                    "foreign key constraint failed",
                ));
            }
        }
        Ok(())
    })();
    match table {
        Some(table) => table.close(result),
        None => result,
    }
}

fn session_changeset_apply(
    host: &dyn SessionApplyHost,
    mut iter: ChangesetIterator<'_>,
    mut filter: Filter<'_, '_>,
    conflict: &mut ApplyConflict<'_>,
    rebase_requested: bool,
    flags: ChangesetApplyFlags,
) -> DbResult<RebaseOutcome> {
    with_scope(host, || {
        let mut callbacks = ApplyState {
            conflict,
            rebase: rebase_requested.then(SessionBuffer::default),
            prepare_error: None,
        };
        let result: DbResult<_> = (|| {
            let fk = if flags.contains(ChangesetApplyFlags::FKNOACTION) {
                Some(host.enter_fk_no_action()?)
            } else {
                None
            };
            iter.input.no_discard = true;
            let savepoint = !flags.contains(ChangesetApplyFlags::NOSAVEPOINT);
            let begin = if savepoint {
                Savepoint::Apply.begin(host)
            } else {
                Ok(())
            };
            let result = begin
                .and_then(|()| session_exec(host, b"PRAGMA defer_foreign_keys = 1"))
                .and_then(|()| apply_rows(host, &mut iter, &mut filter, &mut callbacks, flags));
            let result = result.and(session_exec(host, b"PRAGMA defer_foreign_keys = 0"));
            let result = if savepoint {
                Savepoint::Apply.finish(host, result)
            } else {
                result
            };
            let restored = fk.map_or(Ok(()), |flag| host.leave_fk_no_action(flag));
            result.and(restored)?;
            Ok(RebaseOutcome::after_successful_apply(
                rebase_requested,
                iter.patchset,
                callbacks
                    .rebase
                    .take()
                    .map_or_else(Vec::new, |buffer| buffer.0),
            ))
        })();
        if let Err(error) = &result {
            let mut published = callbacks
                .prepare_error
                .unwrap_or_else(|| DbError::new(error.code, apply_error_message(error.code)));
            published.code = error.code;
            host.set_apply_error(Some(&published));
        } else {
            host.set_apply_error(None);
        }
        result
    })
}

fn session_changeset_apply_v23(
    host: &dyn SessionApplyHost,
    source: ChangesetSource<'_>,
    filter: Filter<'_, '_>,
    conflict: &mut ApplyConflict<'_>,
    rebase_requested: bool,
    flags: ChangesetApplyFlags,
) -> DbResult<RebaseOutcome> {
    let start = ChangesetStartFlags(flags.0 & ChangesetApplyFlags::INVERT.0);
    session_changeset_apply(
        host,
        session_changeset_start(source, start, true),
        filter,
        conflict,
        rebase_requested,
        flags,
    )
}

pub fn sqlite3changeset_apply(
    host: &dyn SessionApplyHost,
    data: &[u8],
    filter: Option<&mut TableFilter<'_>>,
    conflict: &mut ApplyConflict<'_>,
) -> DbResult<()> {
    sqlite3changeset_apply_v2(
        host,
        data,
        filter,
        conflict,
        false,
        ChangesetApplyFlags::default(),
    )
    .map(drop)
}

pub fn sqlite3changeset_apply_v2(
    host: &dyn SessionApplyHost,
    data: &[u8],
    filter: Option<&mut TableFilter<'_>>,
    conflict: &mut ApplyConflict<'_>,
    rebase_requested: bool,
    flags: ChangesetApplyFlags,
) -> DbResult<RebaseOutcome> {
    session_changeset_apply_v23(
        host,
        ChangesetSource::Buffer(data),
        Filter::Table(filter),
        conflict,
        rebase_requested,
        flags,
    )
}

pub fn sqlite3changeset_apply_v3(
    host: &dyn SessionApplyHost,
    data: &[u8],
    filter: Option<&mut ApplyFilter<'_>>,
    conflict: &mut ApplyConflict<'_>,
    rebase_requested: bool,
    flags: ChangesetApplyFlags,
) -> DbResult<RebaseOutcome> {
    session_changeset_apply_v23(
        host,
        ChangesetSource::Buffer(data),
        Filter::Change(filter),
        conflict,
        rebase_requested,
        flags,
    )
}

pub fn sqlite3changeset_apply_strm(
    host: &dyn SessionApplyHost,
    input: &mut ChangesetInput<'_>,
    filter: Option<&mut TableFilter<'_>>,
    conflict: &mut ApplyConflict<'_>,
) -> DbResult<()> {
    sqlite3changeset_apply_v2_strm(
        host,
        input,
        filter,
        conflict,
        false,
        ChangesetApplyFlags::default(),
    )
    .map(drop)
}

pub fn sqlite3changeset_apply_v2_strm(
    host: &dyn SessionApplyHost,
    input: &mut ChangesetInput<'_>,
    filter: Option<&mut TableFilter<'_>>,
    conflict: &mut ApplyConflict<'_>,
    rebase_requested: bool,
    flags: ChangesetApplyFlags,
) -> DbResult<RebaseOutcome> {
    session_changeset_apply_v23(
        host,
        borrowed_stream(input),
        Filter::Table(filter),
        conflict,
        rebase_requested,
        flags,
    )
}

pub fn sqlite3changeset_apply_v3_strm(
    host: &dyn SessionApplyHost,
    input: &mut ChangesetInput<'_>,
    filter: Option<&mut ApplyFilter<'_>>,
    conflict: &mut ApplyConflict<'_>,
    rebase_requested: bool,
    flags: ChangesetApplyFlags,
) -> DbResult<RebaseOutcome> {
    session_changeset_apply_v23(
        host,
        borrowed_stream(input),
        Filter::Change(filter),
        conflict,
        rebase_requested,
        flags,
    )
}

#[cfg(test)]
mod tests {
    use super::super::part_01::{
        sqlite3changeset_start, sqlite3changeset_start_strm, sqlite3changeset_start_v2,
        SessionColumn, SessionHooks, STAT1_METADATA_SQL,
    };
    use super::*;
    use core::sqliteint::{Encoding, PreUpdateHook};
    use std::{
        collections::{BTreeMap, VecDeque},
        sync::Mutex,
    };

    const HEADER: &[u8] = b"T\x02\x01\0t\0";
    const INSERT_1: &[u8] = b"\x12\x02\x01\0\0\0\0\0\0\0\x01\x03\x02a\xff";
    const DELETE_1: &[u8] = b"\x09\0\x01\0\0\0\0\0\0\0\x01\x03\x02a\xff";

    fn wire(changes: &[&[u8]]) -> Vec<u8> {
        [HEADER, &changes.concat()].concat()
    }

    fn update(before: i64, after: i64, key: i64) -> Vec<u8> {
        let mut buffer = SessionBuffer(vec![UPDATE, 0]);
        for value in [Some(key), Some(before), None, Some(after)] {
            buffer
                .append_value(value.map(Value::Integer).as_ref())
                .unwrap();
        }
        buffer.0
    }

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    #[test]
    fn iterator_distinguishes_patchset_omissions_and_preserves_sticky_errors() {
        let patch = b"P\x03\x02\0\x01t\0\x17\xff\x05\x05\x01\x80\0\0\0\0\0\0\0\x09\0\x05\x05";
        let mut position = 0;
        let eof_error = DbError::new(ResultCode(266), "stream failed after patch");
        let mut iter = sqlite3changeset_start_strm(Box::new(|out| {
            if let Some(&byte) = patch.get(position) {
                out[0] = byte;
                position += 1;
                Ok(1)
            } else {
                Ok(0)
            }
        }))
        .unwrap();
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Row
        );
        assert_eq!(sqlite3changeset_pk(&iter).unwrap(), &[2, 0, 1]);
        assert_eq!(sqlite3changeset_op(&iter).unwrap().indirect.as_raw(), 255);
        assert_eq!(sqlite3changeset_old(&iter, 0).unwrap(), Some(&Value::Null));
        assert_eq!(sqlite3changeset_old(&iter, 1).unwrap(), None);
        assert_eq!(
            sqlite3changeset_old(&iter, 2).unwrap(),
            Some(&Value::Integer(i64::MIN))
        );
        assert_eq!(sqlite3changeset_new(&iter, 1).unwrap(), Some(&Value::Null));
        assert_eq!(
            sqlite3changeset_new(&iter, -1).unwrap_err().code,
            ResultCode::RANGE
        );
        assert_eq!(
            sqlite3changeset_conflict(&iter, 0).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Row
        );
        assert_eq!(
            sqlite3changeset_op(&iter).unwrap().operation,
            ChangeOp::Delete
        );
        assert_eq!(sqlite3changeset_old(&iter, 1).unwrap(), None);
        assert_eq!(
            sqlite3changeset_new(&iter, 0).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Done
        );

        let mut iter = sqlite3changeset_start_strm(Box::new(|_| Err(eof_error.clone()))).unwrap();
        assert_eq!(sqlite3changeset_next(&mut iter).unwrap_err(), eof_error);
        assert_eq!(sqlite3changeset_next(&mut iter).unwrap_err(), eof_error);
        assert_eq!(sqlite3changeset_finalize(iter).unwrap_err(), eof_error);
    }

    #[test]
    fn invert_keeps_primary_key_bytes_and_some_null_distinct_from_undefined() {
        let mut input = wire(&[INSERT_1, &update(i64::MIN, i64::MAX, 1), DELETE_1]);
        input[2] = 2;
        let inverse = sqlite3changeset_invert(&input).unwrap();
        assert_eq!(&inverse[..HEADER.len()], &input[..HEADER.len()]);
        assert_eq!(sqlite3changeset_invert(&inverse).unwrap(), input);
        let mut iter = sqlite3changeset_start_v2(&input, ChangesetStartFlags::INVERT).unwrap();
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Row
        );
        assert_eq!(
            sqlite3changeset_old(&iter, 1).unwrap(),
            Some(&text(b"a\xff"))
        );
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Row
        );
        assert_eq!(
            sqlite3changeset_old(&iter, 0).unwrap(),
            Some(&Value::Integer(1))
        );
        assert_eq!(
            sqlite3changeset_old(&iter, 1).unwrap(),
            Some(&Value::Integer(i64::MAX))
        );
        assert_eq!(sqlite3changeset_new(&iter, 0).unwrap(), None);
        assert_eq!(
            sqlite3changeset_new(&iter, 1).unwrap(),
            Some(&Value::Integer(i64::MIN))
        );
        assert_eq!(
            sqlite3changeset_invert(b"P\x01\x01t\0").unwrap_err().code,
            ResultCode::CORRUPT
        );

        let mixed = [input.as_slice(), b"P\x01\x01u\0"].concat();
        let mut iter = sqlite3changeset_start(&mixed).unwrap();
        for _ in 0..3 {
            assert_eq!(
                sqlite3changeset_next(&mut iter).unwrap(),
                ChangesetStep::Row
            );
        }
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn raw_stream_concat_preserves_input_bytes_and_cancels_equal_updates() {
        let first = wire(&[&update(1, 2, 7)]);
        let second = wire(&[&update(2, 1, 7)]);
        assert!(sqlite3changeset_concat(&first, &second).unwrap().is_empty());
        assert!(
            sqlite3changeset_concat(&wire(&[INSERT_1]), &wire(&[DELETE_1]))
                .unwrap()
                .is_empty()
        );

        let mut input = wire(&[INSERT_1]);
        let adjustment = wire(&[&update(42, 44, 1)]);
        let expected = sqlite3changeset_concat(&input, &adjustment).unwrap();
        let mut result = Vec::new();
        let mut left = input.as_slice();
        let mut right = adjustment.as_slice();
        sqlite3changeset_concat_strm(
            &mut |out| Ok(std::io::Read::read(&mut left, &mut out[..1]).unwrap()),
            &mut |out| Ok(std::io::Read::read(&mut right, &mut out[..1]).unwrap()),
            &mut |bytes| {
                result.extend_from_slice(bytes);
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(result, expected);
        let mut iter = sqlite3changeset_start(&result).unwrap();
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Row
        );
        assert_eq!(sqlite3changeset_op(&iter).unwrap().indirect.as_raw(), 0);
        assert_eq!(
            sqlite3changeset_new(&iter, 1).unwrap(),
            Some(&Value::Integer(44))
        );
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Done
        );

        input[0] = b'P';
        assert_eq!(
            sqlite3changeset_concat(&result, &input).unwrap_err().code,
            ResultCode::ERROR
        );
    }

    #[test]
    fn rebase_uses_omitted_remote_values_and_drops_replaced_updates() {
        let remote = wire(&[b"\x12\0\x01\0\0\0\0\0\0\0\x01\x01\0\0\0\0\0\0\0\x04"]);
        let local = wire(&[&update(2, 6, 1)]);
        let mut rebaser = sqlite3rebaser_create().unwrap();
        sqlite3rebaser_configure(&mut rebaser, &remote).unwrap();
        assert_eq!(
            sqlite3rebaser_rebase(&mut rebaser, &local).unwrap(),
            wire(&[&update(4, 6, 1)])
        );

        let mut remote = remote;
        remote[HEADER.len() + 1] = 1;
        sqlite3rebaser_configure(&mut rebaser, &remote).unwrap();
        let mut input = local.as_slice();
        let mut result = Vec::new();
        sqlite3rebaser_rebase_strm(
            &mut rebaser,
            &mut |out| Ok(std::io::Read::read(&mut input, out).unwrap()),
            &mut |chunk| {
                result.extend_from_slice(chunk);
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(result, HEADER);
    }

    #[test]
    fn session_rebase_output_error_takes_precedence_after_iterator_error() {
        let mut rebaser = sqlite3rebaser_create().unwrap();
        let expected = wire(&[INSERT_1]);
        let broken = wire(&[INSERT_1, b"\x12\0\x01"]);
        let failure = DbError::new(ResultCode::ABORT, "output stopped");
        for fail_output in [false, true] {
            let mut input = broken.as_slice();
            let mut chunks = Vec::new();
            let error = sqlite3rebaser_rebase_strm(
                &mut rebaser,
                &mut |out| Ok(std::io::Read::read(&mut input, out).unwrap()),
                &mut |chunk| {
                    chunks.push(chunk.to_vec());
                    if fail_output {
                        Err(failure.clone())
                    } else {
                        Ok(())
                    }
                },
            )
            .unwrap_err();
            assert_eq!(chunks.as_slice(), std::slice::from_ref(&expected));
            if fail_output {
                assert_eq!(error, failure);
            } else {
                assert_eq!(error.code, ResultCode::CORRUPT);
            }
        }
    }

    #[test]
    fn builder_validates_record_side_and_keeps_unconverted_wire_values() {
        let mut group = sqlite3changegroup_new().unwrap();
        assert_eq!(
            sqlite3changegroup_change_null(&mut group, true, 0)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        sqlite3changegroup_add(&mut group, &wire(&[INSERT_1])).unwrap();
        sqlite3changegroup_change_begin(&mut group, ChangeOp::Update, b"T", 256).unwrap();
        assert_eq!(
            sqlite3changegroup_change_begin(&mut group, ChangeOp::Update, b"t", 0)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(
            sqlite3changegroup_change_null(&mut group, false, 2)
                .unwrap_err()
                .code,
            ResultCode::RANGE
        );
        sqlite3changegroup_change_int64(&mut group, false, 0, i64::MIN).unwrap();
        let nan = f64::from_bits(0x7ff8_1122_3344_5566);
        sqlite3changegroup_change_double(&mut group, true, 1, nan).unwrap();
        let field = &group.pending.as_ref().unwrap().fields[3].0;
        assert_eq!(field, b"\x02\x7f\xf8\x11\x22\x33\x44\x55\x66");
        sqlite3changegroup_change_text(&mut group, true, 1, b"\0\xff").unwrap();
        assert_eq!(
            group.pending.as_ref().unwrap().fields[3].0,
            b"\x03\x02\0\xff"
        );
    }

    struct Step {
        sql: &'static str,
        bindings: &'static [(usize, i64)],
        result: DbResult<Option<Vec<Value>>>,
    }

    fn sql(sql: &'static str) -> Step {
        Step {
            sql,
            bindings: &[],
            result: Ok(None),
        }
    }

    fn row(sql: &'static str, values: Vec<Value>) -> Step {
        Step {
            sql,
            bindings: &[],
            result: Ok(Some(values)),
        }
    }

    fn failure(sql: &'static str, code: ResultCode) -> Step {
        Step {
            sql,
            bindings: &[],
            result: Err(DbError::new(code, "scripted failure")),
        }
    }

    fn stat1_metadata_sql() -> &'static str {
        std::str::from_utf8(STAT1_METADATA_SQL).unwrap()
    }

    fn stat1_metadata_steps() -> impl Iterator<Item = Step> {
        (0..2).flat_map(|_| {
            [b"tbl".as_slice(), b"idx", b"stat"]
                .into_iter()
                .zip([1, 2, 0])
                .enumerate()
                .map(|(index, (name, key))| {
                    row(
                        stat1_metadata_sql(),
                        vec![
                            Value::Integer(index as i64),
                            text(name),
                            text(b""),
                            Value::Integer(0),
                            text(b""),
                            Value::Integer(key),
                            Value::Integer(0),
                        ],
                    )
                })
                .chain([sql(stat1_metadata_sql())])
        })
    }

    #[derive(Default)]
    struct HostState {
        steps: VecDeque<Step>,
        prepare_error: Option<(&'static str, DbError)>,
        savepoints: Vec<&'static str>,
        fk: i32,
        fk_no_action: bool,
        flag_transitions: usize,
        error: Option<DbError>,
        diagnostics: Vec<DbError>,
        changes: i64,
    }

    #[derive(Default)]
    struct TestHost {
        state: Mutex<HostState>,
        hooks: Arc<SessionHooks>,
    }

    struct TestStatement<'a> {
        host: &'a TestHost,
        sql: String,
        bindings: BTreeMap<usize, Value>,
        row: Option<Vec<Value>>,
    }

    impl SessionStatement for TestStatement<'_> {
        fn bind(&mut self, parameter: usize, value: &Value) -> DbResult<()> {
            self.bindings.insert(parameter, value.clone());
            Ok(())
        }

        fn step(&mut self) -> DbResult<Option<&[Value]>> {
            let mut state = self.host.state.lock().unwrap();
            let step = state
                .steps
                .pop_front()
                .unwrap_or_else(|| panic!("unexpected SQL: {}", self.sql));
            assert!(
                self.sql.starts_with(step.sql),
                "expected {}, got {}",
                step.sql,
                self.sql
            );
            for &(index, value) in step.bindings {
                assert_eq!(
                    self.bindings.get(&index),
                    Some(&Value::Integer(value)),
                    "{}",
                    self.sql
                );
            }
            self.row = step.result?;
            if let Some(name) = step.sql.strip_prefix("SAVEPOINT ") {
                state.savepoints.push(name);
            } else if let Some(name) = step.sql.strip_prefix("RELEASE ") {
                let index = state
                    .savepoints
                    .iter()
                    .rposition(|&item| item == name)
                    .unwrap();
                state.savepoints.truncate(index);
            } else if let Some(name) = step.sql.strip_prefix("ROLLBACK TO ") {
                let index = state
                    .savepoints
                    .iter()
                    .rposition(|&item| item == name)
                    .unwrap();
                state.savepoints.truncate(index + 1);
            }
            Ok(self.row.as_deref())
        }

        fn step_with_int64(&mut self, column: usize) -> DbResult<Option<(&[Value], i64)>> {
            Ok(self.step()?.map(|row| {
                let value = match &row[column] {
                    Value::Integer(value) => *value,
                    Value::Text { bytes, .. } => {
                        std::str::from_utf8(bytes).unwrap().parse().unwrap()
                    }
                    Value::Null => 0,
                    _ => panic!("missing no-op comparison"),
                };
                (row, value)
            }))
        }

        fn reset(&mut self) -> DbResult<()> {
            self.row = None;
            Ok(())
        }

        fn finalize(self: Box<Self>) -> DbResult<()> {
            Ok(())
        }
    }

    impl SessionHost for TestHost {
        fn with_session_scope(&self, work: &mut dyn FnMut()) {
            work();
        }
        fn session_hooks(&self) -> &Arc<SessionHooks> {
            &self.hooks
        }
        fn set_preupdate_hook(&self, _: Option<PreUpdateHook>) {}
        fn table_xinfo(
            &self,
            database: &[u8],
            table: &[u8],
        ) -> DbResult<Option<Vec<SessionColumn>>> {
            assert_eq!(database, b"main");
            assert!(!table.eq_ignore_ascii_case(b"sqlite_stat1"));
            if !table.eq_ignore_ascii_case(b"t") {
                return Ok(None);
            }
            Ok(Some(vec![
                SessionColumn {
                    name: b"id".to_vec(),
                    default_sql: None,
                    index: 0,
                    primary_key: 1,
                    hidden: false,
                },
                SessionColumn {
                    name: b"val".to_vec(),
                    default_sql: Some(b"7".to_vec()),
                    index: 1,
                    primary_key: 0,
                    hidden: false,
                },
            ]))
        }
        fn table_exists(&self, database: &[u8], table: &[u8]) -> DbResult<bool> {
            assert_eq!(database, b"main");
            Ok(table.eq_ignore_ascii_case(b"sqlite_stat1"))
        }

        fn prepare(&self, sql: &[u8]) -> DbResult<Box<dyn SessionStatement + '_>> {
            if let Some((_, error)) = self
                .state
                .lock()
                .unwrap()
                .prepare_error
                .take_if(|(prefix, _)| sql.starts_with(prefix.as_bytes()))
            {
                return Err(error);
            }
            Ok(Box::new(TestStatement {
                host: self,
                sql: String::from_utf8(sql.to_vec()).unwrap(),
                bindings: BTreeMap::new(),
                row: None,
            }))
        }
    }

    impl SessionApplyHost for TestHost {
        fn changes(&self) -> i64 {
            self.state.lock().unwrap().changes
        }
        fn deferred_foreign_keys(&self) -> DbResult<i32> {
            Ok(self.state.lock().unwrap().fk)
        }
        fn enter_fk_no_action(&self) -> DbResult<bool> {
            let mut state = self.state.lock().unwrap();
            state.flag_transitions += 1;
            Ok(mem::replace(&mut state.fk_no_action, true))
        }
        fn leave_fk_no_action(&self, was_enabled: bool) -> DbResult<()> {
            let mut state = self.state.lock().unwrap();
            state.flag_transitions += usize::from(!was_enabled);
            state.fk_no_action = was_enabled;
            Ok(())
        }
        fn log_schema_mismatch(&self, error: &DbError) {
            self.state.lock().unwrap().diagnostics.push(error.clone());
        }
        fn set_apply_error(&self, error: Option<&DbError>) {
            self.state.lock().unwrap().error = error.cloned();
        }
    }

    #[test]
    fn changegroup_applies_trailing_defaults_but_rejects_key_mismatches() {
        let host = Arc::new(TestHost::default());
        host.state
            .lock()
            .unwrap()
            .steps
            .push_back(row("SELECT NULL, 7", vec![Value::Null, Value::Integer(7)]));
        let adapter: Arc<dyn SessionHost> = host.clone();
        let mut group = sqlite3changegroup_new().unwrap();
        sqlite3changegroup_schema(&mut group, &adapter, b"main").unwrap();
        let single = b"T\x01\x01T\0\x12\x07\x01\0\0\0\0\0\0\0\x08";
        sqlite3changegroup_add(&mut group, single).unwrap();
        let output = sqlite3changegroup_output(&mut group).unwrap();
        let mut iter = sqlite3changeset_start(&output).unwrap();
        assert_eq!(
            sqlite3changeset_next(&mut iter).unwrap(),
            ChangesetStep::Row
        );
        assert_eq!(sqlite3changeset_op(&iter).unwrap().table, b"T");
        assert_eq!(
            sqlite3changeset_new(&iter, 1).unwrap(),
            Some(&Value::Integer(7))
        );
        assert_eq!(
            sqlite3changegroup_add(&mut group, b"T\x01\x02t\0\x12\0\x05")
                .unwrap_err()
                .code,
            ResultCode::SCHEMA
        );
        assert!(host.state.lock().unwrap().steps.is_empty());
    }

    #[test]
    fn changegroup_begin_keeps_metadata_error_and_builder_diagnostic_separate() {
        let host = Arc::new(TestHost::default());
        let adapter: Arc<dyn SessionHost> = host.clone();
        let mut group = sqlite3changegroup_new().unwrap();
        sqlite3changegroup_schema(&mut group, &adapter, b"main").unwrap();
        let denied = DbError::new(ResultCode::AUTH, "metadata SELECT denied");
        host.state.lock().unwrap().prepare_error = Some((stat1_metadata_sql(), denied.clone()));
        let mut diagnostic = None;
        assert_eq!(
            sqlite3changegroup_change_begin_with_diagnostic(
                &mut group,
                ChangeOp::Insert,
                b"sqlite_stat1",
                0,
                Some(&mut diagnostic),
            ),
            Err(denied)
        );
        assert_eq!(
            diagnostic.as_deref(),
            Some(b"no such table: sqlite_stat1".as_slice())
        );
        assert!(group.pending.is_none());

        host.state
            .lock()
            .unwrap()
            .steps
            .extend(stat1_metadata_steps());
        diagnostic = None;
        sqlite3changegroup_change_begin_with_diagnostic(
            &mut group,
            ChangeOp::Insert,
            b"sqlite_stat1",
            0,
            Some(&mut diagnostic),
        )
        .unwrap();
        assert!(diagnostic.is_none());
        assert_eq!(group.tables[0].pk, [1, 2, 0]);
        assert!(host.state.lock().unwrap().steps.is_empty());
    }

    #[test]
    fn apply_retries_pk_constraints_before_replacing_and_emits_rebase() {
        let host = TestHost::default();
        host.state.lock().unwrap().steps = [
            sql("SAVEPOINT changeset_apply"),
            sql("PRAGMA defer_foreign_keys = 1"),
            failure("INSERT INTO", ResultCode(1555)),
            failure("INSERT INTO", ResultCode(1555)),
            failure("INSERT INTO", ResultCode(1555)),
            row("SELECT", vec![Value::Integer(1), text(b"conflict")]),
            sql("SAVEPOINT replace_op"),
            Step {
                bindings: &[(1, 1), (3, 1)],
                ..sql("DELETE FROM")
            },
            sql("INSERT INTO"),
            sql("RELEASE replace_op"),
            sql("PRAGMA defer_foreign_keys = 0"),
            sql("RELEASE changeset_apply"),
        ]
        .into();
        let mut conflicts = 0;
        let data = wire(&[INSERT_1]);
        let result = sqlite3changeset_apply_v2(
            &host,
            &data,
            None,
            &mut |kind, iter| {
                conflicts += 1;
                assert_eq!(kind, ConflictKind::Conflict);
                assert_eq!(
                    sqlite3changeset_conflict(iter, 1).unwrap(),
                    &text(b"conflict")
                );
                assert_eq!(
                    sqlite3changeset_conflict(iter, 2).unwrap_err().code,
                    ResultCode::RANGE
                );
                ConflictAction::Replace
            },
            true,
            ChangesetApplyFlags::FKNOACTION,
        )
        .unwrap();
        let mut expected = data;
        expected[HEADER.len() + 1] = 1;
        assert_eq!(result, RebaseOutcome::Written(expected));
        assert_eq!(conflicts, 1);
        let state = host.state.lock().unwrap();
        assert!(state.steps.is_empty());
        assert_eq!(state.flag_transitions, 2);
        assert!(!state.fk_no_action);
        assert_eq!(state.error, None);
    }

    #[test]
    fn apply_v3_filters_each_row_and_ignores_updates_already_at_target() {
        let host = TestHost::default();
        host.state.lock().unwrap().steps = [
            sql("PRAGMA defer_foreign_keys = 1"),
            Step {
                bindings: &[(2, 1), (3, 8), (4, 7)],
                ..sql("UPDATE main.\"t\" SET \"val\" = ?3 WHERE \"id\" IS ?2 AND \"val\" IS ?4")
            },
            Step {
                bindings: &[(1, 1), (2, 8), (4, 0)],
                ..row(
                    "SELECT",
                    vec![Value::Integer(1), Value::Integer(8), Value::Integer(1)],
                )
            },
            sql("PRAGMA defer_foreign_keys = 0"),
        ]
        .into();
        let data = wire(&[&update(7, 8, 1), &update(7, 8, 2)]);
        let mut visited = 0;
        let result = sqlite3changeset_apply_v3(
            &host,
            &data,
            Some(&mut |iter| {
                visited += 1;
                sqlite3changeset_old(iter, 0).unwrap() == Some(&Value::Integer(1))
            }),
            &mut |_, _| panic!("no-op invoked the conflict handler"),
            false,
            ChangesetApplyFlags(
                ChangesetApplyFlags::NOSAVEPOINT.0 | ChangesetApplyFlags::IGNORENOOP.0,
            ),
        )
        .unwrap();
        assert_eq!(result, RebaseOutcome::Untouched);
        assert_eq!(visited, 2);
        assert!(host.state.lock().unwrap().steps.is_empty());
    }

    #[test]
    fn apply_breaks_unique_update_cycle_with_utf16_index_metadata() {
        let host = TestHost::default();
        {
            let mut state = host.state.lock().unwrap();
            state.changes = 1;
            state.steps = [
                sql("SAVEPOINT changeset_apply"),
                sql("PRAGMA defer_foreign_keys = 1"),
                failure("UPDATE main.", ResultCode(2067)),
                failure("UPDATE main.", ResultCode(2067)),
                failure("UPDATE main.", ResultCode(2067)),
                failure("UPDATE main.", ResultCode(2067)),
                sql("SAVEPOINT update_op"),
                row(
                    "PRAGMA main.index_list('t')",
                    vec![
                        Value::Integer(0),
                        Value::Text {
                            bytes: b"i\0d\0x\0".to_vec(),
                            encoding: Encoding::Utf16Le,
                        },
                        Value::Integer(1),
                        text(b"u"),
                        Value::Integer(0),
                    ],
                ),
                row(
                    "PRAGMA main.index_xinfo('idx')",
                    vec![
                        Value::Integer(0),
                        Value::Integer(1),
                        Value::Text {
                            bytes: b"\0V\0A\0L".to_vec(),
                            encoding: Encoding::Utf16Be,
                        },
                        Value::Integer(0),
                        text(b"BINARY"),
                        Value::Integer(1),
                    ],
                ),
                sql("PRAGMA main.index_xinfo('idx')"),
                sql("PRAGMA main.index_list('t')"),
                Step {
                    bindings: &[(1, 1)],
                    ..sql("UPDATE main.\"t\" SET \"val\" = random() WHERE ")
                },
                Step {
                    bindings: &[(2, 2), (3, 10), (4, 20)],
                    ..sql("UPDATE main.\"t\" SET \"val\" = ?3")
                },
                Step {
                    bindings: &[(1, 1), (2, 20)],
                    ..sql("UPDATE main.\"t\" SET \"val\" = ?2 WHERE ")
                },
                sql("RELEASE update_op"),
                sql("PRAGMA defer_foreign_keys = 0"),
                sql("RELEASE changeset_apply"),
            ]
            .into();
        }
        let input = wire(&[&update(10, 20, 1), &update(20, 10, 2)]);
        sqlite3changeset_apply(&host, &input, None, &mut |_, _| {
            panic!("unique cycle should be resolved")
        })
        .unwrap();
        assert!(host.state.lock().unwrap().steps.is_empty());
    }

    #[test]
    fn update_cycle_authorizer_failure_leaves_nosavepoint_transaction_open() {
        let host = TestHost::default();
        let denied = DbError::new(ResultCode::AUTH, "not authorized");
        {
            let mut state = host.state.lock().unwrap();
            state.prepare_error = Some(("PRAGMA main.index_list(", denied.clone()));
            state.steps = [
                sql("PRAGMA defer_foreign_keys = 1"),
                failure("UPDATE main.", ResultCode(2067)),
                failure("UPDATE main.", ResultCode(2067)),
                sql("SAVEPOINT update_op"),
                sql("PRAGMA defer_foreign_keys = 0"),
            ]
            .into();
        }
        let err = sqlite3changeset_apply_v2(
            &host,
            &wire(&[&update(10, 20, 1)]),
            None,
            &mut |_, _| panic!("unexpected callback"),
            false,
            ChangesetApplyFlags::NOSAVEPOINT,
        )
        .unwrap_err();
        assert_eq!(err, denied);
        let state = host.state.lock().unwrap();
        assert!(state.steps.is_empty());
        assert_eq!(state.savepoints, ["update_op"]);
        assert_eq!(state.error.as_ref(), Some(&denied));
    }

    #[test]
    fn update_cycle_does_not_release_after_a_failed_rollback() {
        let host = TestHost::default();
        host.state.lock().unwrap().steps = [
            sql("PRAGMA defer_foreign_keys = 1"),
            failure("UPDATE main.", ResultCode(2067)),
            failure("UPDATE main.", ResultCode(2067)),
            sql("SAVEPOINT update_op"),
            sql("PRAGMA main.index_list('t')"),
            failure("ROLLBACK TO update_op", ResultCode::AUTH),
            sql("PRAGMA defer_foreign_keys = 0"),
        ]
        .into();
        let err = sqlite3changeset_apply_v2(
            &host,
            &wire(&[&update(10, 20, 1)]),
            None,
            &mut |_, _| panic!("unexpected callback"),
            false,
            ChangesetApplyFlags::NOSAVEPOINT,
        )
        .unwrap_err();
        assert_eq!(err.code, ResultCode::AUTH);
        let state = host.state.lock().unwrap();
        assert!(state.steps.is_empty());
        assert_eq!(state.savepoints, ["update_op"]);
        assert_eq!(
            state.error,
            Some(DbError::new(ResultCode::AUTH, "authorization denied"))
        );
    }

    #[test]
    fn two_column_stat1_insert_checks_noop_projection_and_binds_replacement_delete() {
        let host = TestHost::default();
        let stat1_row = || {
            row(
                "SELECT tbl, ?2, stat, 1 AND (?6 OR ?3 IS stat)",
                vec![text(b"t"), text(b"idx"), text(b"100"), Value::Integer(0)],
            )
        };
        host.state.lock().unwrap().steps = [
            sql("SAVEPOINT changeset_apply"),
            sql("PRAGMA defer_foreign_keys = 1"),
        ]
        .into_iter()
        .chain(stat1_metadata_steps())
        .chain([
            stat1_row(),
            stat1_row(),
            stat1_row(),
            stat1_row(),
            sql("SAVEPOINT replace_op"),
            Step {
                bindings: &[(3, 1)],
                ..sql("DELETE FROM main.sqlite_stat1")
            },
            stat1_row(),
            sql("RELEASE replace_op"),
            sql("PRAGMA defer_foreign_keys = 0"),
            sql("RELEASE changeset_apply"),
        ])
        .collect();
        let data = b"T\x02\x01\x02sqlite_stat1\0\x12\0\x03\x01t\x03\x03idx";
        let mut conflicts = Vec::new();
        sqlite3changeset_apply_v2(
            &host,
            data,
            None,
            &mut |kind, iter| {
                conflicts.push(kind);
                if kind == ConflictKind::Conflict {
                    assert_eq!(sqlite3changeset_conflict(iter, 1).unwrap(), &text(b"idx"));
                    assert_eq!(
                        sqlite3changeset_conflict(iter, 2).unwrap_err().code,
                        ResultCode::RANGE
                    );
                    ConflictAction::Replace
                } else {
                    ConflictAction::Omit
                }
            },
            false,
            ChangesetApplyFlags::IGNORENOOP,
        )
        .unwrap();
        assert_eq!(
            conflicts,
            [ConflictKind::Conflict, ConflictKind::Constraint]
        );
        assert!(host.state.lock().unwrap().steps.is_empty());
    }

    #[test]
    fn two_column_stat1_delete_conflicts_with_null_stat() {
        let host = TestHost::default();
        host.state.lock().unwrap().steps = [
            sql("SAVEPOINT changeset_apply"),
            sql("PRAGMA defer_foreign_keys = 1"),
        ]
        .into_iter()
        .chain(stat1_metadata_steps())
        .chain([
            Step {
                bindings: &[(3, 0)],
                ..sql("DELETE FROM main.sqlite_stat1")
            },
            row(
                "SELECT tbl, ?2, stat",
                vec![text(b"t"), text(b"idx"), Value::Null],
            ),
            sql("PRAGMA defer_foreign_keys = 0"),
            sql("RELEASE changeset_apply"),
        ])
        .collect();
        let data = b"T\x02\x01\x02sqlite_stat1\0\x09\0\x03\x01t\x03\x03idx";
        let mut conflicts = Vec::new();
        sqlite3changeset_apply(&host, data, None, &mut |kind, iter| {
            conflicts.push(kind);
            assert_eq!(sqlite3changeset_conflict(iter, 0).unwrap(), &text(b"t"));
            ConflictAction::Omit
        })
        .unwrap();
        assert_eq!(conflicts, [ConflictKind::Data]);
        assert!(host.state.lock().unwrap().steps.is_empty());
    }

    #[test]
    fn stat1_apply_distinguishes_metadata_and_conflict_select_authorization() {
        let input = b"T\x02\x01\x02sqlite_stat1\0\x09\0\x03\x01t\x03\x03idx";
        for (prefix, trace_metadata) in [
            (stat1_metadata_sql(), false),
            ("SELECT tbl, ?2, stat", true),
        ] {
            let host = TestHost::default();
            let denied = DbError::new(ResultCode::AUTH, prefix);
            {
                let mut state = host.state.lock().unwrap();
                state.prepare_error = Some((prefix, denied.clone()));
                state.steps.extend([
                    sql("SAVEPOINT changeset_apply"),
                    sql("PRAGMA defer_foreign_keys = 1"),
                ]);
                if trace_metadata {
                    state.steps.extend(stat1_metadata_steps());
                }
                state.steps.extend([
                    sql("PRAGMA defer_foreign_keys = 0"),
                    sql("ROLLBACK TO changeset_apply"),
                    sql("RELEASE changeset_apply"),
                ]);
            }
            assert_eq!(
                sqlite3changeset_apply(&host, input, None, &mut |_, _| panic!("prepare denied")),
                Err(denied)
            );
            let state = host.state.lock().unwrap();
            assert!(state.steps.is_empty());
            assert!(state.prepare_error.is_none());
            assert!(state.savepoints.is_empty());
        }
    }

    #[test]
    fn conflict_abort_publishes_the_standard_connection_error() {
        let host = TestHost::default();
        host.state.lock().unwrap().steps = [
            sql("SAVEPOINT changeset_apply"),
            sql("PRAGMA defer_foreign_keys = 1"),
            sql("DELETE FROM main."),
            sql("SELECT"),
            sql("PRAGMA defer_foreign_keys = 0"),
            sql("ROLLBACK TO changeset_apply"),
            sql("RELEASE changeset_apply"),
        ]
        .into();
        let err = sqlite3changeset_apply(&host, &wire(&[DELETE_1]), None, &mut |kind, _| {
            assert_eq!(kind, ConflictKind::NotFound);
            ConflictAction::Abort
        })
        .unwrap_err();
        assert_eq!(err.code, ResultCode::ABORT);
        let state = host.state.lock().unwrap();
        assert!(state.steps.is_empty());
        assert!(state.savepoints.is_empty());
        assert_eq!(
            state.error,
            Some(DbError::new(ResultCode::ABORT, "query aborted"))
        );
    }

    #[test]
    fn foreign_key_and_stream_errors_roll_back_and_keep_the_original_result() {
        let host = TestHost::default();
        let script = || {
            [
                sql("SAVEPOINT changeset_apply"),
                sql("PRAGMA defer_foreign_keys = 1"),
                sql("PRAGMA defer_foreign_keys = 0"),
                sql("ROLLBACK TO changeset_apply"),
                sql("RELEASE changeset_apply"),
            ]
            .into()
        };
        {
            let mut state = host.state.lock().unwrap();
            state.steps = script();
            state.fk = 1;
        }
        let err = sqlite3changeset_apply(&host, &[], None, &mut |kind, iter| {
            assert_eq!(kind, ConflictKind::ForeignKey);
            assert_eq!(sqlite3changeset_fk_conflicts(iter).unwrap(), 1);
            ConflictAction::Unrecognized(77)
        })
        .unwrap_err();
        assert_eq!(err.code, ResultCode::CONSTRAINT);
        let mut state = host.state.lock().unwrap();
        assert!(state.steps.is_empty());
        assert_eq!(
            state.error,
            Some(DbError::new(ResultCode::CONSTRAINT, "constraint failed"))
        );
        state.steps = script();
        drop(state);
        let io = DbError::new(ResultCode(266), "stream io");
        let err =
            sqlite3changeset_apply_strm(&host, &mut |_| Err(io.clone()), None, &mut |_, _| {
                panic!("unexpected callback")
            })
            .unwrap_err();
        assert_eq!(err, io);
        let state = host.state.lock().unwrap();
        assert!(state.steps.is_empty());
        assert_eq!(state.error, Some(DbError::new(io.code, "disk I/O error")));
    }
}
