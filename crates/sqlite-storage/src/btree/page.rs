//! B-tree page format, cache bookkeeping, and cursor invalidation.

use super::cursor::{self, RecordCompare};
use super::transaction::with_pager_busy;
use super::{BtCursor, Btree, BTREE_BULKLOAD, BTREE_SEEK_EQ};
use crate::bitvec::Bitvec;
use crate::btmutex::{BtreeGuard, ConnectionId};
use crate::btreeint::{
    get_2byte, get_4byte, pointer_map_offset, put_2byte, put_4byte, BtLock, BtSharedState,
    BtreeState, CellInfo, CellParser, CellSizer, CursorData, CursorState, MemPage, PageGeometry,
    PointerMapKind, SavedKey, StepDirection, TableLockKind, BTCF_AT_LAST, BTCF_INCRBLOB,
    BTCF_MULTIPLE, BTCF_PINNED, BTCF_VALID_NKEY, BTCF_VALID_OVFL, BTS_EXCLUSIVE, BTS_FAST_SECURE,
    BTS_PENDING, PTF_INTKEY, PTF_LEAF, PTF_LEAFDATA, PTF_ZERODATA,
};
use crate::pager::{DbPage, Pgno};
use crate::pcache::PGHDR_WRITEABLE;
use core::global::SQLITE3_CONFIG;
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    Bitvec as Bitmap, BusyHandler, DbError, DbResult, FaultHook, KeyInfo, ResultCode,
    UnpackedRecord, Value,
};
use core::util::{fault_sim, get_varint};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::panic::Location;
use std::sync::{Arc, Mutex, Weak};

pub use crate::btreeint::SQLITE_FILE_HEADER as MAGIC_HEADER;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AllocationMode {
    Any = 0,
    Exact = 1,
    AtMost = 2,
}

pub const BTALLOC_ANY: AllocationMode = AllocationMode::Any;
pub const BTALLOC_EXACT: AllocationMode = AllocationMode::Exact;
pub const BTALLOC_LE: AllocationMode = AllocationMode::AtMost;

// The supported profile includes auto-vacuum and compiles out TRACE and SHARED_LOCK_TRACE.
pub fn if_not_omit_av<T>(value: T) -> T {
    value
}

pub fn sqlite3_enable_shared_cache(enable: bool) -> ResultCode {
    SQLITE3_CONFIG
        .write()
        .expect("SQLite configuration lock")
        .shared_cache_enabled = enable;
    ResultCode::OK
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharedCacheBlocked {
    pub blocker: ConnectionId,
}

impl From<SharedCacheBlocked> for DbError {
    fn from(_: SharedCacheBlocked) -> Self {
        Self::new(
            ResultCode(ResultCode::LOCKED.0 | (1 << 8)),
            "database table is locked",
        )
    }
}

/// Return the blocking connection so the caller can report the conflict after releasing its data guard.
pub fn query_shared_cache_table_lock(
    shared: &mut BtSharedState,
    sharable: bool,
    owner: ConnectionId,
    table: Pgno,
    kind: TableLockKind,
) -> Result<(), SharedCacheBlocked> {
    if !sharable {
        return Ok(());
    }
    if shared.flags & BTS_EXCLUSIVE != 0 {
        let blocker = shared.writer.expect("exclusive shared-cache writer");
        if blocker != owner {
            return Err(SharedCacheBlocked { blocker });
        }
    }
    if let Some(lock) = shared
        .locks
        .iter()
        .rev()
        .find(|lock| lock.connection != owner && lock.table == table && lock.kind != kind)
    {
        if kind == TableLockKind::Write {
            shared.flags |= BTS_PENDING;
        }
        return Err(SharedCacheBlocked {
            blocker: lock.connection,
        });
    }
    Ok(())
}

/// Install or upgrade a lock after a successful query under the same guard.
pub fn set_shared_cache_table_lock(
    shared: &mut BtSharedState,
    owner: ConnectionId,
    table: Pgno,
    kind: TableLockKind,
) -> DbResult<()> {
    if let Some(lock) = shared
        .locks
        .iter_mut()
        .find(|lock| lock.table == table && lock.connection == owner)
    {
        lock.kind = lock.kind.max(kind);
    } else {
        shared.locks.try_reserve(1)?;
        shared.locks.push(BtLock {
            connection: owner,
            table,
            kind,
        });
    }
    Ok(())
}

pub fn clear_all_shared_cache_table_locks(shared: &mut BtSharedState, owner: ConnectionId) {
    shared.locks.retain(|lock| lock.connection != owner);
    if shared.writer == Some(owner) {
        shared.writer = None;
        shared.flags &= !(BTS_EXCLUSIVE | BTS_PENDING);
    } else if shared.transactions == 2 {
        shared.flags &= !BTS_PENDING;
    }
}

pub fn downgrade_all_shared_cache_table_locks(shared: &mut BtSharedState, owner: ConnectionId) {
    if shared.writer == Some(owner) {
        shared.writer = None;
        shared.flags &= !(BTS_EXCLUSIVE | BTS_PENDING);
        for lock in &mut shared.locks {
            lock.kind = TableLockKind::Read;
        }
    }
}

pub fn btree_invoke_busy_handler(handler: &mut BusyHandler) -> bool {
    handler.invoke()
}

pub fn btree_set_has_content(shared: &mut BtSharedState, pgno: Pgno) -> DbResult<()> {
    if shared.has_content.is_none() {
        shared.has_content = Some(Bitvec::new(shared.page_count)?);
    }
    let content = shared
        .has_content
        .as_mut()
        .expect("allocated has-content bitmap");
    if pgno <= content.size() {
        content.set(pgno)?;
    }
    Ok(())
}

pub fn btree_get_has_content(shared: &BtSharedState, pgno: Pgno) -> bool {
    shared
        .has_content
        .as_ref()
        .is_some_and(|content| pgno > content.size() || content.test(pgno))
}

pub fn btree_clear_has_content(shared: &mut BtSharedState) {
    shared.has_content = None;
}

pub fn invalidate_overflow_cache(cursor: &mut CursorData) {
    cursor.flags &= !BTCF_VALID_OVFL;
}

pub fn invalidate_all_overflow_cache(shared: &BtSharedState) {
    for cursor in shared.cursors.iter().filter_map(Weak::upgrade) {
        invalidate_overflow_cache(&mut cursor.lock().expect("B-tree cursor lock"));
    }
}

pub fn invalidate_incrblob_cursors(
    shared: &BtSharedState,
    tree: &mut BtreeState,
    root: Pgno,
    rowid: i64,
    clear_table: bool,
) -> DbResult<()> {
    with_page_diagnostics(|| {
        invalidate_incrblob_cursors_inner(shared, tree, root, rowid, clear_table)
    })
}

fn invalidate_incrblob_cursors_inner(
    shared: &BtSharedState,
    tree: &mut BtreeState,
    root: Pgno,
    rowid: i64,
    clear_table: bool,
) -> DbResult<()> {
    tree.has_incrblob_cursor = false;
    for cursor in shared.cursors.iter().filter_map(Weak::upgrade) {
        let mut cursor = cursor.lock().expect("B-tree cursor lock");
        if cursor.flags & BTCF_INCRBLOB != 0 {
            tree.has_incrblob_cursor = true;
            if cursor.root != root {
                continue;
            }
            let matching_key = if clear_table {
                true
            } else if let Some(cell) = cursor.cell {
                cell.key == rowid
            } else if let Some(SavedKey::RowId(key)) = cursor.saved_key {
                key == rowid
            } else if matches!(cursor.state, CursorState::Valid | CursorState::SkipNext(_)) {
                let current = cursor
                    .path
                    .pages()
                    .last()
                    .ok_or_else(|| corrupt("missing BLOB cursor page"))?;
                btree_parse_cell(shared, &current.page, current.index)?.key == rowid
            } else {
                false
            };
            if matching_key {
                cursor.state = CursorState::Invalid;
            }
        }
    }
    Ok(())
}

pub fn btree_release_all_cursor_pages(shared: &mut BtSharedState, cursor: &mut CursorData) {
    cursor.path.pages_mut().reverse();
    while let Some(page) = cursor.path.pop() {
        release_page_not_null(shared, page.page);
    }
}

pub fn save_cursor_key(shared: &mut BtSharedState, cursor: &mut CursorData) -> DbResult<SavedKey> {
    with_page_diagnostics(|| save_cursor_key_inner(shared, cursor))
}

fn save_cursor_key_inner(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
) -> DbResult<SavedKey> {
    if cursor.integer_key {
        return cursor::integer_key(shared, cursor).map(SavedKey::RowId);
    }
    let size = cursor::payload_size(shared, cursor)? as usize;
    if size > i32::MAX as usize
        || size / shared.geometry.usable_size() as usize > shared.page_count as usize
    {
        return Err(corrupt("invalid saved index key length"));
    }
    let mut key = Vec::new();
    key.try_reserve_exact(size)?;
    key.resize(size, 0);
    cursor::read_payload(shared, cursor, 0, &mut key)?;
    Ok(SavedKey::Index(key))
}

pub fn save_cursor_position(shared: &mut BtSharedState, cursor: &mut CursorData) -> DbResult<()> {
    let skip = match &cursor.state {
        CursorState::Valid => None,
        CursorState::SkipNext(direction) => Some(*direction),
        _ => return Err(DbError::new(ResultCode::MISUSE, "cursor is not positioned")),
    };
    if cursor.flags & BTCF_PINNED != 0 {
        return Err(DbError::new(ResultCode::CONSTRAINT_PINNED, "constraint failed"));
    }
    cursor.state = CursorState::Valid;
    let key = save_cursor_key(shared, cursor);
    cursor.flags &= !(BTCF_VALID_NKEY | BTCF_VALID_OVFL | BTCF_AT_LAST);
    cursor.cell = None;
    cursor.saved_key = Some(key?);
    btree_release_all_cursor_pages(shared, cursor);
    cursor.state = CursorState::RequireSeek { skip };
    Ok(())
}

pub fn save_all_cursors(
    shared: &mut BtSharedState,
    root: Pgno,
    except: Option<&Arc<Mutex<CursorData>>>,
) -> DbResult<()> {
    with_page_diagnostics(|| {
        if !save_cursors_on_list(shared, root, except)? {
            if let Some(except) = except {
                except.lock().expect("B-tree cursor lock").flags &= !BTCF_MULTIPLE;
            }
        }
        Ok(())
    })
}

fn save_cursors_on_list(
    shared: &mut BtSharedState,
    root: Pgno,
    except: Option<&Arc<Mutex<CursorData>>>,
) -> DbResult<bool> {
    let mut found = false;
    for index in (0..shared.cursors.len()).rev() {
        let Some(cursor) = shared.cursors[index].upgrade() else {
            continue;
        };
        if except.is_some_and(|except| Arc::ptr_eq(except, &cursor)) {
            continue;
        }
        let mut cursor = cursor.lock().expect("B-tree cursor lock");
        if root == 0 || cursor.root == root {
            found = true;
            if matches!(cursor.state, CursorState::Valid | CursorState::SkipNext(_)) {
                save_cursor_position(shared, &mut cursor)?;
            } else {
                btree_release_all_cursor_pages(shared, &mut cursor);
            }
        }
    }
    Ok(found)
}

pub fn sqlite3_btree_clear_cursor(cursor: &mut CursorData) {
    cursor.saved_key = None;
    cursor.state = CursorState::Invalid;
}

/// The fake cursor is a marker only, not a handle that can seek or acquire pins.
#[derive(Clone, Copy)]
pub struct FakeValidCursor(());

impl FakeValidCursor {
    pub const fn has_moved(self) -> bool {
        false
    }
}

pub const fn sqlite3_btree_fake_valid_cursor() -> FakeValidCursor {
    FakeValidCursor(())
}

pub fn sqlite3_btree_cursor_has_moved(cursor: Option<&BtCursor>) -> bool {
    cursor.is_some_and(|cursor| !cursor::is_valid(&cursor.data.lock().expect("B-tree cursor lock")))
}

pub(super) fn valid_cursor_hint_flags(hints: u8) -> bool {
    matches!(hints, 0 | BTREE_SEEK_EQ | BTREE_BULKLOAD)
}

pub fn sqlite3_btree_cursor_hint_flags(cursor: &mut CursorData, hints: u8) {
    assert!(valid_cursor_hint_flags(hints));
    cursor.hints = hints;
}

pub type RecordUnpack<'a> = dyn FnMut(&KeyInfo, &[u8], &mut Vec<Value>) -> DbResult<()> + 'a;

/// The engine supplies the record codec and collation context, not cursor state.
pub struct IndexRecordOps<'a> {
    pub unpack: &'a mut RecordUnpack<'a>,
    pub compare: &'a mut RecordCompare<'a>,
}

fn check_cursor(tree: &Btree, guard: &BtreeGuard<'_>, cursor: &BtCursor) -> DbResult<()> {
    tree.binding.check(guard)?;
    if cursor.binding.connection != tree.binding.connection || cursor.tree_id() != tree.id() {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "cursor belongs to another B-tree",
        ));
    }
    Ok(())
}

#[cfg(test)]
fn btree_moveto(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    key: &SavedKey,
    bias_right: bool,
    load: cursor::LoadPage,
    index: Option<IndexRecordOps<'_>>,
) -> DbResult<Ordering> {
    with_page_diagnostics(|| btree_moveto_inner(tree, guard, cursor, key, (bias_right, None), load, index))
}

fn btree_moveto_inner(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    key: &SavedKey,
    (bias_right, busy): (bool, Option<&mut BusyHandler>),
    load: cursor::LoadPage,
    index: Option<IndexRecordOps<'_>>,
) -> DbResult<Ordering> {
    check_cursor(tree, guard, cursor)?;
    match key {
        SavedKey::RowId(rowid) => with_pager_busy(tree, guard, busy, |shared| {
            let mut data = cursor.data.lock().expect("B-tree cursor lock");
            cursor::seek_table(shared, &mut data, *rowid, bias_right, load)
        }),
        SavedKey::Index(bytes) => {
            let info = cursor
                .data
                .lock()
                .expect("B-tree cursor lock")
                .key_info
                .clone();
            let Some(info) = info else {
                return Err(corrupt("missing index key information"));
            };
            let KeyInfo::Index {
                fields, key_fields, ..
            } = info.as_ref()
            else {
                return Err(corrupt("invalid index key information"));
            };
            if bytes.len() > i32::MAX as usize {
                return Err(corrupt("index key exceeds SQLite record size"));
            }
            let index = index.ok_or_else(|| {
                DbError::new(
                    ResultCode::MISUSE,
                    "packed index seek requires record operations",
                )
            })?;
            let mut values = Vec::new();
            let capacity = usize::from(*key_fields) + 1;
            values.try_reserve_exact(capacity)?;
            (index.unpack)(&info, bytes, &mut values)?;
            values.truncate(capacity);
            if values.is_empty() || values.len() > fields.len() {
                return Err(corrupt("invalid packed index key field count"));
            }
            let mut unpacked = UnpackedRecord {
                info: &info,
                fields: &values,
                cached_prefix: None,
                default_order: Ordering::Equal,
                less: Ordering::Less,
                greater: Ordering::Greater,
                error: None,
                equality_seen: false,
            };
            cursor::seek_index_with_busy(tree, guard, cursor, &mut unpacked, load, index.compare, busy)
        }
    }
}

fn btree_restore_cursor_position(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    load: cursor::LoadPage,
    index: Option<IndexRecordOps<'_>>,
    fault: Option<&FaultHook>,
    busy: Option<&mut BusyHandler>,
) -> DbResult<()> {
    let (key, skip) = {
        let mut data = cursor.data.lock().expect("B-tree cursor lock");
        match &data.state {
            CursorState::Fault(error) => return Err(error.clone()),
            CursorState::RequireSeek { skip } => {
                let skip = *skip;
                data.state = CursorState::Invalid;
                (data.saved_key.take(), skip)
            }
            _ => return Ok(()),
        }
    };
    let key = key.ok_or_else(|| corrupt("missing cursor restore key"))?;
    let injected = match fault {
        Some(fault) => fault(410),
        None => fault_sim(410),
    };
    let result = if injected != ResultCode::OK {
        Err(DbError::new(
            ResultCode::IOERR,
            "injected cursor restore failure",
        ))
    } else {
        btree_moveto_inner(tree, guard, cursor, &key, (false, busy), load, index)
    };
    let mut data = cursor.data.lock().expect("B-tree cursor lock");
    match result {
        Ok(ordering) => {
            let skip = match ordering {
                Ordering::Equal => skip,
                Ordering::Less => Some(StepDirection::Previous),
                Ordering::Greater => Some(StepDirection::Next),
            };
            if let Some(skip) = skip.filter(|_| cursor::is_valid(&data)) {
                data.state = CursorState::SkipNext(skip);
            }
            Ok(())
        }
        Err(error) => {
            if data.saved_key.is_none() {
                data.saved_key = Some(key);
            }
            Err(error)
        }
    }
}

pub(super) fn restore_cursor_position(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    load: cursor::LoadPage,
    index: Option<IndexRecordOps<'_>>,
    fault: Option<&FaultHook>,
) -> DbResult<()> {
    check_cursor(tree, guard, cursor)?;
    with_page_diagnostics(|| btree_restore_cursor_position(tree, guard, cursor, load, index, fault, None))
}

pub(super) fn restore_cursor_position_with_busy(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    load: cursor::LoadPage,
    index: Option<IndexRecordOps<'_>>,
    busy: Option<&mut BusyHandler>,
) -> DbResult<()> {
    check_cursor(tree, guard, cursor)?;
    with_page_diagnostics(|| btree_restore_cursor_position(tree, guard, cursor, load, index, None, busy))
}

pub(super) fn sqlite3_btree_cursor_restore(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    load: cursor::LoadPage,
    index: Option<IndexRecordOps<'_>>,
    fault: Option<&FaultHook>,
) -> DbResult<bool> {
    restore_cursor_position(tree, guard, cursor, load, index, fault)?;
    Ok(sqlite3_btree_cursor_has_moved(Some(cursor)))
}

#[derive(Default)]
struct CorruptionLog {
    lines: Vec<u32>,
    first_unbuffered: Option<u32>,
}

thread_local! {
    static PAGE_DIAGNOSTICS: RefCell<Option<CorruptionLog>> = const { RefCell::new(None) };
}

struct DiagnosticScope;

impl Drop for DiagnosticScope {
    fn drop(&mut self) {
        PAGE_DIAGNOSTICS.with(|pending| pending.borrow_mut().take());
    }
}

/// Collect low-level corruption reports and invoke the configured sink after
/// the operation has released its data guards. Take any enclosing B-tree or
/// cursor data guards inside `operation`; logical B-tree admission may stay held.
pub fn with_page_diagnostics<T>(operation: impl FnOnce() -> T) -> T {
    let outermost = PAGE_DIAGNOSTICS.with(|pending| {
        let mut pending = pending.borrow_mut();
        if pending.is_some() {
            return false;
        }
        *pending = Some(CorruptionLog::default());
        true
    });
    if !outermost {
        return operation();
    }
    let scope = DiagnosticScope;
    let result = operation();
    let pending = PAGE_DIAGNOSTICS.with(|pending| pending.borrow_mut().take().unwrap());
    drop(scope);
    for line in pending.lines.into_iter().chain(pending.first_unbuffered) {
        // sqlite3ReportError prints the first ten hash digits of SQLITE_SOURCE_ID.
        sqlite3_log(
            ResultCode::CORRUPT,
            b"database corruption at line %u of [504dde79e1]",
            &[PrintfArg::Unsigned(u64::from(line))],
            &mut PrintfContext::default(),
        )
        .expect("fixed B-tree corruption diagnostic");
    }
    result
}

fn note_corruption(line: u32) {
    PAGE_DIAGNOSTICS.with(|pending| {
        if let Some(log) = pending.borrow_mut().as_mut() {
            if log.first_unbuffered.is_none() && log.lines.try_reserve(1).is_ok() {
                log.lines.push(line);
            } else {
                log.first_unbuffered.get_or_insert(line);
            }
        }
    });
}

#[track_caller]
pub(super) fn corrupt(message: &'static str) -> DbError {
    note_corruption(Location::caller().line());
    DbError::new(ResultCode::CORRUPT, message)
}

#[track_caller]
pub(super) fn corrupt_page(pgno: Pgno, message: &'static str) -> DbError {
    corrupt_page_at(pgno, message, Location::caller().line())
}

fn corrupt_page_at(pgno: Pgno, message: &'static str, line: u32) -> DbError {
    note_corruption(line);
    DbError::new(
        ResultCode::CORRUPT,
        format!("B-tree page {pgno}: {message}"),
    )
}

pub fn get_2byte_not_zero(bytes: &[u8]) -> DbResult<usize> {
    Ok(match get_2byte(bytes)? {
        0 => 65_536,
        value => usize::from(value),
    })
}

pub fn ptrmap_pageno(shared: &BtSharedState, pgno: Pgno) -> Pgno {
    shared.geometry.pointer_map_page(pgno)
}

fn ptrmap_offset(shared: &BtSharedState, map: Pgno, key: Pgno) -> DbResult<usize> {
    let offset = pointer_map_offset(map, key).inspect_err(|_| note_corruption(line!()))?;
    if offset + 5 > shared.geometry.usable_size() as usize {
        return Err(corrupt_page(map, "pointer-map entry exceeds usable bytes"));
    }
    Ok(offset)
}

pub(super) fn with_page_bytes<T>(
    shared: &BtSharedState,
    page: &DbPage,
    read: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    let mut read = Some(read);
    let mut value = None;
    shared.pager.with_page_data(page, &mut |bytes| {
        value = Some(read.take().expect("one page data view")(bytes));
    })?;
    value.expect("pager supplied a page data view")
}

fn cached_page_initialized(shared: &BtSharedState, page: &DbPage) -> DbResult<bool> {
    let mut initialized = None;
    shared.pager.with_page_extra(page, &mut |extra| {
        initialized = extra.first().map(|&flag| flag != 0);
    })?;
    initialized.ok_or_else(|| DbError::new(ResultCode::MISUSE, "missing B-tree page extra bytes"))
}

// Extra byte 0 is isInit, shared with cursor.rs. The remaining bytes in the
// minimum-sized extra area version the cached image independently of any pin.
const IMAGE_GENERATION: std::ops::Range<usize> = 1..8;

fn image_generation(extra: &[u8]) -> u64 {
    let mut generation = [0; 8];
    generation[..7].copy_from_slice(&extra[IMAGE_GENERATION]);
    u64::from_le_bytes(generation)
}

fn replayed_page(shared: &BtSharedState, page: &MemPage) -> DbResult<Option<MemPage>> {
    let mut generation = 0;
    let mut initialized = false;
    shared.pager.with_page_extra(&page.page, &mut |extra| {
        initialized = extra[0] != 0;
        generation = image_generation(extra);
    })?;
    if generation == page.image_generation {
        return Ok(None);
    }
    let pgno = page.page.try_header()?.pgno;
    if !initialized {
        return Err(corrupt_page(
            pgno,
            "uninitialized B-tree page after playback",
        ));
    }
    let mut current = empty_mem_page(page.page.clone(), pgno);
    read_page_layout(&mut current, pgno, shared.geometry, false)?;
    current.initialized = true;
    Ok(Some(current))
}

pub(super) fn replayed_page_with_free_space(
    shared: &BtSharedState,
    page: &MemPage,
) -> DbResult<Option<MemPage>> {
    let mut current = replayed_page(shared, page)?;
    if let Some(page) = &mut current {
        // Playback can change free space without changing the page kind or cell count.
        compute_free_space(shared, page)?;
    }
    Ok(current)
}

fn write_ptrmap(
    shared: &mut BtSharedState,
    key: Pgno,
    kind: PointerMapKind,
    parent: Pgno,
) -> DbResult<()> {
    let map = ptrmap_pageno(shared, key);
    if map == 0 {
        return Err(corrupt("invalid pointer-map key"));
    }
    let pin = shared.pager.get(map, 0)?;
    let result = (|| {
        if cached_page_initialized(shared, &pin)? {
            return Err(corrupt_page(
                map,
                "pointer-map page is initialized as a B-tree",
            ));
        }
        let offset = ptrmap_offset(shared, map, key)?;
        let mut entry = [kind as u8, 0, 0, 0, 0];
        put_4byte(&mut entry[1..], parent)?;
        let same = with_page_bytes(shared, &pin, |bytes| {
            Ok(bytes.get(offset..offset + 5) == Some(&entry[..]))
        })?;
        if !same {
            shared.pager.write(&pin)?;
            pin.with_bytes_mut(|bytes, _| {
                bytes
                    .get_mut(offset..offset + 5)
                    .ok_or_else(|| corrupt_page(map, "truncated pointer-map entry"))?
                    .copy_from_slice(&entry);
                Ok::<_, DbError>(())
            })?;
        }
        Ok(())
    })();
    shared.pager.unref_not_null(pin);
    result
}

pub fn ptrmap_put(
    shared: &mut BtSharedState,
    key: Pgno,
    kind: PointerMapKind,
    parent: Pgno,
    result: &mut DbResult<()>,
) {
    if result.is_ok() {
        *result = with_page_diagnostics(|| write_ptrmap(shared, key, kind, parent));
    }
}

pub fn ptrmap_get(shared: &mut BtSharedState, key: Pgno) -> DbResult<(PointerMapKind, Pgno)> {
    with_page_diagnostics(|| read_ptrmap(shared, key))
}

fn read_ptrmap(shared: &mut BtSharedState, key: Pgno) -> DbResult<(PointerMapKind, Pgno)> {
    let map = ptrmap_pageno(shared, key);
    if map == 0 {
        return Err(corrupt("invalid pointer-map key"));
    }
    let pin = shared.pager.get(map, 0)?;
    let result = ptrmap_offset(shared, map, key).and_then(|offset| {
        with_page_bytes(shared, &pin, |bytes| {
            let entry = bytes
                .get(offset..offset + 5)
                .ok_or_else(|| corrupt_page(map, "truncated pointer-map entry"))?;
            let kind = match entry[0] {
                1 => PointerMapKind::Root,
                2 => PointerMapKind::Free,
                3 => PointerMapKind::FirstOverflow,
                4 => PointerMapKind::NextOverflow,
                5 => PointerMapKind::Btree,
                _ => return Err(corrupt_page(map, "invalid pointer-map entry type")),
            };
            Ok((kind, get_4byte(&entry[1..])?))
        })
    });
    shared.pager.unref_not_null(pin);
    result
}

pub fn ptrmap_put_ovfl_ptr(
    shared: &mut BtSharedState,
    destination: &MemPage,
    source_cell: &[u8],
    result: &mut DbResult<()>,
) {
    if result.is_ok() {
        *result = with_page_diagnostics(|| {
            let current = replayed_page(shared, destination)?;
            let destination = current.as_ref().unwrap_or(destination);
            let info = (destination.parse_cell)(destination, source_cell)?;
            if u32::from(info.local_size) < info.payload_size {
                let raw = source_cell
                    .get(..usize::from(info.cell_size))
                    .and_then(|cell| cell.last_chunk::<4>())
                    .ok_or_else(|| corrupt("truncated cell overflow pointer"))?;
                let overflow = u32::from_be_bytes(*raw);
                write_ptrmap(
                    shared,
                    overflow,
                    PointerMapKind::FirstOverflow,
                    destination.page_number(),
                )?;
            }
            Ok(())
        });
    }
}

fn pointer_array_end(page: &MemPage) -> usize {
    usize::from(page.cell_offset) + 2 * usize::from(page.cell_count)
}

fn cell_pointer(page: &MemPage, index: u16) -> usize {
    usize::from(page.cell_offset) + 2 * usize::from(index)
}

/// Look up a cell inside an existing byte view. The caller owns the view and
/// its enclosing diagnostic scope.
pub fn find_cell<'a>(page: &MemPage, bytes: &'a [u8], index: u16) -> DbResult<&'a [u8]> {
    if !page.initialized {
        return Err(corrupt("invalid B-tree cell index"));
    }
    // The supplied image, not the handle's snapshot, owns the pointer array.
    let header = usize::from(page.header_offset);
    let count = usize::from(read_u16(bytes, header + 3)?);
    if usize::from(index) >= count {
        return Err(corrupt("invalid B-tree cell index"));
    }
    let pointers = header + 8 + cell_child_pointer_size(bytes, header)?;
    let offset = usize::from(read_u16(bytes, pointers + 2 * usize::from(index))? & page.page_mask);
    if offset < pointers + 2 * count || offset >= bytes.len() {
        return Err(corrupt("invalid B-tree cell offset"));
    }
    Ok(&bytes[offset..])
}

pub fn find_cell_past_ptr<'a>(page: &MemPage, bytes: &'a [u8], index: u16) -> DbResult<&'a [u8]> {
    find_cell(page, bytes, index)?
        .get(cell_child_pointer_size(bytes, usize::from(page.header_offset))?..)
        .ok_or_else(|| corrupt("truncated B-tree child pointer"))
}

fn cell_child_pointer_size(bytes: &[u8], header: usize) -> DbResult<usize> {
    bytes
        .get(header)
        .copied()
        .and_then(page_flags)
        .map(|(_, leaf)| if leaf { 0 } else { 4 })
        .ok_or_else(|| corrupt("invalid page flags"))
}

pub fn btree_parse_cell(shared: &BtSharedState, page: &MemPage, index: u16) -> DbResult<CellInfo> {
    with_page_diagnostics(|| {
        let current = replayed_page(shared, page)?;
        let page = current.as_ref().unwrap_or(page);
        with_page_bytes(shared, &page.page, |bytes| {
            let bytes = usable_bytes(bytes, shared.geometry)?;
            let cell = find_cell(page, bytes, index)?;
            let mut info = (page.parse_cell)(page, cell)?;
            if !page.integer_key || page.leaf {
                info.payload_offset += bytes.len() - cell.len();
            }
            Ok(info)
        })
    })
}

pub fn btree_payload_to_local(page: &MemPage, usable: usize, payload: u64) -> DbResult<u16> {
    with_page_diagnostics(|| {
        page.page.try_with_bytes(|bytes, extra| {
            let (min, max) = if image_generation(extra) == page.image_generation {
                (page.min_local, page.max_local)
            } else {
                if extra[0] == 0 {
                    return Err(corrupt("uninitialized B-tree page after playback"));
                }
                let flags = bytes[usize::from(page.header_offset)];
                let (integer_key, _) =
                    page_flags(flags).ok_or_else(|| corrupt("invalid page flags"))?;
                payload_limits(usable, integer_key)
            };
            Ok(local_payload_size(min, max, usable, payload))
        })?
    })
}

fn local_payload_size(min: u16, max: u16, usable: usize, payload: u64) -> u16 {
    if payload <= u64::from(max) {
        return payload as u16;
    }
    let surplus = u64::from(min) + (payload - u64::from(min)) % (usable as u64 - 4);
    if surplus <= u64::from(max) {
        surplus as u16
    } else {
        min
    }
}

fn btree_parse_cell_adjust_size_for_overflow(page: &MemPage, usable: usize, info: &mut CellInfo) {
    info.local_size = local_payload_size(
        page.min_local,
        page.max_local,
        usable,
        u64::from(info.payload_size),
    );
    info.cell_size = (info.payload_offset + usize::from(info.local_size) + 4) as u16;
}

fn checked_cell(cell: &[u8], info: CellInfo) -> DbResult<CellInfo> {
    if usize::from(info.cell_size) > cell.len() {
        return Err(corrupt("B-tree cell exceeds usable bytes"));
    }
    Ok(info)
}

fn payload_cell(
    page: &MemPage,
    cell: &[u8],
    usable: usize,
    key: i64,
    payload_size: u32,
    payload_offset: usize,
) -> DbResult<CellInfo> {
    let mut info = CellInfo {
        key,
        payload_size,
        payload_offset,
        local_size: 0,
        cell_size: 0,
    };
    if payload_size > u32::from(page.max_local) {
        btree_parse_cell_adjust_size_for_overflow(page, usable, &mut info);
    } else {
        info.local_size = payload_size as u16;
        info.cell_size = (payload_offset + payload_size as usize).max(4) as u16;
    }
    checked_cell(cell, info)
}

fn cell_payload_varint(cell: &[u8]) -> DbResult<(u32, usize)> {
    // The on-page parser accumulates seven bits per byte even for an overlong size.
    let mut value = 0u32;
    for (index, &digit) in cell.iter().take(9).enumerate() {
        value = (value << 7) | u32::from(digit & 0x7f);
        if digit < 0x80 || index == 8 {
            return Ok((value, index + 1));
        }
    }
    Err(corrupt("truncated B-tree payload size"))
}

fn btree_parse_cell_ptr_no_payload(_: &MemPage, cell: &[u8]) -> DbResult<CellInfo> {
    let rowid = cell
        .get(4..)
        .ok_or_else(|| corrupt("truncated B-tree child pointer"))?;
    let (rowid, width) = get_varint(rowid)?;
    Ok(CellInfo {
        key: rowid as i64,
        payload_offset: 0,
        payload_size: 0,
        local_size: 0,
        cell_size: 4 + u16::from(width),
    })
}

fn btree_parse_cell_ptr(page: &MemPage, cell: &[u8]) -> DbResult<CellInfo> {
    let (size, size_width) = cell_payload_varint(cell)?;
    let (rowid, rowid_width) = get_varint(&cell[size_width..])?;
    payload_cell(
        page,
        cell,
        usize::from(page.max_local) + 35,
        rowid as i64,
        size,
        size_width + usize::from(rowid_width),
    )
}

fn minimum_index_usable(max_local: u16) -> usize {
    12 + ((usize::from(max_local) + 23) * 255).div_ceil(64)
}

fn btree_parse_cell_ptr_index<const EXTRA: usize>(
    page: &MemPage,
    cell: &[u8],
) -> DbResult<CellInfo> {
    let prefix = usize::from(page.child_pointer_size);
    let (size, width) = cell_payload_varint(
        cell.get(prefix..)
            .ok_or_else(|| corrupt("truncated index cell child pointer"))?,
    )?;
    payload_cell(
        page,
        cell,
        minimum_index_usable(page.max_local) + EXTRA,
        i64::from(size),
        size,
        prefix + width,
    )
}

fn cell_size_ptr<const EXTRA: usize>(page: &MemPage, cell: &[u8]) -> DbResult<u16> {
    btree_parse_cell_ptr_index::<EXTRA>(page, cell).map(|info| info.cell_size)
}

fn index_cell_handlers<const EXTRA: usize>() -> (CellParser, CellSizer) {
    (btree_parse_cell_ptr_index::<EXTRA>, cell_size_ptr::<EXTRA>)
}

fn cell_size_ptr_no_payload(page: &MemPage, cell: &[u8]) -> DbResult<u16> {
    btree_parse_cell_ptr_no_payload(page, cell).map(|info| info.cell_size)
}

fn cell_size_ptr_table_leaf(page: &MemPage, cell: &[u8]) -> DbResult<u16> {
    btree_parse_cell_ptr(page, cell).map(|info| info.cell_size)
}

fn invalid_cell(_: &MemPage, _: &[u8]) -> DbResult<CellInfo> {
    Err(corrupt("uninitialized B-tree page"))
}

fn invalid_cell_size(_: &MemPage, _: &[u8]) -> DbResult<u16> {
    Err(corrupt("uninitialized B-tree page"))
}

pub fn decode_flags(page: &mut MemPage, geometry: PageGeometry, flags: u8) -> DbResult<()> {
    with_page_diagnostics(|| decode_page_flags(page, page.page_number(), geometry, flags))
}

fn page_flags(flags: u8) -> Option<(bool, bool)> {
    const TABLE: u8 = PTF_LEAFDATA | PTF_INTKEY;
    const TABLE_LEAF: u8 = TABLE | PTF_LEAF;
    const INDEX_LEAF: u8 = PTF_ZERODATA | PTF_LEAF;

    match flags {
        TABLE | TABLE_LEAF => Some((true, flags & PTF_LEAF != 0)),
        PTF_ZERODATA | INDEX_LEAF => Some((false, flags & PTF_LEAF != 0)),
        _ => None,
    }
}

fn index_max_local(usable: usize) -> u16 {
    ((usable - 12) * 64 / 255 - 23) as u16
}

fn payload_limits(usable: usize, integer_key: bool) -> (u16, u16) {
    let min = ((usable - 12) * 32 / 255 - 23) as u16;
    let max = if integer_key {
        (usable - 35) as u16
    } else {
        index_max_local(usable)
    };
    (min, max)
}

fn decode_page_flags(
    page: &mut MemPage,
    pgno: Pgno,
    geometry: PageGeometry,
    flags: u8,
) -> DbResult<()> {
    let usable = geometry.usable_size() as usize;
    let max_index = index_max_local(usable);
    let (integer_key, leaf) = page_flags(flags).ok_or_else(|| {
        // The two invalid flag classes report at distinct sites in decodeFlags.
        let line = if flags >= (PTF_ZERODATA | PTF_LEAF) {
            2084
        } else {
            2108
        };
        corrupt_page_at(pgno, "invalid page flags", line)
    })?;
    page.leaf = leaf;
    page.integer_key = integer_key;
    page.integer_key_leaf = integer_key && page.leaf;
    page.child_pointer_size = if page.leaf { 0 } else { 4 };
    page.max_one_byte_payload = max_index.min(127) as u8;
    (page.min_local, page.max_local) = payload_limits(usable, integer_key);
    page.page_mask = (geometry.page_size().get() - 1) as u16;
    page.cell_offset = u16::from(page.header_offset) + 8 + u16::from(page.child_pointer_size);

    if integer_key {
        if page.leaf {
            page.parse_cell = btree_parse_cell_ptr;
            page.cell_size = cell_size_ptr_table_leaf;
        } else {
            page.parse_cell = btree_parse_cell_ptr_no_payload;
            page.cell_size = cell_size_ptr_no_payload;
        }
    } else {
        // The index payload limit rounds down. Encode the remaining 0..=3 bytes in
        // the parser selection so it needs neither an extra field nor a nested pin borrow.
        (page.parse_cell, page.cell_size) = match usable - minimum_index_usable(max_index) {
            0 => index_cell_handlers::<0>(),
            1 => index_cell_handlers::<1>(),
            2 => index_cell_handlers::<2>(),
            3 => index_cell_handlers::<3>(),
            _ => unreachable!("index payload limit rounds down by at most three bytes"),
        };
    }
    Ok(())
}

fn read_u16(bytes: &[u8], offset: usize) -> DbResult<u16> {
    get_2byte(
        bytes
            .get(offset..)
            .ok_or_else(|| corrupt("truncated B-tree page field"))?,
    )
}

fn write_u16(bytes: &mut [u8], offset: usize, value: usize) -> DbResult<()> {
    let field = bytes
        .get_mut(offset..)
        .ok_or_else(|| corrupt("truncated B-tree page field"))?;
    put_2byte(field, value as u16)
}

fn usable_bytes(bytes: &[u8], geometry: PageGeometry) -> DbResult<&[u8]> {
    bytes
        .get(..geometry.usable_size() as usize)
        .ok_or_else(|| corrupt("truncated B-tree page"))
}

fn writable_page(page: &MemPage) -> DbResult<()> {
    if page.page.try_header()?.flags & PGHDR_WRITEABLE == 0 {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "B-tree page is not writable",
        ));
    }
    Ok(())
}

fn empty_mem_page(pin: DbPage, pgno: Pgno) -> MemPage {
    MemPage {
        initialized: false,
        integer_key: false,
        integer_key_leaf: false,
        leaf: false,
        header_offset: if pgno == 1 { 100 } else { 0 },
        child_pointer_size: 0,
        max_one_byte_payload: 0,
        max_local: 0,
        min_local: 0,
        cell_offset: 0,
        free_bytes: None,
        cell_count: 0,
        page_mask: 0,
        overflow: std::array::from_fn(|_| None),
        page: pin,
        image_generation: 0,
        cell_size: invalid_cell_size,
        parse_cell: invalid_cell,
    }
}

fn btree_cell_size_check(page: &MemPage, pgno: Pgno, bytes: &[u8]) -> DbResult<()> {
    let first = pointer_array_end(page);
    let last = bytes.len() - if page.leaf { 4 } else { 5 };
    for index in 0..page.cell_count {
        let offset = usize::from(read_u16(bytes, cell_pointer(page, index))?);
        if !(first..=last).contains(&offset) {
            return Err(corrupt_page(pgno, "cell offset is outside the cell area"));
        }
        (page.cell_size)(page, &bytes[offset..])?;
    }
    Ok(())
}

fn set_initialized(page: &mut MemPage, initialized: bool) -> DbResult<()> {
    page.initialized = initialized;
    page.page.with_bytes_mut(|_, extra| {
        *extra
            .first_mut()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "missing B-tree page extra bytes"))? =
            u8::from(initialized);
        Ok(())
    })
}

fn initialize_page(page: &mut MemPage, geometry: PageGeometry, check_cells: bool) -> DbResult<()> {
    let pgno = page.page.try_header()?.pgno;
    set_initialized(page, false)?;
    read_page_layout(page, pgno, geometry, check_cells)?;
    set_initialized(page, true)
}

fn read_page_layout(
    page: &mut MemPage,
    pgno: Pgno,
    geometry: PageGeometry,
    check_cells: bool,
) -> DbResult<()> {
    let header = usize::from(page.header_offset);
    let (flags, count, generation) = page.page.try_with_bytes(|bytes, extra| {
        let bytes = usable_bytes(bytes, geometry)?;
        Ok::<_, DbError>((
            bytes[header],
            read_u16(bytes, header + 3)?,
            image_generation(extra),
        ))
    })??;
    // btreeInitPage reports again after decodeFlags returns corruption.
    decode_page_flags(page, pgno, geometry, flags).inspect_err(|_| note_corruption(2268))?;
    if u32::from(count) > geometry.max_cells() {
        return Err(corrupt_page(pgno, "too many cells"));
    }
    page.cell_count = count;
    page.image_generation = generation;
    page.overflow = std::array::from_fn(|_| None);
    page.free_bytes = None;
    if check_cells {
        page.page.try_with_bytes(|bytes, _| {
            btree_cell_size_check(page, pgno, usable_bytes(bytes, geometry)?)
        })??;
    }
    Ok(())
}

pub fn btree_init_page(
    shared: &BtSharedState,
    page: &mut MemPage,
    check_cells: bool,
) -> DbResult<()> {
    with_page_diagnostics(|| {
        // Preserve a pager error rather than inspecting an invalid snapshot.
        shared.pager.with_page_data(&page.page, &mut |_| ())?;
        initialize_page(page, shared.geometry, check_cells)
    })
}

pub fn zero_page(shared: &BtSharedState, page: &mut MemPage, flags: u8) -> DbResult<()> {
    with_page_diagnostics(|| zero_page_inner(shared, page, flags))
}

fn zero_page_inner(shared: &BtSharedState, page: &mut MemPage, flags: u8) -> DbResult<()> {
    writable_page(page)?;
    decode_flags(page, shared.geometry, flags)?;
    let hdr = usize::from(page.header_offset);
    let usable = shared.geometry.usable_size() as usize;
    page.image_generation = page.page.with_bytes_mut(|bytes, extra| {
        let bytes = bytes
            .get_mut(..usable)
            .ok_or_else(|| corrupt("truncated B-tree page"))?;
        if shared.flags & BTS_FAST_SECURE != 0 {
            bytes[hdr..].fill(0);
        }
        bytes[hdr] = flags;
        bytes[hdr + 1..hdr + 5].fill(0);
        write_u16(bytes, hdr + 5, usable)?;
        bytes[hdr + 7] = 0;
        Ok::<_, DbError>(image_generation(extra))
    })?;
    page.cell_count = 0;
    page.overflow = std::array::from_fn(|_| None);
    page.free_bytes = Some((usable - usize::from(page.cell_offset)) as u16);
    set_initialized(page, true)
}

/// Adopt a pin already acquired from this pager, releasing it on failure.
pub(crate) fn btree_page_from_db_page(shared: &mut BtSharedState, pin: DbPage) -> DbResult<MemPage> {
    with_page_diagnostics(|| page_from_pin(shared, pin, false, false))
}

fn page_from_pin(
    shared: &mut BtSharedState,
    pin: DbPage,
    initialize: bool,
    check_cells: bool,
) -> DbResult<MemPage> {
    let pgno = pin.try_header()?.pgno;
    let was_initialized = match cached_page_initialized(shared, &pin) {
        Ok(initialized) => initialized,
        Err(error) => {
            release_invalid_pin(shared, pin, pgno);
            return Err(error);
        }
    };
    let mut page = empty_mem_page(pin, pgno);
    if initialize || was_initialized {
        if let Err(error) =
            initialize_page(&mut page, shared.geometry, check_cells && !was_initialized)
        {
            release_invalid_pin(shared, page.page, pgno);
            return Err(error);
        }
    }
    Ok(page)
}

fn release_invalid_pin(shared: &mut BtSharedState, pin: DbPage, pgno: Pgno) {
    if pgno == 1 {
        release_page_one_pin(shared, pin);
    } else {
        shared.pager.unref_not_null(pin);
    }
}

pub(super) fn btree_get_page(shared: &mut BtSharedState, pgno: Pgno, flags: u8) -> DbResult<MemPage> {
    let pin = shared.pager.get(pgno, flags)?;
    btree_page_from_db_page(shared, pin)
}

pub fn btree_page_lookup(shared: &mut BtSharedState, pgno: Pgno) -> DbResult<Option<MemPage>> {
    shared
        .pager
        .lookup(pgno)
        .map(|pin| btree_page_from_db_page(shared, pin))
        .transpose()
}

fn btree_pagecount(shared: &BtSharedState) -> Pgno {
    shared.page_count
}

pub fn sqlite3_btree_last_page(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<Pgno> {
    Ok(tree.read_view(guard)?.page_count)
}

pub(super) fn get_and_init_page(
    shared: &mut BtSharedState,
    pgno: Pgno,
    flags: u8,
) -> DbResult<MemPage> {
    get_and_init_page_checked(shared, pgno, flags, false)
}

fn get_and_init_page_checked(
    shared: &mut BtSharedState,
    pgno: Pgno,
    flags: u8,
    check_cells: bool,
) -> DbResult<MemPage> {
    with_page_diagnostics(|| {
        if pgno > btree_pagecount(shared) {
            return Err(corrupt_page(pgno, "page is outside the database"));
        }
        let pin = shared.pager.get(pgno, flags)?;
        page_from_pin(shared, pin, true, check_cells)
    })
}

pub fn btree_get_unused_page(
    shared: &mut BtSharedState,
    pgno: Pgno,
    flags: u8,
) -> DbResult<MemPage> {
    with_page_diagnostics(|| get_unused_page(shared, pgno, flags))
}

fn get_unused_page(shared: &mut BtSharedState, pgno: Pgno, flags: u8) -> DbResult<MemPage> {
    let pin = shared.pager.get(pgno, flags)?;
    let mut page = empty_mem_page(pin, pgno);
    let result = if shared.pager.page_refcount(&page.page) > 1 {
        Err(corrupt_page(pgno, "unused page is already pinned"))
    } else {
        set_initialized(&mut page, false)
    };
    if let Err(error) = result {
        release_invalid_pin(shared, page.page, pgno);
        return Err(error);
    }
    Ok(page)
}

pub fn release_page_not_null(shared: &mut BtSharedState, page: MemPage) {
    shared.pager.unref_not_null(page.page);
}

pub fn release_page(shared: &mut BtSharedState, page: Option<MemPage>) {
    if let Some(page) = page {
        release_page_not_null(shared, page);
    }
}

pub fn release_page_one(shared: &mut BtSharedState, page: MemPage) {
    release_page_one_pin(shared, page.page);
}

fn release_page_one_pin(shared: &mut BtSharedState, pin: DbPage) {
    shared
        .pager
        .unref_page_one(&mut Some(pin))
        .expect("B-tree must release its own page-one pin");
}

/// Invalidate retained layout snapshots when rollback replaces the cached image.
/// The transaction layer saves cursor paths before playback and refreshes its
/// directly accessed metadata (such as page one) after playback.
pub(crate) fn page_reinit(pin: &DbPage, geometry: PageGeometry, check_cells: bool) -> DbResult<()> {
    with_page_diagnostics(|| reinit_after_playback(pin, geometry, check_cells))
}

fn reinit_after_playback(pin: &DbPage, geometry: PageGeometry, check_cells: bool) -> DbResult<()> {
    let header = pin.try_header()?;
    let refresh = pin.with_bytes_mut(|_, extra| {
        let next = image_generation(extra) + 1;
        if next == 1 << 56 {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "B-tree image generation exhausted",
            ));
        }
        extra[IMAGE_GENERATION].copy_from_slice(&next.to_le_bytes()[..7]);
        let was_initialized =
            std::mem::take(extra.first_mut().ok_or_else(|| {
                DbError::new(ResultCode::MISUSE, "missing B-tree page extra bytes")
            })?) != 0;
        Ok(header.references > 1 && was_initialized)
    })?;
    if refresh {
        let mut page = empty_mem_page(pin.clone(), header.pgno);
        match initialize_page(&mut page, geometry, check_cells) {
            // A restored image may be overflow or freelist data, not a B-tree.
            Err(error) if error.code == ResultCode::CORRUPT => {}
            result => result?,
        }
    }
    Ok(())
}

pub fn btree_compute_free_space(shared: &BtSharedState, page: &mut MemPage) -> DbResult<()> {
    with_page_diagnostics(|| {
        if let Some(current) = replayed_page(shared, page)? {
            *page = current;
        }
        compute_free_space(shared, page)
    })
}

fn compute_free_space(shared: &BtSharedState, page: &mut MemPage) -> DbResult<()> {
    let pgno = page.page.try_header()?.pgno;
    let first = pointer_array_end(page);
    let hdr = usize::from(page.header_offset);
    let mut short_blocks = 0;
    let free = with_page_bytes(shared, &page.page, |bytes| {
        let bytes = usable_bytes(bytes, shared.geometry)?;
        let last = bytes.len() - 4;
        let top = get_2byte_not_zero(&bytes[hdr + 5..])?;
        let mut block = usize::from(read_u16(bytes, hdr + 1)?);
        let mut free_end = top + usize::from(bytes[hdr + 7]);
        if block != 0 && block < top {
            return Err(corrupt_page(pgno, "freeblock precedes cell content"));
        }
        while block != 0 {
            if block > last {
                return Err(corrupt_page(pgno, "freeblock exceeds usable bytes"));
            }
            let next = usize::from(read_u16(bytes, block)?);
            let size = usize::from(read_u16(bytes, block + 2)?);
            short_blocks += usize::from(size < 4);
            if block + size > bytes.len() {
                return Err(corrupt_page(pgno, "invalid freeblock length"));
            }
            if next != 0 && next < block + size + 4 {
                return Err(corrupt_page(pgno, "freeblocks overlap or are out of order"));
            }
            free_end += size;
            block = next;
        }
        if !(first..=bytes.len()).contains(&free_end) {
            return Err(corrupt_page(pgno, "invalid total free space"));
        }
        Ok((free_end - first) as u16)
    });
    // Invoke the test hook outside the page-cache byte view.
    for _ in 0..short_blocks {
        if fault_sim(422) == ResultCode::OK {
            return Err(corrupt_page(pgno, "freeblock is shorter than its header"));
        }
    }
    page.free_bytes = Some(free?);
    Ok(())
}

fn page_find_slot(bytes: &mut [u8], hdr: usize, size: usize) -> DbResult<Option<usize>> {
    let mut link = hdr + 1;
    let mut block = usize::from(read_u16(bytes, link)?);
    let last_fit = bytes.len() - size;
    while block != 0 && block <= last_fit {
        let block_size = usize::from(read_u16(bytes, block + 2)?);
        if let Some(excess) = block_size.checked_sub(size) {
            if block + block_size > bytes.len() {
                return Err(corrupt("freeblock exceeds usable bytes"));
            }
            if excess < 4 {
                if bytes[hdr + 7] > 57 {
                    return Ok(None);
                }
                let next = usize::from(read_u16(bytes, block)?);
                write_u16(bytes, link, next)?;
                bytes[hdr + 7] += excess as u8;
                return Ok(Some(block));
            }
            write_u16(bytes, block + 2, excess)?;
            return Ok(Some(block + excess));
        }
        link = block;
        block = usize::from(read_u16(bytes, link)?);
        if block != 0 && block <= link {
            return Err(corrupt("freeblock chain is out of order"));
        }
    }
    if block > bytes.len() - 4 {
        return Err(corrupt("freeblock chain exceeds usable bytes"));
    }
    Ok(None)
}

// SQLite preserves the physical order of the cells in the one/two-freeblock fast path.
fn slide_freeblocks(
    page: &MemPage,
    bytes: &mut [u8],
    hdr: usize,
    max_fragments: i32,
) -> DbResult<Option<usize>> {
    if i32::from(bytes[hdr + 7]) > max_fragments {
        return Ok(None);
    }
    let first = usize::from(read_u16(bytes, hdr + 1)?);
    if first == 0 {
        return Ok(None);
    }
    if first > bytes.len() - 4 {
        return Err(corrupt("first freeblock exceeds usable bytes"));
    }
    let second = usize::from(read_u16(bytes, first)?);
    if second > bytes.len() - 4 {
        return Err(corrupt("second freeblock exceeds usable bytes"));
    }
    if second != 0 && read_u16(bytes, second)? != 0 {
        return Ok(None);
    }
    let first_size = usize::from(read_u16(bytes, first + 2)?);
    let top = usize::from(read_u16(bytes, hdr + 5)?);
    if top >= first || first_size < 4 || first + first_size > bytes.len() {
        return Err(corrupt("invalid first freeblock in defragmentation"));
    }
    let second_size = if second == 0 {
        0
    } else {
        let size = usize::from(read_u16(bytes, second + 2)?);
        let between = first + first_size;
        if between > second || size < 4 || second + size > bytes.len() {
            return Err(corrupt("invalid second freeblock in defragmentation"));
        }
        bytes.copy_within(between..second, between + size);
        size
    };
    let distance = first_size + second_size;
    bytes.copy_within(top..first, top + distance);
    for index in 0..page.cell_count {
        let slot = cell_pointer(page, index);
        let offset = usize::from(read_u16(bytes, slot)?);
        if offset < first {
            write_u16(bytes, slot, offset + distance)?;
        } else if offset < second {
            write_u16(bytes, slot, offset + second_size)?;
        }
    }
    Ok(Some(top + distance))
}

fn defragment_bytes(
    page: &MemPage,
    bytes: &mut [u8],
    scratch: &mut [u8],
    max_fragments: i32,
) -> DbResult<()> {
    let hdr = usize::from(page.header_offset);
    let gap = pointer_array_end(page);
    let free = page
        .free_bytes
        .ok_or_else(|| corrupt("uncomputed B-tree free space"))?;
    let top = if let Some(top) = slide_freeblocks(page, bytes, hdr, max_fragments)? {
        top
    } else {
        let mut top = bytes.len();
        let old_top = usize::from(read_u16(bytes, hdr + 5)?);
        if page.cell_count > 0 {
            let scratch = scratch.get_mut(..bytes.len()).ok_or_else(|| {
                DbError::new(
                    ResultCode::MISUSE,
                    "B-tree defragmentation scratch is too small",
                )
            })?;
            scratch.copy_from_slice(bytes);
            for index in 0..page.cell_count {
                let slot = cell_pointer(page, index);
                let offset = usize::from(read_u16(scratch, slot)?);
                if offset > bytes.len() - 4 {
                    return Err(corrupt("cell exceeds usable bytes during defragmentation"));
                }
                let size = usize::from((page.cell_size)(page, &scratch[offset..])?);
                let cell = scratch
                    .get(offset..offset + size)
                    .ok_or_else(|| corrupt("cell exceeds usable bytes during defragmentation"))?;
                top = top
                    .checked_sub(size)
                    .filter(|&top| top >= old_top)
                    .ok_or_else(|| corrupt("cell content overlaps during defragmentation"))?;
                write_u16(bytes, slot, top)?;
                bytes[top..top + size].copy_from_slice(cell);
            }
        }
        bytes[hdr + 7] = 0;
        top
    };
    if top < gap || usize::from(bytes[hdr + 7]) + top - gap != usize::from(free) {
        return Err(corrupt("inconsistent free space during defragmentation"));
    }
    write_u16(bytes, hdr + 5, top)?;
    write_u16(bytes, hdr + 1, 0)?;
    bytes[gap..top].fill(0);
    Ok(())
}

pub fn defragment_page(
    shared: &mut BtSharedState,
    page: &MemPage,
    max_fragments: i32,
) -> DbResult<()> {
    with_page_diagnostics(|| defragment_page_inner(shared, page, max_fragments))
}

fn defragment_page_inner(
    shared: &mut BtSharedState,
    page: &MemPage,
    max_fragments: i32,
) -> DbResult<()> {
    writable_page(page)?;
    let current = replayed_page_with_free_space(shared, page)?;
    let page = current.as_ref().unwrap_or(page);
    let usable = shared.geometry.usable_size() as usize;
    let scratch = shared.pager.temp_space();
    page.page.with_bytes_mut(|bytes, _| {
        let bytes = bytes
            .get_mut(..usable)
            .ok_or_else(|| corrupt("truncated B-tree page"))?;
        defragment_bytes(page, bytes, scratch, max_fragments)
    })
}

/// Reserve cell content without accounting for the new cell pointer in `free_bytes`.
pub fn allocate_space(shared: &mut BtSharedState, page: &MemPage, size: usize) -> DbResult<usize> {
    with_page_diagnostics(|| allocate_space_inner(shared, page, size))
}

fn allocate_space_inner(
    shared: &mut BtSharedState,
    page: &MemPage,
    size: usize,
) -> DbResult<usize> {
    writable_page(page)?;
    let current = replayed_page_with_free_space(shared, page)?;
    let page = current.as_ref().unwrap_or(page);
    let usable = shared.geometry.usable_size() as usize;
    let free = usize::from(
        page.free_bytes
            .ok_or_else(|| corrupt("uncomputed B-tree free space"))?,
    );
    if !(4..usable - 8).contains(&size) || free < size + 2 {
        return Err(corrupt(
            "not enough free space for a B-tree cell and its pointer",
        ));
    }
    let hdr = usize::from(page.header_offset);
    let gap = pointer_array_end(page);
    let scratch = shared.pager.temp_space();
    page.page.with_bytes_mut(|bytes, _| {
        let bytes = bytes
            .get_mut(..usable)
            .ok_or_else(|| corrupt("truncated B-tree page"))?;
        let mut top = get_2byte_not_zero(&bytes[hdr + 5..])?;
        if !(gap..=usable).contains(&top) {
            return Err(corrupt("invalid B-tree cell content offset"));
        }
        if gap + 2 <= top && read_u16(bytes, hdr + 1)? != 0 {
            if let Some(slot) = page_find_slot(bytes, hdr, size)? {
                return if slot <= gap {
                    Err(corrupt("freeblock overlaps the cell pointer array"))
                } else {
                    Ok(slot)
                };
            }
        }
        if gap + 2 + size > top {
            defragment_bytes(page, bytes, scratch, (free - size - 2).min(4) as i32)?;
            top = get_2byte_not_zero(&bytes[hdr + 5..])?;
        }
        if top < gap + 2 + size {
            return Err(corrupt(
                "defragmentation did not make space for the B-tree cell",
            ));
        }
        top -= size;
        write_u16(bytes, hdr + 5, top)?;
        Ok(top)
    })
}

pub fn free_space(
    shared: &BtSharedState,
    page: &mut MemPage,
    start: usize,
    size: usize,
) -> DbResult<()> {
    with_page_diagnostics(|| free_space_inner(shared, page, start, size))
}

fn free_space_inner(
    shared: &BtSharedState,
    page: &mut MemPage,
    mut start: usize,
    size: usize,
) -> DbResult<()> {
    writable_page(page)?;
    if let Some(mut current) = replayed_page_with_free_space(shared, page)? {
        // The layout comes from disk; staged divider cells belong to the caller.
        current.overflow = std::mem::take(&mut page.overflow);
        *page = current;
    }
    let usable = shared.geometry.usable_size() as usize;
    let hdr = usize::from(page.header_offset);
    let mut end = start
        .checked_add(size)
        .filter(|&end| end <= usable)
        .ok_or_else(|| corrupt("free space exceeds usable bytes"))?;
    if size < 4 || start < usize::from(page.cell_offset) {
        return Err(corrupt("invalid returned B-tree cell space"));
    }
    let new_free = page
        .free_bytes
        .and_then(|free| usize::from(free).checked_add(size))
        .filter(|&free| free <= usable - usize::from(page.cell_offset))
        .ok_or_else(|| corrupt("invalid total free space"))?;
    page.page.with_bytes_mut(|bytes, _| {
        let bytes = bytes
            .get_mut(..usable)
            .ok_or_else(|| corrupt("truncated B-tree page"))?;
        let mut link = hdr + 1;
        let mut next = usize::from(read_u16(bytes, link)?);
        while next != 0 && next < start {
            if next <= link || next > usable - 4 {
                return Err(corrupt("invalid freeblock chain"));
            }
            link = next;
            next = usize::from(read_u16(bytes, link)?);
        }
        if next > usable - 4 {
            return Err(corrupt("next freeblock exceeds usable bytes"));
        }
        let mut fragments = 0;
        if next != 0 && end + 3 >= next {
            if end > next {
                return Err(corrupt("returned space overlaps next freeblock"));
            }
            fragments = next - end;
            let next_size = usize::from(read_u16(bytes, next + 2)?);
            end = next + next_size;
            if next_size < 4 || end > usable {
                return Err(corrupt("merged freeblock exceeds usable bytes"));
            }
            next = usize::from(read_u16(bytes, next)?);
        }
        if link != hdr + 1 {
            let previous_end = link + usize::from(read_u16(bytes, link + 2)?);
            if previous_end > start {
                return Err(corrupt("returned space overlaps previous freeblock"));
            }
            if previous_end + 3 >= start {
                fragments += start - previous_end;
                start = link;
            }
        }
        if fragments > usize::from(bytes[hdr + 7]) {
            return Err(corrupt("freeblock fragments exceed recorded count"));
        }
        let top = get_2byte_not_zero(&bytes[hdr + 5..])?;
        if start < top || (start == top && link != hdr + 1) {
            return Err(corrupt("returned space precedes cell content"));
        }
        bytes[hdr + 7] -= fragments as u8;
        if shared.flags & BTS_FAST_SECURE != 0 {
            bytes[start..end].fill(0);
        }
        if start == top {
            write_u16(bytes, hdr + 1, next)?;
            write_u16(bytes, hdr + 5, end)?;
        } else {
            write_u16(bytes, link, start)?;
            write_u16(bytes, start, next)?;
            write_u16(bytes, start + 2, end - start)?;
        }
        Ok(())
    })?;
    page.free_bytes = Some(new_free as u16);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btmutex::BtreeLocks;
    use crate::btreeint::{BtShared, OverflowCell, TransactionState};
    use crate::pager::{journal::JournalPager, Pager, PAGER_MEMORY, PAGER_OMIT_JOURNAL};
    use crate::pcache::PCache;
    use crate::pcache1::PCacheGlobal;
    use core::global::SQLITE3_CONFIG;
    use core::sqliteint::{Encoding, KeyCollation, KeyField, SavepointOp, SortFlags};
    use core::util::put_varint;
    use std::process::Command;
    use vfs::os::OpenFlags;
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    // Pager tests isolate its process-wide cache from tests that replace it.
    fn isolated(case: &str) -> bool {
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
        const WORKER: &str = "SQLITE_BTREE_PAGE_TEST";
        if std::env::var_os(WORKER).as_deref() == Some(test.as_ref()) {
            return true;
        }
        let result = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(WORKER, &test)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr)
        );
        false
    }

    fn shared(size: u32, reserve: u8) -> BtSharedState {
        shared_with_flags(size, reserve, PAGER_MEMORY | PAGER_OMIT_JOURNAL)
    }

    fn shared_with_flags(size: u32, reserve: u8, flags: u8) -> BtSharedState {
        let geometry = PageGeometry::new(size, reserve).unwrap();
        let mut pager = JournalPager::open(
            Arc::new(UnixVfs::new(b"page-test", LockingStyle::None)),
            None,
            16,
            flags,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(move |pin| page_reinit(pin, geometry, false).unwrap()),
        )
        .unwrap();
        pager.set_page_size(size, Some(reserve)).unwrap();
        pager.shared_lock().unwrap();
        let pin = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        pager.write(&pin).unwrap();
        let mut shared = BtSharedState {
            pager: Box::new(pager),
            cursors: Vec::new(),
            page_one: None,
            open_flags: 0,
            read_only_status: None,
            auto_vacuum: true,
            incremental_vacuum: false,
            truncate_on_commit: false,
            transaction: TransactionState::Write,
            max_one_byte_payload: 0,
            reserve_wanted: reserve,
            flags: 0,
            max_local: 0,
            min_local: 0,
            max_leaf: 0,
            min_leaf: 0,
            geometry,
            transactions: 1,
            page_count: 1,
            schema: None,
            has_content: None,
            locks: Vec::new(),
            writer: None,
            temp_space: Vec::new(),
            preformat_size: None,
        };
        let mut page = btree_page_from_db_page(&mut shared, pin).unwrap();
        zero_page(&shared, &mut page, 13).unwrap();
        shared.page_one = Some(page);
        shared
    }

    fn set_image(shared: &mut BtSharedState, pgno: Pgno, edit: impl FnOnce(&mut [u8])) {
        let pin = shared.pager.get(pgno, 0).unwrap();
        shared.pager.write(&pin).unwrap();
        pin.with_bytes_mut(|bytes, extra| {
            extra[0] = 0;
            edit(bytes);
        });
        shared.page_count = shared.page_count.max(pgno);
        shared.pager.unref_not_null(pin);
    }

    #[test]
    fn parses_all_page_types_and_reserved_widths() {
        let cache =
            PCache::with_config(512, 16, false, Arc::new(PCacheGlobal::local_bulk(0))).unwrap();
        let pin = cache.fetch(2, true).unwrap().unwrap().pin;
        let mut page = empty_mem_page(pin, 2);
        for reserved in 0..=11 {
            let geometry = PageGeometry::new(512, reserved).unwrap();
            let usable = geometry.usable_size();
            for flags in [2, 10, 13] {
                decode_flags(&mut page, geometry, flags).unwrap();
                let mut record = [0u8; 512];
                let expected_local = page.min_local + 20;
                let payload = u64::from(expected_local) + u64::from(usable - 4);
                let mut width = usize::from(page.child_pointer_size);
                width += usize::from(put_varint(&mut record[width..], payload).unwrap());
                if flags == 13 {
                    width +=
                        usize::from(put_varint(&mut record[width..], i64::MIN as u64).unwrap());
                }
                let size = width + usize::from(expected_local) + 4;
                let cell = (page.parse_cell)(&page, &record[..size]).unwrap();
                assert_eq!(cell.payload_size, payload as u32);
                assert_eq!(cell.local_size, expected_local);
                assert_eq!(cell.payload_offset, width);
                assert_eq!(
                    cell.key,
                    if flags == 13 {
                        i64::MIN
                    } else {
                        payload as i64
                    }
                );
                assert_eq!(
                    (page.cell_size)(&page, &record[..size]).unwrap(),
                    size as u16
                );
                assert_eq!(
                    (page.parse_cell)(&page, &record[..size - 1])
                        .unwrap_err()
                        .code,
                    ResultCode::CORRUPT
                );
            }
        }
        let geometry = PageGeometry::new(512, 0).unwrap();
        decode_flags(&mut page, geometry, 5).unwrap();
        let mut separator = [0; 13];
        put_varint(&mut separator[4..], (-1i64) as u64).unwrap();
        let cell = (page.parse_cell)(&page, &separator).unwrap();
        assert_eq!((cell.key, cell.payload_size, cell.cell_size), (-1, 0, 13));
        decode_flags(&mut page, geometry, 13).unwrap();
        assert_eq!((page.cell_size)(&page, &[0, 1, 0, 0]).unwrap(), 4);
        assert_eq!(
            decode_flags(&mut page, geometry, 9).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn page_one_zeroing_preserves_header_and_reserved_area() {
        if !isolated("page_one_zeroing_preserves_header_and_reserved_area") {
            return;
        }
        let mut shared = shared(65_536, 0);
        let mut page = shared.page_one.take().unwrap();
        page.page.with_bytes_mut(|bytes, _| {
            bytes[..16].copy_from_slice(MAGIC_HEADER);
            bytes[100..].fill(0x55);
        });
        shared.flags |= BTS_FAST_SECURE;
        zero_page(&shared, &mut page, 13).unwrap();
        assert_eq!(page.free_bytes, Some(65_428));
        page.page.with_bytes(|bytes, extra| {
            assert_eq!(&bytes[..16], MAGIC_HEADER);
            assert_eq!(get_2byte_not_zero(&bytes[105..]).unwrap(), 65_536);
            assert!(bytes[108..].iter().all(|&byte| byte == 0));
            assert_eq!(extra[0], 1);
        });
        assert_eq!(allocate_space(&mut shared, &page, 4).unwrap(), 65_532);
        release_page_one(&mut shared, page);

        let mut shared = self::shared(512, 12);
        shared.flags |= BTS_FAST_SECURE;
        let mut page = shared.page_one.take().unwrap();
        page.page.with_bytes_mut(|bytes, _| bytes[499..].fill(0xff));
        zero_page(&shared, &mut page, 10).unwrap();
        page.page.with_bytes(|bytes, _| {
            assert_eq!(get_2byte_not_zero(&bytes[105..]).unwrap(), 500);
            assert_eq!(bytes[499], 0);
            assert_eq!(bytes[500..], [0xff; 12]);
        });
        release_page_one(&mut shared, page);
    }

    fn fragmented_image(bytes: &mut [u8]) {
        bytes.fill(0);
        bytes[0] = 13;
        write_u16(bytes, 1, 488).unwrap();
        write_u16(bytes, 3, 2).unwrap();
        write_u16(bytes, 5, 480).unwrap();
        write_u16(bytes, 8, 480).unwrap();
        write_u16(bytes, 10, 504).unwrap();
        write_u16(bytes, 490, 16).unwrap();
        bytes[480..488].copy_from_slice(&[6, 1, 1, 1, 1, 1, 1, 1]);
        bytes[504..512].copy_from_slice(&[6, 2, 2, 2, 2, 2, 2, 2]);
    }

    #[test]
    fn freeblocks_allocate_pack_and_coalesce() {
        if !isolated("freeblocks_allocate_pack_and_coalesce") {
            return;
        }
        let mut shared = shared(512, 0);
        set_image(&mut shared, 2, fragmented_image);
        let mut page = get_and_init_page_checked(&mut shared, 2, 0, true).unwrap();
        btree_compute_free_space(&shared, &mut page).unwrap();
        assert_eq!(page.free_bytes, Some(484));
        assert_eq!(allocate_space(&mut shared, &page, 12).unwrap(), 492);
        page.page
            .with_bytes(|bytes, _| assert_eq!(read_u16(bytes, 490).unwrap(), 4));
        page.page.with_bytes_mut(|bytes, _| fragmented_image(bytes));
        defragment_page(&mut shared, &page, 0).unwrap();
        page.page.with_bytes(|bytes, _| {
            assert_eq!(read_u16(bytes, 1).unwrap(), 0);
            assert_eq!(
                (read_u16(bytes, 8).unwrap(), read_u16(bytes, 10).unwrap()),
                (496, 504)
            );
        });
        page.page.with_bytes_mut(|bytes, _| fragmented_image(bytes));
        defragment_page(&mut shared, &page, -1).unwrap();
        page.page.with_bytes(|bytes, _| {
            assert_eq!(
                (read_u16(bytes, 8).unwrap(), read_u16(bytes, 10).unwrap()),
                (504, 496)
            );
        });
        assert_eq!(btree_parse_cell(&shared, &page, 0).unwrap().key, 1);
        assert_eq!(btree_parse_cell(&shared, &page, 1).unwrap().key, 2);

        page.page.with_bytes_mut(|bytes, _| {
            write_u16(bytes, 1, 460).unwrap();
            write_u16(bytes, 5, 450).unwrap();
            bytes[7] = 5;
            write_u16(bytes, 460, 483).unwrap();
            write_u16(bytes, 462, 8).unwrap();
            write_u16(bytes, 483, 0).unwrap();
            write_u16(bytes, 485, 17).unwrap();
        });
        btree_compute_free_space(&shared, &mut page).unwrap();
        shared.flags |= BTS_FAST_SECURE;
        free_space(&shared, &mut page, 470, 10).unwrap();
        assert_eq!(page.free_bytes, Some(478));
        page.page.with_bytes(|bytes, _| {
            assert_eq!(bytes[7], 0);
            assert_eq!(
                (read_u16(bytes, 460).unwrap(), read_u16(bytes, 462).unwrap()),
                (0, 40)
            );
            assert!(bytes[464..500].iter().all(|&byte| byte == 0));
        });
        assert_eq!(
            free_space(&shared, &mut page, 470, 10).unwrap_err().code,
            ResultCode::CORRUPT
        );
        page.page.with_bytes_mut(|bytes, _| {
            fragmented_image(bytes);
            write_u16(bytes, 490, 3).unwrap();
        });
        assert_eq!(
            btree_compute_free_space(&shared, &mut page)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        release_page(&mut shared, Some(page));
    }

    #[test]
    fn pager_rejects_bad_cells_and_reused_pins() {
        if !isolated("pager_rejects_bad_cells_and_reused_pins") {
            return;
        }
        let mut shared = shared(512, 0);
        set_image(&mut shared, 2, |bytes| {
            fragmented_image(bytes);
            write_u16(bytes, 10, 510).unwrap();
        });
        assert_eq!(
            get_and_init_page_checked(&mut shared, 2, 0, true)
                .err()
                .unwrap()
                .code,
            ResultCode::CORRUPT
        );
        let page = btree_page_lookup(&mut shared, 2).unwrap().unwrap();
        assert!(!page.initialized);
        assert_eq!(
            btree_get_unused_page(&mut shared, 2, 0).err().unwrap().code,
            ResultCode::CORRUPT
        );
        release_page_not_null(&mut shared, page);
        let mut page = btree_get_unused_page(&mut shared, 2, 0).unwrap();
        zero_page(&shared, &mut page, 13).unwrap();
        let rollback_pin = shared.pager.reference(&page.page);
        rollback_pin.with_bytes_mut(|bytes, _| bytes[0] = 0);
        page_reinit(&rollback_pin, shared.geometry, true).unwrap();
        assert!(!cached_page_initialized(&shared, &rollback_pin).unwrap());
        assert_eq!(
            btree_parse_cell(&shared, &page, 0).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(
            btree_payload_to_local(&page, 512, 150).unwrap_err().code,
            ResultCode::CORRUPT
        );
        zero_page(&shared, &mut page, 13).unwrap();
        rollback_pin.with_bytes_mut(|bytes, _| {
            fragmented_image(bytes);
            write_u16(bytes, 10, 510).unwrap();
        });
        page_reinit(&rollback_pin, shared.geometry, true).unwrap();
        assert_eq!(
            btree_parse_cell(&shared, &page, 0).unwrap_err().code,
            ResultCode::CORRUPT
        );
        shared.pager.unref_not_null(rollback_pin);
        release_page_not_null(&mut shared, page);
        assert_eq!(
            get_and_init_page(&mut shared, 3, 0).err().unwrap().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn savepoint_playback_refreshes_the_layout_seen_by_a_retained_pin() {
        if !isolated("savepoint_playback_refreshes_the_layout_seen_by_a_retained_pin") {
            return;
        }
        let mut shared = shared_with_flags(512, 0, PAGER_MEMORY);
        set_image(&mut shared, 2, fragmented_image);
        let mut page = get_and_init_page(&mut shared, 2, 0).unwrap();
        shared.pager.open_savepoints(1).unwrap();
        shared.pager.write(&page.page).unwrap();
        page.page
            .with_bytes_mut(|bytes, _| write_leaf(bytes, 10, &[3, 2, 1, 42]));
        btree_init_page(&shared, &mut page, true).unwrap();
        btree_compute_free_space(&shared, &mut page).unwrap();
        assert_eq!(btree_parse_cell(&shared, &page, 0).unwrap().key, 3);
        assert!(btree_parse_cell(&shared, &page, 1).is_err());
        assert_eq!(btree_payload_to_local(&page, 512, 150).unwrap(), 39);

        shared.pager.savepoint(SavepointOp::Rollback, 0).unwrap();
        assert_eq!(btree_payload_to_local(&page, 512, 150).unwrap(), 150);
        let second = btree_parse_cell(&shared, &page, 1).unwrap();
        assert_eq!((second.key, second.payload_size), (2, 6));
        shared.pager.write(&page.page).unwrap();
        defragment_page(&mut shared, &page, -1).unwrap();
        assert_eq!(btree_parse_cell(&shared, &page, 1).unwrap().key, 2);
        btree_compute_free_space(&shared, &mut page).unwrap();
        assert!(page.integer_key_leaf);
        assert_eq!((page.cell_count, page.free_bytes), (2, Some(484)));
        release_page_not_null(&mut shared, page);
    }

    #[test]
    fn freeing_a_divider_preserves_staging_for_the_replayed_image() {
        if !isolated("freeing_a_divider_preserves_staging_for_the_replayed_image") {
            return;
        }
        for refresh_before_staging in [false, true] {
            check_freeing_a_divider_after_playback(refresh_before_staging);
        }
    }

    fn check_freeing_a_divider_after_playback(refresh_before_staging: bool) {
        let mut shared = shared_with_flags(512, 0, PAGER_MEMORY);
        set_image(&mut shared, 2, |bytes| {
            bytes[0] = 5;
            write_u16(bytes, 3, 2).unwrap();
            write_u16(bytes, 5, 502).unwrap();
            put_4byte(&mut bytes[8..], 5).unwrap();
            write_u16(bytes, 12, 502).unwrap();
            write_u16(bytes, 14, 507).unwrap();
            bytes[502..].copy_from_slice(&[0, 0, 0, 3, 1, 0, 0, 0, 4, 3]);
        });
        let mut page = get_and_init_page(&mut shared, 2, 0).unwrap();
        shared.pager.open_savepoints(1).unwrap();
        shared.pager.write(&page.page).unwrap();
        page.page.with_bytes_mut(|bytes, _| bytes[506] = 2);
        page.overflow[0] = Some(OverflowCell {
            before: 1,
            body: vec![0, 0, 0, 6, 4],
        });

        shared.pager.savepoint(SavepointOp::Rollback, 0).unwrap();
        if refresh_before_staging {
            btree_compute_free_space(&shared, &mut page).unwrap();
            assert!(page.overflow[0].is_none());
        }
        assert_eq!(btree_parse_cell(&shared, &page, 0).unwrap().key, 1);
        shared.pager.write(&page.page).unwrap();
        let divider = vec![0, 0, 0, 6, 2];
        page.overflow[0] = Some(OverflowCell {
            before: 1,
            body: divider.clone(),
        });

        free_space(&shared, &mut page, 502, 5).unwrap();
        let staged = page.overflow[0].as_ref().unwrap();
        assert_eq!((staged.before, &staged.body), (1, &divider));
        assert_eq!(page.free_bytes, Some(491));
        page.page
            .with_bytes(|bytes, _| assert_eq!(read_u16(bytes, 5).unwrap(), 507));
        release_page_not_null(&mut shared, page);
    }

    #[test]
    fn bad_page_reports_corruption_after_releasing_data_guards() {
        if !isolated("bad_page_reports_corruption_after_releasing_data_guards") {
            return;
        }
        let mut shared = shared(512, 0);
        set_image(&mut shared, 2, |bytes| bytes[0] = 0x09);
        let mut locks = BtreeLocks::default();
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, false))).unwrap();
        tree.state.transaction = TransactionState::Read;
        let guard = tree.enter(&locks).unwrap();
        let mut cursor = cursor::open_cursor_locked(&tree, &guard, 2, 0, None).unwrap();

        let reported = Arc::new(Mutex::new(Vec::new()));
        let cache = Arc::clone(&tree.shared);
        let data = Arc::clone(&cursor.data);
        let seen = Arc::clone(&reported);
        let previous = SQLITE3_CONFIG
            .write()
            .unwrap()
            .log
            .replace(Arc::new(move |code, msg| {
                assert!(cache.state.try_lock().is_ok(), "B-tree data guard held");
                assert!(data.try_lock().is_ok(), "cursor data guard held");
                seen.lock().unwrap().push((code, msg.to_vec()));
            }));
        let result = btree_moveto(
            &tree,
            &guard,
            &mut cursor,
            &SavedKey::RowId(1),
            false,
            get_and_init_page,
            None,
        );
        SQLITE3_CONFIG.write().unwrap().log = previous;

        assert_eq!(result.unwrap_err().code, ResultCode::CORRUPT);
        let reported = reported.lock().unwrap();
        let reported: Vec<_> = reported
            .iter()
            .map(|(code, message)| (*code, message.as_slice()))
            .collect();
        assert_eq!(
            reported,
            [
                (
                    ResultCode::CORRUPT,
                    &b"database corruption at line 2108 of [504dde79e1]"[..]
                ),
                (
                    ResultCode::CORRUPT,
                    &b"database corruption at line 2268 of [504dde79e1]"[..]
                ),
            ]
        );
        cursor::close_cursor(&tree, &guard, cursor).unwrap();
    }

    #[test]
    fn last_page_requires_admission_for_the_matching_connection() {
        if !isolated("last_page_requires_admission_for_the_matching_connection") {
            return;
        }
        let cache = Arc::new(BtShared::new(shared(512, 0), true));
        let mut writer_locks = BtreeLocks::default();
        let mut reader_locks = BtreeLocks::default();
        let writer = Btree::attach(&mut writer_locks, Arc::clone(&cache)).unwrap();
        let reader = Btree::attach(&mut reader_locks, Arc::clone(&cache)).unwrap();
        let guard = writer.enter(&writer_locks).unwrap();
        cache.state.lock().unwrap().page_count = 2;
        assert_eq!(sqlite3_btree_last_page(&writer, &guard).unwrap(), 2);
        assert_eq!(
            sqlite3_btree_last_page(&reader, &guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        cache.state.lock().unwrap().page_count = 1;
        drop(guard);
        let guard = reader.enter(&reader_locks).unwrap();
        assert_eq!(sqlite3_btree_last_page(&reader, &guard).unwrap(), 1);
    }

    #[test]
    fn invalid_pointer_map_offsets_report_corruption_in_both_paths() {
        if !isolated("invalid_pointer_map_offsets_report_corruption_in_both_paths") {
            return;
        }
        let mut shared = shared(512, 0);
        let map = ptrmap_pageno(&shared, 2);
        set_image(&mut shared, map, |_| {});
        let logs = Arc::new(std::sync::Mutex::new(Vec::new()));
        let capture = Arc::clone(&logs);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, message| {
            capture.lock().unwrap().push((code, message.to_vec()));
        }));

        let read = ptrmap_get(&mut shared, map).unwrap_err();
        let mut write = Ok(());
        ptrmap_put(&mut shared, map, PointerMapKind::Btree, 1, &mut write);
        SQLITE3_CONFIG.write().unwrap().log = None;
        assert_eq!(read.code, ResultCode::CORRUPT);
        assert_eq!(write.unwrap_err(), read);
        let logs = logs.lock().unwrap();
        assert_eq!(logs.len(), 2);
        assert!(logs.iter().all(|(code, message)| {
            *code == ResultCode::CORRUPT && message.starts_with(b"database corruption at line ")
        }));
    }

    #[test]
    fn pointer_map_bytes_and_rollback_content_tracking() {
        if !isolated("pointer_map_bytes_and_rollback_content_tracking") {
            return;
        }
        let mut shared = shared(512, 5);
        set_image(&mut shared, 2, |_| {});
        set_image(&mut shared, 3, |_| {});
        assert_eq!(ptrmap_pageno(&shared, 1), 0);
        assert_eq!(
            ptrmap_get(&mut shared, 3).unwrap_err().code,
            ResultCode::CORRUPT
        );
        let mut status = Err(DbError::new(ResultCode::IOERR, "prior error"));
        ptrmap_put(&mut shared, 3, PointerMapKind::Root, 0, &mut status);
        assert_eq!(status.unwrap_err().code, ResultCode::IOERR);
        assert_eq!(
            ptrmap_get(&mut shared, 3).unwrap_err().code,
            ResultCode::CORRUPT
        );
        status = Ok(());
        ptrmap_put(
            &mut shared,
            3,
            PointerMapKind::Btree,
            0x0102_0304,
            &mut status,
        );
        status.unwrap();
        let page = btree_get_page(&mut shared, 2, 0).unwrap();
        page.page
            .with_bytes(|bytes, _| assert_eq!(&bytes[..5], &[5, 1, 2, 3, 4]));
        release_page_not_null(&mut shared, page);
        assert_eq!(
            ptrmap_get(&mut shared, 3).unwrap(),
            (PointerMapKind::Btree, 0x0102_0304)
        );
        let mut destination = btree_get_page(&mut shared, 3, 0).unwrap();
        zero_page(&shared, &mut destination, 13).unwrap();
        let mut overflowing_cell = [0u8; 512];
        let payload = u64::from(destination.min_local) + u64::from(shared.geometry.usable_size());
        let width = usize::from(put_varint(&mut overflowing_cell, payload).unwrap());
        let info = (destination.parse_cell)(&destination, &overflowing_cell).unwrap();
        assert_eq!(info.payload_offset, width + 1);
        let size = usize::from(info.cell_size);
        overflowing_cell[size - 4..size].copy_from_slice(&4u32.to_be_bytes());
        status = Ok(());
        ptrmap_put_ovfl_ptr(
            &mut shared,
            &destination,
            &overflowing_cell[..size - 1],
            &mut status,
        );
        assert_eq!(status.unwrap_err().code, ResultCode::CORRUPT);
        status = Ok(());
        ptrmap_put_ovfl_ptr(
            &mut shared,
            &destination,
            &overflowing_cell[..size],
            &mut status,
        );
        status.unwrap();
        assert_eq!(
            ptrmap_get(&mut shared, 4).unwrap(),
            (PointerMapKind::FirstOverflow, 3)
        );
        release_page_not_null(&mut shared, destination);
        assert!(!btree_get_has_content(&shared, 4));
        btree_set_has_content(&mut shared, 3).unwrap();
        assert!(btree_get_has_content(&shared, 3));
        assert!(btree_get_has_content(&shared, 4));
        assert!(!btree_get_has_content(&shared, 2));
        btree_clear_has_content(&mut shared);
        assert!(!btree_get_has_content(&shared, 3));
    }

    #[test]
    fn shared_cache_conflict_sets_pending_and_releases_on_downgrade() {
        if !isolated("shared_cache_conflict_sets_pending_and_releases_on_downgrade") {
            return;
        }
        let mut shared = shared(512, 0);
        let reader = BtreeLocks::default().connection_id();
        let writer = BtreeLocks::default().connection_id();
        shared.writer = Some(writer);
        shared.transactions = 2;
        set_shared_cache_table_lock(&mut shared, reader, 2, TableLockKind::Read).unwrap();
        let blocked =
            query_shared_cache_table_lock(&mut shared, true, writer, 2, TableLockKind::Write)
                .unwrap_err();
        assert_eq!(blocked.blocker, reader);
        assert_eq!(DbError::from(blocked).code, ResultCode(262));
        assert_ne!(shared.flags & BTS_PENDING, 0);
        clear_all_shared_cache_table_locks(&mut shared, reader);
        assert_eq!(shared.flags & BTS_PENDING, 0);
        query_shared_cache_table_lock(&mut shared, true, writer, 2, TableLockKind::Write).unwrap();
        set_shared_cache_table_lock(&mut shared, writer, 2, TableLockKind::Write).unwrap();
        set_shared_cache_table_lock(&mut shared, writer, 2, TableLockKind::Read).unwrap();
        assert_eq!(shared.locks[0].kind, TableLockKind::Write);
        shared.flags |= BTS_EXCLUSIVE;
        assert_eq!(
            query_shared_cache_table_lock(&mut shared, true, reader, 1, TableLockKind::Read)
                .unwrap_err()
                .blocker,
            writer
        );
        downgrade_all_shared_cache_table_locks(&mut shared, writer);
        assert_eq!(shared.writer, None);
        assert_eq!(shared.locks[0].kind, TableLockKind::Read);
        query_shared_cache_table_lock(&mut shared, true, reader, 2, TableLockKind::Read).unwrap();
    }

    fn write_leaf(bytes: &mut [u8], flags: u8, cell: &[u8]) {
        bytes[..8].fill(0);
        bytes[0] = flags;
        let top = bytes.len() - cell.len();
        write_u16(bytes, 3, 1).unwrap();
        write_u16(bytes, 5, top).unwrap();
        write_u16(bytes, 8, top).unwrap();
        bytes[top..].copy_from_slice(cell);
    }

    #[test]
    fn cursor_save_restore_repositions_and_preserves_invalidation() {
        if !isolated("cursor_save_restore_repositions_and_preserves_invalidation") {
            return;
        }
        let mut shared = shared(512, 0);
        set_image(&mut shared, 2, |bytes| {
            write_leaf(bytes, 13, &[2, 42, 1, 2])
        });
        let mut locks = BtreeLocks::default();
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, false))).unwrap();
        tree.state.transaction = TransactionState::Write;
        let guard = tree.enter(&locks).unwrap();
        let mut table = cursor::open_cursor_locked(&tree, &guard, 2, 0, None).unwrap();
        assert_eq!(
            btree_moveto(
                &tree,
                &guard,
                &mut table,
                &SavedKey::RowId(42),
                false,
                get_and_init_page,
                None
            )
            .unwrap(),
            Ordering::Equal
        );
        {
            let mut shared = tree.shared.state.lock().unwrap();
            let mut data = table.data.lock().unwrap();
            data.flags |= BTCF_PINNED;
            assert_eq!(
                save_cursor_position(&mut shared, &mut data)
                    .unwrap_err()
                    .code,
                ResultCode(2835)
            );
            assert!(cursor::is_valid(&data));
            data.flags &= !BTCF_PINNED;
            data.flags |= BTCF_VALID_OVFL | BTCF_AT_LAST;
            drop(data);
            save_all_cursors(&mut shared, 2, None).unwrap();
            let data = table.data.lock().unwrap();
            assert!(matches!(data.saved_key, Some(SavedKey::RowId(42))));
            assert!(data.path.pages().is_empty());
            assert_eq!(
                data.flags & (BTCF_VALID_NKEY | BTCF_VALID_OVFL | BTCF_AT_LAST),
                0
            );
        }
        assert!(!sqlite3_btree_cursor_restore(
            &tree,
            &guard,
            &mut table,
            get_and_init_page,
            None,
            None
        )
        .unwrap());
        {
            let mut shared = tree.shared.state.lock().unwrap();
            save_all_cursors(&mut shared, 2, None).unwrap();
            set_image(&mut shared, 2, |bytes| {
                write_leaf(bytes, 13, &[2, 43, 1, 2])
            });
        }
        assert!(sqlite3_btree_cursor_restore(
            &tree,
            &guard,
            &mut table,
            get_and_init_page,
            None,
            None
        )
        .unwrap());
        {
            let shared = tree.shared.state.lock().unwrap();
            let mut data = table.data.lock().unwrap();
            assert!(matches!(
                data.state,
                CursorState::SkipNext(StepDirection::Next)
            ));
            data.flags |= BTCF_INCRBLOB;
            drop(data);
            let mut connection = BtreeState::default();
            invalidate_incrblob_cursors(&shared, &mut connection, 2, 43, false).unwrap();
            assert!(connection.has_incrblob_cursor);
            assert!(matches!(
                table.data.lock().unwrap().state,
                CursorState::Invalid
            ));
        }
        btree_moveto(
            &tree,
            &guard,
            &mut table,
            &SavedKey::RowId(43),
            false,
            get_and_init_page,
            None,
        )
        .unwrap();
        save_all_cursors(&mut tree.shared.state.lock().unwrap(), 2, None).unwrap();
        let fault: FaultHook = Arc::new(|id| {
            assert_eq!(id, 410);
            ResultCode::IOERR
        });
        assert_eq!(
            restore_cursor_position(
                &tree,
                &guard,
                &mut table,
                get_and_init_page,
                None,
                Some(&fault)
            )
            .unwrap_err()
            .code,
            ResultCode::IOERR
        );
        {
            let data = table.data.lock().unwrap();
            assert!(matches!(data.state, CursorState::Invalid));
            assert!(matches!(data.saved_key, Some(SavedKey::RowId(43))));
        }
        cursor::close_cursor(&tree, &guard, table).unwrap();
    }

    #[test]
    fn saved_index_key_uses_record_port_without_holding_data_guards() {
        if !isolated("saved_index_key_uses_record_port_without_holding_data_guards") {
            return;
        }
        let mut shared = shared(512, 0);
        set_image(&mut shared, 2, |bytes| {
            write_leaf(bytes, 10, &[3, 2, 1, 42])
        });
        let mut locks = BtreeLocks::default();
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, false))).unwrap();
        tree.state.transaction = TransactionState::Write;
        let guard = tree.enter(&locks).unwrap();
        let info = KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: vec![KeyField {
                collation: KeyCollation::IntrinsicBinary,
                sort: SortFlags::default(),
            }],
        };
        let mut index =
            cursor::open_cursor_locked(&tree, &guard, 2, 0, Some(Arc::new(info))).unwrap();
        {
            let mut shared = tree.shared.state.lock().unwrap();
            let mut data = index.data.lock().unwrap();
            cursor::first(&mut shared, &mut data, get_and_init_page).unwrap();
            save_cursor_position(&mut shared, &mut data).unwrap();
            assert!(
                matches!(&data.saved_key, Some(SavedKey::Index(bytes)) if bytes == &[2, 1, 42])
            );
        }
        let mut unpack = |_: &KeyInfo, bytes: &[u8], values: &mut Vec<Value>| {
            assert_eq!(bytes, &[2, 1, 42]);
            values.push(Value::Integer(i64::from(bytes[2])));
            Ok(())
        };
        let mut compare = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            assert_eq!(tree.read_view(&guard)?.page_count, 2);
            assert!(matches!(key.fields, [Value::Integer(42)]));
            assert_eq!(bytes, &[2, 1, 42]);
            Ok(Ordering::Equal)
        };
        assert!(!sqlite3_btree_cursor_restore(
            &tree,
            &guard,
            &mut index,
            get_and_init_page,
            Some(IndexRecordOps {
                unpack: &mut unpack,
                compare: &mut compare
            }),
            None,
        )
        .unwrap());
        assert!(index.data.lock().unwrap().saved_key.is_none());
        cursor::close_cursor(&tree, &guard, index).unwrap();
    }
}
