//! B-tree writes, root management, and database consistency checks.

use super::balance::{
    allocate_btree_page, balance, btree_overwrite_content, btree_overwrite_overflow_cell,
    clear_cell_overflow, drop_cell, fill_in_cell_into, free_page, insert_cell, insert_cell_fast,
};
use super::cursor;
use super::page::{
    self, btree_compute_free_space, btree_get_page, btree_init_page, btree_parse_cell,
    btree_payload_to_local, btree_release_all_cursor_pages, corrupt, corrupt_page, find_cell,
    get_2byte_not_zero, get_and_init_page, invalidate_all_overflow_cache,
    invalidate_incrblob_cursors, ptrmap_get, ptrmap_put, query_shared_cache_table_lock,
    release_page_not_null, save_all_cursors, save_cursor_key, set_shared_cache_table_lock,
    with_page_diagnostics, zero_page, AllocationMode, IndexRecordOps,
};
use super::transaction::{with_pager_busy, with_shared_pager_busy};
use super::{
    BtCursor, Btree, BtreePayload, CursorPosition, TransactionRequest, BTREE_APPEND,
    BTREE_AUXDELETE, BTREE_DATA_VERSION, BTREE_INCR_VACUUM, BTREE_INTKEY, BTREE_LARGEST_ROOT_PAGE,
    BTREE_PREFORMAT, BTREE_SAVEPOSITION, BTREE_SINGLE, SQLITE_N_BTREE_META,
};
use crate::btmutex::BtreeGuard;
use crate::btreeint::{
    get_2byte, get_4byte, put_4byte, BtSharedState, CellInfo, CursorData, CursorPage, CursorState,
    MemPage, PageGeometry, PointerMapKind, SavedKey, StepDirection, TableLockKind,
    TransactionState, BTCF_AT_LAST, BTCF_INCRBLOB, BTCF_MULTIPLE, BTCF_VALID_NKEY, BTCF_VALID_OVFL,
    BTCF_WRITE_FLAG, BTCURSOR_MAX_DEPTH, BTS_NO_WAL, BTS_READ_ONLY, PTF_INTKEY, PTF_LEAF,
    PTF_LEAFDATA, PTF_ZERODATA,
};
use crate::pager::{DbPage, JournalMode, Pgno, PAGER_GET_READONLY};
use core::hash::{Hash, HashElemId};
use core::sqliteint::{
    BusyHandler, CheckpointMode, CheckpointOutcome, DbError, DbResult, FileName, InterruptFlag,
    KeyInfo, ResultCode, Schema, UnpackedRecord, Value,
};
use core::util::put_varint;
use core::status::{PagerEvent, PagerStatus};
use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::fmt::{self, Write};
use std::num::{NonZeroI32, NonZeroU32};
use std::sync::Arc;

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn with_tree<T>(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    operation: impl FnOnce(&mut BtSharedState) -> DbResult<T>,
) -> DbResult<T> {
    tree.binding.check(guard)?;
    with_page_diagnostics(|| operation(&mut tree.shared.state.lock().expect("B-tree data lock")))
}

fn check_cursor(tree: &Btree, guard: &BtreeGuard<'_>, cursor: &BtCursor) -> DbResult<()> {
    tree.binding.check(guard)?;
    if tree.id() != cursor.tree_id() || tree.binding.connection != cursor.binding.connection {
        return Err(misuse("cursor belongs to another B-tree handle"));
    }
    Ok(())
}

fn read_bytes<T>(
    shared: &BtSharedState,
    pin: &DbPage,
    read: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    page::with_page_bytes(shared, pin, |bytes| {
        read(
            bytes
                .get(..shared.geometry.usable_size() as usize)
                .ok_or_else(|| corrupt("truncated B-tree page"))?,
        )
    })
}

fn page_one(shared: &BtSharedState) -> DbResult<&DbPage> {
    Ok(&shared
        .page_one
        .as_ref()
        .ok_or_else(|| corrupt_page(1, "database header is not pinned"))?
        .page)
}

fn header_word(shared: &BtSharedState, offset: usize) -> DbResult<u32> {
    read_bytes(shared, page_one(shared)?, |bytes| {
        get_4byte(&bytes[offset..])
    })
}

fn write_header(
    shared: &mut BtSharedState,
    edit: impl FnOnce(&mut [u8]) -> DbResult<()>,
) -> DbResult<()> {
    let pin = &shared
        .page_one
        .as_ref()
        .ok_or_else(|| corrupt_page(1, "database header is not pinned"))?
        .page;
    shared.pager.write(pin)?;
    pin.with_bytes_mut(|bytes, _| edit(bytes))
}

fn require_transaction(tree: &Btree) -> DbResult<()> {
    if tree.state.transaction == TransactionState::None {
        return Err(misuse("B-tree operation requires an open transaction"));
    }
    Ok(())
}

fn require_write(tree: &Btree, shared: &BtSharedState) -> DbResult<()> {
    if shared.flags & BTS_READ_ONLY != 0 {
        return Err(DbError::new(ResultCode::READONLY, "B-tree is read-only"));
    }
    if tree.state.transaction != TransactionState::Write
        || shared.transaction != TransactionState::Write
    {
        return Err(misuse("B-tree operation requires a write transaction"));
    }
    Ok(())
}

fn require_write_cursor(tree: &Btree, shared: &BtSharedState, data: &CursorData) -> DbResult<()> {
    if data.flags & BTCF_WRITE_FLAG == 0 {
        return Err(DbError::new(
            ResultCode::READONLY,
            "B-tree cursor is read-only",
        ));
    }
    require_write(tree, shared)
}

pub fn get_meta(tree: &Btree, guard: &BtreeGuard<'_>, index: usize) -> DbResult<u32> {
    require_transaction(tree)?;
    if index >= SQLITE_N_BTREE_META {
        return Err(misuse("invalid B-tree metadata index"));
    }
    with_tree(tree, guard, |shared| {
        query_shared_cache_table_lock(
            shared,
            tree.binding.sharable,
            tree.binding.connection,
            1,
            TableLockKind::Read,
        )?;
        if index == BTREE_DATA_VERSION {
            Ok(shared
                .pager
                .data_version()
                .wrapping_add(tree.state.data_version_offset))
        } else {
            header_word(shared, 36 + 4 * index)
        }
    })
}

fn update_meta_locked(shared: &mut BtSharedState, index: usize, value: u32) -> DbResult<()> {
    if index == BTREE_INCR_VACUUM && (value > 1 || (value != 0 && !shared.auto_vacuum)) {
        return Err(misuse("invalid incremental vacuum metadata"));
    }
    write_header(shared, |bytes| {
        put_4byte(&mut bytes[36 + 4 * index..], value)
    })?;
    if index == BTREE_INCR_VACUUM {
        shared.incremental_vacuum = value != 0;
    }
    Ok(())
}

pub fn update_meta(tree: &Btree, guard: &BtreeGuard<'_>, index: usize, value: u32) -> DbResult<()> {
    if !(1..SQLITE_N_BTREE_META).contains(&index) {
        return Err(misuse("invalid writable B-tree metadata index"));
    }
    with_tree(tree, guard, |shared| {
        require_write(tree, shared)?;
        update_meta_locked(shared, index, value)
    })
}

fn reserved_page(geometry: PageGeometry, number: Pgno, auto_vacuum: bool) -> bool {
    number == geometry.pending_byte_page() || (auto_vacuum && geometry.is_pointer_map_page(number))
}

fn first_overflow_offset(page: &MemPage, cell: &[u8]) -> DbResult<Option<usize>> {
    let info = (page.parse_cell)(page, cell)?;
    if info.payload_size > u32::from(info.local_size) {
        Ok(Some(usize::from(info.cell_size) - 4))
    } else {
        Ok(None)
    }
}

fn parent_link_offset(
    page: &MemPage,
    bytes: &[u8],
    kind: PointerMapKind,
    from: Pgno,
) -> DbResult<Option<usize>> {
    if kind == PointerMapKind::NextOverflow {
        return Ok((get_4byte(bytes)? == from).then_some(0));
    }
    for index in 0..page.cell_count {
        let cell = find_cell(page, bytes, index)?;
        let offset = match kind {
            PointerMapKind::Btree if !page.leaf => 0,
            PointerMapKind::FirstOverflow => match first_overflow_offset(page, cell)? {
                Some(offset) => offset,
                None => continue,
            },
            _ => break,
        };
        if get_4byte(&cell[offset..])? == from {
            return Ok(Some(bytes.len() - cell.len() + offset));
        }
    }
    if kind == PointerMapKind::Btree && !page.leaf {
        let offset = usize::from(page.header_offset) + 8;
        if get_4byte(&bytes[offset..])? == from {
            return Ok(Some(offset));
        }
    }
    Ok(None)
}

fn retarget_parent_link(
    shared: &mut BtSharedState,
    parent: Pgno,
    kind: PointerMapKind,
    from: Pgno,
    to: Pgno,
) -> DbResult<()> {
    if parent == 0 || parent > shared.page_count || reserved_page(shared.geometry, parent, true) {
        return Err(corrupt_page(parent, "invalid root-slot relocation parent"));
    }
    let mut page = btree_get_page(shared, parent, 0)?;
    let result = (|| {
        shared.pager.write(&page.page)?;
        if kind != PointerMapKind::NextOverflow && !page.initialized {
            btree_init_page(shared, &mut page, false)?;
        }
        let offset = read_bytes(shared, &page.page, |bytes| {
            parent_link_offset(&page, bytes, kind, from)
        })?
        .ok_or_else(|| corrupt_page(parent, "missing link to relocated page"))?;
        page.page
            .with_bytes_mut(|bytes, _| put_4byte(&mut bytes[offset..], to))
    })();
    release_page_not_null(shared, page);
    result
}

fn set_moved_page_child_maps(shared: &mut BtSharedState, page: &MemPage) -> DbResult<()> {
    let number = page.page_number();
    for index in 0..page.cell_count {
        let (child, overflow) = read_bytes(shared, &page.page, |bytes| {
            let cell = find_cell(page, bytes, index)?;
            let child = (!page.leaf).then(|| get_4byte(cell)).transpose()?;
            let overflow = first_overflow_offset(page, cell)?
                .map(|offset| get_4byte(&cell[offset..]))
                .transpose()?;
            Ok((child, overflow))
        })?;
        let mut result = Ok(());
        if let Some(overflow) = overflow {
            ptrmap_put(
                shared,
                overflow,
                PointerMapKind::FirstOverflow,
                number,
                &mut result,
            );
        }
        if let Some(child) = child {
            ptrmap_put(shared, child, PointerMapKind::Btree, number, &mut result);
        }
        result?;
    }
    let mut result = Ok(());
    if !page.leaf {
        let right = child_at(shared, page, page.cell_count)?;
        ptrmap_put(shared, right, PointerMapKind::Btree, number, &mut result);
    }
    result
}

fn move_root_slot_page(
    shared: &mut BtSharedState,
    from: Pgno,
    to: Pgno,
    kind: PointerMapKind,
    parent: Pgno,
) -> DbResult<()> {
    if from < 3 || from > shared.page_count {
        return Err(corrupt_page(from, "invalid root-slot relocation source"));
    }
    let is_btree = match kind {
        PointerMapKind::Root | PointerMapKind::Btree => true,
        PointerMapKind::FirstOverflow | PointerMapKind::NextOverflow => false,
        PointerMapKind::Free => return Err(corrupt_page(from, "cannot relocate a free page")),
    };
    let mut page = btree_get_page(shared, from, 0)?;
    let result = (|| {
        shared.pager.move_page(&page.page, to, false)?;
        if is_btree {
            if !page.initialized {
                btree_init_page(shared, &mut page, false)?;
            }
            set_moved_page_child_maps(shared, &page)?;
        } else {
            let next = read_bytes(shared, &page.page, get_4byte)?;
            if next != 0 {
                let mut result = Ok(());
                ptrmap_put(shared, next, PointerMapKind::NextOverflow, to, &mut result);
                result?;
            }
        }
        let mut result = Ok(());
        if kind != PointerMapKind::Root {
            retarget_parent_link(shared, parent, kind, from, to)?;
            ptrmap_put(shared, to, kind, parent, &mut result);
        }
        result
    })();
    release_page_not_null(shared, page);
    result
}

fn create_root(shared: &mut BtSharedState) -> DbResult<MemPage> {
    if !shared.auto_vacuum {
        return allocate_btree_page(shared, 1, AllocationMode::Any);
    }
    invalidate_all_overflow_cache(shared);
    let largest = header_word(shared, 52)?;
    if largest == 0 || largest > shared.page_count {
        return Err(corrupt_page(largest, "invalid largest B-tree root page"));
    }
    let mut root = largest;
    loop {
        root = root
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "no room for a B-tree root"))?;
        if !reserved_page(shared.geometry, root, true) {
            break;
        }
    }
    let allocated = allocate_btree_page(shared, root, AllocationMode::Exact)?;
    let destination = allocated.page_number();
    let page = if destination == root {
        allocated
    } else {
        release_page_not_null(shared, allocated);
        save_all_cursors(shared, 0, None)?;
        let (kind, parent) = ptrmap_get(shared, root)?;
        if matches!(kind, PointerMapKind::Root | PointerMapKind::Free) {
            return Err(corrupt_page(root, "invalid root relocation source"));
        }
        move_root_slot_page(shared, root, destination, kind, parent)?;
        let page = btree_get_page(shared, root, 0)?;
        if let Err(error) = shared.pager.write(&page.page) {
            release_page_not_null(shared, page);
            return Err(error);
        }
        page
    };
    let mut result = Ok(());
    ptrmap_put(shared, root, PointerMapKind::Root, 0, &mut result);
    match result.and_then(|()| update_meta_locked(shared, BTREE_LARGEST_ROOT_PAGE, root)) {
        Ok(()) => Ok(page),
        Err(error) => {
            release_page_not_null(shared, page);
            Err(error)
        }
    }
}

pub fn create_table(tree: &Btree, guard: &BtreeGuard<'_>, flags: u8) -> DbResult<Pgno> {
    with_tree(tree, guard, |shared| {
        require_write(tree, shared)?;
        let mut root = create_root(shared)?;
        let number = root.page_number();
        let kind = if flags & BTREE_INTKEY != 0 {
            PTF_INTKEY | PTF_LEAFDATA
        } else {
            PTF_ZERODATA
        };
        let result = zero_page(shared, &mut root, kind | PTF_LEAF);
        release_page_not_null(shared, root);
        result.map(|()| number)
    })
}

fn cell_snapshot(
    shared: &BtSharedState,
    page: &MemPage,
    index: u16,
    output: &mut Vec<u8>,
) -> DbResult<CellInfo> {
    read_bytes(shared, &page.page, |bytes| {
        let cell = find_cell(page, bytes, index)?;
        let info = (page.parse_cell)(page, cell)?;
        output.clear();
        output.try_reserve(usize::from(info.cell_size))?;
        output.extend_from_slice(&cell[..usize::from(info.cell_size)]);
        Ok(info)
    })
}

fn clear_database_page(
    shared: &mut BtSharedState,
    number: Pgno,
    depth: usize,
    mut count: Option<&mut i64>,
) -> DbResult<()> {
    if number == 0 || number > shared.page_count || depth > BTCURSOR_MAX_DEPTH {
        return Err(corrupt_page(
            number,
            "invalid page or depth while clearing B-tree",
        ));
    }
    let mut page = get_and_init_page(shared, number, 0)?;
    let result = (|| {
        if shared.open_flags & BTREE_SINGLE == 0
            && shared.pager.page_refcount(&page.page) != 1 + u64::from(number == 1)
        {
            return Err(corrupt_page(number, "B-tree page is already pinned"));
        }
        let mut cell = Vec::new();
        for index in 0..page.cell_count {
            let info = cell_snapshot(shared, &page, index, &mut cell)?;
            if !page.leaf {
                clear_database_page(shared, get_4byte(&cell)?, depth + 1, count.as_deref_mut())?;
            }
            if info.payload_size != u32::from(info.local_size) {
                clear_cell_overflow(shared, &cell, &info)?;
            }
        }
        let hdr = usize::from(page.header_offset);
        if !page.leaf {
            let right = read_bytes(shared, &page.page, |bytes| get_4byte(&bytes[hdr + 8..]))?;
            clear_database_page(shared, right, depth + 1, count.as_deref_mut())?;
        }
        if let Some(count) = count.filter(|_| page.leaf || !page.integer_key) {
            *count = count
                .checked_add(i64::from(page.cell_count))
                .ok_or_else(|| corrupt_page(number, "B-tree row count overflow"))?;
        }
        if depth != 0 {
            free_page(shared, &mut page)
        } else {
            let flags = read_bytes(shared, &page.page, |bytes| Ok(bytes[hdr] | PTF_LEAF))?;
            shared.pager.write(&page.page)?;
            zero_page(shared, &mut page, flags)
        }
    })();
    release_page_not_null(shared, page);
    result
}

pub fn clear_table(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    root: Pgno,
    count: Option<&mut i64>,
) -> DbResult<()> {
    tree.binding.check(guard)?;
    with_page_diagnostics(|| {
        let mut shared = tree.shared.state.lock().expect("B-tree data lock");
        require_write(tree, &shared)?;
        save_all_cursors(&mut shared, root, None)?;
        if tree.state.has_incrblob_cursor {
            invalidate_incrblob_cursors(&shared, &mut tree.state, root, 0, true)?;
        }
        clear_database_page(&mut shared, root, 0, count)
    })
}

pub fn clear_table_of_cursor(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    cursor: &BtCursor,
) -> DbResult<()> {
    check_cursor(tree, guard, cursor)?;
    clear_table(tree, guard, cursor.root_page(guard)?, None)
}

fn free_root(shared: &mut BtSharedState, root: Pgno, relocated: bool) -> DbResult<()> {
    let mut page = btree_get_page(shared, root, 0)?;
    let result = (|| {
        if relocated {
            shared.pager.write(&page.page)?;
        }
        free_page(shared, &mut page)
    })();
    release_page_not_null(shared, page);
    result
}

pub fn drop_table(tree: &mut Btree, guard: &BtreeGuard<'_>, root: Pgno) -> DbResult<Option<Pgno>> {
    if root < 2 {
        return Err(corrupt_page(root, "cannot drop this B-tree root"));
    }
    clear_table(tree, guard, root, None)?;
    with_tree(tree, guard, |shared| {
        if !shared.auto_vacuum {
            free_root(shared, root, false)?;
            return Ok(None);
        }
        let largest = header_word(shared, 52)?;
        if largest < root
            || largest > shared.page_count
            || reserved_page(shared.geometry, largest, true)
        {
            return Err(corrupt_page(largest, "invalid largest B-tree root page"));
        }
        let moved = if largest == root {
            None
        } else {
            // Drop's caller checks for other active statements. Release stale
            // or saved cursor pins before the largest root changes page number.
            save_all_cursors(shared, largest, None)?;
            move_root_slot_page(shared, largest, root, PointerMapKind::Root, 0)?;
            Some(largest)
        };
        free_root(shared, largest, moved.is_some())?;
        let mut new_max = largest - 1;
        while reserved_page(shared.geometry, new_max, true) {
            new_max -= 1;
        }
        update_meta_locked(shared, BTREE_LARGEST_ROOT_PAGE, new_max)?;
        Ok(moved)
    })
}

pub fn transaction_state(tree: Option<&Btree>) -> TransactionState {
    tree.map_or(TransactionState::None, |tree| tree.state.transaction)
}

pub fn is_in_backup(tree: &Btree) -> bool {
    tree.state.backups != 0
}

/// A point-in-time view with no access to the pager or its files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PagerDiagnostics {
    /// The B-tree's cached page count, initially zero. It may be stale when the
    /// shared B-tree has no active transaction.
    pub page_count: Pgno,
    pub journal_mode: JournalMode,
    pub data_version: u32,
    pub memory_used: i32,
    pub is_readonly: bool,
    pub is_memdb: bool,
}

pub fn pager_diagnostics(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<PagerDiagnostics> {
    with_tree(tree, guard, |shared| {
        let pager = &shared.pager;
        Ok(PagerDiagnostics {
            page_count: shared.page_count,
            journal_mode: pager.journal_mode(),
            data_version: pager.data_version(),
            memory_used: pager.memory_used(),
            is_readonly: pager.is_readonly(),
            is_memdb: pager.is_memdb(),
        })
    })
}

struct BtreePagerStatus<'a> {
    pager: &'a mut dyn crate::pager::Pager,
    connections: NonZeroI32,
    page_size: u32,
}

impl PagerStatus for BtreePagerStatus<'_> {
    fn memory_used(&self) -> i32 {
        self.pager.memory_used()
    }

    fn connection_count(&self) -> NonZeroI32 {
        self.connections
    }

    fn page_size(&self) -> u32 {
        self.page_size
    }

    fn cache_stat(&mut self, event: PagerEvent, reset: bool) -> u32 {
        self.pager.cache_stat(event, reset)
    }
}

pub fn with_pager_status(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    visit: impl FnOnce(&mut dyn PagerStatus),
) -> DbResult<()> {
    with_tree(tree, guard, |shared| {
        visit(&mut BtreePagerStatus {
            pager: shared.pager.as_mut(),
            connections: NonZeroI32::new(i32::try_from(connection_count(tree)).unwrap_or(i32::MAX))
                .expect("an attached B-tree has a connection"),
            page_size: shared.geometry.page_size().get(),
        });
        Ok(())
    })
}

fn owned_name(name: &FileName) -> FileName {
    FileName {
        path: name.path.clone(),
        parameters: name.parameters.clone(),
    }
}

pub fn filename(tree: &Btree) -> Option<FileName> {
    tree.shared.filenames.as_deref()?.database().map(owned_name)
}

pub fn journal_name(tree: &Btree) -> Option<FileName> {
    tree.shared.filenames.as_deref()?.journal().map(owned_name)
}

pub fn checkpoint(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    mode: CheckpointMode,
    interrupt: &InterruptFlag,
) -> DbResult<CheckpointOutcome> {
    checkpoint_inner(tree, guard, mode, interrupt, None)
}

/// Checkpoint with the connection's busy handler in Full, Restart or Truncate
/// mode. Passive and Noop never invoke it, and checkpoint-lock contention
/// is reported without retrying.
pub fn checkpoint_with_busy(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    mode: CheckpointMode,
    interrupt: &InterruptFlag,
    busy: &mut BusyHandler,
) -> DbResult<CheckpointOutcome> {
    let busy = (!matches!(mode, CheckpointMode::Passive | CheckpointMode::Noop)).then_some(busy);
    checkpoint_inner(tree, guard, mode, interrupt, busy)
}

fn checkpoint_inner(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    mode: CheckpointMode,
    interrupt: &InterruptFlag,
    busy: Option<&mut BusyHandler>,
) -> DbResult<CheckpointOutcome> {
    with_pager_busy(tree, guard, busy, |shared| {
        if shared.transaction != TransactionState::None {
            return Err(DbError::new(
                ResultCode::LOCKED,
                "B-tree transaction blocks checkpoint",
            ));
        }
        shared.pager.checkpoint(mode, interrupt)
    })
}

/// The closure may edit the borrowed schema but must not reenter storage.
pub fn with_schema<T>(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    access: impl FnOnce(&mut Schema) -> T,
) -> DbResult<T> {
    with_tree(tree, guard, |shared| {
        Ok(access(shared.schema.get_or_insert_with(Schema::default)))
    })
}

/// Inspect the shared schema without allocating one.
pub fn with_existing_schema<T>(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    inspect: impl FnOnce(Option<&Schema>) -> T,
) -> DbResult<T> {
    with_tree(tree, guard, |shared| Ok(inspect(shared.schema.as_ref())))
}

/// An owned point-in-time view of the B-tree's schema and cache mode.
#[derive(Debug)]
pub struct SchemaSnapshot {
    pub schema: Schema,
    pub shared_cache: bool,
}

/// Copy the current schema, or return `None` if it has not been allocated.
/// The data lock is released before returning; the caller retains `guard`.
pub fn schema_snapshot(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<Option<SchemaSnapshot>> {
    tree.binding.check(guard)?;
    let state = tree.shared.state.lock()?;
    let Some(schema) = state.schema.as_ref() else {
        return Ok(None);
    };
    let mut snapshot = Schema {
        cookie: schema.cookie,
        generation: schema.generation,
        tables: Hash::default(),
        indexes: Hash::default(),
        triggers: Hash::default(),
        foreign_keys: Hash::default(),
        sequence_table: schema.sequence_table,
        file_format: schema.file_format,
        encoding: schema.encoding,
        flags: schema.flags,
        cache_size: schema.cache_size,
    };
    let tables = copy_schema_entries(&schema.tables, |id| Ok(*id))?;
    let indexes = copy_schema_entries(&schema.indexes, |id| Ok(*id))?;
    let triggers = copy_schema_entries(&schema.triggers, |id| Ok(*id))?;
    let foreign_keys = copy_schema_entries(&schema.foreign_keys, |ids| copy_schema_slice(ids))?;
    // Hash insertion can invoke allocator callbacks. Only native copies run under the lock.
    drop(state);

    snapshot.tables = rebuild_schema_hash(tables)?;
    snapshot.indexes = rebuild_schema_hash(indexes)?;
    snapshot.triggers = rebuild_schema_hash(triggers)?;
    snapshot.foreign_keys = rebuild_schema_hash(foreign_keys)?;
    Ok(Some(SchemaSnapshot {
        schema: snapshot,
        shared_cache: is_sharable(tree),
    }))
}

type SchemaEntries<T> = Vec<(Box<[u8]>, T)>;

fn copy_schema_slice<T: Copy>(values: &[T]) -> DbResult<Vec<T>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(values.len())?;
    copy.extend_from_slice(values);
    Ok(copy)
}

fn copy_schema_entries<T>(
    source: &Hash<T>,
    copy_data: impl Fn(&T) -> DbResult<T>,
) -> DbResult<SchemaEntries<T>> {
    let mut entries = Vec::new();
    entries.try_reserve_exact(source.count())?;
    for entry in source.iter() {
        entries.push((
            copy_schema_slice(&entry.key)?.into_boxed_slice(),
            copy_data(entry.data())?,
        ));
    }
    Ok(entries)
}

fn rebuild_schema_hash<T>(entries: SchemaEntries<T>) -> DbResult<Hash<T>> {
    let mut hash = Hash::default();
    for (key, data) in entries {
        hash.insert(key, Some(data)).map_err(|(error, _)| error)?;
    }
    let len = hash.count();
    if len == 0 {
        return Ok(hash);
    }

    // Fresh slots were appended in source iteration order, but insertion and
    // rehashing changed the links. Restore the order observed by catalog readers.
    hash.first = Some(HashElemId(0));
    hash.buckets.fill(Default::default());
    let mut contiguous_buckets = !hash.buckets.is_empty();
    for (i, slot) in hash.slots.iter_mut().enumerate() {
        let entry = slot.as_mut().expect("new schema hash has no vacant slots");
        entry.prev = i.checked_sub(1).map(HashElemId);
        entry.next = (i + 1 < len).then_some(HashElemId(i + 1));
        if contiguous_buckets {
            let bucket = entry.hash as usize % hash.buckets.len();
            let bucket = &mut hash.buckets[bucket];
            let first = bucket.chain.get_or_insert(HashElemId(i));
            contiguous_buckets = first.0 + bucket.count == i;
            bucket.count += 1;
        }
    }
    if !contiguous_buckets {
        // The source may have had a different bucket count. Linear lookup
        // keeps the original iteration order when the new chains are not contiguous.
        hash.buckets.clear();
    }
    Ok(hash)
}

pub fn schema_locked(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<()> {
    with_tree(tree, guard, |shared| {
        query_shared_cache_table_lock(
            shared,
            tree.binding.sharable,
            tree.binding.connection,
            1,
            TableLockKind::Read,
        )?;
        Ok(())
    })
}

pub fn lock_table(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    root: Pgno,
    kind: TableLockKind,
) -> DbResult<()> {
    require_transaction(tree)?;
    with_tree(tree, guard, |shared| {
        if tree.binding.sharable {
            query_shared_cache_table_lock(shared, true, tree.binding.connection, root, kind)?;
            set_shared_cache_table_lock(shared, tree.binding.connection, root, kind)?;
        }
        Ok(())
    })
}

pub fn set_version(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    version: u8,
    mut begin: impl FnMut(&mut Btree, TransactionRequest) -> DbResult<()>,
) -> DbResult<()> {
    if !matches!(version, 1 | 2) {
        return Err(misuse("invalid B-tree file format version"));
    }
    with_tree(tree, guard, |shared| {
        shared.flags &= !BTS_NO_WAL;
        if version == 1 {
            shared.flags |= BTS_NO_WAL;
        }
        Ok(())
    })?;
    let result = (|| {
        begin(tree, TransactionRequest::Read)?;
        if with_tree(tree, guard, |shared| {
            read_bytes(shared, page_one(shared)?, |bytes| {
                Ok(bytes[18..20] != [version; 2])
            })
        })? {
            begin(tree, TransactionRequest::Exclusive)?;
            with_tree(tree, guard, |shared| {
                require_write(tree, shared)?;
                write_header(shared, |bytes| {
                    bytes[18..20].fill(version);
                    Ok(())
                })
            })?;
        }
        Ok(())
    })();
    with_tree(tree, guard, |shared| {
        shared.flags &= !BTS_NO_WAL;
        Ok(())
    })?;
    result
}

pub fn has_hint(cursor: &BtCursor, mask: u8) -> bool {
    cursor.data.lock().expect("B-tree cursor lock").hints & mask != 0
}

pub fn is_readonly(tree: &Btree) -> bool {
    tree.shared.is_read_only()
}

pub const fn header_size() -> usize {
    std::mem::size_of::<MemPage>().next_multiple_of(8)
}

pub fn clear_cache(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<()> {
    with_tree(tree, guard, |shared| {
        if shared.transaction == TransactionState::None {
            shared.pager.clear_cache()?;
        }
        Ok(())
    })
}

pub fn is_sharable(tree: &Btree) -> bool {
    tree.binding.sharable
}

pub fn connection_count(tree: &Btree) -> usize {
    if tree.binding.sharable {
        // The cache owns the gate; each attached connection owns one clone.
        Arc::strong_count(&tree.shared.gate) - 1
    } else {
        1
    }
}

fn current(data: &CursorData) -> DbResult<&CursorPage> {
    data.path
        .pages()
        .last()
        .ok_or_else(|| corrupt("cursor has no B-tree page"))
}

fn current_mut(data: &mut CursorData) -> DbResult<&mut CursorPage> {
    data.path
        .pages_mut()
        .last_mut()
        .ok_or_else(|| corrupt("cursor has no B-tree page"))
}

fn invalidate_cell(data: &mut CursorData) {
    data.cell = None;
    data.flags &= !(BTCF_VALID_NKEY | BTCF_VALID_OVFL);
}

fn reset_cursor(shared: &mut BtSharedState, data: &mut CursorData) -> DbResult<CursorPosition> {
    if let CursorState::Fault(error) = &data.state {
        return Err(error.clone());
    }
    data.state = CursorState::Invalid;
    data.saved_key = None;
    Ok(if cursor::is_empty(shared, data, get_and_init_page)? {
        CursorPosition::End
    } else {
        CursorPosition::Row
    })
}

fn btree_overwrite_cell(
    shared: &mut BtSharedState,
    data: &mut CursorData,
    bytes: &[u8],
    zero_tail: usize,
    info: CellInfo,
) -> DbResult<()> {
    let page = &current(data)?.page;
    let usable = shared.geometry.usable_size() as usize;
    let local = info.local_payload_range()?;
    if local.start < usize::from(page.cell_offset) || local.end > usable {
        return Err(corrupt_page(
            page.page_number(),
            "invalid local overwrite range",
        ));
    }
    if local.len() == info.payload_size as usize {
        btree_overwrite_content(shared, page, local, bytes, 0)
    } else {
        if local.end + 4 > usable {
            return Err(corrupt_page(
                page.page_number(),
                "truncated overwrite overflow link",
            ));
        }
        btree_overwrite_overflow_cell(
            shared,
            data,
            &BtreePayload::Table {
                rowid: info.key,
                data: bytes,
                zero_tail,
            },
        )
    }
}

fn seek_index_key(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    encoded: &[u8],
    unpacked: &[Value],
    ops: Option<IndexRecordOps<'_>>,
    busy: Option<&mut BusyHandler>,
) -> DbResult<Ordering> {
    let ops = ops.ok_or_else(|| misuse("index insert requires record operations"))?;
    let info = cursor
        .data
        .lock()
        .expect("B-tree cursor lock")
        .key_info
        .clone()
        .ok_or_else(|| corrupt("missing index key information"))?;
    let KeyInfo::Index {
        fields, key_fields, ..
    } = info.as_ref()
    else {
        return Err(corrupt("invalid index key information"));
    };
    let mut values = Vec::new();
    let values = if unpacked.is_empty() {
        let capacity = usize::from(*key_fields) + 1;
        values.try_reserve_exact(capacity)?;
        (ops.unpack)(&info, encoded, &mut values)?;
        values.truncate(capacity);
        &values
    } else {
        unpacked
    };
    if values.is_empty() || values.len() > fields.len() {
        return Err(corrupt("invalid index key field count"));
    }
    let mut key = UnpackedRecord {
        info: &info,
        fields: values,
        cached_prefix: None,
        default_order: Ordering::Equal,
        less: Ordering::Less,
        greater: Ordering::Greater,
        error: None,
        equality_seen: false,
    };
    cursor::seek_index_with_busy(
        tree,
        guard,
        cursor,
        &mut key,
        get_and_init_page,
        ops.compare,
        busy,
    )
}

fn saved_insert_key(payload: &BtreePayload<'_>) -> DbResult<SavedKey> {
    match *payload {
        BtreePayload::Table { rowid, .. } => Ok(SavedKey::RowId(rowid)),
        BtreePayload::Index { encoded_key, .. } => {
            let mut bytes = Vec::new();
            bytes.try_reserve_exact(encoded_key.len())?;
            bytes.extend_from_slice(encoded_key);
            Ok(SavedKey::Index(bytes))
        }
    }
}

fn insert_positioned(
    shared: &mut BtSharedState,
    handle: &BtCursor,
    data: &mut CursorData,
    payload: &BtreePayload<'_>,
    flags: u8,
    order: Ordering,
    overwrite_table: bool,
) -> DbResult<()> {
    let preformatted = flags & BTREE_PREFORMAT != 0;
    let replace = order == Ordering::Equal;
    let mut old = Vec::new();
    let old_info = if replace && cursor::is_valid(data) {
        let at = current(data)?;
        let info = btree_parse_cell(shared, &at.page, at.index)?;
        if !preformatted && (overwrite_table || !data.integer_key) {
            let (bytes, zero_tail) = match *payload {
                BtreePayload::Table {
                    data, zero_tail, ..
                } => (data, zero_tail),
                BtreePayload::Index { encoded_key, .. } => (encoded_key, 0),
            };
            if bytes.len().checked_add(zero_tail) == Some(info.payload_size as usize) {
                return btree_overwrite_cell(shared, data, bytes, zero_tail, info);
            }
        }
        if !at.page.leaf || info.payload_size != u32::from(info.local_size) {
            cell_snapshot(shared, &at.page, at.index, &mut old)?;
        }
        Some(info)
    } else if replace {
        return Err(corrupt_page(
            data.root,
            "insert lost its replacement position",
        ));
    } else {
        None
    };

    let at = current_mut(data)?;
    if !at.page.leaf && (!replace || at.page.integer_key || preformatted) {
        return Err(corrupt_page(
            at.page.page_number(),
            "invalid interior insert position",
        ));
    }
    if at.page.free_bytes.is_none() {
        btree_compute_free_space(shared, &mut at.page)?;
    }
    // A transfer can leave a preformatted cell waiting for another cursor.
    let reuse_scratch = preformatted || shared.preformat_size.is_none();
    let mut scratch = if reuse_scratch {
        std::mem::take(&mut shared.temp_space)
    } else {
        Vec::new()
    };
    let result = (|| {
        let cell = if preformatted {
            let size = shared
                .preformat_size
                .take()
                .map(usize::from)
                .ok_or_else(|| misuse("no preformatted B-tree row to insert"))?;
            scratch
                .get_mut(..size.max(4))
                .ok_or_else(|| corrupt("invalid preformatted cell size"))?
        } else {
            fill_in_cell_into(shared, &at.page, payload, &mut scratch)?;
            &mut scratch[..]
        };
        let size = (at.page.cell_size)(&at.page, cell)?;
        if usize::from(size) != cell.len() {
            return Err(corrupt_page(
                at.page.page_number(),
                "mis-sized B-tree insert cell",
            ));
        }
        if preformatted && shared.auto_vacuum {
            let info = (at.page.parse_cell)(&at.page, cell)?;
            if info.payload_size != u32::from(info.local_size) {
                let mut result = Ok(());
                ptrmap_put(
                    shared,
                    get_4byte(&cell[cell.len() - 4..])?,
                    PointerMapKind::FirstOverflow,
                    at.page.page_number(),
                    &mut result,
                );
                result?;
            }
        }
        if let Some(info) = old_info {
            shared.pager.write(&at.page.page)?;
            if !at.page.leaf {
                cell[..4].copy_from_slice(&old[..4]);
            }
            if info.payload_size != u32::from(info.local_size) {
                clear_cell_overflow(shared, &old, &info)?;
            }
            if info.cell_size == size
                && info.payload_size == u32::from(info.local_size)
                && (!shared.auto_vacuum || size < at.page.min_local)
            {
                let offset = read_bytes(shared, &at.page.page, |bytes| {
                    Ok(bytes.len() - find_cell(&at.page, bytes, at.index)?.len())
                })?;
                if offset < usize::from(at.page.header_offset) + 10 {
                    return Err(corrupt_page(
                        at.page.page_number(),
                        "replacement overlaps page header",
                    ));
                }
                at.page.page.with_bytes_mut(|bytes, _| {
                    bytes[offset..offset + cell.len()].copy_from_slice(cell);
                });
                return Ok(());
            }
            drop_cell(shared, &mut at.page, at.index, info.cell_size)?;
        } else if order == Ordering::Less && at.page.cell_count != 0 {
            at.index += 1;
        }
        insert_cell_fast(shared, &mut at.page, at.index, cell)
    })();
    if reuse_scratch {
        shared.temp_space = scratch;
    }
    invalidate_cell(data);
    result?;

    if current(data)?.page.overflow[0].is_some() {
        let result = balance(shared, data, Some(handle));
        data.state = CursorState::Invalid;
        data.flags &= !BTCF_AT_LAST;
        for at in data.path.pages_mut() {
            at.page.overflow.fill_with(|| None);
        }
        result?;
        if flags & BTREE_SAVEPOSITION != 0 {
            let key = saved_insert_key(payload)?;
            btree_release_all_cursor_pages(shared, data);
            data.saved_key = Some(key);
            data.state = CursorState::RequireSeek { skip: None };
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub struct InsertHint {
    pub flags: u8,
    /// Equal requests a seek unless SAVEPOSITION supplies an existing match.
    pub seek: Ordering,
}

pub fn insert(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    handle: &mut BtCursor,
    payload: &BtreePayload<'_>,
    hint: InsertHint,
    index_ops: Option<IndexRecordOps<'_>>,
) -> DbResult<()> {
    insert_with_busy(tree, guard, handle, payload, hint, index_ops, None)
}

pub fn insert_with_busy(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    handle: &mut BtCursor,
    payload: &BtreePayload<'_>,
    hint: InsertHint,
    index_ops: Option<IndexRecordOps<'_>>,
    mut busy: Option<&mut BusyHandler>,
) -> DbResult<()> {
    let InsertHint {
        flags,
        seek: mut order,
    } = hint;
    check_cursor(tree, guard, handle)?;
    if flags & !(BTREE_SAVEPOSITION | BTREE_APPEND | BTREE_PREFORMAT) != 0 {
        return Err(misuse("invalid B-tree insert flags"));
    }
    with_page_diagnostics(|| {
        let (root, multiple) = {
            let shared = tree.shared.state.lock()?;
            let data = handle.data.lock().expect("B-tree cursor lock");
            require_write_cursor(tree, &shared, &data)?;
            if data.key_info.is_none() != matches!(payload, BtreePayload::Table { .. }) {
                return Err(misuse("payload does not match B-tree cursor type"));
            }
            (data.root, data.flags & BTCF_MULTIPLE != 0)
        };
        if multiple {
            with_pager_busy(tree, guard, busy.as_deref_mut(), |shared| {
                save_all_cursors(shared, root, Some(&handle.data))
            })?;
        }
        let (search_index, overwrite_table) = {
            let shared = tree.shared.state.lock()?;
            if let BtreePayload::Table { rowid, .. } = *payload {
                if tree.state.has_incrblob_cursor {
                    invalidate_incrblob_cursors(&shared, &mut tree.state, root, rowid, false)?;
                }
            }
            let mut data = handle.data.lock().expect("B-tree cursor lock");
            if let CursorState::Fault(error) = &data.state {
                return Err(error.clone());
            }
            let reposition = matches!(data.state, CursorState::RequireSeek { .. });
            if reposition {
                drop(data);
                drop(shared);
                with_pager_busy(tree, guard, busy.as_deref_mut(), |shared| {
                    let mut data = handle.data.lock().expect("B-tree cursor lock");
                    reset_cursor(shared, &mut data).map(drop)
                })?;
                data = handle.data.lock().expect("B-tree cursor lock");
                order = Ordering::Equal;
            }
            match *payload {
                BtreePayload::Table { rowid, .. } => {
                    if cursor::is_valid(&data) && data.cell.is_some_and(|info| info.key == rowid) {
                        order = Ordering::Equal;
                        (false, true)
                    } else {
                        (false, false)
                    }
                }
                BtreePayload::Index { .. } => (
                    order == Ordering::Equal && (flags & BTREE_SAVEPOSITION == 0 || reposition),
                    false,
                ),
            }
        };
        if search_index {
            if flags & BTREE_PREFORMAT != 0 {
                return Err(misuse("preformatted index insert requires a prior seek"));
            }
            let BtreePayload::Index {
                encoded_key,
                unpacked_key,
            } = *payload
            else {
                return Err(misuse("expected an index key"));
            };
            order = seek_index_key(
                tree, guard, handle, encoded_key, unpacked_key, index_ops, busy.as_deref_mut(),
            )?;
        }
        with_pager_busy(tree, guard, busy, |shared| {
            let mut data = handle.data.lock().expect("B-tree cursor lock");
            require_write_cursor(tree, shared, &data)?;
            if let BtreePayload::Table { rowid, .. } = *payload {
                if !overwrite_table && order == Ordering::Equal {
                    order = cursor::seek_table(
                        shared,
                        &mut data,
                        rowid,
                        flags & BTREE_APPEND != 0,
                        get_and_init_page,
                    )?;
                }
            }
            if !matches!(data.state, CursorState::Valid | CursorState::Invalid)
                || (matches!(data.state, CursorState::Invalid)
                    && current(&data)?.page.cell_count != 0)
            {
                return Err(corrupt_page(data.root, "invalid insertion cursor position"));
            }
            insert_positioned(
                shared,
                handle,
                &mut data,
                payload,
                flags,
                order,
                overwrite_table,
            )
        })
    })
}

fn no_restore(_: &mut BtSharedState, _: &mut CursorData) -> DbResult<()> {
    Err(corrupt("unexpected saved cursor position"))
}

enum DeletePosition {
    Reset,
    Save(SavedKey),
    Adjacent,
}

pub fn delete(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    handle: &mut BtCursor,
    flags: u8,
    index_ops: Option<IndexRecordOps<'_>>,
) -> DbResult<()> {
    delete_with_busy(tree, guard, handle, flags, index_ops, None)
}

pub fn delete_with_busy(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    handle: &mut BtCursor,
    flags: u8,
    index_ops: Option<IndexRecordOps<'_>>,
    mut busy: Option<&mut BusyHandler>,
) -> DbResult<()> {
    check_cursor(tree, guard, handle)?;
    if flags & !(BTREE_SAVEPOSITION | BTREE_AUXDELETE) != 0 {
        return Err(misuse("invalid B-tree delete flags"));
    }
    with_page_diagnostics(|| {
        let restore = {
            let shared = tree.shared.state.lock().expect("B-tree data lock");
            let data = handle.data.lock().expect("B-tree cursor lock");
            require_write_cursor(tree, &shared, &data)?;
            match &data.state {
                CursorState::Valid => false,
                CursorState::RequireSeek { .. } => true,
                CursorState::Fault(error) => return Err(error.clone()),
                _ => return Err(corrupt_page(data.root, "delete cursor is not positioned")),
            }
        };
        if restore {
            page::restore_cursor_position_with_busy(
                tree,
                guard,
                handle,
                get_and_init_page,
                index_ops,
                busy.as_deref_mut(),
            )?;
            if !cursor::is_valid(&handle.data.lock().expect("B-tree cursor lock")) {
                // The saved key was deleted by another cursor.
                return Ok(());
            }
        }

        with_shared_pager_busy(&tree.shared, busy, |shared| {
            let mut old = Vec::new();
            let (root, multiple, rowid, depth, index, info, position) = {
                let mut data = handle.data.lock().expect("B-tree cursor lock");
                let depth = data
                    .path
                    .pages()
                    .len()
                    .checked_sub(1)
                    .ok_or_else(|| corrupt("delete cursor has no page"))?;
                let at = current_mut(&mut data)?;
                if at.page.free_bytes.is_none() {
                    btree_compute_free_space(shared, &mut at.page)?;
                }
                let info = cell_snapshot(shared, &at.page, at.index, &mut old)?;
                let index = at.index;
                let leaf = at.page.leaf;
                let rowid = at.page.integer_key.then_some(info.key);
                let position = if flags & BTREE_SAVEPOSITION == 0 {
                    DeletePosition::Reset
                } else if !leaf
                    || at.page.cell_count == 1
                    || u32::from(at.page.free_bytes.expect("measured free bytes"))
                        + u32::from(info.cell_size)
                        + 2
                        > shared.geometry.usable_size() * 2 / 3
                {
                    DeletePosition::Save(save_cursor_key(shared, &mut data)?)
                } else {
                    DeletePosition::Adjacent
                };
                if !leaf
                    && cursor::previous(shared, &mut data, 0, get_and_init_page, no_restore)?
                        == CursorPosition::End
                {
                    return Err(corrupt_page(
                        data.root,
                        "interior delete has no predecessor",
                    ));
                }
                (
                    data.root,
                    data.flags & BTCF_MULTIPLE != 0,
                    rowid,
                    depth,
                    index,
                    info,
                    position,
                )
            };
            if multiple {
                save_all_cursors(shared, root, Some(&handle.data))?;
            }
            if let Some(rowid) = rowid.filter(|_| tree.state.has_incrblob_cursor) {
                invalidate_incrblob_cursors(shared, &mut tree.state, root, rowid, false)?;
            }
            let mut data = handle.data.lock().expect("B-tree cursor lock");
            invalidate_cell(&mut data);
            data.flags &= !BTCF_AT_LAST;

            let (parents, descendants) = data.path.pages_mut().split_at_mut(depth + 1);
            let page = &mut parents[depth].page;
            shared.pager.write(&page.page)?;
            if info.payload_size != u32::from(info.local_size) {
                clear_cell_overflow(shared, &old, &info)?;
            }
            drop_cell(shared, page, index, info.cell_size)?;
            if !page.leaf {
                let child = descendants
                    .first()
                    .ok_or_else(|| corrupt("missing predecessor subtree"))?
                    .page
                    .page_number();
                let at = descendants
                    .last_mut()
                    .ok_or_else(|| corrupt("missing predecessor leaf"))?;
                let leaf = &mut at.page;
                if !leaf.leaf || at.index.checked_add(1) != Some(leaf.cell_count) {
                    return Err(corrupt_page(
                        leaf.page_number(),
                        "invalid interior delete predecessor",
                    ));
                }
                if leaf.free_bytes.is_none() {
                    btree_compute_free_space(shared, leaf)?;
                }
                let pred = cell_snapshot(shared, leaf, at.index, &mut old)?;
                let size = pred.local_payload_range()?.end
                    + usize::from(pred.payload_size != u32::from(pred.local_size)) * 4;
                old.truncate(size);
                old.try_reserve(4)?;
                old.resize(size + 4, 0);
                old.copy_within(..size, 4);
                shared.pager.write(&leaf.page)?;
                insert_cell(shared, page, index, &old, child)?;
                drop_cell(shared, leaf, at.index, pred.cell_size)?;
            }
            balance(shared, &mut data, Some(handle))?;
            if data.path.pages().len() > depth + 1 {
                while data.path.pages().len() > depth + 1 {
                    release_page_not_null(shared, data.path.pop().expect("cursor descendant").page);
                }
                balance(shared, &mut data, Some(handle))?;
            }
            match position {
                DeletePosition::Adjacent => {
                    let at = current_mut(&mut data)?;
                    let direction = if index >= at.page.cell_count {
                        at.index = at
                            .page
                            .cell_count
                            .checked_sub(1)
                            .ok_or_else(|| corrupt("empty delete position"))?;
                        StepDirection::Previous
                    } else {
                        at.index = index;
                        StepDirection::Next
                    };
                    data.state = CursorState::SkipNext(direction);
                }
                DeletePosition::Save(key) => {
                    reset_cursor(shared, &mut data)?;
                    btree_release_all_cursor_pages(shared, &mut data);
                    data.saved_key = Some(key);
                    data.state = CursorState::RequireSeek { skip: None };
                }
                DeletePosition::Reset => {
                    reset_cursor(shared, &mut data)?;
                }
            }
            Ok(())
        })
    })
}

pub fn mark_incremental_blob(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    handle: &BtCursor,
) -> DbResult<()> {
    check_cursor(tree, guard, handle)?;
    let mut data = handle.data.lock().expect("B-tree cursor lock");
    if data.key_info.is_some() {
        return Err(misuse("incremental BLOB requires a table cursor"));
    }
    data.flags |= BTCF_INCRBLOB;
    tree.state.has_incrblob_cursor = true;
    Ok(())
}

pub fn write_payload(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    handle: &mut BtCursor,
    offset: u32,
    input: &[u8],
) -> DbResult<()> {
    check_cursor(tree, guard, handle)?;
    with_page_diagnostics(|| {
        page::restore_cursor_position(tree, guard, handle, get_and_init_page, None, None)?;
        let mut shared = tree.shared.state.lock().expect("B-tree data lock");
        let root = {
            let data = handle.data.lock().expect("B-tree cursor lock");
            if data.flags & BTCF_INCRBLOB == 0 || !data.integer_key {
                return Err(misuse("payload write requires an incremental BLOB cursor"));
            }
            if !cursor::is_valid(&data) {
                return Err(DbError::new(
                    ResultCode::ABORT,
                    "incremental BLOB row no longer exists",
                ));
            }
            data.root
        };
        save_all_cursors(&mut shared, root, Some(&handle.data))?;
        let mut data = handle.data.lock().expect("B-tree cursor lock");
        require_write_cursor(tree, &shared, &data)?;
        cursor::overwrite_payload(&mut shared, &mut data, offset, input)
    })
}

struct TransferReader<'a> {
    tree: &'a Btree,
    next: Pgno,
    chunk: Vec<u8>,
    offset: usize,
}

impl TransferReader<'_> {
    fn fill(&mut self, mut dest: &mut [u8]) -> DbResult<()> {
        while !dest.is_empty() {
            if self.offset == self.chunk.len() {
                let mut shared = self.tree.shared.state.lock().expect("B-tree data lock");
                if self.next == 0
                    || self.next > shared.page_count
                    || reserved_page(shared.geometry, self.next, shared.auto_vacuum)
                {
                    return Err(corrupt_page(
                        self.next,
                        "invalid transfer source overflow page",
                    ));
                }
                let pin = shared.pager.get(self.next, PAGER_GET_READONLY)?;
                let result = read_bytes(&shared, &pin, |bytes| {
                    let next = get_4byte(bytes)?;
                    self.chunk.clear();
                    self.chunk.extend_from_slice(&bytes[4..]);
                    Ok(next)
                });
                shared.pager.unref_not_null(pin);
                self.next = result?;
                self.offset = 0;
            }
            let copied = dest.len().min(self.chunk.len() - self.offset);
            let (out, rest) = dest.split_at_mut(copied);
            out.copy_from_slice(&self.chunk[self.offset..self.offset + copied]);
            self.offset += copied;
            dest = rest;
        }
        Ok(())
    }
}

pub fn transfer_row(
    destination: &Btree,
    destination_guard: &BtreeGuard<'_>,
    dest: &BtCursor,
    source: &Btree,
    source_guard: &BtreeGuard<'_>,
    src: &BtCursor,
    rowid: i64,
) -> DbResult<()> {
    check_cursor(destination, destination_guard, dest)?;
    check_cursor(source, source_guard, src)?;
    require_transaction(source)?;

    with_page_diagnostics(|| {
        let (info, integer_key, mut reader) = {
            let shared = source.shared.state.lock().expect("B-tree data lock");
            let data = src.data.lock().expect("B-tree cursor lock");
            if let CursorState::Fault(error) = &data.state {
                return Err(error.clone());
            }
            if !cursor::is_valid(&data) {
                return Err(corrupt_page(data.root, "transfer source is not positioned"));
            }
            let at = current(&data)?;
            let info = btree_parse_cell(&shared, &at.page, at.index)?;
            let local = info.local_payload_range()?;
            let mut reader = TransferReader {
                tree: source,
                next: 0,
                chunk: Vec::new(),
                offset: 0,
            };
            reader
                .chunk
                .try_reserve_exact(shared.geometry.usable_size() as usize)?;
            read_bytes(&shared, &at.page.page, |bytes| {
                if local.end > bytes.len() {
                    return Err(corrupt_page(
                        at.page.page_number(),
                        "truncated transfer source cell",
                    ));
                }
                if info.payload_size > u32::from(info.local_size) {
                    reader.next = get_4byte(&bytes[local.end..])?;
                }
                reader.chunk.extend_from_slice(&bytes[local]);
                Ok(())
            })?;
            (info, data.key_info.is_none(), reader)
        };

        let (mut cell, usable, local) = {
            let mut shared = destination.shared.state.lock().expect("B-tree data lock");
            let data = dest.data.lock().expect("B-tree cursor lock");
            require_write_cursor(destination, &shared, &data)?;
            if let CursorState::Fault(error) = &data.state {
                return Err(error.clone());
            }
            if integer_key != data.key_info.is_none() {
                return Err(misuse("transfer cursors have different key types"));
            }
            let at = current(&data)?;
            let usable = shared.geometry.usable_size() as usize;
            let local = usize::from(btree_payload_to_local(
                &at.page,
                usable,
                u64::from(info.payload_size),
            )?);
            shared.preformat_size = None;
            (std::mem::take(&mut shared.temp_space), usable, local)
        };

        let mut previous = None::<MemPage>;
        let result = (|| {
            let mut header = [0; 18];
            let mut header_size =
                usize::from(put_varint(&mut header, u64::from(info.payload_size))?);
            if integer_key {
                header_size += usize::from(put_varint(&mut header[header_size..], rowid as u64)?);
            }
            let mut remaining = info.payload_size as usize - local;
            let link = header_size + local;
            let cell_size = link + usize::from(remaining != 0) * 4;
            cell.clear();
            cell.try_reserve(cell_size.max(4))?;
            cell.extend_from_slice(&header[..header_size]);
            cell.resize(cell_size.max(4), 0);
            reader.fill(&mut cell[header_size..link])?;

            let mut buffer = Vec::new();
            let capacity = usable - 4;
            if remaining > 0 {
                buffer.try_reserve_exact(capacity.min(remaining))?;
            }
            while remaining > 0 {
                let count = capacity.min(remaining);
                buffer.resize(count, 0);
                reader.fill(&mut buffer)?;

                let mut shared = destination.shared.state.lock().expect("B-tree data lock");
                let page = allocate_btree_page(&mut shared, 0, AllocationMode::Any)?;
                let number = page.page_number();
                let old = previous.replace(page);
                let written = (|| {
                    if let Some(old) = &old {
                        if shared.auto_vacuum {
                            let mut result = Ok(());
                            ptrmap_put(
                                &mut shared,
                                number,
                                PointerMapKind::NextOverflow,
                                old.page_number(),
                                &mut result,
                            );
                            result?;
                        }
                        old.page
                            .with_bytes_mut(|bytes, _| put_4byte(bytes, number))?;
                    } else {
                        put_4byte(&mut cell[link..], number)?;
                    }
                    previous
                        .as_ref()
                        .expect("allocated transfer overflow")
                        .page
                        .with_bytes_mut(|bytes, _| {
                            put_4byte(bytes, 0)?;
                            bytes[4..4 + count].copy_from_slice(&buffer);
                            Ok::<_, DbError>(())
                        })
                })();
                page::release_page(&mut shared, old);
                written?;
                remaining -= count;
            }
            u16::try_from(cell_size)
                .map_err(|_| corrupt("preformatted B-tree cell exceeds size limit"))
        })();
        let mut shared = destination.shared.state.lock().expect("B-tree data lock");
        page::release_page(&mut shared, previous);
        shared.temp_space = cell;
        shared.preformat_size = result.as_ref().ok().copied();
        result.map(|_| ())
    })
}

fn check_interrupted(interrupt: &InterruptFlag) -> DbResult<()> {
    if interrupt.load() {
        return Err(DbError::new(ResultCode::INTERRUPT, "interrupted"));
    }
    Ok(())
}

fn child_at(shared: &BtSharedState, page: &MemPage, index: u16) -> DbResult<Pgno> {
    read_bytes(shared, &page.page, |bytes| {
        if index == page.cell_count {
            get_4byte(&bytes[usize::from(page.header_offset) + 8..])
        } else {
            get_4byte(find_cell(page, bytes, index)?)
        }
    })
}

fn count_page(
    shared: &mut BtSharedState,
    page: &MemPage,
    depth: usize,
    pager_flags: u8,
    interrupt: &InterruptFlag,
) -> DbResult<i64> {
    check_interrupted(interrupt)?;
    let mut count = if page.leaf || !page.integer_key {
        i64::from(page.cell_count)
    } else {
        0
    };
    if !page.leaf {
        if depth >= BTCURSOR_MAX_DEPTH {
            return Err(corrupt_page(
                page.page_number(),
                "B-tree count exceeds maximum depth",
            ));
        }
        for index in 0..=page.cell_count {
            let child = child_at(shared, page, index)?;
            if child == 0 || child > shared.page_count {
                return Err(corrupt_page(child, "B-tree child outside database"));
            }
            let child = get_and_init_page(shared, child, pager_flags)?;
            let result = if child.initialized
                && child.cell_count != 0
                && child.integer_key == page.integer_key
            {
                count_page(shared, &child, depth + 1, pager_flags, interrupt)
            } else {
                Err(corrupt_page(
                    child.page_number(),
                    "invalid B-tree child page",
                ))
            };
            release_page_not_null(shared, child);
            count = count
                .checked_add(result?)
                .ok_or_else(|| corrupt("B-tree row count overflow"))?;
        }
    }
    Ok(count)
}

pub fn count(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    handle: &BtCursor,
    interrupt: &InterruptFlag,
) -> DbResult<i64> {
    check_cursor(tree, guard, handle)?;
    require_transaction(tree)?;
    with_tree(tree, guard, |shared| {
        let mut data = handle.data.lock().expect("B-tree cursor lock");
        if reset_cursor(shared, &mut data)? == CursorPosition::End {
            return Ok(0);
        }
        count_page(
            shared,
            &current(&data)?.page,
            data.path.pages().len(),
            data.pager_flags,
            interrupt,
        )
    })
}

pub type IntegrityProgress<'a> = (NonZeroU32, &'a mut dyn FnMut() -> bool);

pub struct IntegrityOptions<'a> {
    pub max_errors: i32,
    pub interrupt: &'a InterruptFlag,
    pub progress: Option<IntegrityProgress<'a>>,
}

impl<'a> IntegrityOptions<'a> {
    pub fn new(max_errors: i32, interrupt: &'a InterruptFlag) -> Self {
        Self {
            max_errors,
            interrupt,
            progress: None,
        }
    }
}

#[derive(Clone, Copy)]
enum CheckLocation {
    None,
    Freelist,
    Tree(Pgno, Pgno),
    Cell(Pgno, Pgno, u16),
    RightChild(Pgno, Pgno),
}

struct IntegrityCheck<'a> {
    tree: &'a Btree,
    interrupt: &'a InterruptFlag,
    progress: Option<IntegrityProgress<'a>>,
    geometry: PageGeometry,
    auto_vacuum: bool,
    page_count: Pgno,
    remaining: i32,
    errors: i32,
    code: ResultCode,
    steps: u32,
    rows: i64,
    location: CheckLocation,
    references: Vec<u8>,
    heap: BinaryHeap<Reverse<u32>>,
    message: &'a mut Vec<u8>,
}

struct MessageWriter<'a> {
    bytes: &'a mut Vec<u8>,
    out_of_memory: bool,
}

impl Write for MessageWriter<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if text.len() > core::sqlitelimit::SQLITE_MAX_LENGTH as usize - self.bytes.len() {
            return Err(fmt::Error);
        }
        if self.bytes.try_reserve(text.len()).is_err() {
            self.out_of_memory = true;
            return Err(fmt::Error);
        }
        self.bytes.extend_from_slice(text.as_bytes());
        Ok(())
    }
}

impl IntegrityCheck<'_> {
    fn check_oom(&mut self, code: ResultCode) {
        if matches!(code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
            self.code = ResultCode::NOMEM;
            self.remaining = 0;
            self.errors = self.errors.max(1);
        }
    }

    fn check_progress(&mut self) {
        if self.interrupt.load() {
            self.code = ResultCode::INTERRUPT;
            self.remaining = 0;
            self.errors = self.errors.saturating_add(1);
        }
        if let Some((threshold, callback)) = &mut self.progress {
            self.steps = self.steps.wrapping_add(1);
            if self.steps.is_multiple_of(threshold.get()) && callback() {
                self.code = ResultCode::INTERRUPT;
                self.remaining = 0;
                self.errors = self.errors.saturating_add(1);
            }
        }
    }

    fn check_append_msg(&mut self, message: fmt::Arguments<'_>) {
        self.check_progress();
        if self.remaining == 0 {
            return;
        }
        self.remaining -= 1;
        self.errors = self.errors.saturating_add(1);
        let start = self.message.len();
        let mut writer = MessageWriter {
            bytes: self.message,
            out_of_memory: false,
        };
        let written = (|| {
            if start != 0 {
                writer.write_char('\n')?;
            }
            match self.location {
                CheckLocation::None => (),
                CheckLocation::Freelist => writer.write_str("Freelist: ")?,
                CheckLocation::Tree(root, page) => write!(writer, "Tree {root} page {page}: ")?,
                CheckLocation::Cell(root, page, cell) => {
                    write!(writer, "Tree {root} page {page} cell {cell}: ")?
                }
                CheckLocation::RightChild(root, page) => {
                    write!(writer, "Tree {root} page {page} right child: ")?
                }
            }
            writer.write_fmt(message)
        })();
        if written.is_err() {
            if writer.out_of_memory {
                self.message.clear();
                self.check_oom(ResultCode::NOMEM);
            } else {
                self.message.truncate(start);
            }
        }
    }

    fn get_page_referenced(&self, page: Pgno) -> bool {
        self.references[page as usize / 8] & (1 << (page & 7)) != 0
    }

    fn set_page_referenced(&mut self, page: Pgno) {
        self.references[page as usize / 8] |= 1 << (page & 7);
    }

    fn check_ref(&mut self, page: Pgno) -> bool {
        if page == 0 || page > self.page_count {
            self.check_append_msg(format_args!("invalid page number {page}"));
        } else if self.get_page_referenced(page) {
            self.check_append_msg(format_args!("2nd reference to page {page}"));
        } else {
            self.set_page_referenced(page);
            return true;
        }
        false
    }

    fn check_ptrmap(&mut self, page: Pgno, kind: PointerMapKind, parent: Pgno) {
        if !self.auto_vacuum {
            return;
        }
        let actual = {
            let mut shared = self.tree.shared.state.lock().expect("B-tree data lock");
            ptrmap_get(&mut shared, page)
        };
        match actual {
            Ok((found, prior)) if (found, prior) != (kind, parent) => {
                self.check_append_msg(format_args!(
                    "Bad ptr map entry key={page} expected=({},{parent}) got=({},{prior})",
                    kind as u8, found as u8
                ));
            }
            Ok(_) => (),
            Err(error) => {
                self.check_oom(error.code);
                self.check_append_msg(format_args!("Failed to read ptrmap key={page}"));
            }
        }
    }

    fn check_list(&mut self, freelist: bool, mut number: Pgno, expected: u32) {
        let initial_errors = self.errors;
        let mut remaining = expected;
        let mut entries = Vec::new();
        while number != 0 && self.remaining > 0 {
            if !self.check_ref(number) {
                break;
            }
            remaining = remaining.wrapping_sub(1);
            let next = {
                let mut shared = self.tree.shared.state.lock().expect("B-tree data lock");
                (|| {
                    let pin = shared.pager.get(number, 0)?;
                    let result = read_bytes(&shared, &pin, |bytes| {
                        entries.clear();
                        let n = if freelist {
                            get_4byte(&bytes[4..])? as usize
                        } else {
                            0
                        };
                        if n <= bytes.len() / 4 - 2 {
                            entries.try_reserve(n)?;
                            for index in 0..n {
                                entries.push(get_4byte(&bytes[8 + index * 4..])?);
                            }
                        }
                        Ok((get_4byte(bytes)?, n))
                    });
                    shared.pager.unref_not_null(pin);
                    result
                })()
            };
            let (next, n) = match next {
                Ok(value) => value,
                Err(error) => {
                    self.check_oom(error.code);
                    self.check_append_msg(format_args!("failed to get page {number}"));
                    break;
                }
            };
            if freelist {
                self.check_ptrmap(number, PointerMapKind::Free, 0);
                if n != entries.len() {
                    self.check_append_msg(format_args!(
                        "freelist leaf count too big on page {number}"
                    ));
                    remaining = remaining.wrapping_sub(1);
                } else {
                    for &entry in &entries {
                        self.check_ptrmap(entry, PointerMapKind::Free, 0);
                        self.check_ref(entry);
                    }
                    remaining = remaining.wrapping_sub(n as u32);
                }
            } else if remaining > 0 {
                self.check_ptrmap(next, PointerMapKind::NextOverflow, number);
            }
            number = next;
        }
        if remaining != 0 && self.errors == initial_errors {
            let name = if freelist {
                "size"
            } else {
                "overflow list length"
            };
            self.check_append_msg(format_args!(
                "{name} is {} but should be {expected}",
                expected.wrapping_sub(remaining)
            ));
        }
    }
}

fn btree_heap_insert(
    heap: &mut BinaryHeap<Reverse<u32>>,
    start: usize,
    end: usize,
) -> DbResult<()> {
    heap.try_reserve(1)?;
    heap.push(Reverse(((start as u32) << 16) | (end as u32 - 1)));
    Ok(())
}

fn btree_heap_pull(heap: &mut BinaryHeap<Reverse<u32>>) -> Option<(usize, usize)> {
    heap.pop()
        .map(|Reverse(span)| ((span >> 16) as usize, (span & 0xffff) as usize + 1))
}

fn check_coverage(
    check: &mut IntegrityCheck<'_>,
    page: &MemPage,
    number: Pgno,
    bytes: &[u8],
    content: usize,
) -> DbResult<()> {
    let hdr = usize::from(page.header_offset);
    check.heap.clear();
    for index in 0..page.cell_count {
        let slot = usize::from(page.cell_offset) + 2 * usize::from(index);
        let offset = usize::from(get_2byte(&bytes[slot..])?);
        let size = usize::from((page.cell_size)(page, &bytes[offset..])?);
        btree_heap_insert(&mut check.heap, offset, offset + size)?;
    }
    let mut block = usize::from(get_2byte(&bytes[hdr + 1..])?);
    while block != 0 {
        let size = usize::from(get_2byte(&bytes[block + 2..])?);
        btree_heap_insert(&mut check.heap, block, block + size)?;
        block = usize::from(get_2byte(&bytes[block..])?);
    }
    let mut previous = content;
    let mut fragments = 0;
    while let Some((start, end)) = btree_heap_pull(&mut check.heap) {
        if start < previous {
            check.check_append_msg(format_args!(
                "Multiple uses for byte {start} of page {number}"
            ));
            break;
        }
        fragments += start - previous;
        previous = end;
    }
    fragments += bytes.len() - previous;
    let reported = bytes[hdr + 7];
    if check.heap.is_empty() && fragments != usize::from(reported) {
        check.check_append_msg(format_args!(
            "Fragmentation of {fragments} bytes reported as {reported} on page {number}"
        ));
    }
    Ok(())
}

fn check_tree_page(
    check: &mut IntegrityCheck<'_>,
    root: Pgno,
    number: Pgno,
    mut max_key: i64,
    level: usize,
) -> (i32, i64) {
    check.check_progress();
    if check.remaining == 0 || number == 0 || !check.check_ref(number) {
        return (0, max_key);
    }
    let location = std::mem::replace(&mut check.location, CheckLocation::Tree(root, number));
    let result = (|| {
        let page = {
            let mut shared = check.tree.shared.state.lock().expect("B-tree data lock");
            btree_get_page(&mut shared, number, 0)
        };
        let mut page = match page {
            Ok(page) => page,
            Err(error) => {
                check.check_oom(error.code);
                check.check_append_msg(format_args!(
                    "unable to get the page. error code={}",
                    error.code.0
                ));
                return (0, max_key);
            }
        };
        let prior = page.initialized;
        let mut coverage = true;
        let value = if level > BTCURSOR_MAX_DEPTH {
            check.check_append_msg(format_args!("btree depth exceeds {BTCURSOR_MAX_DEPTH}"));
            (0, max_key)
        } else {
            let bytes = {
                let shared = check.tree.shared.state.lock().expect("B-tree data lock");
                btree_init_page(&shared, &mut page, false)
                    .map_err(|e| ("btreeInitPage() returns error code", e))
                    .and_then(|()| {
                        btree_compute_free_space(&shared, &mut page)
                            .map_err(|e| ("free space corruption", e))
                    })
                    .and_then(|()| {
                        read_bytes(&shared, &page.page, |image| {
                            let mut bytes = Vec::new();
                            bytes.try_reserve_exact(image.len())?;
                            bytes.extend_from_slice(image);
                            Ok(bytes)
                        })
                        .map_err(|e| ("unable to read page data", e))
                    })
            };
            match bytes {
                Ok(bytes) => match check_tree_cells(
                    check,
                    &page,
                    root,
                    &bytes,
                    &mut max_key,
                    level,
                    &mut coverage,
                ) {
                    Ok(height) => (height, max_key),
                    Err(error) => {
                        check.check_oom(error.code);
                        check.check_append_msg(format_args!("free space corruption"));
                        (0, max_key)
                    }
                },
                Err((phase, error)) => {
                    check.check_oom(error.code);
                    if phase == "btreeInitPage() returns error code" {
                        check.check_append_msg(format_args!("{phase} {}", error.code.0));
                    } else {
                        check.check_append_msg(format_args!("{phase}"));
                    }
                    (0, max_key)
                }
            }
        };
        let mut shared = check.tree.shared.state.lock().expect("B-tree data lock");
        if !coverage {
            cursor::set_cached_page_initialized(&page.page, prior);
        }
        release_page_not_null(&mut shared, page);
        value
    })();
    check.location = location;
    result
}

fn check_tree_cells(
    check: &mut IntegrityCheck<'_>,
    page: &MemPage,
    root: Pgno,
    bytes: &[u8],
    max_key: &mut i64,
    level: usize,
    coverage: &mut bool,
) -> DbResult<i32> {
    let number = page.page_number();
    let hdr = usize::from(page.header_offset);
    let content = get_2byte_not_zero(&bytes[hdr + 5..])?;
    let cell_start = usize::from(page.cell_offset);
    if !(cell_start + 2 * usize::from(page.cell_count)..=bytes.len()).contains(&content) {
        return Err(corrupt_page(number, "invalid cell content offset"));
    }
    if page.leaf || !page.integer_key {
        check.rows += i64::from(page.cell_count);
    }
    let mut can_equal = page.leaf;
    let mut depth = -1;
    if !page.leaf {
        let child = get_4byte(&bytes[hdr + 8..])?;
        if check.auto_vacuum {
            check.location = CheckLocation::RightChild(root, number);
            check.check_ptrmap(child, PointerMapKind::Btree, number);
        }
        (depth, *max_key) = check_tree_page(check, root, child, *max_key, level + 1);
    }
    for index in (0..page.cell_count).rev() {
        if check.remaining == 0 {
            break;
        }
        // Auto-vacuum keeps the right-child prefix for the whole interior page.
        if page.leaf || !check.auto_vacuum {
            check.location = CheckLocation::Cell(root, number, index);
        }
        let offset = usize::from(get_2byte(&bytes[cell_start + 2 * usize::from(index)..])?);
        if !(content..=bytes.len() - 4).contains(&offset) {
            check.check_append_msg(format_args!(
                "Offset {offset} out of range {content}..{}",
                bytes.len() - 4
            ));
            *coverage = false;
            continue;
        }
        let cell = &bytes[offset..];
        let info = match (page.parse_cell)(page, cell) {
            Ok(info) => info,
            Err(_) => {
                check.check_append_msg(format_args!("Extends off end of page"));
                *coverage = false;
                continue;
            }
        };
        if info.payload_size != 0 && cell.get(info.payload_offset).is_none_or(|&b| b < 2) {
            check.check_append_msg(format_args!("Bad cell header size"));
            *coverage = false;
            continue;
        }
        if page.integer_key {
            if info.key > *max_key || (!can_equal && info.key == *max_key) {
                check.check_append_msg(format_args!("Rowid {} out of order", info.key));
            }
            *max_key = info.key;
            can_equal = false;
        }
        if info.payload_size > u32::from(info.local_size) {
            let overflow = get_4byte(&cell[usize::from(info.cell_size) - 4..])?;
            let pages =
                (info.payload_size - u32::from(info.local_size)).div_ceil(bytes.len() as u32 - 4);
            check.check_ptrmap(overflow, PointerMapKind::FirstOverflow, number);
            check.check_list(false, overflow, pages);
        }
        if !page.leaf {
            let child = get_4byte(cell)?;
            check.check_ptrmap(child, PointerMapKind::Btree, number);
            let (height, key) = check_tree_page(check, root, child, *max_key, level + 1);
            *max_key = key;
            can_equal = false;
            if height != depth {
                check.check_append_msg(format_args!("Child page depth differs"));
                depth = height;
            }
        }
    }
    check.location = CheckLocation::None;
    if *coverage && check.remaining > 0 {
        check_coverage(check, page, number, bytes, content)?;
    }
    Ok(depth + 1)
}

pub fn integrity_check<'a>(
    tree: &'a Btree,
    guard: &BtreeGuard<'_>,
    roots: &[Pgno],
    counts: &mut [Value],
    options: IntegrityOptions<'a>,
    message: &'a mut Vec<u8>,
) -> DbResult<i32> {
    let IntegrityOptions {
        max_errors,
        interrupt,
        progress,
    } = options;
    require_transaction(tree)?;
    if roots.is_empty() || (roots == [0]) || counts.len() < roots.len() || max_errors < 0 {
        return Err(misuse("invalid B-tree integrity check arguments"));
    }
    let partial = roots[0] == 0;
    let freelist = !partial || roots[1] == 1;
    message.clear();
    let (geometry, page_count, auto_vacuum, first_free, free_count, max_root, incr_vacuum) =
        with_tree(tree, guard, |shared| {
            let header = if shared.page_count == 0 {
                (0, 0, 0, 0)
            } else {
                read_bytes(shared, page_one(shared)?, |bytes| {
                    Ok((
                        get_4byte(&bytes[32..])?,
                        get_4byte(&bytes[36..])?,
                        get_4byte(&bytes[52..])?,
                        get_4byte(&bytes[64..])?,
                    ))
                })?
            };
            Ok((
                shared.geometry,
                shared.page_count,
                shared.auto_vacuum,
                header.0,
                header.1,
                header.2,
                header.3,
            ))
        })?;
    if page_count == 0 {
        return Ok(0);
    }
    with_page_diagnostics(|| {
        let mut check = IntegrityCheck {
            tree,
            interrupt,
            progress,
            geometry,
            auto_vacuum,
            page_count,
            remaining: max_errors,
            errors: 0,
            code: ResultCode::OK,
            steps: 0,
            rows: 0,
            location: CheckLocation::None,
            references: Vec::new(),
            heap: BinaryHeap::new(),
            message,
        };
        let size = page_count as usize / 8 + 1;
        check.references.try_reserve_exact(size)?;
        check.references.resize(size, 0);
        let pending = check.geometry.pending_byte_page();
        if pending <= page_count {
            check.set_page_referenced(pending);
        }
        if freelist {
            check.location = CheckLocation::Freelist;
            check.check_list(true, first_free, free_count);
            check.location = CheckLocation::None;
        }
        if !partial {
            if auto_vacuum {
                let biggest = roots.iter().copied().max().expect("nonempty roots");
                if biggest != max_root {
                    check.check_append_msg(format_args!(
                        "max rootpage ({biggest}) disagrees with header ({max_root})"
                    ));
                }
            } else if incr_vacuum != 0 {
                check.check_append_msg(format_args!(
                    "incremental_vacuum enabled with a max rootpage of zero"
                ));
            }
        }
        for (&root, count) in roots.iter().zip(counts) {
            if check.remaining == 0 {
                break;
            }
            check.rows = 0;
            if root != 0 {
                if root > 1 && !partial {
                    check.check_ptrmap(root, PointerMapKind::Root, 0);
                }
                check_tree_page(&mut check, root, root, i64::MAX, 1);
            }
            *count = Value::Integer(check.rows);
        }
        if !partial {
            for page in 1..=page_count {
                if check.remaining == 0 {
                    break;
                }
                let map = auto_vacuum && geometry.is_pointer_map_page(page);
                match (check.get_page_referenced(page), map) {
                    (false, false) => {
                        check.check_append_msg(format_args!("Page {page}: never used"))
                    }
                    (true, true) => {
                        check.check_append_msg(format_args!("Page {page}: pointer map referenced"))
                    }
                    _ => (),
                }
            }
        }
        match check.code {
            ResultCode::OK => Ok(check.errors),
            ResultCode::NOMEM => Err(DbError::new(
                ResultCode::NOMEM,
                "out of memory during B-tree integrity check",
            )),
            code => Err(DbError::new(code, "B-tree integrity check interrupted")),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btmutex::BtreeLocks;
    use crate::btree::{transaction, BTREE_WRCSR};
    use crate::btreeint::BtShared;
    use crate::pager::{journal::JournalPager, Pager, PAGER_MEMORY, PAGER_OMIT_JOURNAL};
    use core::sqliteint::{
        Encoding, ForeignKeyId, IndexId, KeyCollation, KeyField, SchemaFlags, SortFlags, TableId,
        TriggerId,
    };
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;
    use std::process::Command;
    use vfs::os::{OpenFlags, Vfs};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    // The pager initializes the process-wide cache backend. Keep these tests
    // isolated from tests that register a different backend before startup.
    fn isolated(case: &str) -> bool {
        const WORKER: &str = "SQLITE_BTREE_MUTATION_TEST";
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
        if std::env::var_os(WORKER).as_deref() == Some(test.as_ref()) {
            return true;
        }
        let output = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(WORKER, &test)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        false
    }

    fn shared_state(
        pager: JournalPager,
        geometry: PageGeometry,
        auto_vacuum: bool,
    ) -> BtSharedState {
        BtSharedState {
            pager: Box::new(pager),
            cursors: Vec::new(),
            page_one: None,
            open_flags: 0,
            auto_vacuum,
            incremental_vacuum: false,
            truncate_on_commit: false,
            transaction: TransactionState::None,
            max_one_byte_payload: 0,
            reserve_wanted: 0,
            flags: 0,
            read_only_status: None,
            max_local: 0,
            min_local: 0,
            max_leaf: 0,
            min_leaf: 0,
            geometry,
            transactions: 0,
            page_count: 0,
            schema: None,
            has_content: None,
            locks: Vec::new(),
            writer: None,
            temp_space: Vec::new(),
            preformat_size: None,
        }
    }

    fn database(page_size: u32, auto_vacuum: bool) -> (BtreeLocks, Btree) {
        let geometry = PageGeometry::new(page_size, 0).unwrap();
        let mut pager = JournalPager::open(
            Arc::new(UnixVfs::new(b"mutation-test", LockingStyle::None)),
            None,
            16,
            PAGER_MEMORY | PAGER_OMIT_JOURNAL,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(move |pin| page::page_reinit(pin, geometry, false).unwrap()),
        )
        .unwrap();
        pager.set_page_size(page_size, None).unwrap();
        pager.shared_lock().unwrap();
        let pin = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        pager.write(&pin).unwrap();
        let mut shared = shared_state(pager, geometry, auto_vacuum);
        shared.transaction = TransactionState::Write;
        shared.transactions = 1;
        shared.page_count = 1;
        let mut one = page::btree_page_from_db_page(&mut shared, pin).unwrap();
        zero_page(&shared, &mut one, PTF_LEAF | PTF_INTKEY | PTF_LEAFDATA).unwrap();
        one.page.with_bytes_mut(|bytes, _| {
            bytes[18..20].fill(1);
            put_4byte(&mut bytes[52..], u32::from(auto_vacuum)).unwrap();
        });
        shared.page_one = Some(one);
        let mut locks = BtreeLocks::default();
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, false))).unwrap();
        tree.state.transaction = TransactionState::Write;
        (locks, tree)
    }

    #[test]
    fn schema_snapshot_keeps_catalog_order_and_survives_schema_reset() {
        if !isolated("schema_snapshot_keeps_catalog_order_and_survives_schema_reset") {
            return;
        }
        let name = FileName {
            path: b"schema-snapshot".as_slice().into(),
            parameters: Vec::new(),
        };
        let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"schema-snapshot", LockingStyle::None));
        let flags = OpenFlags::MAIN_DB
            | OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::URI
            | OpenFlags::from_bits(0x0002_0080); // SHAREDCACHE | MEMORY
        let mut locks = BtreeLocks::default();
        let mut peer_locks = BtreeLocks::default();
        let tree = transaction::open(&mut locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        let peer = transaction::open(&mut peer_locks, vfs, Some(&name), 0, flags).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let tables = with_schema(&tree, &guard, |schema| {
            schema.cookie = -17;
            schema.generation = 12;
            schema.sequence_table = Some(TableId(3));
            schema.file_format = 4;
            schema.encoding = Some(Encoding::Utf16Le);
            schema.flags = SchemaFlags::LOADED;
            schema.cache_size = -200;
            for byte in b's'..=b'z' {
                schema
                    .tables
                    .insert(Box::from([byte]), Some(TableId(u32::from(byte))))
                    .unwrap();
            }
            for byte in 0x80..0xa0 {
                schema
                    .tables
                    .insert(Box::from([byte]), Some(TableId(u32::from(byte))))
                    .unwrap();
            }
            for byte in 0x80..0xa0 {
                schema.tables.insert(Box::from([byte]), None).unwrap();
            }
            schema
                .indexes
                .insert(b"idx".as_slice().into(), Some(IndexId(5)))
                .unwrap();
            schema
                .triggers
                .insert(b"trg".as_slice().into(), Some(TriggerId(6)))
                .unwrap();
            schema
                .foreign_keys
                .insert(
                    b"parent".as_slice().into(),
                    Some(vec![ForeignKeyId(9), ForeignKeyId(7)]),
                )
                .unwrap();
            schema
                .tables
                .iter()
                .map(|entry| entry.data)
                .collect::<Vec<_>>()
        })
        .unwrap();
        drop(guard);

        let peer_guard = peer.enter(&peer_locks).unwrap();
        core::fault::benign_malloc_hooks(
            Some(Arc::new({
                let cache = Arc::clone(&peer.shared);
                move || assert!(cache.state.try_lock().is_ok(), "B-tree data is locked")
            })),
            None,
        );
        let snapshot = schema_snapshot(&peer, &peer_guard).unwrap().unwrap();
        core::fault::benign_malloc_hooks(None, None);
        assert!(peer.shared.state.try_lock().is_ok());
        with_schema(&peer, &peer_guard, |schema| *schema = Schema::default()).unwrap();
        drop(peer_guard);

        assert!(snapshot.shared_cache);
        let schema = snapshot.schema;
        assert_eq!((schema.cookie, schema.generation), (-17, 12));
        assert_eq!(schema.sequence_table, Some(TableId(3)));
        assert_eq!(
            (schema.file_format, schema.encoding),
            (4, Some(Encoding::Utf16Le))
        );
        assert_eq!(
            (schema.flags, schema.cache_size),
            (SchemaFlags::LOADED, -200)
        );
        assert!(schema
            .tables
            .iter()
            .map(|entry| entry.data)
            .eq(tables.iter().copied()));
        for id in tables {
            let key = (id.0 as u8).to_ascii_uppercase();
            assert_eq!(schema.tables.find(&[key]), Some(&id));
        }
        assert_eq!(schema.indexes.find(b"IDX"), Some(&IndexId(5)));
        assert_eq!(schema.triggers.find(b"TRG"), Some(&TriggerId(6)));
        assert_eq!(
            schema.foreign_keys.find(b"PARENT").map(Vec::as_slice),
            Some(&[ForeignKeyId(9), ForeignKeyId(7)][..])
        );
    }

    #[test]
    fn schema_snapshot_distinguishes_absent_private_and_unavailable_schemas() {
        if !isolated("schema_snapshot_distinguishes_absent_private_and_unavailable_schemas") {
            return;
        }
        let (locks, tree) = database(512, false);
        let guard = tree.enter(&locks).unwrap();
        let (other_locks, other) = database(512, false);
        let other_guard = other.enter(&other_locks).unwrap();
        assert_eq!(
            schema_snapshot(&tree, &other_guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert!(schema_snapshot(&tree, &guard).unwrap().is_none());
        assert!(with_existing_schema(&tree, &guard, |schema| schema.is_none()).unwrap());

        with_schema(&tree, &guard, |_| ()).unwrap();
        let snapshot = schema_snapshot(&tree, &guard).unwrap().unwrap();
        assert!(!snapshot.shared_cache);
        tree.shared
            .state
            .with_checked_out(|_| {
                assert_eq!(
                    schema_snapshot(&tree, &guard).unwrap_err().code,
                    ResultCode::LOCKED
                );
                Ok(())
            })
            .unwrap();
    }

    fn seek(tree: &Btree, handle: &BtCursor, rowid: i64) -> Ordering {
        let mut shared = tree.shared.state.lock().unwrap();
        let mut data = handle.data.lock().unwrap();
        cursor::seek_table(&mut shared, &mut data, rowid, false, get_and_init_page).unwrap()
    }

    fn payload(tree: &Btree, handle: &BtCursor) -> Vec<u8> {
        let mut shared = tree.shared.state.lock().unwrap();
        let mut data = handle.data.lock().unwrap();
        let mut bytes = vec![0; cursor::payload_size(&shared, &mut data).unwrap() as usize];
        cursor::read_payload(&mut shared, &mut data, 0, &mut bytes).unwrap();
        bytes
    }

    fn insert_table(
        tree: &mut Btree,
        guard: &BtreeGuard<'_>,
        handle: &mut BtCursor,
        rowid: i64,
        data: &[u8],
        zero_tail: usize,
    ) {
        insert(
            tree,
            guard,
            handle,
            &BtreePayload::Table {
                rowid,
                data,
                zero_tail,
            },
            InsertHint {
                flags: BTREE_APPEND,
                seek: Ordering::Equal,
            },
            None,
        )
        .unwrap();
    }

    #[test]
    fn split_overwrite_delete_and_clear_keep_counts_and_blob_state() {
        if !isolated("split_overwrite_delete_and_clear_keep_counts_and_blob_state") {
            return;
        }
        let (locks, mut tree) = database(512, false);
        let guard = tree.enter(&locks).unwrap();
        let root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut writer =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        let mut row = [41; 120];
        row[0] = 2;
        for id in (-9..=18).chain([i64::MAX]) {
            insert_table(&mut tree, &guard, &mut writer, id, &row, 0);
        }
        let mut big = vec![7; 1_300];
        big[0] = 2;
        insert_table(&mut tree, &guard, &mut writer, i64::MIN, &big, 0);
        let interrupt = InterruptFlag::default();
        assert_eq!(count(&tree, &guard, &writer, &interrupt).unwrap(), 30);
        let mut blob = cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        assert_eq!(seek(&tree, &blob, i64::MIN), Ordering::Equal);
        mark_incremental_blob(&mut tree, &guard, &blob).unwrap();
        assert_eq!(
            write_payload(&tree, &guard, &mut blob, 1299, b"no")
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        assert_eq!(payload(&tree, &blob), big);
        write_payload(&tree, &guard, &mut blob, 500, b"yes").unwrap();
        assert_eq!(&payload(&tree, &blob)[500..503], b"yes");
        assert_eq!(seek(&tree, &writer, i64::MIN), Ordering::Equal);
        assert_eq!(&payload(&tree, &writer)[500..503], b"yes");
        let pages_before = tree.read_view(&guard).unwrap().page_count;
        insert_table(&mut tree, &guard, &mut writer, i64::MIN, &[2, 0, 99], 1297);
        assert_eq!(tree.read_view(&guard).unwrap().page_count, pages_before);
        assert_eq!(
            write_payload(&tree, &guard, &mut blob, 0, b"no")
                .unwrap_err()
                .code,
            ResultCode::ABORT
        );
        assert_eq!(seek(&tree, &writer, i64::MIN), Ordering::Equal);
        let data = payload(&tree, &writer);
        assert_eq!(&data[..3], &[2, 0, 99]);
        assert!(data[3..].iter().all(|&byte| byte == 0));

        delete(&mut tree, &guard, &mut writer, BTREE_SAVEPOSITION, None).unwrap();
        assert_eq!(
            writer.next(&tree, &guard, 0, None).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(writer.integer_key(&tree, &guard).unwrap(), -9);
        let (mut counts, mut message) = ([Value::Null, Value::Null], Vec::new());
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, root],
                &mut counts,
                IntegrityOptions::new(10, &interrupt),
                &mut message
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
        assert!(matches!(counts[1], Value::Integer(29)));
        let mut removed = 10;
        clear_table(&mut tree, &guard, root, Some(&mut removed)).unwrap();
        assert_eq!(removed, 39);
        assert_eq!(count(&tree, &guard, &writer, &interrupt).unwrap(), 0);
        for id in 1..=10 {
            insert_table(&mut tree, &guard, &mut writer, id, &row[..20], 0);
        }
        assert_eq!(seek(&tree, &writer, 10), Ordering::Equal);
        delete(&mut tree, &guard, &mut writer, BTREE_SAVEPOSITION, None).unwrap();
        assert_eq!(
            writer.previous(&tree, &guard, 0, None).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(writer.integer_key(&tree, &guard).unwrap(), 9);
        cursor::close_cursor(&tree, &guard, writer).unwrap();
        cursor::close_cursor(&tree, &guard, blob).unwrap();
        assert_eq!(drop_table(&mut tree, &guard, root).unwrap(), None);
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1],
                &mut counts,
                IntegrityOptions::new(10, &interrupt),
                &mut message
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
    }

    #[test]
    fn preformatted_transfer_rechunks_overflow_and_uses_destination_rowid() {
        if !isolated("preformatted_transfer_rechunks_overflow_and_uses_destination_rowid") {
            return;
        }
        let (src_locks, mut source) = database(512, false);
        let (dst_locks, mut dest) = database(1024, true);
        let src_guard = source.enter(&src_locks).unwrap();
        let dst_guard = dest.enter(&dst_locks).unwrap();
        let src_root = create_table(&source, &src_guard, BTREE_INTKEY).unwrap();
        let dst_root = create_table(&dest, &dst_guard, BTREE_INTKEY).unwrap();
        let other_root = create_table(&dest, &dst_guard, BTREE_INTKEY).unwrap();
        let mut from =
            cursor::open_cursor_locked(&source, &src_guard, src_root, BTREE_WRCSR, None).unwrap();
        let mut to =
            cursor::open_cursor_locked(&dest, &dst_guard, dst_root, BTREE_WRCSR, None).unwrap();
        let mut other =
            cursor::open_cursor_locked(&dest, &dst_guard, other_root, BTREE_WRCSR, None).unwrap();
        let rowid = -123456789;
        let mut bytes: Vec<u8> = (0..3600).map(|value| (value % 251) as u8).collect();
        bytes[0] = 2;
        insert_table(&mut source, &src_guard, &mut from, 99, &bytes, 0);
        assert_eq!(seek(&source, &from, 99), Ordering::Equal);
        let order = seek(&dest, &to, rowid);
        assert_eq!(order, Ordering::Less);
        transfer_row(&dest, &dst_guard, &to, &source, &src_guard, &from, rowid).unwrap();
        insert_table(&mut dest, &dst_guard, &mut other, 1, &[2, 1, 0x7f], 0);
        let data = BtreePayload::Table {
            rowid,
            data: &[],
            zero_tail: 0,
        };
        insert(
            &mut dest,
            &dst_guard,
            &mut to,
            &data,
            InsertHint {
                flags: BTREE_PREFORMAT,
                seek: order,
            },
            None,
        )
        .unwrap();
        assert_eq!(seek(&dest, &to, rowid), Ordering::Equal);
        assert_eq!(payload(&dest, &to), bytes);
        let (mut counts, mut message) = ([Value::Null, Value::Null, Value::Null], Vec::new());
        assert_eq!(
            integrity_check(
                &dest,
                &dst_guard,
                &[1, dst_root, other_root],
                &mut counts,
                IntegrityOptions::new(10, &InterruptFlag::default()),
                &mut message
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
        assert!(matches!(counts[1], Value::Integer(1)));
        assert!(matches!(counts[2], Value::Integer(1)));
    }

    #[test]
    fn auto_vacuum_drop_compacts_roots_and_metadata() {
        if !isolated("auto_vacuum_drop_compacts_roots_and_metadata") {
            return;
        }
        let (locks, mut tree) = database(512, true);
        let guard = tree.enter(&locks).unwrap();
        let first = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let last = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        assert_eq!((first, last), (3, 4));
        update_meta(&tree, &guard, BTREE_INCR_VACUUM, 1).unwrap();
        let mut handle =
            cursor::open_cursor_locked(&tree, &guard, last, BTREE_WRCSR, None).unwrap();
        let large = [2; 1800];
        insert_table(&mut tree, &guard, &mut handle, -10, &large, 0);
        for id in 1..=12 {
            insert_table(&mut tree, &guard, &mut handle, id, &[2; 120], 0);
        }
        cursor::close_cursor(&tree, &guard, handle).unwrap();
        assert_eq!(drop_table(&mut tree, &guard, first).unwrap(), Some(last));
        assert_eq!(
            get_meta(&tree, &guard, BTREE_LARGEST_ROOT_PAGE).unwrap(),
            first
        );
        assert_eq!(get_meta(&tree, &guard, 0).unwrap(), 1);
        assert_eq!(get_meta(&tree, &guard, BTREE_INCR_VACUUM).unwrap(), 1);
        let moved = cursor::open_cursor_locked(&tree, &guard, first, 0, None).unwrap();
        assert_eq!(seek(&tree, &moved, -10), Ordering::Equal);
        assert_eq!(payload(&tree, &moved), large);
        let (mut counts, mut message) = ([Value::Null, Value::Null], Vec::new());
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, first],
                &mut counts,
                IntegrityOptions::new(10, &InterruptFlag::default()),
                &mut message
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
        assert!(matches!(counts[1], Value::Integer(13)));
    }

    #[test]
    fn auto_vacuum_create_retargets_overflow_links() {
        if !isolated("auto_vacuum_create_retargets_overflow_links") {
            return;
        }
        let (locks, mut tree) = database(512, true);
        let guard = tree.enter(&locks).unwrap();
        let root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut handle =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        let data = [2; 1800];
        insert_table(&mut tree, &guard, &mut handle, 1, &data, 0);
        with_tree(&tree, &guard, |shared| {
            assert_eq!(
                ptrmap_get(shared, 4)?,
                (PointerMapKind::FirstOverflow, root)
            );
            assert_eq!(ptrmap_get(shared, 5)?, (PointerMapKind::NextOverflow, 4));
            Ok(())
        })
        .unwrap();
        let before = pager_diagnostics(&tree, &guard).unwrap();
        let first = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let next = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        assert_eq!((first, next), (4, 5));
        let after = pager_diagnostics(&tree, &guard).unwrap();
        assert_eq!(after.page_count, before.page_count + 2);
        assert_eq!(seek(&tree, &handle, 1), Ordering::Equal);
        assert_eq!(payload(&tree, &handle), data);
        let (mut counts, mut message) = (
            [Value::Null, Value::Null, Value::Null, Value::Null],
            Vec::new(),
        );
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, root, first, next],
                &mut counts,
                IntegrityOptions::new(10, &InterruptFlag::default()),
                &mut message,
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
    }

    #[test]
    fn disk_pager_diagnostics_work_without_a_snapshot() {
        if !isolated("disk_pager_diagnostics_work_without_a_snapshot") {
            return;
        }
        struct TestDir(PathBuf);
        impl Drop for TestDir {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }

        let dir = std::env::temp_dir().canonicalize().unwrap().join(format!(
            "sqlite-mutation-diagnostics-{}",
            std::process::id()
        ));
        fs::create_dir(&dir).unwrap();
        let dir = TestDir(dir);
        let name = FileName {
            path: dir.0.join("db").as_os_str().as_bytes().into(),
            parameters: Vec::new(),
        };
        let geometry = PageGeometry::new(512, 0).unwrap();
        let mut pager = JournalPager::open(
            Arc::new(UnixVfs::new(b"mutation-diagnostics", LockingStyle::DotFile)),
            Some(&name),
            16,
            0,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(|_| {}),
        )
        .unwrap();
        pager.set_page_size(512, None).unwrap();
        let mut locks = BtreeLocks::default();
        let shared = BtShared::new(shared_state(pager, geometry, false), false);
        let tree = Btree::attach(&mut locks, Arc::new(shared)).unwrap();
        let guard = tree.enter(&locks).unwrap();

        let before = pager_diagnostics(&tree, &guard).unwrap();
        assert!(!before.is_memdb);
        assert_eq!(before.page_count, 0);

        with_tree(&tree, &guard, |shared| {
            shared.pager.shared_lock()?;
            let page_one = shared.pager.get(1, PAGER_GET_READONLY)?;
            shared.pager.unref_page_one(&mut Some(page_one))?;
            Ok(())
        })
        .unwrap();
        assert_eq!(pager_diagnostics(&tree, &guard).unwrap().page_count, 0);
    }

    #[test]
    fn auto_vacuum_create_retargets_a_btree_child() {
        if !isolated("auto_vacuum_create_retargets_a_btree_child") {
            return;
        }
        let (locks, mut tree) = database(512, true);
        let guard = tree.enter(&locks).unwrap();
        let root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut handle =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        for id in 1..=12 {
            insert_table(&mut tree, &guard, &mut handle, id, &[2; 120], 0);
        }
        with_tree(&tree, &guard, |shared| {
            assert_eq!(ptrmap_get(shared, 4)?, (PointerMapKind::Btree, root));
            Ok(())
        })
        .unwrap();
        let new_root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        assert_eq!(new_root, 4);
        for id in [1, 12] {
            assert_eq!(seek(&tree, &handle, id), Ordering::Equal);
            assert_eq!(payload(&tree, &handle), [2; 120]);
        }
        let (mut counts, mut message) = ([Value::Null, Value::Null, Value::Null], Vec::new());
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, root, new_root],
                &mut counts,
                IntegrityOptions::new(10, &InterruptFlag::default()),
                &mut message,
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
        assert!(matches!(counts[1], Value::Integer(12)));
    }

    #[test]
    fn integrity_checks_each_left_child_pointer_map_entry() {
        if !isolated("integrity_checks_each_left_child_pointer_map_entry") {
            return;
        }
        let (locks, mut tree) = database(512, true);
        let guard = tree.enter(&locks).unwrap();
        let root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut handle =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        for id in 1..=12 {
            insert_table(&mut tree, &guard, &mut handle, id, &[2; 120], 0);
        }
        cursor::close_cursor(&tree, &guard, handle).unwrap();
        let left = with_tree(&tree, &guard, |shared| {
            let page = get_and_init_page(shared, root, 0)?;
            assert!(!page.leaf && page.cell_count > 0);
            let result = child_at(shared, &page, 0);
            release_page_not_null(shared, page);
            let left = result?;
            assert_eq!(ptrmap_get(shared, left)?, (PointerMapKind::Btree, root));
            Ok(left)
        })
        .unwrap();
        let interrupt = InterruptFlag::default();
        let (mut counts, mut message) = ([Value::Null, Value::Null], Vec::new());
        let check = |counts: &mut [Value], message: &mut Vec<u8>| {
            integrity_check(
                &tree,
                &guard,
                &[1, root],
                counts,
                IntegrityOptions::new(10, &interrupt),
                message,
            )
            .unwrap()
        };
        assert_eq!(check(&mut counts, &mut message), 0);
        for (kind, parent) in [
            (PointerMapKind::Btree, 0),
            (PointerMapKind::FirstOverflow, root),
        ] {
            with_tree(&tree, &guard, |shared| {
                let mut result = Ok(());
                ptrmap_put(shared, left, kind, parent, &mut result);
                result
            })
            .unwrap();
            assert_eq!(check(&mut counts, &mut message), 1);
            assert_eq!(
                message,
                format!(
                    "Tree {root} page {root} right child: Bad ptr map entry key={left} expected=(5,{root}) got=({},{parent})",
                    kind as u8
                )
                .as_bytes()
            );
            assert!(matches!(counts[1], Value::Integer(12)));
        }
    }

    #[test]
    fn integrity_limits_errors_and_checks_partial_roots_and_progress() {
        if !isolated("integrity_limits_errors_and_checks_partial_roots_and_progress") {
            return;
        }
        let (locks, mut tree) = database(512, false);
        let guard = tree.enter(&locks).unwrap();
        let root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let orphan = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut handle =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        insert_table(&mut tree, &guard, &mut handle, 1, &[2, 0, 9], 0);
        insert_table(&mut tree, &guard, &mut handle, 2, &[2, 0, 8], 0);
        let interrupt = InterruptFlag::default();
        let (mut counts, mut message) = ([Value::Null, Value::Null], Vec::new());
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[0, root],
                &mut counts,
                IntegrityOptions::new(10, &interrupt),
                &mut message
            )
            .unwrap(),
            0
        );
        assert!(matches!(counts, [Value::Integer(0), Value::Integer(2)]));
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, root],
                &mut counts,
                IntegrityOptions::new(10, &interrupt),
                &mut message
            )
            .unwrap(),
            1
        );
        assert_eq!(message, format!("Page {orphan}: never used").as_bytes());
        with_tree(&tree, &guard, |shared| {
            let pin = shared.pager.get(root, 0)?;
            shared.pager.write(&pin).unwrap();
            pin.with_bytes_mut(|bytes, _| bytes.copy_within(8..10, 10));
            shared.pager.unref_not_null(pin);
            Ok(())
        })
        .unwrap();
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[0, root],
                &mut counts,
                IntegrityOptions::new(1, &interrupt),
                &mut message
            )
            .unwrap(),
            1
        );
        assert_eq!(
            message,
            format!("Tree {root} page {root} cell 0: Rowid 1 out of order").as_bytes()
        );
        let mut calls = 0;
        let mut progress = || {
            calls += 1;
            assert!(tree.read_view(&guard).is_ok());
            true
        };
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, root],
                &mut counts,
                IntegrityOptions {
                    max_errors: 10,
                    interrupt: &interrupt,
                    progress: Some((NonZeroU32::new(1).unwrap(), &mut progress)),
                },
                &mut message
            )
            .unwrap_err()
            .code,
            ResultCode::INTERRUPT
        );
        assert_eq!(calls, 1);
        assert!(message.is_empty());
    }

    #[test]
    fn index_interior_delete_preserves_the_successor_and_count() {
        if !isolated("index_interior_delete_preserves_the_successor_and_count") {
            return;
        }
        let (locks, mut tree) = database(512, false);
        let guard = tree.enter(&locks).unwrap();
        let root = create_table(&tree, &guard, super::super::BTREE_BLOBKEY).unwrap();
        let info = Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: vec![KeyField {
                collation: KeyCollation::IntrinsicBinary,
                sort: SortFlags::default(),
            }],
        });
        let mut handle =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, Some(info)).unwrap();
        let mut unpack = |_: &KeyInfo, bytes: &[u8], values: &mut Vec<Value>| {
            values.push(Value::Integer(i64::from(bytes[2])));
            Ok(())
        };
        let mut compare = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            let [Value::Integer(value)] = key.fields else {
                unreachable!("test record must have one column")
            };
            Ok(i64::from(bytes[2]).cmp(value))
        };
        for key in 1..=120 {
            insert(
                &mut tree,
                &guard,
                &mut handle,
                &BtreePayload::Index {
                    encoded_key: &[2, 1, key],
                    unpacked_key: &[],
                },
                InsertHint {
                    flags: 0,
                    seek: Ordering::Equal,
                },
                Some(IndexRecordOps {
                    unpack: &mut unpack,
                    compare: &mut compare,
                }),
            )
            .unwrap();
        }
        let interrupt = InterruptFlag::default();
        assert_eq!(count(&tree, &guard, &handle, &interrupt).unwrap(), 120);
        assert!(!current(&handle.data.lock().unwrap()).unwrap().page.leaf);
        let removed = payload(&tree, &handle)[2];
        delete(&mut tree, &guard, &mut handle, BTREE_SAVEPOSITION, None).unwrap();
        assert_eq!(
            handle.next(&tree, &guard, 0, None).unwrap_err().code,
            ResultCode::MISUSE
        );
        let mut compare_during_restore = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            drop(tree.shared.state.try_lock().expect("no shared-state guard"));
            tree.read_view(&guard)?;
            compare(bytes, key)
        };
        assert_eq!(
            handle
                .next(
                    &tree,
                    &guard,
                    0,
                    Some(IndexRecordOps {
                        unpack: &mut unpack,
                        compare: &mut compare_during_restore,
                    }),
                )
                .unwrap(),
            CursorPosition::Row
        );
        assert_eq!(payload(&tree, &handle), [2, 1, removed + 1]);
        assert_eq!(count(&tree, &guard, &handle, &interrupt).unwrap(), 119);
        let (mut counts, mut message) = ([Value::Null, Value::Null], Vec::new());
        assert_eq!(
            integrity_check(
                &tree,
                &guard,
                &[1, root],
                &mut counts,
                IntegrityOptions::new(10, &interrupt),
                &mut message
            )
            .unwrap(),
            0,
            "{}",
            String::from_utf8_lossy(&message)
        );
        assert!(matches!(counts[1], Value::Integer(119)));
    }

    #[test]
    fn failed_version_upgrade_restores_wal_admission_and_keeps_header() {
        if !isolated("failed_version_upgrade_restores_wal_admission_and_keeps_header") {
            return;
        }
        let (locks, mut tree) = database(512, false);
        let guard = tree.enter(&locks).unwrap();
        assert_eq!(
            checkpoint(
                &tree,
                &guard,
                CheckpointMode::Passive,
                &InterruptFlag::default()
            )
            .unwrap_err()
            .code,
            ResultCode::LOCKED
        );
        let mut calls = Vec::new();
        set_version(&mut tree, &guard, 2, |_, mode| {
            calls.push(mode);
            Ok(())
        })
        .unwrap();
        assert_eq!(
            calls,
            [TransactionRequest::Read, TransactionRequest::Exclusive]
        );

        assert_eq!(
            set_version(&mut tree, &guard, 1, |tree, mode| {
                assert_ne!(tree.shared.state.lock().unwrap().flags & BTS_NO_WAL, 0);
                match mode {
                    TransactionRequest::Read => Ok(()),
                    _ => Err(DbError::new(ResultCode::BUSY, "test writer is busy")),
                }
            })
            .unwrap_err()
            .code,
            ResultCode::BUSY
        );
        with_tree(&tree, &guard, |shared| {
            assert_eq!(shared.flags & BTS_NO_WAL, 0);
            read_bytes(shared, page_one(shared)?, |bytes| {
                assert_eq!(&bytes[18..20], &[2, 2]);
                Ok(())
            })
        })
        .unwrap();
    }
}
