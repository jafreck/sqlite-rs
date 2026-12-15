//! Cursor operations used by the B-tree facade and the mutation code.

use super::page::{self, corrupt, get_and_init_page, IndexRecordOps};
use super::transaction::with_pager_busy;
use super::{BtCursor, Btree, CursorPosition, BTREE_FORDELETE, BTREE_SINGLE, BTREE_WRCSR};
use crate::btmutex::{BtreeGuard, BtreeLocks};
use crate::btreeint::{
    get_4byte, pointer_map_offset, BtSharedState, CellInfo, CursorData, CursorPage, CursorState,
    MemPage, StepDirection, TransactionState, BTCF_AT_LAST, BTCF_MULTIPLE,
    BTCF_PINNED, BTCF_VALID_NKEY, BTCF_VALID_OVFL, BTCF_WRITE_FLAG, BTCURSOR_MAX_DEPTH,
    BTS_READ_ONLY, PTRMAP_BTREE, PTRMAP_OVERFLOW2, PTRMAP_ROOTPAGE,
};
use crate::pager::{lock_database_file, DbPage, Pgno, PAGER_GET_READONLY};
use core::sqliteint::{BusyHandler, DbError, DbResult, KeyInfo, ResultCode, UnpackedRecord};
use core::util::{get_varint, varint_value};
use core::vdbemem::PayloadReader;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::ops::Range;
use std::sync::Arc;

/// The page-format implementation acquires and initializes the requested pin.
pub(super) type LoadPage = fn(&mut BtSharedState, Pgno, u8) -> DbResult<MemPage>;

/// The record implementation compares a packed cell against the unpacked key,
/// updating `equality_seen` even when a prefix match returns `default_order`.
pub type RecordCompare<'a> = dyn FnMut(&[u8], &mut UnpackedRecord<'_>) -> DbResult<Ordering> + 'a;

const MOVED: ResultCode = ResultCode(29);

/// Admit the owning connection for both private and shared-cache trees.
pub fn open_cursor(
    tree: &Btree,
    locks: &BtreeLocks,
    root: Pgno,
    write_flags: u8,
    key: Option<Arc<KeyInfo>>,
) -> DbResult<BtCursor> {
    let guard = tree.enter(locks)?;
    open_cursor_locked(tree, &guard, root, write_flags, key)
}

/// Open within an existing admission; the transaction layer owns table locks.
pub fn open_cursor_locked(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    root: Pgno,
    write_flags: u8,
    key: Option<Arc<KeyInfo>>,
) -> DbResult<BtCursor> {
    tree.binding.check(guard)?;
    if root == 0 {
        return Err(corrupt("zero B-tree root page"));
    }
    if !matches!(write_flags, 0 | BTREE_WRCSR) && write_flags != BTREE_WRCSR | BTREE_FORDELETE {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "invalid B-tree cursor flags",
        ));
    }
    let mut shared = tree.shared.state.lock().expect("B-tree data lock");
    let write = write_flags != 0;
    if write && shared.flags & BTS_READ_ONLY != 0 {
        return Err(DbError::new(ResultCode::READONLY, "read-only B-tree"));
    }
    if tree.state.transaction == TransactionState::None
        || (write && tree.state.transaction != TransactionState::Write)
        || shared.page_one.is_none()
    {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "B-tree cursor requires an active transaction",
        ));
    }
    let root = if root == 1 && shared.page_count == 0 {
        0
    } else {
        root
    };
    let mut flags = if write { BTCF_WRITE_FLAG } else { 0 };
    if write && shared.temp_space.is_empty() {
        // The first four bytes are reserved for an interior child pointer.
        let size = shared.geometry.page_size().get() as usize;
        shared.temp_space.try_reserve_exact(size)?;
        shared.temp_space.resize(size, 0);
    }
    for other in shared.cursors.iter().filter_map(|entry| entry.upgrade()) {
        let mut other = other.lock().expect("B-tree cursor lock");
        if other.root == root {
            other.flags |= BTCF_MULTIPLE;
            flags |= BTCF_MULTIPLE;
        }
    }
    shared.bind_cursor(
        tree,
        guard,
        CursorData {
            flags,
            pager_flags: if write { 0 } else { PAGER_GET_READONLY },
            root,
            integer_key: key.is_none(),
            key_info: key,
            ..CursorData::default()
        },
    )
}

/// Unlink and unpin the cursor. The facade closes the tree if this reports
/// that the last cursor on a single-cursor tree has closed.
pub fn close_cursor(tree: &Btree, guard: &BtreeGuard<'_>, cursor: BtCursor) -> DbResult<bool> {
    check_cursor(tree, guard, &cursor)?;
    let mut shared = tree.shared.state.lock().expect("B-tree data lock");
    let registration = Arc::downgrade(&cursor.data);
    shared
        .cursors
        .retain(|entry| !entry.ptr_eq(&registration) && entry.strong_count() != 0);
    // The consumed handle must release its pins before page one is unlocked.
    {
        let mut data = cursor.data.lock().expect("B-tree cursor lock");
        while let Some(page) = data.path.pop() {
            shared.pager.unref_not_null(page.page.page);
        }
        zero_cursor(&mut data);
    }
    if !shared.cursors.is_empty() {
        return Ok(false);
    }
    if shared.transaction == TransactionState::None {
        if let Some(page) = shared.page_one.take() {
            shared.pager.unref_page_one(&mut Some(page.page))?;
        }
    }
    Ok(shared.open_flags & BTREE_SINGLE != 0)
}

fn check_cursor(tree: &Btree, guard: &BtreeGuard<'_>, cursor: &BtCursor) -> DbResult<()> {
    tree.binding.check(guard)?;
    if cursor.binding.tree != tree.binding.tree
        || cursor.binding.connection != tree.binding.connection
    {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "cursor belongs to another B-tree",
        ));
    }
    Ok(())
}

fn with_cursor_state<T>(
    tree: &Btree,
    cursor: &BtCursor,
    access: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<T>,
) -> DbResult<T> {
    let mut shared = tree.shared.state.lock()?;
    let mut data = cursor.data.lock().expect("B-tree cursor lock");
    access(&mut shared, &mut data)
}

impl BtCursor {
    /// Prevent other cursors from saving this cursor's position while pinned.
    pub fn set_pinned(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        pinned: bool,
    ) -> DbResult<()> {
        check_cursor(tree, guard, self)?;
        let mut data = self.data.lock().expect("B-tree cursor lock");
        match (data.flags & BTCF_PINNED != 0, pinned) {
            (false, true) => pin(&mut data),
            (true, false) => unpin(&mut data),
            _ => {}
        }
        Ok(())
    }

    /// Replace the cursor hints, optionally discarding its current or saved position.
    /// Accepts zero, `BTREE_SEEK_EQ`, or `BTREE_BULKLOAD`.
    pub fn configure(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        clear: bool,
        hints: u8,
    ) -> DbResult<()> {
        self.with_admitted_state(tree, guard, |_, data| {
            if !page::valid_cursor_hint_flags(hints) {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "invalid B-tree cursor hints",
                ));
            }
            if clear {
                page::sqlite3_btree_clear_cursor(data);
            }
            page::sqlite3_btree_cursor_hint_flags(data, hints);
            Ok(())
        })
    }

    /// Estimate the row count from the current leaf and its ancestors without
    /// moving the cursor. Returns zero when unpositioned and -1 on an interior page.
    pub fn row_count_estimate(&self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<i64> {
        self.with_admitted_state(tree, guard, |_, data| Ok(row_count_estimate(data)))
    }

    /// Return the database size in bytes as an upper bound on record size.
    pub fn max_record_size(&self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<i64> {
        self.with_admitted_state(tree, guard, |shared, _| Ok(max_record_size(shared)))
    }

    /// Invalidate the current position and discard any saved key, even after a cursor fault.
    pub fn clear_position(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<()> {
        check_cursor(tree, guard, self)?;
        let mut data = self.data.lock().expect("B-tree cursor lock");
        page::sqlite3_btree_clear_cursor(&mut data);
        Ok(())
    }

    /// Check for content at the root without moving an already valid cursor.
    pub fn is_empty(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<bool> {
        self.with_admitted_state(tree, guard, |shared, data| {
            is_empty(shared, data, get_and_init_page)
        })
    }

    /// Position at the first row of the table or index.
    pub fn first(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<CursorPosition> {
        self.with_admitted_state(tree, guard, |shared, data| {
            first(shared, data, get_and_init_page)
        })
    }

    /// Position at the last row of the table or index.
    pub fn last(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<CursorPosition> {
        self.with_admitted_state(tree, guard, |shared, data| {
            last(shared, data, get_and_init_page)
        })
    }

    /// Advance one row. A saved index position needs `index` to restore it;
    /// table cursors can always pass `None`.
    pub fn next(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        flags: u8,
        index: Option<IndexRecordOps<'_>>,
    ) -> DbResult<CursorPosition> {
        self.step(tree, guard, flags, index, StepDirection::Next)
    }

    /// Move back one row, with the same restore requirements as [`Self::next`].
    pub fn previous(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        flags: u8,
        index: Option<IndexRecordOps<'_>>,
    ) -> DbResult<CursorPosition> {
        self.step(tree, guard, flags, index, StepDirection::Previous)
    }

    /// Compare the positioned rowid with `rowid`, or return `Less` with
    /// [`Self::eof`] true if the table is empty.
    pub fn seek_table(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        rowid: i64,
        bias_right: bool,
    ) -> DbResult<Ordering> {
        self.with_admitted_state(tree, guard, |shared, data| {
            seek_table(shared, data, rowid, bias_right, get_and_init_page)
        })
    }

    /// Seek an unpacked index key without lending storage's page loader.
    pub fn seek_index(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        key: &mut UnpackedRecord<'_>,
        compare: &mut RecordCompare<'_>,
    ) -> DbResult<Ordering> {
        self.with_admitted_state(tree, guard, |_, _| Ok(()))?;
        page::with_page_diagnostics(|| {
            seek_index(tree, guard, self, key, get_and_init_page, compare)
        })
    }

    /// Restore a saved position. Returns true if the cursor no longer points
    /// to its original row. A saved index position needs record operations.
    pub fn restore(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        index: Option<IndexRecordOps<'_>>,
    ) -> DbResult<bool> {
        self.with_admitted_state(tree, guard, |_, data| {
            if matches!(data.state, CursorState::RequireSeek { .. })
                && data.key_info.is_some()
                && index.is_none()
            {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "index cursor restore requires record operations",
                ));
            }
            Ok(())
        })?;
        page::sqlite3_btree_cursor_restore(tree, guard, self, get_and_init_page, index, None)
    }

    /// Return whether the cursor is not positioned on a row.
    pub fn eof(&self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<bool> {
        self.with_admitted_state(tree, guard, |_, data| Ok(eof(data)))
    }

    /// Read the rowid of the current table row.
    pub fn integer_key(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<i64> {
        self.with_positioned_state(tree, guard, |shared, data| integer_key(shared, data))
    }

    /// Return the payload length of the current row, including overflow bytes.
    pub fn payload_size(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<u32> {
        self.with_positioned_state(tree, guard, |shared, data| payload_size(shared, data))
    }

    /// Return the database-file byte offset of the current row's payload start.
    pub fn payload_offset(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<u64> {
        self.with_positioned_state(tree, guard, |shared, data| offset(shared, data))
    }

    /// Return the number of payload bytes on the current page, without reading overflow pages.
    pub fn local_payload_size(&mut self, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<u32> {
        self.with_positioned_state(tree, guard, |shared, data| {
            with_local_payload(shared, data, |bytes| bytes.len() as u32)
        })
    }

    /// Read the on-page record prefix together with the total payload size.
    /// The callback must not reenter storage or invoke application code.
    pub fn with_record_prefix<T>(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        read: impl FnOnce(u32, &[u8]) -> DbResult<T>,
    ) -> DbResult<T> {
        self.with_positioned_state(tree, guard, |shared, data| {
            with_payload_prefix(shared, data, read)?
        })
    }

    /// Copy an in-bounds range of the current row's payload, without restoring
    /// a moved cursor or lending a view of a pinned page to the caller.
    pub fn read_payload(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        offset: u32,
        output: &mut [u8],
    ) -> DbResult<()> {
        self.with_positioned_state(tree, guard, |shared, data| {
            read_payload(shared, data, offset, output)
        })
    }

    /// Read from a valid row. If the position had to be restored, report a
    /// moved or missing row without writing to `output`.
    pub fn read_payload_checked(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        offset: u32,
        output: &mut [u8],
        index: Option<IndexRecordOps<'_>>,
    ) -> DbResult<()> {
        let needs_restore = self.with_admitted_state(tree, guard, |shared, data| {
            if matches!(data.state, CursorState::RequireSeek { .. }) {
                Ok(true)
            } else {
                read_payload_checked(shared, data, offset, output, no_restore).map(|()| false)
            }
        })?;
        if needs_restore {
            self.restore(tree, guard, index)?;
            return self.with_admitted_state(tree, guard, |_, data| moved_payload_result(data));
        }
        Ok(())
    }

    fn with_admitted_state<T>(
        &self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        access: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<T>,
    ) -> DbResult<T> {
        check_cursor(tree, guard, self)?;
        page::with_page_diagnostics(|| {
            with_cursor_state(tree, self, |shared, data| {
                if let CursorState::Fault(error) = &data.state {
                    return Err(error.clone());
                }
                if tree.state.transaction == TransactionState::None || shared.page_one.is_none() {
                    return Err(DbError::new(
                        ResultCode::MISUSE,
                        "B-tree cursor requires an active transaction",
                    ));
                }
                access(shared, data)
            })
        })
    }

    fn with_positioned_state<T>(
        &self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        access: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<T>,
    ) -> DbResult<T> {
        self.with_admitted_state(tree, guard, |shared, data| {
            if !is_valid(data) {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "B-tree cursor is not positioned on a row",
                ));
            }
            access(shared, data)
        })
    }

    fn step(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        flags: u8,
        index: Option<IndexRecordOps<'_>>,
        direction: StepDirection,
    ) -> DbResult<CursorPosition> {
        let advance = |shared: &mut BtSharedState, data: &mut CursorData| match direction {
            StepDirection::Next => next(shared, data, flags, get_and_init_page, no_restore),
            StepDirection::Previous => previous(shared, data, flags, get_and_init_page, no_restore),
        };
        page::with_page_diagnostics(|| {
            if let Some(position) = self.with_admitted_state(tree, guard, |shared, data| {
                if !matches!(data.state, CursorState::RequireSeek { .. }) {
                    return advance(shared, data).map(Some);
                }
                if data.key_info.is_some() && index.is_none() {
                    return Err(DbError::new(
                        ResultCode::MISUSE,
                        "index cursor restore requires record operations",
                    ));
                }
                Ok(None)
            })? {
                return Ok(position);
            }
            // Restoring an index position can invoke reentrant collations.
            page::restore_cursor_position(tree, guard, self, get_and_init_page, index, None)?;
            self.with_admitted_state(tree, guard, advance)
        })
    }
}

pub const fn cursor_size() -> usize {
    (std::mem::size_of::<CursorData>() + 7) & !7
}

pub fn zero_cursor(cursor: &mut CursorData) {
    *cursor = CursorData::default();
}

fn current(cursor: &CursorData) -> DbResult<&CursorPage> {
    cursor
        .path
        .pages()
        .last()
        .ok_or_else(|| corrupt("missing cursor page"))
}

fn set_index(cursor: &mut CursorData, index: u16) -> DbResult<()> {
    cursor
        .path
        .pages_mut()
        .last_mut()
        .ok_or_else(|| corrupt("missing cursor page"))?
        .index = index;
    invalidate_cell(cursor);
    Ok(())
}

fn invalidate_cell(cursor: &mut CursorData) {
    cursor.cell = None;
    cursor.flags &= !(BTCF_VALID_NKEY | BTCF_VALID_OVFL);
}

fn usable_page(bytes: &[u8], usable: usize) -> DbResult<&[u8]> {
    bytes
        .get(..usable)
        .ok_or_else(|| corrupt("short B-tree page"))
}

fn with_page_bytes<T>(
    shared: &BtSharedState,
    page: &DbPage,
    read: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    let mut read = Some(read);
    let mut result = None;
    shared.pager.with_page_data(page, &mut |bytes| {
        result = Some(read.take().expect("one page data view")(bytes));
    })?;
    result.expect("pager supplied a page data view")
}

/// Store the page-format initialization bit with the cached image, not the
/// cursor pin. Page-format initialization and page reuse/reinitialization
/// must update the bit, including when they occur outside cursor traversal.
pub(crate) fn set_cached_page_initialized(page: &DbPage, initialized: bool) {
    page.with_bytes_mut(|_, extra| extra[0] = u8::from(initialized));
}

fn load_cursor_page(
    shared: &mut BtSharedState,
    page: Pgno,
    flags: u8,
    load: LoadPage,
) -> DbResult<MemPage> {
    let page = load(shared, page, flags)?;
    set_cached_page_initialized(&page.page, page.initialized);
    Ok(page)
}

fn cached_page_initialized(shared: &BtSharedState, page: &DbPage) -> DbResult<bool> {
    let mut initialized = false;
    shared.pager.with_page_extra(page, &mut |extra| {
        initialized = extra[0] != 0;
    })?;
    Ok(initialized)
}

fn cell_offset(page: &MemPage, index: u16, bytes: &[u8]) -> DbResult<usize> {
    checked_cell_offset(page, index, bytes).map_err(corrupt)
}

fn checked_cell_offset(page: &MemPage, index: u16, bytes: &[u8]) -> Result<usize, &'static str> {
    if !page.initialized || index >= page.cell_count {
        return Err("invalid B-tree cell index");
    }
    let slot = usize::from(page.cell_offset) + 2 * usize::from(index);
    let pointer = bytes
        .get(slot..slot + 2)
        .ok_or("truncated cell pointer array")?;
    let offset = u16::from_be_bytes([pointer[0], pointer[1]]);
    let offset = usize::from(offset & page.page_mask);
    let end = usize::from(page.cell_offset) + 2 * usize::from(page.cell_count);
    if offset < end || offset >= bytes.len() {
        return Err("invalid B-tree cell offset");
    }
    Ok(offset)
}

fn parse_cell(position: &CursorPage, bytes: &[u8]) -> DbResult<CellInfo> {
    let CursorPage { page, index } = position;
    let start = cell_offset(page, *index, bytes)?;
    let mut info = (page.parse_cell)(page, &bytes[start..])?;
    // The parser sees a cell slice; cached cursor offsets address the pin.
    info.payload_offset = info
        .payload_offset
        .checked_add(start)
        .ok_or_else(|| corrupt("invalid B-tree payload offset"))?;
    Ok(info)
}

fn get_cell_info(shared: &BtSharedState, cursor: &mut CursorData) -> DbResult<CellInfo> {
    if !is_valid(cursor) {
        return Err(corrupt("cursor is not positioned on a row"));
    }
    let position = current(cursor)?;
    let info = with_page_bytes(shared, &position.page.page, |bytes| {
        let bytes = usable_page(bytes, shared.geometry.usable_size() as usize)?;
        if let Some(info) = cursor.cell {
            #[cfg(debug_assertions)]
            {
                let actual = parse_cell(position, bytes)?;
                debug_assert_eq!(
                    (
                        info.key,
                        info.payload_offset,
                        info.payload_size,
                        info.local_size,
                        info.cell_size
                    ),
                    (
                        actual.key,
                        actual.payload_offset,
                        actual.payload_size,
                        actual.local_size,
                        actual.cell_size
                    ),
                    "B-tree cursor cell cache must be invalidated on mutation"
                );
            }
            Ok(info)
        } else {
            parse_cell(position, bytes)
        }
    })?;
    cursor.cell = Some(info);
    cursor.flags |= BTCF_VALID_NKEY;
    Ok(info)
}

pub fn is_valid(cursor: &CursorData) -> bool {
    matches!(cursor.state, CursorState::Valid)
}

pub fn eof(cursor: &CursorData) -> bool {
    !is_valid(cursor)
}

pub fn pin(cursor: &mut CursorData) {
    assert_eq!(cursor.flags & BTCF_PINNED, 0);
    cursor.flags |= BTCF_PINNED;
}

pub fn unpin(cursor: &mut CursorData) {
    assert_ne!(cursor.flags & BTCF_PINNED, 0);
    cursor.flags &= !BTCF_PINNED;
}

pub fn integer_key(shared: &BtSharedState, cursor: &mut CursorData) -> DbResult<i64> {
    if !cursor.integer_key {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "integer key requires a table cursor",
        ));
    }
    Ok(get_cell_info(shared, cursor)?.key)
}

pub fn offset(shared: &BtSharedState, cursor: &mut CursorData) -> DbResult<u64> {
    let info = get_cell_info(shared, cursor)?;
    let page = current(cursor)?.page.page.try_header()?.pgno;
    Ok(
        u64::from(page - 1) * u64::from(shared.geometry.page_size().get())
            + info.payload_offset as u64,
    )
}

pub fn payload_size(shared: &BtSharedState, cursor: &mut CursorData) -> DbResult<u32> {
    Ok(get_cell_info(shared, cursor)?.payload_size)
}

pub fn max_record_size(shared: &BtSharedState) -> i64 {
    i64::from(shared.geometry.page_size().get()) * i64::from(shared.page_count)
}

pub fn row_count_estimate(cursor: &CursorData) -> i64 {
    if eof(cursor) {
        return 0;
    }
    match cursor.path.pages().split_last() {
        Some((last, parents)) if last.page.leaf => parents
            .iter()
            .fold(i64::from(last.page.cell_count), |n, parent| {
                n.wrapping_mul(i64::from(parent.page.cell_count) + 1)
            }),
        _ => -1,
    }
}

fn child_number(shared: &BtSharedState, parent: &CursorPage, index: u16) -> DbResult<Pgno> {
    let page = &parent.page;
    if page.leaf || !page.initialized || index > page.cell_count {
        return Err(corrupt("invalid B-tree child index"));
    }
    with_page_bytes(shared, &page.page, |bytes| {
        let bytes = usable_page(bytes, shared.geometry.usable_size() as usize)?;
        let offset = if index == page.cell_count {
            usize::from(page.header_offset) + 8
        } else {
            cell_offset(page, index, bytes)?
        };
        get_4byte(
            bytes
                .get(offset..)
                .ok_or_else(|| corrupt("missing B-tree child pointer"))?,
        )
    })
}

fn move_to_child(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    index: u16,
    load: LoadPage,
) -> DbResult<()> {
    if cursor.path.pages().len() >= BTCURSOR_MAX_DEPTH {
        return Err(corrupt("B-tree cursor exceeds maximum depth"));
    }
    let number = child_number(shared, current(cursor)?, index)?;
    if number == 0 || number > shared.page_count {
        return Err(corrupt("B-tree child outside database"));
    }
    set_index(cursor, index)?;
    let page = load_cursor_page(shared, number, cursor.pager_flags, load)?;
    if !page.initialized || page.cell_count == 0 || page.integer_key != cursor.integer_key {
        shared.pager.unref_not_null(page.page);
        return Err(corrupt("invalid B-tree child page"));
    }
    cursor.path.push(CursorPage { page, index: 0 })
}

fn move_to_parent(shared: &mut BtSharedState, cursor: &mut CursorData) -> DbResult<()> {
    if cursor.path.pages().len() < 2 {
        return Err(corrupt("missing B-tree parent page"));
    }
    let child = cursor.path.pop().expect("child page");
    #[cfg(debug_assertions)]
    let check = {
        let parent = current(cursor)?;
        child_number(shared, parent, parent.index).and_then(|number| {
            if child.page.page.try_header()?.pgno == number {
                Ok(())
            } else {
                Err(corrupt("B-tree parent no longer references cursor child"))
            }
        })
    };
    shared.pager.unref_not_null(child.page.page);
    invalidate_cell(cursor);
    #[cfg(debug_assertions)]
    check?;
    Ok(())
}

fn move_to_root(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    load: LoadPage,
) -> DbResult<CursorPosition> {
    if cursor.root == 0 {
        cursor.state = CursorState::Invalid;
        cursor.flags &= !BTCF_AT_LAST;
        invalidate_cell(cursor);
        return Ok(CursorPosition::End);
    }
    if let CursorState::Fault(error) = &cursor.state {
        return Err(error.clone());
    }
    if matches!(cursor.state, CursorState::RequireSeek { .. }) {
        cursor.saved_key = None;
    }
    cursor.state = CursorState::Invalid;
    cursor.flags &= !BTCF_AT_LAST;
    invalidate_cell(cursor);
    while cursor.path.pages().len() > 1 {
        let page = cursor.path.pop().expect("descendant page");
        shared.pager.unref_not_null(page.page.page);
    }
    if cursor.path.pages().is_empty() {
        if cursor.root > shared.page_count {
            return Err(corrupt("B-tree root outside database"));
        }
        let page = load_cursor_page(shared, cursor.root, cursor.pager_flags, load)?;
        cursor.path.push(CursorPage { page, index: 0 })?;
    }
    set_index(cursor, 0)?;
    let root = &current(cursor)?.page;
    let integer_key = root.integer_key;
    let count = root.cell_count;
    let leaf = root.leaf;
    if !root.initialized || integer_key != cursor.key_info.is_none() {
        return Err(corrupt("B-tree root has the wrong page type"));
    }
    cursor.integer_key = integer_key;
    if leaf && count == 0 {
        return Ok(CursorPosition::End);
    }
    if count == 0 {
        if cursor.root != 1 {
            return Err(corrupt("empty interior B-tree root other than page one"));
        }
        move_to_child(shared, cursor, 0, load)?;
    }
    cursor.state = CursorState::Valid;
    Ok(CursorPosition::Row)
}

fn move_to_leftmost(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    load: LoadPage,
) -> DbResult<CursorPosition> {
    while !current(cursor)?.page.leaf {
        let index = current(cursor)?.index;
        move_to_child(shared, cursor, index, load)?;
    }
    Ok(CursorPosition::Row)
}

fn move_to_rightmost(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    load: LoadPage,
) -> DbResult<CursorPosition> {
    while !current(cursor)?.page.leaf {
        let index = current(cursor)?.page.cell_count;
        move_to_child(shared, cursor, index, load)?;
    }
    let count = current(cursor)?.page.cell_count;
    set_index(
        cursor,
        count
            .checked_sub(1)
            .ok_or_else(|| corrupt("empty B-tree leaf"))?,
    )?;
    Ok(CursorPosition::Row)
}

pub(super) fn first(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    load: LoadPage,
) -> DbResult<CursorPosition> {
    match move_to_root(shared, cursor, load)? {
        CursorPosition::End => Ok(CursorPosition::End),
        CursorPosition::Row => move_to_leftmost(shared, cursor, load),
    }
}

pub(super) fn is_empty(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    load: LoadPage,
) -> DbResult<bool> {
    Ok(!is_valid(cursor) && move_to_root(shared, cursor, load)? == CursorPosition::End)
}

fn last(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    load: LoadPage,
) -> DbResult<CursorPosition> {
    if is_valid(cursor) && cursor.flags & BTCF_AT_LAST != 0 {
        return Ok(CursorPosition::Row);
    }
    if move_to_root(shared, cursor, load)? == CursorPosition::End {
        return Ok(CursorPosition::End);
    }
    let result = move_to_rightmost(shared, cursor, load)?;
    cursor.flags |= BTCF_AT_LAST;
    Ok(result)
}

fn step_start(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    direction: StepDirection,
    restore: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<()>,
) -> DbResult<Option<CursorPosition>> {
    if let CursorState::Fault(error) = &cursor.state {
        return Err(error.clone());
    }
    if matches!(cursor.state, CursorState::RequireSeek { .. }) {
        restore(shared, cursor)?;
    }
    match cursor.state {
        CursorState::Valid => Ok(None),
        CursorState::Invalid => Ok(Some(CursorPosition::End)),
        CursorState::SkipNext(skip) => {
            cursor.state = CursorState::Valid;
            Ok((skip == direction).then_some(CursorPosition::Row))
        }
        CursorState::Fault(ref error) => Err(error.clone()),
        CursorState::RequireSeek { .. } => Err(corrupt("cursor restore did not reposition")),
    }
}

fn next(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    _flags: u8,
    load: LoadPage,
    restore: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<()>,
) -> DbResult<CursorPosition> {
    invalidate_cell(cursor);
    if let Some(position) = step_start(shared, cursor, StepDirection::Next, restore)? {
        return Ok(position);
    }
    loop {
        let page = current(cursor)?;
        let next = page
            .index
            .checked_add(1)
            .ok_or_else(|| corrupt("invalid cursor index"))?;
        let count = page.page.cell_count;
        if !page.page.initialized {
            return Err(corrupt("uninitialized B-tree page"));
        }
        if !page.page.leaf {
            if next > count {
                return Err(corrupt("invalid interior cursor index"));
            }
            move_to_child(shared, cursor, next, load)?;
            return move_to_leftmost(shared, cursor, load);
        }
        set_index(cursor, next)?;
        if next < count {
            return Ok(CursorPosition::Row);
        }
        loop {
            if cursor.path.pages().len() == 1 {
                cursor.state = CursorState::Invalid;
                return Ok(CursorPosition::End);
            }
            move_to_parent(shared, cursor)?;
            let parent = current(cursor)?;
            if parent.index < parent.page.cell_count {
                break;
            }
        }
        if !cursor.integer_key {
            return Ok(CursorPosition::Row);
        }
    }
}

pub(super) fn previous(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    _flags: u8,
    load: LoadPage,
    restore: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<()>,
) -> DbResult<CursorPosition> {
    invalidate_cell(cursor);
    cursor.flags &= !BTCF_AT_LAST;
    if let Some(position) = step_start(shared, cursor, StepDirection::Previous, restore)? {
        return Ok(position);
    }
    let page = current(cursor)?;
    if !page.page.initialized {
        return Err(corrupt("uninitialized B-tree page"));
    }
    if !page.page.leaf {
        move_to_child(shared, cursor, page.index, load)?;
        return move_to_rightmost(shared, cursor, load);
    }
    while current(cursor)?.index == 0 {
        if cursor.path.pages().len() == 1 {
            cursor.state = CursorState::Invalid;
            return Ok(CursorPosition::End);
        }
        move_to_parent(shared, cursor)?;
    }
    let index = current(cursor)?.index - 1;
    set_index(cursor, index)?;
    if cursor.integer_key && !current(cursor)?.page.leaf {
        move_to_child(shared, cursor, index, load)?;
        return move_to_rightmost(shared, cursor, load);
    }
    Ok(CursorPosition::Row)
}

fn rowid_at(page: &MemPage, bytes: &[u8], index: u16) -> DbResult<i64> {
    let offset = cell_offset(page, index, bytes)? + usize::from(page.child_pointer_size);
    let mut body = bytes
        .get(offset..)
        .ok_or_else(|| corrupt("truncated table cell"))?;
    if page.integer_key_leaf {
        let end = body
            .iter()
            .position(|b| *b < 0x80)
            .ok_or_else(|| corrupt("truncated table payload length"))?;
        body = &body[end + 1..];
    }
    varint_value(body)
}

// SQLite keeps the last cell it compared on a leaf miss, not necessarily
// the lower bound. The lower bound is the child slot on an interior miss.
fn search_page(
    count: u16,
    bias_right: bool,
    mut compare: impl FnMut(u16) -> DbResult<Ordering>,
) -> DbResult<(u16, u16, Ordering)> {
    let (mut lower, mut upper) = (0, count);
    let last = count
        .checked_sub(1)
        .ok_or_else(|| corrupt("empty B-tree search page"))?;
    let mut index = if bias_right { last } else { last / 2 };
    loop {
        let order = compare(index)?;
        match order {
            Ordering::Equal => return Ok((index, index, order)),
            Ordering::Less => lower = index + 1,
            Ordering::Greater => upper = index,
        }
        if lower >= upper {
            return Ok((index, lower, order));
        }
        index = lower + (upper - lower - 1) / 2;
    }
}

pub(super) fn seek_table(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    rowid: i64,
    bias_right: bool,
    load: LoadPage,
) -> DbResult<Ordering> {
    if cursor.key_info.is_some() {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "table seek on index cursor",
        ));
    }
    if is_valid(cursor) && cursor.cell.is_some() {
        let cell = get_cell_info(shared, cursor)?;
        if cell.key == rowid {
            return Ok(Ordering::Equal);
        }
        if cell.key < rowid && cursor.flags & BTCF_AT_LAST != 0 {
            return Ok(Ordering::Less);
        }
        if cell.key.checked_add(1) == Some(rowid)
            && next(shared, cursor, 0, load, no_restore)? == CursorPosition::Row
            && integer_key(shared, cursor)? == rowid
        {
            return Ok(Ordering::Equal);
        }
    }
    if move_to_root(shared, cursor, load)? == CursorPosition::End {
        return Ok(Ordering::Less);
    }
    loop {
        let page = &current(cursor)?.page;
        let (index, child, result) = with_page_bytes(shared, &page.page, |bytes| {
            let bytes = usable_page(bytes, shared.geometry.usable_size() as usize)?;
            search_page(page.cell_count, bias_right, |index| {
                Ok(rowid_at(page, bytes, index)?.cmp(&rowid))
            })
        })?;
        if page.leaf {
            set_index(cursor, index)?;
            return Ok(result);
        }
        move_to_child(shared, cursor, child, load)?;
    }
}

fn no_restore(_: &mut BtSharedState, _: &mut CursorData) -> DbResult<()> {
    Err(corrupt("unexpected cursor restore"))
}

enum Payload<'a> {
    Read(&'a mut [u8]),
    Write(&'a [u8]),
}

impl Payload<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Read(out) => out.len(),
            Self::Write(input) => input.len(),
        }
    }
}

fn copy_payload(
    shared: &mut BtSharedState,
    page: &DbPage,
    page_range: Range<usize>,
    buffer: &mut Payload<'_>,
    start: usize,
) -> DbResult<()> {
    let end = start + page_range.len();
    match buffer {
        Payload::Read(output) => with_page_bytes(shared, page, |bytes| {
            let data = bytes
                .get(page_range)
                .ok_or_else(|| corrupt("payload exceeds page"))?;
            output[start..end].copy_from_slice(data);
            Ok(())
        }),
        Payload::Write(input) => {
            shared.pager.write(page)?;
            page.with_bytes_mut(|bytes, _| {
                let data = bytes
                    .get_mut(page_range)
                    .ok_or_else(|| corrupt("payload exceeds page"))?;
                data.copy_from_slice(&input[start..end]);
                Ok(())
            })
        }
    }
}

fn overflow_link(shared: &BtSharedState, page: &DbPage, offset: usize) -> DbResult<Pgno> {
    with_page_bytes(shared, page, |bytes| {
        get_4byte(
            bytes
                .get(offset..)
                .ok_or_else(|| corrupt("truncated overflow link"))?,
        )
    })
}

fn get_overflow_page(shared: &mut BtSharedState, page: Pgno) -> DbResult<Pgno> {
    let geometry = shared.geometry;
    if shared.auto_vacuum {
        let mut guess = page.saturating_add(1);
        while guess > page
            && (geometry.is_pointer_map_page(guess) || guess == geometry.pending_byte_page())
        {
            let Some(next) = guess.checked_add(1) else {
                break;
            };
            guess = next;
        }
        if guess > page && guess <= shared.page_count {
            let map = geometry.pointer_map_page(guess);
            let offset = pointer_map_offset(map, guess)?;
            let pin = shared.pager.get(map, PAGER_GET_READONLY)?;
            let result = with_page_bytes(shared, &pin, |bytes| {
                let bytes = usable_page(bytes, geometry.usable_size() as usize)?;
                let entry = bytes
                    .get(offset..offset + 5)
                    .ok_or_else(|| corrupt("truncated overflow pointer-map entry"))?;
                let kind = entry[0];
                if !(PTRMAP_ROOTPAGE..=PTRMAP_BTREE).contains(&kind) {
                    return Err(corrupt("invalid overflow pointer-map entry"));
                }
                Ok(kind == PTRMAP_OVERFLOW2 && get_4byte(&entry[1..])? == page)
            });
            shared.pager.unref_not_null(pin);
            if result? {
                return Ok(guess);
            }
        }
    }
    let pin = shared.pager.get(page, PAGER_GET_READONLY)?;
    let result = overflow_link(shared, &pin, 0);
    shared.pager.unref_not_null(pin);
    result
}

fn read_overflow_direct(
    shared: &mut BtSharedState,
    page: Pgno,
    output: &mut [u8],
    start: usize,
    len: usize,
) -> DbResult<Option<Pgno>> {
    if start < 4 || !shared.pager.direct_read_ok(page)? {
        return Ok(None);
    }
    let file = shared
        .pager
        .file()
        .ok_or_else(|| corrupt("missing file for direct overflow read"))?;
    let offset = u64::from(page - 1) * u64::from(shared.geometry.page_size().get());
    let buffer = &mut output[start - 4..start + len];
    let mut saved = [0; 4];
    saved.copy_from_slice(&buffer[..4]);
    let result = lock_database_file(file).and_then(|mut file| file.read(offset, buffer));
    let next = get_4byte(buffer);
    buffer[..4].copy_from_slice(&saved);
    result?;
    next.map(Some)
}

fn access_payload(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    offset: u32,
    mut buffer: Payload<'_>,
) -> DbResult<()> {
    let usable = shared.geometry.usable_size() as usize;
    let cell = get_cell_info(shared, cursor)?;
    let local = cell.local_payload_range()?;
    let writing = matches!(buffer, Payload::Write(_));
    let mut offset = offset as usize;
    let mut written = 0;
    if offset > cell.payload_size as usize || buffer.len() > cell.payload_size as usize - offset {
        return Err(corrupt("payload request exceeds record size"));
    }
    if local.end > usable {
        return Err(corrupt("local B-tree payload exceeds usable bytes"));
    }
    if offset < local.len() {
        let page = &current(cursor)?.page.page;
        written = buffer.len().min(local.len() - offset);
        let start = local.start + offset;
        copy_payload(shared, page, start..start + written, &mut buffer, 0)?;
    }
    if written == buffer.len() {
        return Ok(());
    }
    offset = offset.saturating_sub(local.len());
    if local.end + 4 > usable {
        return Err(corrupt("overflow link exceeds usable B-tree page"));
    }
    let first_page = overflow_link(shared, &current(cursor)?.page.page, local.end)?;
    let capacity = usable - 4;
    let pages = (cell.payload_size as usize - local.len()).div_ceil(capacity);
    if cursor.flags & BTCF_VALID_OVFL == 0 {
        cursor.overflow.clear();
        cursor.overflow.try_reserve(pages)?;
        cursor.overflow.resize(pages, 0);
        cursor.flags |= BTCF_VALID_OVFL;
    }
    if cursor.overflow.len() != pages
        || (cursor.overflow[0] != 0 && cursor.overflow[0] != first_page)
    {
        return Err(corrupt("inconsistent overflow page cache"));
    }
    let wanted = offset / capacity;
    let (mut index, mut page) = if cursor.overflow[wanted] == 0 {
        (0, first_page)
    } else {
        offset %= capacity;
        (wanted, cursor.overflow[wanted])
    };
    while written < buffer.len() {
        if page == 0 || page > shared.page_count || index >= pages {
            return Err(corrupt("invalid or prematurely terminated overflow chain"));
        }
        cursor.overflow[index] = page;
        let next;
        if offset >= capacity {
            next = match cursor.overflow.get(index + 1).copied() {
                Some(cached) if cached != 0 => cached,
                _ => get_overflow_page(shared, page)?,
            };
            offset -= capacity;
        } else {
            let len = (buffer.len() - written).min(capacity - offset);
            let direct = match &mut buffer {
                Payload::Read(output) if offset == 0 => {
                    read_overflow_direct(shared, page, output, written, len)?
                }
                _ => None,
            };
            next = if let Some(next) = direct {
                next
            } else {
                let pin = shared
                    .pager
                    .get(page, if writing { 0 } else { PAGER_GET_READONLY })?;
                let result = (|| {
                    if writing
                        && (shared.pager.page_refcount(&pin) != 1
                            || cached_page_initialized(shared, &pin)?)
                    {
                        return Err(corrupt("overflow write targets a pinned or B-tree page"));
                    }
                    let next = overflow_link(shared, &pin, 0)?;
                    let start = offset + 4;
                    copy_payload(shared, &pin, start..start + len, &mut buffer, written)?;
                    Ok(next)
                })();
                shared.pager.unref_not_null(pin);
                result?
            };
            written += len;
            offset = 0;
        }
        page = next;
        index += 1;
    }
    Ok(())
}

pub fn read_payload(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    offset: u32,
    output: &mut [u8],
) -> DbResult<()> {
    access_payload(shared, cursor, offset, Payload::Read(output))
}

/// Overwrite an already-positioned row after the mutation layer has checked
/// write admission and saved conflicting cursor positions.
pub fn overwrite_payload(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    offset: u32,
    input: &[u8],
) -> DbResult<()> {
    access_payload(shared, cursor, offset, Payload::Write(input))
}

fn read_payload_checked(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    offset: u32,
    output: &mut [u8],
    restore: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<()>,
) -> DbResult<()> {
    match &cursor.state {
        CursorState::Valid => return read_payload(shared, cursor, offset, output),
        CursorState::Fault(error) => return Err(error.clone()),
        CursorState::RequireSeek { .. } => restore(shared, cursor)?,
        CursorState::Invalid | CursorState::SkipNext(_) => (),
    }
    moved_payload_result(cursor)
}

fn moved_payload_result(cursor: &CursorData) -> DbResult<()> {
    if is_valid(cursor) {
        Err(DbError::new(MOVED, "B-tree payload cursor moved"))
    } else {
        Err(DbError::new(
            ResultCode::ABORT,
            "B-tree payload row no longer exists",
        ))
    }
}

/// The supplied closure is scoped to the page pin and must not reenter the
/// pager or invoke application callbacks.
pub fn with_local_payload<T>(
    shared: &BtSharedState,
    cursor: &mut CursorData,
    read: impl FnOnce(&[u8]) -> T,
) -> DbResult<T> {
    with_payload_prefix(shared, cursor, |_, bytes| read(bytes))
}

fn with_payload_prefix<T>(
    shared: &BtSharedState,
    cursor: &mut CursorData,
    read: impl FnOnce(u32, &[u8]) -> T,
) -> DbResult<T> {
    let usable = shared.geometry.usable_size() as usize;
    let info = get_cell_info(shared, cursor)?;
    let range = info.local_payload_range()?;
    with_page_bytes(shared, &current(cursor)?.page.page, |bytes| {
        let bytes = usable_page(bytes, usable)?;
        let start = range.start.min(bytes.len());
        Ok(read(
            info.payload_size,
            &bytes[start..range.end.min(bytes.len())],
        ))
    })
}

/// Value-layer access keeps the cursor positioned without lending its cache
/// guard across the fallback read of overflow pages.
pub struct CursorPayloadReader<'a> {
    tree: &'a Btree,
    guard: &'a BtreeGuard<'a>,
    cursor: RefCell<&'a mut BtCursor>,
    local: Vec<u8>,
    bound: u64,
}

impl<'a> CursorPayloadReader<'a> {
    pub fn new(
        tree: &'a Btree,
        guard: &'a BtreeGuard<'a>,
        cursor: &'a mut BtCursor,
    ) -> DbResult<Self> {
        let (local, bound) = cursor.with_positioned_state(tree, guard, |shared, data| {
            with_local_payload(shared, data, |bytes| {
                let mut local = Vec::new();
                local.try_reserve_exact(bytes.len())?;
                local.extend_from_slice(bytes);
                Ok::<_, DbError>((local, max_record_size(shared) as u64))
            })?
        })?;
        Ok(Self {
            tree,
            guard,
            bound,
            local,
            cursor: RefCell::new(cursor),
        })
    }

    /// Read into an owned value without copying the on-page prefix first.
    pub fn for_owned_read(
        tree: &'a Btree,
        guard: &'a BtreeGuard<'a>,
        cursor: &'a mut BtCursor,
    ) -> DbResult<Self> {
        let bound = cursor.with_positioned_state(tree, guard, |shared, _| {
            Ok(max_record_size(shared) as u64)
        })?;
        Ok(Self {
            tree,
            guard,
            bound,
            local: Vec::new(),
            cursor: RefCell::new(cursor),
        })
    }
}

impl PayloadReader for CursorPayloadReader<'_> {
    fn max_record_size(&self) -> u64 {
        self.bound
    }

    fn local_payload(&self) -> &[u8] {
        &self.local
    }

    fn read_payload(&self, offset: u32, output: &mut [u8]) -> DbResult<()> {
        self.cursor
            .borrow_mut()
            .read_payload(self.tree, self.guard, offset, output)
    }
}

fn local_index_cell_fits(page: &MemPage, index: u16, bytes: &[u8]) -> bool {
    let Ok(start) = checked_cell_offset(page, index, bytes) else {
        return false;
    };
    let Some(cell) = bytes.get(start + usize::from(page.child_pointer_size)..) else {
        return false;
    };
    let Ok((size, prefix)) = get_varint(cell) else {
        return false;
    };
    prefix <= 2
        && (2..=u64::from(page.max_local)).contains(&size)
        && (usize::from(prefix) + size as usize).max(4) <= cell.len()
}

// The last-page probe is only defined for small local records. The full
// search also parses and loads records that cross an overflow boundary.
struct IndexSeek<'a, 'guard> {
    tree: &'a Btree,
    guard: &'a BtreeGuard<'guard>,
    cursor: &'a BtCursor,
    busy: Option<&'a mut BusyHandler>,
}

impl IndexSeek<'_, '_> {
    fn access<T>(
        &mut self,
        operation: impl FnOnce(&mut BtSharedState, &mut CursorData) -> DbResult<T>,
    ) -> DbResult<T> {
        if self.busy.is_none() {
            return with_cursor_state(self.tree, self.cursor, operation);
        }
        with_pager_busy(self.tree, self.guard, self.busy.as_deref_mut(), |shared| {
            let mut data = self.cursor.data.lock().expect("B-tree cursor lock");
            operation(shared, &mut data)
        })
    }
}

fn index_cell_compare(
    seek: &mut IndexSeek<'_, '_>,
    index: u16,
    key: &mut UnpackedRecord<'_>,
    compare: &mut RecordCompare<'_>,
    record: &mut Vec<u8>,
    local_only: bool,
) -> DbResult<Option<Ordering>> {
    let page = seek.access(|shared, data| {
        set_index(data, index)?;
        if !is_valid(data) {
            return Err(corrupt("cursor is not positioned on a row"));
        }
        let position = current(data)?;
        let usable = shared.geometry.usable_size() as usize;
        let cell = with_page_bytes(shared, &position.page.page, |bytes| {
            let bytes = usable_page(bytes, usable)?;
            if local_only && !local_index_cell_fits(&position.page, index, bytes) {
                return Ok(None);
            }
            let cell = parse_cell(position, bytes)?;
            let size = cell.payload_size as usize;
            if size < 2 || size > i32::MAX as usize || size / usable > shared.page_count as usize {
                return Err(corrupt("invalid B-tree index record size"));
            }
            record.clear();
            record.try_reserve(size)?;
            if u32::from(cell.local_size) == cell.payload_size {
                let payload = bytes
                    .get(cell.local_payload_range()?)
                    .ok_or_else(|| corrupt("local B-tree payload exceeds usable bytes"))?;
                record.extend_from_slice(payload);
            }
            Ok(Some(cell))
        })?;
        let Some(cell) = cell else {
            return Ok(None);
        };
        data.cell = Some(cell);
        data.flags |= BTCF_VALID_NKEY;
        if u32::from(cell.local_size) != cell.payload_size {
            record.resize(cell.payload_size as usize, 0);
            read_payload(shared, data, 0, record)?;
        }
        data.flags &= !BTCF_VALID_OVFL;
        Ok(Some(current(data)?.page.page.try_header()?.pgno))
    })?;
    let Some(page) = page else {
        return Ok(None);
    };
    // Collations may read the same tree. Only the caller's logical admission
    // remains held here; neither the shared-state nor cursor mutex is held.
    let order = compare(record, key)
        .inspect_err(|error| key.error = Some(error.code))
        .and_then(|order| match key.error {
            None => Ok(order),
            Some(code) => Err(DbError::new(code, "B-tree index key comparison failed")),
        });
    seek.access(|shared, data| {
        if let CursorState::Fault(error) = &data.state {
            return Err(error.clone());
        }
        if is_valid(data) && data.cell.is_some() {
            let position = current(data)?;
            if position.index == index && position.page.page.try_header()?.pgno == page {
                return with_page_bytes(shared, &position.page.page, |_| Ok(()));
            }
        }
        Err(DbError::new(
            MOVED,
            "B-tree index cursor moved during comparison",
        ))
    })?;
    match order {
        Err(_) if local_only => {
            key.error = None;
            Ok(None)
        }
        result => result.map(Some),
    }
}

fn cursor_on_last_page(cursor: &CursorData) -> bool {
    cursor
        .path
        .pages()
        .split_last()
        .is_some_and(|(current, parents)| {
            current.page.leaf
                && parents
                    .iter()
                    .all(|parent| parent.index == parent.page.cell_count)
        })
}

/// Seek an opaque index cursor under logical admission, without keeping data
/// guards across a record comparison.
pub(super) fn seek_index(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    key: &mut UnpackedRecord<'_>,
    load: LoadPage,
    compare: &mut RecordCompare<'_>,
) -> DbResult<Ordering> {
    seek_index_with_busy(tree, guard, cursor, key, load, compare, None)
}

pub(super) fn seek_index_with_busy(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    key: &mut UnpackedRecord<'_>,
    load: LoadPage,
    compare: &mut RecordCompare<'_>,
    busy: Option<&mut BusyHandler>,
) -> DbResult<Ordering> {
    check_cursor(tree, guard, cursor)?;
    let (last_cell, probe_first) = with_cursor_state(tree, cursor, |_, data| {
        if data.key_info.is_none() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "index seek on table cursor",
            ));
        }
        if !is_valid(data) || !cursor_on_last_page(data) {
            return Ok((None, false));
        }
        let page = current(data)?;
        let last_cell =
            (page.index.checked_add(1) == Some(page.page.cell_count)).then_some(page.index);
        Ok((last_cell, data.path.pages().len() > 1))
    })?;
    let mut seek = IndexSeek {
        tree,
        guard,
        cursor,
        busy,
    };
    key.error = None;
    let mut record = Vec::new();
    if let Some(index) = last_cell {
        if let Some(order @ (Ordering::Less | Ordering::Equal)) =
            index_cell_compare(&mut seek, index, key, compare, &mut record, true)?
        {
            return Ok(order);
        }
    }
    let at_last_page = probe_first
        && matches!(
            index_cell_compare(&mut seek, 0, key, compare, &mut record, true)?,
            Some(Ordering::Less | Ordering::Equal)
        );
    if seek.access(|shared, data| {
        if at_last_page {
            data.flags &= !BTCF_AT_LAST;
            Ok(CursorPosition::Row)
        } else {
            move_to_root(shared, data, load)
        }
    })? == CursorPosition::End
    {
        return Ok(Ordering::Less);
    }
    let result = (|| loop {
        let (count, leaf) = with_cursor_state(tree, cursor, |_, data| {
            let page = &current(data)?.page;
            Ok::<_, DbError>((page.cell_count, page.leaf))
        })?;
        let (index, child, result) = search_page(count, false, |index| {
            index_cell_compare(&mut seek, index, key, compare, &mut record, false)?
                .ok_or_else(|| corrupt("missing B-tree index comparison"))
        })?;
        if leaf || result == Ordering::Equal {
            with_cursor_state(tree, cursor, |_, data| set_index(data, index))?;
            break Ok(result);
        }
        seek.access(|shared, data| {
            move_to_child(shared, data, child, load)
        })?;
    })();
    with_cursor_state(tree, cursor, |_, data| {
        invalidate_cell(data);
        result
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btree::{mutation::has_hint, BTREE_BULKLOAD, BTREE_SEEK_EQ};
    use crate::btreeint::{BtShared, PageGeometry};
    use crate::pager::{
        journal::JournalPager, LockingMode, Pager, PAGER_MEMORY, PAGER_OMIT_JOURNAL,
    };
    use core::global::SQLITE3_CONFIG;
    use core::sqliteint::{Encoding, FileName, Value};
    use core::util::put_varint;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;
    use std::process::Command;
    use vfs::os::{OpenFlags, IOERR_READ};
    use vfs::os_unix::part_01::{unix_set_system_call, UnixSyscall};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    const WIDTH: usize = 512;

    // The pager installs a process-wide cache that the pcache1 tests replace.
    fn isolated(case: &str) -> bool {
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
        const WORKER: &str = "SQLITE_BTREE_CURSOR_TEST";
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

    fn load(shared: &mut BtSharedState, pgno: Pgno, flags: u8) -> DbResult<MemPage> {
        let page = shared.pager.get(pgno, flags)?;
        let (kind, cell_count) = with_page_bytes(shared, &page, |bytes| {
            let header = if pgno == 1 { 100 } else { 0 };
            Ok((
                bytes[header],
                u16::from_be_bytes([bytes[header + 3], bytes[header + 4]]),
            ))
        })?;
        let integer_key = kind & 1 != 0;
        let leaf = kind & 8 != 0;
        let header_offset = if pgno == 1 { 100 } else { 0 };
        Ok(MemPage {
            initialized: matches!(kind, 2 | 5 | 10 | 13),
            integer_key,
            integer_key_leaf: integer_key && leaf,
            leaf,
            header_offset,
            child_pointer_size: if leaf { 0 } else { 4 },
            max_one_byte_payload: if integer_key { 127 } else { 102 },
            max_local: if integer_key { 477 } else { 102 },
            min_local: 39,
            cell_offset: u16::from(header_offset) + if leaf { 8 } else { 12 },
            free_bytes: None,
            cell_count,
            page_mask: 511,
            overflow: std::array::from_fn(|_| None),
            page,
            image_generation: 0,
            cell_size: |page, bytes| Ok((page.parse_cell)(page, bytes)?.cell_size),
            parse_cell: |page, bytes| {
                let mut pos = usize::from(page.child_pointer_size);
                let mut size = 0;
                if !page.integer_key || page.leaf {
                    let (payload, n) = get_varint(&bytes[pos..])?;
                    size = u32::try_from(payload).map_err(|_| corrupt("large test payload"))?;
                    pos += usize::from(n);
                }
                let mut key = i64::from(size);
                if page.integer_key {
                    let (rowid, n) = get_varint(&bytes[pos..])?;
                    key = rowid as i64;
                    pos += usize::from(n);
                }
                let min = u32::from(page.min_local);
                let max = u32::from(page.max_local);
                let local = if size <= max {
                    size
                } else {
                    let surplus = min + (size - min) % 508;
                    if surplus > max {
                        min
                    } else {
                        surplus
                    }
                };
                Ok(CellInfo {
                    key,
                    payload_offset: pos,
                    payload_size: size,
                    local_size: local as u16,
                    cell_size: (pos + local as usize + if size > local { 4 } else { 0 }).max(4)
                        as u16,
                })
            },
        })
    }

    fn page(pgno: Pgno, flags: u8, right: Pgno, cells: &[Vec<u8>]) -> [u8; WIDTH] {
        let header = if pgno == 1 { 100 } else { 0 };
        let mut bytes = [0; WIDTH];
        bytes[header] = flags;
        bytes[header + 3..header + 5].copy_from_slice(&(cells.len() as u16).to_be_bytes());
        let array = if flags & 8 == 0 {
            bytes[header + 8..header + 12].copy_from_slice(&right.to_be_bytes());
            header + 12
        } else {
            header + 8
        };
        let mut top = WIDTH;
        for (index, cell) in cells.iter().enumerate() {
            top -= cell.len().max(4);
            assert!(top >= array + 2 * cells.len());
            bytes[top..top + cell.len()].copy_from_slice(cell);
            bytes[array + 2 * index..array + 2 * index + 2]
                .copy_from_slice(&(top as u16).to_be_bytes());
        }
        bytes[header + 5..header + 7].copy_from_slice(&(top as u16).to_be_bytes());
        bytes
    }

    fn varint(output: &mut Vec<u8>, value: u64) {
        let mut bytes = [0; 9];
        let size = put_varint(&mut bytes, value).unwrap();
        output.extend_from_slice(&bytes[..usize::from(size)]);
    }

    fn table_cell(rowid: i64, payload: &[u8]) -> Vec<u8> {
        let mut bytes = Vec::new();
        varint(&mut bytes, payload.len() as u64);
        varint(&mut bytes, rowid as u64);
        bytes.extend_from_slice(payload);
        bytes
    }

    fn index_cell(value: u8, child: Option<Pgno>) -> Vec<u8> {
        let mut bytes = Vec::new();
        if let Some(child) = child {
            bytes.extend_from_slice(&child.to_be_bytes());
        }
        bytes.extend_from_slice(&[3, 2, 1, value]);
        bytes
    }

    fn shared(pages: &[[u8; WIDTH]]) -> BtSharedState {
        let mut pager = JournalPager::open(
            Arc::new(UnixVfs::new(b"cursor-test", LockingStyle::None)),
            None,
            16,
            PAGER_MEMORY | PAGER_OMIT_JOURNAL,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(|_| {}),
        )
        .unwrap();
        pager.set_page_size(WIDTH as u32, None).unwrap();
        pager.shared_lock().unwrap();
        let page_one = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        for (offset, data) in pages.iter().enumerate() {
            let page = pager.get(offset as Pgno + 1, 0).unwrap();
            pager.write(&page).unwrap();
            page.with_bytes_mut(|bytes, _| bytes.copy_from_slice(data));
            pager.unref_not_null(page);
        }
        shared_with_pager(pager, pages.len() as Pgno, page_one)
    }

    fn shared_with_pager(pager: JournalPager, page_count: Pgno, page_one: DbPage) -> BtSharedState {
        let mut shared = BtSharedState {
            pager: Box::new(pager),
            cursors: Vec::new(),
            page_one: None,
            open_flags: 0,
            auto_vacuum: false,
            incremental_vacuum: false,
            truncate_on_commit: false,
            transaction: TransactionState::Write,
            max_one_byte_payload: 102,
            reserve_wanted: 0,
            flags: 0,
            read_only_status: None,
            max_local: 102,
            min_local: 39,
            max_leaf: 477,
            min_leaf: 39,
            geometry: PageGeometry::new(WIDTH as u32, 0).unwrap(),
            transactions: 1,
            page_count,
            schema: None,
            has_content: None,
            locks: Vec::new(),
            writer: None,
            temp_space: Vec::new(),
            preformat_size: None,
        };
        shared.page_one = Some(load_cursor_page(&mut shared, 1, 0, load).unwrap());
        shared.pager.unref_not_null(page_one);
        shared
    }

    fn read_tree(shared: BtSharedState) -> (BtreeLocks, Btree) {
        let mut locks = BtreeLocks::default();
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, true))).unwrap();
        tree.state.transaction = TransactionState::Read;
        (locks, tree)
    }

    fn index_info() -> Arc<KeyInfo> {
        Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: Vec::new(),
        })
    }

    fn index_key<'a>(info: &'a KeyInfo, fields: &'a [Value]) -> UnpackedRecord<'a> {
        UnpackedRecord {
            info,
            fields,
            cached_prefix: None,
            default_order: Ordering::Equal,
            less: Ordering::Less,
            greater: Ordering::Greater,
            error: None,
            equality_seen: false,
        }
    }

    #[test]
    fn opaque_cursor_scans_seeks_and_reads_under_owning_admission() {
        if !isolated("opaque_cursor_scans_seeks_and_reads_under_owning_admission") {
            return;
        }
        let mut separator = 2u32.to_be_bytes().to_vec();
        varint(&mut separator, 3);
        let (locks, tree) = read_tree(shared(&[
            page(1, 5, 3, &[separator]),
            page(2, 13, 0, &[table_cell(3, b"first")]),
            page(3, 13, 0, &[table_cell(9, b"second")]),
            page(4, 13, 0, &[]),
        ]));
        let mut cursor = open_cursor(&tree, &locks, 1, 0, None).unwrap();
        let mut other_locks = BtreeLocks::default();
        let other = Btree::attach(&mut other_locks, Arc::clone(&tree.shared)).unwrap();
        {
            let guard = other.enter(&other_locks).unwrap();
            assert_eq!(
                cursor.first(&tree, &guard).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(
                cursor.payload_offset(&tree, &guard).unwrap_err(),
                cursor.payload_size(&tree, &guard).unwrap_err()
            );
            assert_eq!(
                cursor.first(&other, &guard).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(
                cursor.configure(&other, &guard, true, 0).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(
                cursor.row_count_estimate(&tree, &guard).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(
                cursor.max_record_size(&tree, &guard).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(
                cursor.is_empty(&other, &guard).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(
                cursor.clear_position(&other, &guard).unwrap_err().code,
                ResultCode::MISUSE
            );
        }
        let guard = tree.enter(&locks).unwrap();
        assert_eq!(
            cursor.max_record_size(&tree, &guard).unwrap(),
            4 * WIDTH as i64
        );
        assert!(cursor.eof(&tree, &guard).unwrap());
        assert!(!cursor.is_empty(&tree, &guard).unwrap());
        assert_eq!(cursor.row_count_estimate(&tree, &guard).unwrap(), -1);
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 3);
        assert_eq!(
            cursor.payload_offset(&tree, &guard).unwrap(),
            2 * WIDTH as u64 - 5
        );
        assert_eq!(
            cursor.next(&tree, &guard, 0, None).unwrap(),
            CursorPosition::Row
        );
        assert!(!cursor.is_empty(&tree, &guard).unwrap());
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 9);
        assert_eq!(
            cursor.next(&tree, &guard, 0, None).unwrap(),
            CursorPosition::End
        );
        assert!(cursor.eof(&tree, &guard).unwrap());
        assert_eq!(cursor.last(&tree, &guard).unwrap(), CursorPosition::Row);
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 9);
        assert_eq!(
            cursor.previous(&tree, &guard, 0, None).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 3);
        assert_eq!(
            cursor.previous(&tree, &guard, 0, None).unwrap(),
            CursorPosition::End
        );

        assert_eq!(
            cursor.seek_table(&tree, &guard, 3, false).unwrap(),
            Ordering::Equal
        );
        assert_eq!(cursor.payload_size(&tree, &guard).unwrap(), 5);
        let mut output = [0; 3];
        cursor
            .read_payload_checked(&tree, &guard, 1, &mut output, None)
            .unwrap();
        assert_eq!(&output, b"irs");
        with_cursor_state(&tree, &cursor, page::save_cursor_position).unwrap();
        assert_eq!(
            cursor
                .read_payload_checked(&tree, &guard, 0, &mut output, None)
                .unwrap_err()
                .code,
            MOVED
        );
        assert_eq!(&output, b"irs");
        {
            let reader = CursorPayloadReader::new(&tree, &guard, &mut cursor).unwrap();
            assert_eq!(reader.local_payload(), b"first");
            assert_eq!(reader.max_record_size(), 4 * WIDTH as u64);
            reader.read_payload(1, &mut output).unwrap();
            assert_eq!(&output, b"irs");
        }
        assert_eq!(
            cursor
                .read_payload(&tree, &guard, 4, &mut output)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        assert_eq!(
            cursor.seek_table(&tree, &guard, 5, false).unwrap(),
            Ordering::Greater
        );
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 9);

        let mut empty = open_cursor_locked(&tree, &guard, 4, 0, None).unwrap();
        assert!(empty.is_empty(&tree, &guard).unwrap());
        assert_eq!(empty.first(&tree, &guard).unwrap(), CursorPosition::End);
        assert_eq!(
            empty.seek_table(&tree, &guard, 5, false).unwrap(),
            Ordering::Less
        );
        assert!(empty.eof(&tree, &guard).unwrap());
        assert_eq!(
            empty
                .read_payload(&tree, &guard, 0, &mut output)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        close_cursor(&tree, &guard, empty).unwrap();
        close_cursor(&tree, &guard, cursor).unwrap();
    }

    #[test]
    fn clear_position_discards_saved_key_and_resets_fault() {
        if !isolated("clear_position_discards_saved_key_and_resets_fault") {
            return;
        }
        let (locks, tree) = read_tree(shared(&[page(1, 13, 0, &[table_cell(7, b"value")])]));
        let guard = tree.enter(&locks).unwrap();
        let mut cursor = open_cursor_locked(&tree, &guard, 1, 0, None).unwrap();
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);
        with_cursor_state(&tree, &cursor, |shared, data| {
            page::save_cursor_position(shared, data)?;
            data.state = CursorState::Fault(DbError::new(ResultCode::IOERR_NOMEM, "test fault"));
            Ok(())
        })
        .unwrap();
        assert_eq!(
            cursor.is_empty(&tree, &guard).unwrap_err().code,
            ResultCode::IOERR_NOMEM
        );

        cursor.clear_position(&tree, &guard).unwrap();

        assert!(cursor.data.lock().unwrap().saved_key.is_none());
        assert_eq!(
            cursor.next(&tree, &guard, 0, None).unwrap(),
            CursorPosition::End
        );
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 7);
        close_cursor(&tree, &guard, cursor).unwrap();
    }

    #[test]
    fn local_payload_size_does_not_follow_overflow() {
        if !isolated("local_payload_size_does_not_follow_overflow") {
            return;
        }
        let mut overflow_cell = Vec::new();
        varint(&mut overflow_cell, 600);
        varint(&mut overflow_cell, 2);
        overflow_cell.extend_from_slice(&[0x42; 92]);
        overflow_cell.extend_from_slice(&2u32.to_be_bytes()); // Missing overflow page.
        let (locks, tree) = read_tree(shared(&[page(
            1,
            13,
            0,
            &[table_cell(1, b"local"), overflow_cell],
        )]));
        let guard = tree.enter(&locks).unwrap();
        let mut cursor = open_cursor_locked(&tree, &guard, 1, 0, None).unwrap();
        assert_eq!(
            cursor.local_payload_size(&tree, &guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            cursor.payload_offset(&tree, &guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);
        assert_eq!(cursor.local_payload_size(&tree, &guard).unwrap(), 5);
        assert_eq!(
            cursor.payload_offset(&tree, &guard).unwrap(),
            WIDTH as u64 - 5
        );
        assert_eq!(
            cursor.next(&tree, &guard, 0, None).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(cursor.local_payload_size(&tree, &guard).unwrap(), 92);
        assert_eq!(cursor.payload_size(&tree, &guard).unwrap(), 600);
        assert_eq!(
            cursor.payload_offset(&tree, &guard).unwrap(),
            WIDTH as u64 - 7 - 92 - 4
        );
        assert_eq!(
            cursor
                .read_payload(&tree, &guard, 92, &mut [0])
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        close_cursor(&tree, &guard, cursor).unwrap();
    }

    #[test]
    fn table_seek_and_scan_skip_separator_keys_in_both_directions() {
        if !isolated("table_seek_and_scan_skip_separator_keys_in_both_directions") {
            return;
        }
        let mut separator = 3u32.to_be_bytes().to_vec();
        varint(&mut separator, (-2i64) as u64);
        let mut shared = shared(&[
            page(1, 5, 2, &[]),
            page(2, 5, 4, &[separator]),
            page(
                3,
                13,
                0,
                &[table_cell(i64::MIN, b"a"), table_cell(-2, b"b")],
            ),
            page(4, 13, 0, &[table_cell(6, b"c"), table_cell(i64::MAX, b"d")]),
        ]);
        let mut cursor = CursorData {
            root: 1,
            ..CursorData::default()
        };
        assert_eq!(
            first(&mut shared, &mut cursor, load).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(row_count_estimate(&cursor), 4);
        assert_eq!(max_record_size(&shared), 2048);
        for rowid in [i64::MIN, -2, 6, i64::MAX] {
            assert_eq!(integer_key(&shared, &mut cursor).unwrap(), rowid);
            next(&mut shared, &mut cursor, 0, load, no_restore).unwrap();
        }
        assert!(eof(&cursor));
        assert_eq!(
            last(&mut shared, &mut cursor, load).unwrap(),
            CursorPosition::Row
        );
        for rowid in [i64::MAX, 6, -2, i64::MIN] {
            assert_eq!(integer_key(&shared, &mut cursor).unwrap(), rowid);
            previous(&mut shared, &mut cursor, 1, load, no_restore).unwrap();
        }
        assert!(eof(&cursor));
        assert_eq!(
            seek_table(&mut shared, &mut cursor, -2, true, load).unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            seek_table(&mut shared, &mut cursor, 5, false, load).unwrap(),
            Ordering::Greater
        );
        assert_eq!(integer_key(&shared, &mut cursor).unwrap(), 6);
        assert_eq!(offset(&shared, &mut cursor).unwrap(), 4 * WIDTH as u64 - 2);
    }

    #[test]
    fn configure_reuses_index_cursor_and_discards_saved_position() {
        if !isolated("configure_reuses_index_cursor_and_discards_saved_position") {
            return;
        }
        let (locks, tree) = read_tree(shared(&[
            page(1, 13, 0, &[]),
            page(2, 10, 0, &[index_cell(7, None)]),
        ]));
        let guard = tree.enter(&locks).unwrap();
        let mut cursor = open_cursor_locked(&tree, &guard, 2, 0, Some(index_info())).unwrap();
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);
        cursor
            .configure(&tree, &guard, false, BTREE_SEEK_EQ)
            .unwrap();
        assert!(has_hint(&cursor, BTREE_SEEK_EQ));
        assert_eq!(
            cursor
                .configure(&tree, &guard, true, BTREE_SEEK_EQ | BTREE_BULKLOAD)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert!(has_hint(&cursor, BTREE_SEEK_EQ));
        assert!(!cursor.eof(&tree, &guard).unwrap());

        with_cursor_state(&tree, &cursor, page::save_cursor_position).unwrap();
        assert_eq!(cursor.row_count_estimate(&tree, &guard).unwrap(), 0);
        assert!(cursor.data.lock().unwrap().saved_key.is_some());
        cursor
            .configure(&tree, &guard, true, BTREE_BULKLOAD)
            .unwrap();
        assert!(!has_hint(&cursor, BTREE_SEEK_EQ));
        assert!(has_hint(&cursor, BTREE_BULKLOAD));
        assert!(cursor.data.lock().unwrap().saved_key.is_none());
        assert_eq!(
            cursor.next(&tree, &guard, 0, None).unwrap(),
            CursorPosition::End
        );
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);
        cursor.configure(&tree, &guard, true, 0).unwrap();
        assert!(cursor.eof(&tree, &guard).unwrap());
        assert!(!has_hint(&cursor, BTREE_BULKLOAD));
        close_cursor(&tree, &guard, cursor).unwrap();
    }

    #[test]
    fn index_search_preserves_separator_records_and_prefix_equality() {
        if !isolated("index_search_preserves_separator_records_and_prefix_equality") {
            return;
        }
        let (locks, tree) = read_tree(shared(&[
            page(1, 13, 0, &[]),
            page(2, 2, 4, &[index_cell(7, Some(3))]),
            page(3, 10, 0, &[index_cell(2, None)]),
            page(4, 10, 0, &[index_cell(9, None)]),
        ]));
        let guard = tree.enter(&locks).unwrap();
        let info = index_info();
        let mut cursor = open_cursor_locked(&tree, &guard, 2, 0, Some(Arc::clone(&info))).unwrap();
        assert_eq!(cursor.row_count_estimate(&tree, &guard).unwrap(), 0);
        let mut compare = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            let Value::Integer(value) = key.fields[0] else {
                panic!("integer test key")
            };
            let order = i64::from(bytes[2]).cmp(&value);
            if order == Ordering::Equal {
                key.equality_seen = true;
                Ok(key.default_order)
            } else {
                Ok(order)
            }
        };
        let mut key = index_key(&info, &[Value::Integer(7)]);
        assert_eq!(
            seek_index(&tree, &guard, &mut cursor, &mut key, load, &mut compare).unwrap(),
            Ordering::Equal
        );
        assert!(key.equality_seen);
        assert_eq!(cursor.row_count_estimate(&tree, &guard).unwrap(), -1);
        with_cursor_state(&tree, &cursor, |shared, data| {
            previous(shared, data, 0, load, no_restore).unwrap();
            for value in [2, 7, 9] {
                assert_eq!(
                    with_local_payload(shared, data, |bytes| bytes[2]).unwrap(),
                    value
                );
                next(shared, data, 0, load, no_restore).unwrap();
            }
            assert!(eof(data));
            Ok(())
        })
        .unwrap();
        key.default_order = Ordering::Less;
        key.equality_seen = false;
        assert_eq!(
            seek_index(&tree, &guard, &mut cursor, &mut key, load, &mut compare).unwrap(),
            Ordering::Greater
        );
        assert!(key.equality_seen);
        assert_eq!(cursor.row_count_estimate(&tree, &guard).unwrap(), 2);
        with_cursor_state(&tree, &cursor, |shared, data| {
            assert_eq!(
                with_local_payload(shared, data, |bytes| bytes[2]).unwrap(),
                9
            );
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn index_comparison_allows_nested_read_and_rejects_invalidated_position() {
        if !isolated("index_comparison_allows_nested_read_and_rejects_invalidated_position") {
            return;
        }
        let (locks, tree) = read_tree(shared(&[
            page(1, 13, 0, &[table_cell(7, b"value")]),
            page(2, 10, 0, &[index_cell(7, None)]),
        ]));
        let guard = tree.enter(&locks).unwrap();
        let info = index_info();
        let mut cursor = open_cursor_locked(&tree, &guard, 2, 0, Some(Arc::clone(&info))).unwrap();
        let nested_cursor = open_cursor_locked(&tree, &guard, 1, 0, None).unwrap();
        let outer_data = Arc::downgrade(&cursor.data);
        let mut key = index_key(&info, &[Value::Integer(7)]);
        let mut compare = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            let nested = nested_cursor.enter(&locks)?;
            check_cursor(&tree, &nested, &nested_cursor)?;
            // Fail promptly on a regression instead of blocking on either lock.
            drop(tree.shared.state.try_lock().expect("no shared-state guard"));
            drop(
                outer_data
                    .upgrade()
                    .unwrap()
                    .try_lock()
                    .expect("no cursor guard"),
            );
            with_cursor_state(&tree, &nested_cursor, |shared, data| {
                assert_eq!(first(shared, data, load)?, CursorPosition::Row);
                let mut output = [0; 5];
                read_payload(shared, data, 0, &mut output)?;
                assert_eq!(output, *b"value");
                assert_eq!(integer_key(shared, data)?, i64::from(bytes[2]));
                Ok::<_, DbError>(())
            })?;
            key.equality_seen = true;
            Ok(Ordering::Equal)
        };
        let mut busy = BusyHandler::new(Some(Box::new(|_| panic!("unexpected lock contention"))));
        assert_eq!(
            seek_index_with_busy(
                &tree,
                &guard,
                &mut cursor,
                &mut key,
                load,
                &mut compare,
                Some(&mut busy),
            )
            .unwrap(),
            Ordering::Equal
        );
        assert!(key.equality_seen);
        // The second seek probes the already-positioned last cell. An
        // invalidation is not an ignorable probe comparison error.
        assert_eq!(
            seek_index(&tree, &guard, &mut cursor, &mut key, load, &mut |_, _| {
                let outer_data = outer_data.upgrade().unwrap();
                let mut data = outer_data.try_lock().unwrap();
                data.state = CursorState::RequireSeek { skip: None };
                invalidate_cell(&mut data);
                Ok(Ordering::Equal)
            })
            .unwrap_err()
            .code,
            MOVED
        );
        assert!(matches!(
            cursor.data.lock().unwrap().state,
            CursorState::RequireSeek { .. }
        ));
    }

    #[test]
    fn index_seek_skips_a_short_cell_in_the_optional_last_row_probe() {
        if !isolated("index_seek_skips_a_short_cell_in_the_optional_last_row_probe") {
            return;
        }
        let mut leaf = page(
            2,
            10,
            0,
            &[index_cell(2, None), index_cell(5, None), index_cell(9, None)],
        );
        leaf[WIDTH - 12] = 32; // Local payload crosses the end of the page.
        let (locks, tree) = read_tree(shared(&[page(1, 13, 0, &[]), leaf]));
        let guard = tree.enter(&locks).unwrap();
        let info = index_info();
        let mut cursor = open_cursor_locked(&tree, &guard, 2, 0, Some(Arc::clone(&info))).unwrap();
        assert_eq!(cursor.last(&tree, &guard).unwrap(), CursorPosition::Row);
        let mut compare = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            let Value::Integer(value) = key.fields[0] else {
                panic!("integer test key")
            };
            Ok(i64::from(bytes[2]).cmp(&value))
        };
        let mut middle = index_key(&info, &[Value::Integer(5)]);
        assert_eq!(
            cursor.seek_index(&tree, &guard, &mut middle, &mut compare).unwrap(),
            Ordering::Equal
        );
        let mut last = index_key(&info, &[Value::Integer(9)]);
        assert_eq!(
            cursor.seek_index(&tree, &guard, &mut last, &mut compare).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn index_search_assembles_overflow_record_and_propagates_comparison_error() {
        if !isolated("index_search_assembles_overflow_record_and_propagates_comparison_error") {
            return;
        }
        let mut record = vec![3];
        varint(&mut record, 12 + 2 * 817);
        record.resize(820, 0x96);
        let mut cell = Vec::new();
        varint(&mut cell, record.len() as u64);
        cell.extend_from_slice(&record[..39]);
        cell.extend_from_slice(&3u32.to_be_bytes());
        let mut overflow_a = [0; WIDTH];
        overflow_a[..4].copy_from_slice(&4u32.to_be_bytes());
        overflow_a[4..].copy_from_slice(&record[39..547]);
        let mut overflow_b = [0; WIDTH];
        overflow_b[4..277].copy_from_slice(&record[547..]);
        let (locks, tree) = read_tree(shared(&[
            page(1, 13, 0, &[]),
            page(2, 10, 0, &[cell]),
            overflow_a,
            overflow_b,
        ]));
        let guard = tree.enter(&locks).unwrap();
        let info = index_info();
        let mut cursor = open_cursor_locked(&tree, &guard, 2, 0, Some(Arc::clone(&info))).unwrap();
        let mut key = index_key(&info, &[]);
        let error = seek_index(
            &tree,
            &guard,
            &mut cursor,
            &mut key,
            load,
            &mut |bytes, _| {
                assert_eq!(bytes, record);
                Err(DbError::new(
                    ResultCode::ERROR_MISSING_COLLSEQ,
                    "test collation",
                ))
            },
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(key.error, Some(error.code));
        assert_eq!(
            seek_index(
                &tree,
                &guard,
                &mut cursor,
                &mut key,
                load,
                &mut |bytes, key| {
                    assert_eq!(bytes, record);
                    key.equality_seen = true;
                    Ok(Ordering::Equal)
                }
            )
            .unwrap(),
            Ordering::Equal
        );
        assert!(key.equality_seen);
        let reader = CursorPayloadReader::for_owned_read(&tree, &guard, &mut cursor).unwrap();
        let mut actual = vec![0; record.len()];
        reader.read_payload(0, &mut actual).unwrap();
        assert_eq!(actual, record);
        assert_eq!(
            reader.read_payload(1, &mut actual).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(key.error, None);
    }

    #[test]
    fn overflow_reads_skip_with_pointer_map_and_writes_cross_page_boundaries() {
        if !isolated("overflow_reads_skip_with_pointer_map_and_writes_cross_page_boundaries") {
            return;
        }
        let content: Vec<u8> = (0..1100).map(|i| (i * 29) as u8).collect();
        let mut cell = Vec::new();
        varint(&mut cell, 1100);
        varint(&mut cell, 4);
        cell.extend_from_slice(&content[..84]);
        cell.extend_from_slice(&3u32.to_be_bytes());
        let mut map = [0; WIDTH];
        map[5..10].copy_from_slice(&[PTRMAP_OVERFLOW2, 0, 0, 0, 3]);
        let mut overflow_a = [0; WIDTH];
        overflow_a[..4].copy_from_slice(&4u32.to_be_bytes());
        overflow_a[4..].copy_from_slice(&content[84..592]);
        let mut overflow_b = [0; WIDTH];
        overflow_b[4..].copy_from_slice(&content[592..]);
        let mut shared = shared(&[page(1, 13, 0, &[cell]), map, overflow_a, overflow_b]);
        shared.auto_vacuum = true;
        let mut cursor = CursorData {
            root: 1,
            ..CursorData::default()
        };
        first(&mut shared, &mut cursor, load).unwrap();
        assert_eq!(payload_size(&shared, &mut cursor).unwrap(), 1100);
        assert_eq!(
            with_local_payload(&shared, &mut cursor, |bytes| bytes.len()).unwrap(),
            84
        );
        let mut tail = [0; 16];
        read_payload(&mut shared, &mut cursor, 1084, &mut tail).unwrap();
        assert_eq!(tail, content[1084..]);
        let mut complete = [0; 1100];
        read_payload(&mut shared, &mut cursor, 0, &mut complete).unwrap();
        assert_eq!(complete, content.as_slice());
        let patch = [0x5a; 520];
        overwrite_payload(&mut shared, &mut cursor, 80, &patch).unwrap();
        read_payload(&mut shared, &mut cursor, 0, &mut complete).unwrap();
        assert_eq!(&complete[..80], &content[..80]);
        assert_eq!(&complete[80..600], &patch);
        assert_eq!(&complete[600..], &content[600..]);
        assert_eq!(
            read_payload(&mut shared, &mut cursor, u32::MAX, &mut tail)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        let pin = shared.pager.get(3, 0).unwrap();
        pin.with_bytes_mut(|bytes, _| bytes[..4].fill(0));
        shared.pager.unref_not_null(pin);
        invalidate_cell(&mut cursor);
        let logs = Arc::new(std::sync::Mutex::new(Vec::new()));
        let capture = Arc::clone(&logs);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, message| {
            capture.lock().unwrap().push((code, message.to_vec()));
        }));
        let error = page::with_page_diagnostics(|| {
            let result = read_payload(&mut shared, &mut cursor, 0, &mut complete);
            assert!(logs.lock().unwrap().is_empty());
            result.unwrap_err()
        });
        SQLITE3_CONFIG.write().unwrap().log = None;
        assert_eq!(error.code, ResultCode::CORRUPT);
        let logs = logs.lock().unwrap();
        assert_eq!(logs.len(), 1);
        assert_eq!(logs[0].0, ResultCode::CORRUPT);
        assert!(logs[0].1.starts_with(b"database corruption at line "));
    }

    #[test]
    fn overflow_write_rejects_an_initialized_btree_page_after_its_pin_is_released() {
        if !isolated("overflow_write_rejects_an_initialized_btree_page_after_its_pin_is_released") {
            return;
        }
        let mut cell = Vec::new();
        varint(&mut cell, 600);
        varint(&mut cell, 7);
        cell.extend_from_slice(&[0x42; 92]);
        cell.extend_from_slice(&2u32.to_be_bytes());
        let target = page(2, 13, 0, &[table_cell(1, b"not overflow")]);
        let mut shared = shared(&[page(1, 13, 0, &[cell]), target]);
        let mut other = CursorData {
            root: 2,
            ..CursorData::default()
        };
        assert_eq!(
            first(&mut shared, &mut other, load).unwrap(),
            CursorPosition::Row
        );
        shared
            .pager
            .unref_not_null(other.path.pop().unwrap().page.page);
        let pin = shared.pager.get(2, 0).unwrap();
        assert_eq!(shared.pager.page_refcount(&pin), 1);
        shared.pager.unref_not_null(pin);

        let mut cursor = CursorData {
            root: 1,
            flags: BTCF_WRITE_FLAG,
            ..CursorData::default()
        };
        first(&mut shared, &mut cursor, load).unwrap();
        assert_eq!(
            overwrite_payload(&mut shared, &mut cursor, 92, b"overwrite")
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        let pin = shared.pager.get(2, 0).unwrap();
        with_page_bytes(&shared, &pin, |bytes| {
            assert_eq!(bytes, target);
            Ok(())
        })
        .unwrap();
        shared.pager.unref_not_null(pin);
    }

    #[test]
    fn pinned_local_payload_returns_the_original_failed_wal_reload_error() {
        if !isolated("pinned_local_payload_returns_the_original_failed_wal_reload_error") {
            return;
        }
        struct TestDir(PathBuf);
        impl Drop for TestDir {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }
        fn fail_reload(_: &fs::File, _: &mut [u8], offset: u64) -> std::io::Result<usize> {
            assert_eq!(offset, WIDTH as u64);
            Err(std::io::Error::other("failed to reload cursor page"))
        }

        let dir = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("sqlite-cursor-reload-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let dir = TestDir(dir);
        let db = dir.0.join("db");
        fs::write(
            &db,
            [
                page(1, 13, 0, &[]),
                page(2, 13, 0, &[table_cell(7, b"old")]),
            ]
            .concat(),
        )
        .unwrap();
        let name = FileName {
            path: db.as_os_str().as_bytes().into(),
            parameters: Vec::new(),
        };
        let mut pager = JournalPager::open(
            Arc::new(UnixVfs::new(b"cursor-reload", LockingStyle::DotFile)),
            Some(&name),
            16,
            0,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(|_| {}),
        )
        .unwrap();
        pager.set_page_size(WIDTH as u32, None).unwrap();
        pager.locking_mode(Some(LockingMode::Exclusive));
        pager.shared_lock().unwrap();
        assert!(!pager.open_wal().unwrap());
        pager.shared_lock().unwrap();
        let page_one = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        let pin = pager.get(2, 0).unwrap();
        pager.write(&pin).unwrap();
        pin.with_bytes_mut(|bytes, _| {
            bytes.copy_from_slice(&page(2, 13, 0, &[table_cell(7, b"new")]))
        });
        pager.unref_not_null(pin);
        pager.flush().unwrap();

        let mut shared = shared_with_pager(pager, 2, page_one);
        let mut cursor = CursorData {
            root: 2,
            ..CursorData::default()
        };
        assert_eq!(
            first(&mut shared, &mut cursor, load).unwrap(),
            CursorPosition::Row
        );
        with_local_payload(&shared, &mut cursor, |bytes| assert_eq!(bytes, b"new")).unwrap();
        assert!(cursor.cell.is_some());

        unix_set_system_call(Some("pread"), Some(UnixSyscall::Pread(fail_reload))).unwrap();
        let result = shared.pager.rollback();
        unix_set_system_call(Some("pread"), None).unwrap();
        let error = result.unwrap_err();
        assert_eq!(error.code, IOERR_READ);
        assert_eq!(
            shared
                .pager
                .page_refcount(&current(&cursor).unwrap().page.page),
            1
        );
        let mut output = [0xee; 3];
        assert_eq!(
            read_payload(&mut shared, &mut cursor, 0, &mut output).unwrap_err(),
            error
        );
        assert_eq!(output, [0xee; 3]);
        assert_eq!(
            with_local_payload(&shared, &mut cursor, |_| panic!(
                "failed reload exposed payload"
            ))
            .unwrap_err(),
            error
        );
        assert_eq!(payload_size(&shared, &mut cursor).unwrap_err(), error);
        invalidate_cell(&mut cursor);
        assert_eq!(payload_size(&shared, &mut cursor).unwrap_err(), error);
    }

    #[test]
    fn checked_payload_and_steps_distinguish_restore_skip_and_fault() {
        if !isolated("checked_payload_and_steps_distinguish_restore_skip_and_fault") {
            return;
        }
        let mut shared = shared(&[page(1, 13, 0, &[table_cell(8, b"a"), table_cell(10, b"b")])]);
        let mut cursor = CursorData {
            root: 1,
            ..CursorData::default()
        };
        let mut output = [0xee];
        assert_eq!(
            read_payload_checked(&mut shared, &mut cursor, 0, &mut output, no_restore)
                .unwrap_err()
                .code,
            ResultCode::ABORT
        );
        cursor.state = CursorState::RequireSeek { skip: None };
        let restore = |shared: &mut BtSharedState, cursor: &mut CursorData| {
            seek_table(shared, cursor, 10, false, load)?;
            Ok(())
        };
        assert_eq!(
            read_payload_checked(&mut shared, &mut cursor, 0, &mut output, restore)
                .unwrap_err()
                .code,
            MOVED
        );
        assert_eq!(output, [0xee]);
        read_payload_checked(&mut shared, &mut cursor, 0, &mut output, no_restore).unwrap();
        assert_eq!(output, *b"b");
        cursor.state = CursorState::SkipNext(StepDirection::Next);
        assert_eq!(
            next(&mut shared, &mut cursor, 0, load, no_restore).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(integer_key(&shared, &mut cursor).unwrap(), 10);
        cursor.state = CursorState::SkipNext(StepDirection::Next);
        assert_eq!(
            previous(&mut shared, &mut cursor, 0, load, no_restore).unwrap(),
            CursorPosition::Row
        );
        assert_eq!(integer_key(&shared, &mut cursor).unwrap(), 8);
        cursor.state = CursorState::Fault(DbError::new(ResultCode::IOERR_NOMEM, "test fault"));
        assert_eq!(
            next(&mut shared, &mut cursor, 0, load, no_restore)
                .unwrap_err()
                .code,
            ResultCode::IOERR_NOMEM
        );
    }

    #[test]
    fn rejects_child_type_mismatch_and_empty_non_schema_interior_root() {
        if !isolated("rejects_child_type_mismatch_and_empty_non_schema_interior_root") {
            return;
        }
        let mut shared = shared(&[
            page(1, 5, 2, &[]),
            page(2, 10, 0, &[index_cell(7, None)]),
            page(3, 5, 2, &[]),
        ]);
        for root in [1, 3] {
            let mut cursor = CursorData {
                root,
                ..CursorData::default()
            };
            assert_eq!(
                first(&mut shared, &mut cursor, load).unwrap_err().code,
                ResultCode::CORRUPT
            );
            assert_eq!(cursor.path.pages().len(), 1);
        }
    }

    #[test]
    fn admitted_cursor_pin_blocks_saving_its_position_until_unpinned() {
        if !isolated("admitted_cursor_pin_blocks_saving_its_position_until_unpinned") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let shared = shared(&[page(1, 13, 0, &[table_cell(7, b"row")])]);
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, false))).unwrap();
        tree.state.transaction = TransactionState::Read;
        let guard = tree.enter(&locks).unwrap();
        let mut cursor = open_cursor_locked(&tree, &guard, 1, 0, None).unwrap();
        assert_eq!(cursor.first(&tree, &guard).unwrap(), CursorPosition::Row);

        cursor.set_pinned(&tree, &guard, true).unwrap();
        let foreign = BtreeLocks::default();
        assert_eq!(
            cursor
                .set_pinned(&tree, &foreign.enter_all(), false)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        {
            let mut shared = tree.shared.state.lock().unwrap();
            assert_eq!(
                page::save_all_cursors(&mut shared, 1, None)
                    .unwrap_err()
                    .code,
                ResultCode(2835)
            );
        }
        assert_eq!(cursor.integer_key(&tree, &guard).unwrap(), 7);
        cursor.set_pinned(&tree, &guard, false).unwrap();
        page::save_all_cursors(&mut tree.shared.state.lock().unwrap(), 1, None).unwrap();
        assert_eq!(
            cursor.seek_table(&tree, &guard, 7, false).unwrap(),
            Ordering::Equal
        );
    }

    #[test]
    fn open_registers_same_root_cursors_and_close_releases_last_page_one_pin() {
        if !isolated("open_registers_same_root_cursors_and_close_releases_last_page_one_pin") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let mut shared = shared(&[page(1, 13, 0, &[])]);
        shared.page_count = 0;
        shared.open_flags = BTREE_SINGLE;
        let mut tree = Btree::attach(&mut locks, Arc::new(BtShared::new(shared, false))).unwrap();
        tree.state.transaction = TransactionState::Read;
        let first_cursor = open_cursor(&tree, &locks, 1, 0, None).unwrap();
        let second_cursor = open_cursor(&tree, &locks, 1, 0, None).unwrap();
        let guard = tree.enter(&locks).unwrap();
        assert_eq!(first_cursor.root_page(&guard).unwrap(), 0);
        {
            let mut shared = tree.shared.state.lock().unwrap();
            let mut data = second_cursor.data.lock().unwrap();
            assert_ne!(data.flags & BTCF_MULTIPLE, 0);
            assert_ne!(first_cursor.data.lock().unwrap().flags & BTCF_MULTIPLE, 0);
            assert_eq!(data.pager_flags, PAGER_GET_READONLY);
            pin(&mut data);
            assert_ne!(data.flags & BTCF_PINNED, 0);
            unpin(&mut data);
            assert!(is_empty(&mut shared, &mut data, load).unwrap());
            assert_eq!(
                first(&mut shared, &mut data, load).unwrap(),
                CursorPosition::End
            );
        }
        assert!(!close_cursor(&tree, &guard, first_cursor).unwrap());
        {
            let mut shared = tree.shared.state.lock().unwrap();
            shared.transaction = TransactionState::None;
            assert!(shared.page_one.is_some());
        }
        assert!(close_cursor(&tree, &guard, second_cursor).unwrap());
        assert!(tree.shared.state.lock().unwrap().page_one.is_none());
    }
}
