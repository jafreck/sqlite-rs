//! B-tree freelist, cell mutation and sibling redistribution.
//!
//! Callers holding B-tree or cursor data locks must acquire them inside
//! `with_page_diagnostics` so corruption callbacks can reenter after unlock.

use super::cursor::set_cached_page_initialized;
use super::page::{
    AllocationMode, allocate_space, btree_compute_free_space, btree_get_has_content,
    btree_get_page, btree_get_unused_page, btree_init_page, btree_page_lookup, btree_parse_cell,
    btree_payload_to_local, btree_set_has_content, corrupt, corrupt_page, defragment_page,
    find_cell, free_space, get_2byte_not_zero, get_and_init_page, ptrmap_get, ptrmap_put,
    ptrmap_put_ovfl_ptr, release_page, release_page_not_null, replayed_page_with_free_space,
    with_page_diagnostics, zero_page,
};
use super::{BTREE_BULKLOAD, BtCursor, BtreePayload};
use crate::btreeint::{
    BTS_FAST_SECURE, BTS_SECURE_DELETE, BtSharedState, CellInfo, CursorData, CursorPage,
    CursorState, MemPage, OverflowCell, PTF_LEAF, PointerMapKind, get_2byte, put_2byte,
};
use crate::pager::{DbPage, PAGER_GET_NOCONTENT, Pgno};
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::util::{abs_int32, get_4byte, get_varint, put_4byte, put_varint};
use std::collections::HashSet;
use std::ops::Range;
use std::sync::Arc;

const NN: usize = 1;
const NB: usize = NN * 2 + 1;
const MAX_SIBLINGS: usize = NB + 2;
const FIRST_TRUNK: usize = 32;
const FREE_COUNT: usize = 36;

fn no_memory() -> DbError {
    DbError::new(
        ResultCode::NOMEM,
        "cannot allocate B-tree balancing workspace",
    )
}

fn usable(shared: &BtSharedState) -> usize {
    shared.geometry.usable_size() as usize
}

fn read_bytes<T>(
    shared: &BtSharedState,
    pin: &DbPage,
    read: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    let mut read = Some(read);
    let mut output = None;
    shared.pager.with_page_data(pin, &mut |bytes| {
        output = Some(
            bytes
                .get(..usable(shared))
                .ok_or_else(|| corrupt("truncated B-tree page"))
                .and_then(read.take().expect("one pager data view")),
        );
    })?;
    output.expect("pager supplied a data view")
}

fn read_word(bytes: &[u8], at: usize) -> DbResult<Pgno> {
    get_4byte(
        bytes
            .get(at..)
            .ok_or_else(|| corrupt("missing B-tree page number"))?,
    )
}

fn header_pin(shared: &BtSharedState) -> DbResult<&DbPage> {
    shared
        .page_one
        .as_ref()
        .map(|one| &one.page)
        .ok_or_else(|| {
            DbError::new(
                ResultCode::MISUSE,
                "freelist requires a pinned database header",
            )
        })
}

fn edit_header(
    shared: &mut BtSharedState,
    edit: impl FnOnce(&mut [u8]) -> DbResult<()>,
) -> DbResult<()> {
    let one = shared.page_one.as_ref().ok_or_else(|| {
        DbError::new(
            ResultCode::MISUSE,
            "freelist requires a pinned database header",
        )
    })?;
    shared.pager.write(&one.page)?;
    one.page.with_bytes_mut(|bytes, _| edit(bytes))
}

fn data_page(shared: &BtSharedState, number: Pgno) -> bool {
    (2..=shared.page_count).contains(&number)
        && number != shared.geometry.pending_byte_page()
        && !(shared.auto_vacuum && shared.geometry.is_pointer_map_page(number))
}

fn next_data_page(shared: &BtSharedState, mut number: Pgno) -> DbResult<Pgno> {
    loop {
        number = number
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "B-tree page number exhausted"))?;
        if number != shared.geometry.pending_byte_page()
            && !(shared.auto_vacuum && shared.geometry.is_pointer_map_page(number))
        {
            return Ok(number);
        }
    }
}

fn dirty_unused(shared: &mut BtSharedState, number: Pgno, flags: u8) -> DbResult<MemPage> {
    let page = btree_get_unused_page(shared, number, flags)?;
    if let Err(error) = shared.pager.write(&page.page) {
        release_page_not_null(shared, page);
        return Err(error);
    }
    Ok(page)
}

fn freelist(shared: &BtSharedState) -> DbResult<(Pgno, Pgno)> {
    read_bytes(shared, header_pin(shared)?, |bytes| {
        Ok((
            read_word(bytes, FIRST_TRUNK)?,
            read_word(bytes, FREE_COUNT)?,
        ))
    })
}

fn trunk_header(number: Pgno, bytes: &[u8]) -> DbResult<(Pgno, usize)> {
    let leaves = read_word(bytes, 4)? as usize;
    if leaves > bytes.len() / 4 - 2 {
        return Err(corrupt_page(
            number,
            "freelist trunk leaf count exceeds page capacity",
        ));
    }
    Ok((read_word(bytes, 0)?, leaves))
}

fn link_trunk(shared: &mut BtSharedState, previous: Pgno, next: Pgno) -> DbResult<()> {
    if previous == 1 {
        return edit_header(shared, |bytes| put_4byte(&mut bytes[FIRST_TRUNK..], next));
    }
    let page = dirty_unused(shared, previous, 0)?;
    let result = page.page.with_bytes_mut(|bytes, _| put_4byte(bytes, next));
    release_page_not_null(shared, page);
    result
}

// The returned page is dirty and pinned; the caller owns its pager reference.
pub fn allocate_btree_page(
    shared: &mut BtSharedState,
    nearby: Pgno,
    mode: AllocationMode,
) -> DbResult<MemPage> {
    with_page_diagnostics(|| allocate_btree_page_inner(shared, nearby, mode))
}

fn allocate_btree_page_inner(
    shared: &mut BtSharedState,
    nearby: Pgno,
    mode: AllocationMode,
) -> DbResult<MemPage> {
    let (mut number, count) = freelist(shared)?;
    if count >= shared.page_count {
        return Err(corrupt("freelist page count exceeds database size"));
    }
    if count == 0 {
        let flags = if shared.truncate_on_commit {
            0
        } else {
            PAGER_GET_NOCONTENT
        };
        edit_header(shared, |_| Ok(()))?;
        let old_end = shared.page_count;
        let end = next_data_page(shared, old_end)?;
        for pgno in old_end + 1..end {
            if pgno != shared.geometry.pending_byte_page() {
                shared.page_count = pgno;
                let map = dirty_unused(shared, pgno, flags)?;
                release_page_not_null(shared, map);
            }
        }
        shared.page_count = end;
        edit_header(shared, |bytes| put_4byte(&mut bytes[28..], end))?;
        let page = dirty_unused(shared, end, flags)?;
        if shared.flags & BTS_FAST_SECURE != 0 {
            page.page.with_bytes_mut(|bytes, _| bytes.fill(0));
        }
        return Ok(page);
    }

    let search = match mode {
        AllocationMode::Any => false,
        AllocationMode::Exact => {
            shared.auto_vacuum
                && nearby <= shared.page_count
                && ptrmap_get(shared, nearby)?.0 == PointerMapKind::Free
        }
        AllocationMode::AtMost => true,
    };
    let matches = |pgno| pgno == nearby || (mode == AllocationMode::AtMost && pgno < nearby);
    let distance = |pgno: Pgno| abs_int32(pgno.wrapping_sub(nearby) as i32);
    edit_header(shared, |bytes| {
        put_4byte(&mut bytes[FREE_COUNT..], count - 1)
    })?;
    let mut previous = 1;
    for _ in 0..count {
        if !data_page(shared, number) {
            return Err(corrupt_page(previous, "invalid freelist trunk page number"));
        }
        let trunk = btree_get_unused_page(shared, number, 0)?;
        let choice = (|| {
            let (next, count, leaf) = read_bytes(shared, &trunk.page, |bytes| {
                let (next, count) = trunk_header(number, bytes)?;
                let mut selected = None;
                for i in 0..count {
                    let pgno = read_word(bytes, 8 + i * 4)?;
                    if selected.is_none_or(|(_, best): (usize, Pgno)| {
                        nearby != 0
                            && mode != AllocationMode::AtMost
                            && distance(pgno) < distance(best)
                    }) {
                        selected = Some((i, pgno));
                    }
                    if nearby != 0 && mode == AllocationMode::AtMost && pgno <= nearby {
                        selected = Some((i, pgno));
                        break;
                    }
                }
                Ok((next, count, selected))
            })?;
            if (!search && count == 0) || (search && matches(number)) {
                shared.pager.write(&trunk.page)?;
                let replacement = if count == 0 {
                    next
                } else {
                    let first = read_bytes(shared, &trunk.page, |bytes| read_word(bytes, 8))?;
                    if !data_page(shared, first) || first == previous {
                        return Err(corrupt_page(number, "invalid replacement freelist trunk"));
                    }
                    let mut copy = Vec::new();
                    copy.try_reserve_exact((count - 1) * 4)
                        .map_err(|_| no_memory())?;
                    read_bytes(shared, &trunk.page, |bytes| {
                        copy.extend_from_slice(&bytes[12..8 + count * 4]);
                        Ok(())
                    })?;
                    let page = dirty_unused(shared, first, 0)?;
                    let result: DbResult<()> = page.page.with_bytes_mut(|bytes, _| {
                        put_4byte(bytes, next)?;
                        put_4byte(&mut bytes[4..], (count - 1) as u32)?;
                        bytes[8..8 + copy.len()].copy_from_slice(&copy);
                        Ok(())
                    });
                    release_page_not_null(shared, page);
                    result?;
                    first
                };
                link_trunk(shared, previous, replacement)?;
                return Ok((None, true, next));
            }
            if let Some((index, pgno)) = leaf {
                if !data_page(shared, pgno) || pgno == previous {
                    return Err(corrupt_page(number, "invalid freelist leaf page number"));
                }
                if !search || matches(pgno) {
                    shared.pager.write(&trunk.page)?;
                    trunk.page.with_bytes_mut(|bytes, _| {
                        let last = 4 + count * 4;
                        if index + 1 != count {
                            bytes.copy_within(last..last + 4, 8 + index * 4);
                        }
                        put_4byte(&mut bytes[4..], (count - 1) as u32)
                    })?;
                    let flags = if btree_get_has_content(shared, pgno) {
                        0
                    } else {
                        PAGER_GET_NOCONTENT
                    };
                    return Ok((Some(dirty_unused(shared, pgno, flags)?), false, next));
                }
            }
            Ok((None, false, next))
        })();
        if matches!(&choice, Ok((_, true, _))) {
            return Ok(trunk);
        }
        release_page_not_null(shared, trunk);
        let (page, _, next) = choice?;
        if let Some(page) = page {
            return Ok(page);
        }
        previous = number;
        number = next;
    }
    Err(corrupt("freelist search exhausted the recorded page count"))
}

fn map_put(
    shared: &mut BtSharedState,
    page: Pgno,
    kind: PointerMapKind,
    parent: Pgno,
) -> DbResult<()> {
    let mut result = Ok(());
    ptrmap_put(shared, page, kind, parent, &mut result);
    result
}

fn map_overflow(shared: &mut BtSharedState, page: &MemPage, cell: &[u8]) -> DbResult<()> {
    let mut result = Ok(());
    ptrmap_put_ovfl_ptr(shared, page, cell, &mut result);
    result
}

pub fn free_page2(
    shared: &mut BtSharedState,
    page: Option<&mut MemPage>,
    number: Pgno,
) -> DbResult<()> {
    with_page_diagnostics(|| free_page2_inner(shared, page, number))
}

fn free_page2_inner(
    shared: &mut BtSharedState,
    page: Option<&mut MemPage>,
    number: Pgno,
) -> DbResult<()> {
    if !data_page(shared, number) {
        return Err(corrupt_page(number, "invalid page number to free"));
    }
    if let Some(page) = page {
        if page.page_number() != number {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "freelist pin has the wrong page number",
            ));
        }
        return free_pinned(shared, Some(page), number);
    }
    let mut cached = btree_page_lookup(shared, number)?;
    let result = free_pinned(shared, cached.as_mut(), number);
    release_page(shared, cached);
    result
}

fn free_pinned(
    shared: &mut BtSharedState,
    mut page: Option<&mut MemPage>,
    number: Pgno,
) -> DbResult<()> {
    let mut acquired = None;
    let secure = shared.flags & BTS_SECURE_DELETE != 0;
    let result = (|| {
        let (head, count) = freelist(shared)?;
        if count >= shared.page_count - 1 || head == number {
            return Err(corrupt_page(
                1,
                "invalid freelist header while freeing a page",
            ));
        }
        edit_header(shared, |bytes| {
            put_4byte(&mut bytes[FREE_COUNT..], count + 1)
        })?;
        if secure {
            if page.is_none() {
                acquired = Some(btree_get_page(shared, number, 0)?);
            }
            let pin = &page
                .as_deref()
                .or(acquired.as_ref())
                .expect("free page pin")
                .page;
            shared.pager.write(pin)?;
            pin.with_bytes_mut(|bytes, _| bytes.fill(0));
        }
        if shared.auto_vacuum {
            map_put(shared, number, PointerMapKind::Free, 0)?;
        }
        let mut next = 0;
        if count != 0 {
            if !data_page(shared, head) {
                return Err(corrupt_page(1, "invalid head of freelist"));
            }
            let trunk = btree_get_page(shared, head, 0)?;
            let added: DbResult<bool> = (|| {
                let (_, leaves) =
                    read_bytes(shared, &trunk.page, |bytes| trunk_header(head, bytes))?;
                // Leave six otherwise usable slots empty for pre-3.6 SQLite.
                if leaves >= usable(shared) / 4 - 8 {
                    return Ok(false);
                }
                shared.pager.write(&trunk.page)?;
                trunk.page.with_bytes_mut(|bytes, _| {
                    put_4byte(&mut bytes[4..], (leaves + 1) as u32)?;
                    put_4byte(&mut bytes[8 + 4 * leaves..], number)
                })?;
                if !secure {
                    if let Some(page) = page.as_deref() {
                        shared.pager.dont_write(&page.page)?;
                    }
                }
                btree_set_has_content(shared, number)?;
                Ok(true)
            })();
            release_page_not_null(shared, trunk);
            if added? {
                return Ok(());
            }
            next = head;
        }
        if page.is_none() && acquired.is_none() {
            acquired = Some(btree_get_page(shared, number, 0)?);
        }
        let pin = &page
            .as_deref()
            .or(acquired.as_ref())
            .expect("new trunk pin")
            .page;
        shared.pager.write(pin)?;
        pin.with_bytes_mut(|bytes, _| {
            put_4byte(bytes, next)?;
            put_4byte(&mut bytes[4..], 0)
        })?;
        edit_header(shared, |bytes| put_4byte(&mut bytes[FIRST_TRUNK..], number))
    })();
    if let Some(page) = page.take().or(acquired.as_mut()) {
        page.initialized = false;
        set_cached_page_initialized(&page.page, false);
    }
    release_page(shared, acquired);
    result
}

pub fn free_page(shared: &mut BtSharedState, page: &mut MemPage) -> DbResult<()> {
    let number = page.page_number();
    free_page2(shared, Some(page), number)
}

pub fn btree_clear_cell(
    shared: &mut BtSharedState,
    page: &MemPage,
    cell: &[u8],
) -> DbResult<CellInfo> {
    with_page_diagnostics(|| {
        let info = (page.parse_cell)(page, cell)?;
        if u32::from(info.local_size) != info.payload_size {
            clear_cell_overflow_inner(shared, cell, &info)?;
        }
        Ok(info)
    })
}

pub fn clear_cell_overflow(
    shared: &mut BtSharedState,
    cell: &[u8],
    info: &CellInfo,
) -> DbResult<()> {
    with_page_diagnostics(|| clear_cell_overflow_inner(shared, cell, info))
}

fn clear_cell_overflow_inner(
    shared: &mut BtSharedState,
    cell: &[u8],
    info: &CellInfo,
) -> DbResult<()> {
    let remaining = info
        .payload_size
        .checked_sub(u32::from(info.local_size))
        .filter(|&n| n != 0)
        .ok_or_else(|| corrupt("cell has no overflow payload"))?;
    let link = usize::from(info.cell_size)
        .checked_sub(4)
        .ok_or_else(|| corrupt("missing cell overflow link"))?;
    let mut number = read_word(cell, link)?;
    let count = remaining.div_ceil((usable(shared) - 4) as u32);
    let mut visited = HashSet::new();
    for i in 0..count {
        check_overflow_page(shared, number, &mut visited)?;
        let mut guessed = None;
        if i + 1 < count && shared.auto_vacuum {
            let candidate = next_data_page(shared, number)?;
            if candidate <= shared.page_count
                && ptrmap_get(shared, candidate)? == (PointerMapKind::NextOverflow, number)
            {
                guessed = Some(candidate);
            }
        }
        let mut page = if i + 1 < count && guessed.is_none() {
            Some(btree_get_page(shared, number, 0)?)
        } else {
            btree_page_lookup(shared, number)?
        };
        let result = (|| {
            if page
                .as_ref()
                .is_some_and(|p| shared.pager.page_refcount(&p.page) != 1)
            {
                return Err(corrupt_page(number, "overflow page is already pinned"));
            }
            let next = if i + 1 == count {
                0
            } else if let Some(next) = guessed {
                next
            } else {
                read_bytes(
                    shared,
                    &page.as_ref().expect("overflow link pin").page,
                    |bytes| read_word(bytes, 0),
                )?
            };
            free_pinned(shared, page.as_mut(), number)?;
            Ok(next)
        })();
        release_page(shared, page);
        number = result?;
    }
    Ok(())
}

fn check_overflow_page(
    shared: &BtSharedState,
    number: Pgno,
    visited: &mut HashSet<Pgno>,
) -> DbResult<()> {
    if !data_page(shared, number) || visited.contains(&number) {
        return Err(corrupt_page(
            number,
            "invalid or cyclic B-tree overflow chain",
        ));
    }
    visited.try_reserve(1).map_err(|_| no_memory())?;
    visited.insert(number);
    Ok(())
}

fn copy_payload(dest: &mut [u8], data: &[u8], offset: usize) {
    let from = offset.min(data.len());
    let count = dest.len().min(data.len() - from);
    dest[..count].copy_from_slice(&data[from..from + count]);
    dest[count..].fill(0);
}

pub fn fill_in_cell(
    shared: &mut BtSharedState,
    page: &MemPage,
    payload: &BtreePayload<'_>,
) -> DbResult<Vec<u8>> {
    let mut cell = Vec::new();
    fill_in_cell_into(shared, page, payload, &mut cell)?;
    Ok(cell)
}

pub(super) fn fill_in_cell_into(
    shared: &mut BtSharedState,
    page: &MemPage,
    payload: &BtreePayload<'_>,
    cell: &mut Vec<u8>,
) -> DbResult<()> {
    with_page_diagnostics(|| fill_in_cell_inner(shared, page, payload, cell))
}

fn fill_in_cell_inner(
    shared: &mut BtSharedState,
    page: &MemPage,
    payload: &BtreePayload<'_>,
    cell: &mut Vec<u8>,
) -> DbResult<()> {
    let (data, length, rowid) = match *payload {
        BtreePayload::Table {
            rowid,
            data,
            zero_tail,
        } if page.integer_key_leaf => (data, data.len().checked_add(zero_tail), Some(rowid)),
        BtreePayload::Index { encoded_key, .. } if !page.integer_key => {
            (encoded_key, Some(encoded_key.len()), None)
        }
        _ => {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "payload does not match B-tree page type",
            ));
        }
    };
    let length = length
        .filter(|&n| n <= i32::MAX as usize)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "B-tree payload exceeds size limit"))?;
    let mut header = [0; 22];
    let mut size = usize::from(page.child_pointer_size);
    size += usize::from(put_varint(&mut header[size..], length as u64)?);
    if let Some(rowid) = rowid {
        size += usize::from(put_varint(&mut header[size..], rowid as u64)?);
    }
    let local = usize::from(btree_payload_to_local(page, usable(shared), length as u64)?);
    let cell_size = (size + local + if local < length { 4 } else { 0 }).max(4);
    cell.clear();
    cell.try_reserve_exact(cell_size).map_err(|_| no_memory())?;
    cell.extend_from_slice(&header[..size]);
    cell.resize(cell_size, 0);
    copy_payload(&mut cell[size..size + local], data, 0);

    let per_page = usable(shared) - 4;
    let mut previous = None::<MemPage>;
    let result = (|| {
        for offset in (local..length).step_by(per_page) {
            let prior = previous.as_ref().map_or(0, MemPage::page_number);
            let nearby = if shared.auto_vacuum {
                next_data_page(shared, prior)?
            } else {
                prior
            };
            let new_page = allocate_btree_page(shared, nearby, AllocationMode::Any)?;
            let number = new_page.page_number();
            let old = previous.replace(new_page);
            let init: DbResult<()> = (|| {
                if shared.auto_vacuum {
                    let kind = if prior == 0 {
                        PointerMapKind::FirstOverflow
                    } else {
                        PointerMapKind::NextOverflow
                    };
                    map_put(shared, number, kind, prior)?;
                }
                if let Some(old) = &old {
                    old.page
                        .with_bytes_mut(|bytes, _| put_4byte(bytes, number))?;
                } else {
                    put_4byte(&mut cell[size + local..], number)?;
                }
                let amt = per_page.min(length - offset);
                previous
                    .as_ref()
                    .expect("allocated overflow page")
                    .page
                    .with_bytes_mut(|bytes, _| {
                        put_4byte(bytes, 0)?;
                        copy_payload(&mut bytes[4..4 + amt], data, offset);
                        Ok(())
                    })
            })();
            release_page(shared, old);
            init?;
        }
        Ok(())
    })();
    release_page(shared, previous);
    result
}

fn read_half(bytes: &[u8], at: usize) -> DbResult<usize> {
    Ok(usize::from(get_2byte(
        bytes
            .get(at..)
            .ok_or_else(|| corrupt("missing B-tree page field"))?,
    )?))
}

fn write_half(bytes: &mut [u8], at: usize, value: usize) -> DbResult<()> {
    let value = u16::try_from(value).or_else(|_| {
        if value == 65_536 {
            Ok(0)
        } else {
            Err(corrupt("B-tree page field overflows 16 bits"))
        }
    })?;
    put_2byte(
        bytes
            .get_mut(at..)
            .ok_or_else(|| corrupt("missing B-tree page field"))?,
        value,
    )
}

fn page_flags(shared: &BtSharedState, page: &MemPage) -> DbResult<u8> {
    read_bytes(shared, &page.page, |bytes| {
        Ok(bytes[usize::from(page.header_offset)])
    })
}

fn cell_at<'a>(page: &MemPage, bytes: &'a [u8], index: u16) -> DbResult<&'a [u8]> {
    let cell = find_cell(page, bytes, index)?;
    let size = usize::from((page.cell_size)(page, cell)?);
    cell.get(..size)
        .ok_or_else(|| corrupt("truncated B-tree cell"))
}

fn free_bytes(shared: &BtSharedState, page: &mut MemPage) -> DbResult<usize> {
    if page.free_bytes.is_none() {
        btree_compute_free_space(shared, page)?;
    }
    page.free_bytes
        .map(usize::from)
        .ok_or_else(|| corrupt("unknown B-tree page free space"))
}

pub fn drop_cell(
    shared: &mut BtSharedState,
    page: &mut MemPage,
    index: u16,
    size: u16,
) -> DbResult<()> {
    with_page_diagnostics(|| drop_cell_inner(shared, page, index, size))
}

fn drop_cell_inner(
    shared: &mut BtSharedState,
    page: &mut MemPage,
    index: u16,
    size: u16,
) -> DbResult<()> {
    let number = page.page_number();
    free_bytes(shared, page)?;
    let offset = read_bytes(shared, &page.page, |bytes| {
        let body = cell_at(page, bytes, index)?;
        if body.len() != usize::from(size) {
            return Err(corrupt_page(
                number,
                "incorrect size of removed B-tree cell",
            ));
        }
        read_half(
            bytes,
            usize::from(page.cell_offset) + 2 * usize::from(index),
        )
    })?;
    shared.pager.write(&page.page)?;
    free_space(shared, page, offset, usize::from(size))?;
    let count = usize::from(page.cell_count - 1);
    let hdr = usize::from(page.header_offset);
    let pointers = usize::from(page.cell_offset);
    let end = usable(shared);
    page.page.with_bytes_mut(|bytes, _| {
        write_half(bytes, hdr + 3, count)?;
        if count == 0 {
            write_half(bytes, hdr + 1, 0)?;
            write_half(bytes, hdr + 5, end)?;
            bytes[hdr + 7] = 0;
        } else {
            let slot = pointers + 2 * usize::from(index);
            bytes.copy_within(slot + 2..pointers + 2 * (count + 1), slot);
        }
        Ok::<_, DbError>(())
    })?;
    page.cell_count -= 1;
    page.free_bytes = if count == 0 {
        Some((end - pointers) as u16)
    } else {
        page.free_bytes.and_then(|free| free.checked_add(2))
    };
    Ok(())
}

fn copy_cell(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())
        .map_err(|_| no_memory())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

pub fn insert_cell(
    shared: &mut BtSharedState,
    page: &mut MemPage,
    index: u16,
    cell: &[u8],
    child: Pgno,
) -> DbResult<()> {
    with_page_diagnostics(|| insert_cell_impl(shared, page, index, cell, Some(child)))
}

pub fn insert_cell_fast(
    shared: &mut BtSharedState,
    page: &mut MemPage,
    index: u16,
    cell: &[u8],
) -> DbResult<()> {
    with_page_diagnostics(|| insert_cell_impl(shared, page, index, cell, None))
}

fn insert_cell_impl(
    shared: &mut BtSharedState,
    page: &mut MemPage,
    index: u16,
    cell: &[u8],
    child: Option<Pgno>,
) -> DbResult<()> {
    if let Some(current) = replayed_page_with_free_space(shared, page)? {
        *page = current;
    }
    let number = page.page_number();
    if child.is_some_and(|child| page.leaf || child == 0 || cell.len() < 4) {
        return Err(corrupt_page(number, "invalid child pointer for interior cell"));
    }
    let size = usize::from((page.cell_size)(page, cell)?);
    if size != cell.len() {
        return Err(corrupt_page(
            number,
            "incorrect size of inserted B-tree cell",
        ));
    }
    let overflow_count = page.overflow.iter().flatten().count();
    if usize::from(index) > usize::from(page.cell_count) + overflow_count {
        return Err(corrupt_page(number, "invalid B-tree cell insertion index"));
    }
    let free = free_bytes(shared, page)?;
    if overflow_count != 0 || size + 2 > free {
        if overflow_count >= page.overflow.len() - 1
            || (overflow_count != 0
                && page.overflow[overflow_count - 1]
                    .as_ref()
                    .and_then(|cell| cell.before.checked_add(1))
                    != Some(index))
        {
            return Err(corrupt_page(
                number,
                "invalid B-tree overflow cell order or count",
            ));
        }
        let mut body = copy_cell(cell)?;
        if let Some(child) = child {
            put_4byte(&mut body, child)?;
        }
        page.overflow[overflow_count] = Some(OverflowCell {
            before: index,
            body,
        });
        return Ok(());
    }

    shared.pager.write(&page.page)?;
    let offset = allocate_space(shared, page, size)?;
    let first = usize::from(page.cell_offset);
    let slot = first + 2 * usize::from(index);
    let end = first + 2 * usize::from(page.cell_count);
    let count = page.cell_count + 1;
    page.page.with_bytes_mut(|bytes, _| {
        let dest = &mut bytes[offset..offset + size];
        dest.copy_from_slice(cell);
        if let Some(child) = child {
            put_4byte(dest, child)?;
        }
        bytes.copy_within(slot..end, slot + 2);
        write_half(bytes, slot, offset)?;
        write_half(
            bytes,
            usize::from(page.header_offset) + 3,
            usize::from(count),
        )
    })?;
    page.cell_count = count;
    page.free_bytes = Some((free - size - 2) as u16);
    if shared.auto_vacuum {
        map_overflow(shared, page, cell)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct CellOrigin {
    page: Pgno,
    offset: usize,
}

struct BalanceCell {
    start: usize,
    end: usize,
    size: u16,
    origin: Option<CellOrigin>,
}

// Each copied cell has its own bounds, replacing the source page-end and
// cumulative run indexes needed when cells are borrowed by address in C.
#[derive(Default)]
struct CellArray {
    cells: Vec<BalanceCell>,
    bytes: Vec<u8>,
}

impl CellArray {
    fn push(&mut self, cell: &[u8], known_size: u16, origin: Option<CellOrigin>) -> DbResult<()> {
        self.push_with_prefix(&[], cell, known_size, origin)
    }

    fn push_with_prefix(
        &mut self,
        prefix: &[u8],
        cell: &[u8],
        size: u16,
        origin: Option<CellOrigin>,
    ) -> DbResult<()> {
        let len = prefix.len().checked_add(cell.len()).ok_or_else(no_memory)?;
        self.cells.try_reserve(1).map_err(|_| no_memory())?;
        self.bytes.try_reserve(len).map_err(|_| no_memory())?;
        let start = self.bytes.len();
        self.bytes.extend_from_slice(prefix);
        self.bytes.extend_from_slice(cell);
        self.cells.push(BalanceCell {
            start,
            end: start + len,
            size,
            origin,
        });
        Ok(())
    }

    fn compute_cell_size(&mut self, reference: &MemPage, index: usize) -> DbResult<usize> {
        let cell = self
            .cells
            .get_mut(index)
            .ok_or_else(|| corrupt("invalid balancing cell index"))?;
        cell.size = (reference.cell_size)(reference, &self.bytes[cell.start..cell.end])?;
        Ok(usize::from(cell.size))
    }

    fn cached_cell_size(&mut self, reference: &MemPage, index: usize) -> DbResult<usize> {
        let size = self
            .cells
            .get(index)
            .ok_or_else(|| corrupt("invalid balancing cell index"))?
            .size;
        if size == 0 {
            self.compute_cell_size(reference, index)
        } else {
            Ok(usize::from(size))
        }
    }

    fn populate_cell_cache(&mut self, reference: &MemPage, range: Range<usize>) -> DbResult<()> {
        for index in range {
            self.cached_cell_size(reference, index)?;
        }
        Ok(())
    }

    fn body(&self, index: usize) -> DbResult<&[u8]> {
        let cell = self
            .cells
            .get(index)
            .ok_or_else(|| corrupt("invalid balancing cell index"))?;
        let end = cell.start + usize::from(cell.size);
        if cell.size == 0 || end > cell.end {
            return Err(corrupt("invalid cached B-tree cell size"));
        }
        Ok(&self.bytes[cell.start..end])
    }

    fn collect_page(&mut self, shared: &BtSharedState, page: &MemPage) -> DbResult<()> {
        let pgno = page.page_number();
        read_bytes(shared, &page.page, |bytes| {
            let mut overflow = page.overflow.iter().flatten().peekable();
            let mut index = 0;
            for slot in 0..=page.cell_count {
                while overflow.peek().is_some_and(|cell| cell.before == index) {
                    let cell = overflow.next().expect("pending overflow cell");
                    self.push(&cell.body, 0, None)?;
                    index += 1;
                }
                if slot < page.cell_count {
                    let cell = cell_at(page, bytes, slot)?;
                    let offset = bytes.len() - find_cell(page, bytes, slot)?.len();
                    self.push(
                        cell,
                        cell.len() as u16,
                        Some(CellOrigin { page: pgno, offset }),
                    )?;
                    index += 1;
                }
            }
            if overflow.next().is_some() {
                return Err(corrupt_page(pgno, "out-of-order B-tree overflow cells"));
            }
            Ok(())
        })
    }
}

fn page_free_array(
    shared: &BtSharedState,
    page: &mut MemPage,
    origin: Pgno,
    range: Range<usize>,
    array: &CellArray,
) -> DbResult<()> {
    let cells = array
        .cells
        .get(range)
        .ok_or_else(|| corrupt("invalid page edit range"))?;
    let mut pending = None::<Range<usize>>;
    for cell in cells {
        let Some(location) = cell.origin.filter(|at| at.page == origin) else {
            continue;
        };
        let next = location.offset..location.offset + usize::from(cell.size);
        if let Some(prior) = pending.as_mut() {
            if prior.end == next.start {
                prior.end = next.end;
                continue;
            }
            if next.end == prior.start {
                prior.start = next.start;
                continue;
            }
            free_space(shared, page, prior.start, prior.len())?;
        }
        pending = Some(next);
    }
    if let Some(prior) = pending {
        free_space(shared, page, prior.start, prior.len())?;
    }
    Ok(())
}

fn freeblock_slot(
    bytes: &mut [u8],
    hdr: usize,
    begin: usize,
    size: usize,
) -> DbResult<Option<usize>> {
    let mut link = hdr + 1;
    let mut block = read_half(bytes, link)?;
    while block != 0 {
        if block <= link || block < begin || block > bytes.len() - 4 {
            return Err(corrupt("invalid freeblock during B-tree balance"));
        }
        let width = read_half(bytes, block + 2)?;
        if width < 4 || width > bytes.len() - block {
            return Err(corrupt("invalid freeblock size during B-tree balance"));
        }
        let next = read_half(bytes, block)?;
        if next != 0 && next < block + width {
            return Err(corrupt("overlapping freeblocks during B-tree balance"));
        }
        if let Some(excess) = width.checked_sub(size) {
            if excess >= 4 {
                write_half(bytes, block + 2, excess)?;
                return Ok(Some(block + excess));
            }
            if bytes[hdr + 7] > 57 {
                break;
            }
            write_half(bytes, link, next)?;
            bytes[hdr + 7] += excess as u8;
            return Ok(Some(block));
        }
        link = block;
        block = next;
    }
    Ok(None)
}

// Returns false when a fragmented page has to be rebuilt.
fn page_insert_array(
    shared: &BtSharedState,
    page: &MemPage,
    origin: Option<(Pgno, &Range<usize>)>,
    range: Range<usize>,
    array: &CellArray,
) -> DbResult<bool> {
    let hdr = usize::from(page.header_offset);
    let pointers = usize::from(page.cell_offset);
    let begin = pointers + range.len() * 2;
    let end = usable(shared);
    page.page.with_bytes_mut(|bytes, _| {
        let bytes = &mut bytes[..end];
        let mut top = get_2byte_not_zero(&bytes[hdr + 5..])?;
        if top > end {
            return Err(corrupt("cell content starts after usable bytes"));
        }
        if top < begin {
            return Ok(false);
        }
        for (i, index) in range.clone().enumerate() {
            let cell = array.body(index)?;
            let location = array.cells[index].origin;
            let existing = origin.and_then(|(number, old)| {
                location.filter(|loc| old.contains(&index) && loc.page == number)
            });
            let offset = if let Some(loc) = existing {
                loc.offset
            } else {
                let offset = if let Some(slot) = freeblock_slot(bytes, hdr, begin, cell.len())? {
                    slot
                } else if top - begin >= cell.len() {
                    top -= cell.len();
                    top
                } else {
                    return Ok(false);
                };
                bytes[offset..offset + cell.len()].copy_from_slice(cell);
                offset
            };
            write_half(bytes, pointers + i * 2, offset)?;
        }
        write_half(bytes, hdr + 3, range.len())?;
        write_half(bytes, hdr + 5, top)?;
        Ok(true)
    })
}

fn rebuild_page(
    shared: &BtSharedState,
    page: &mut MemPage,
    range: Range<usize>,
    array: &CellArray,
) -> DbResult<()> {
    let hdr = usize::from(page.header_offset);
    let pointers = usize::from(page.cell_offset);
    let begin = pointers + 2 * range.len();
    let end = usable(shared);
    page.page.with_bytes_mut(|bytes, _| {
        let mut top = end;
        for (n, index) in range.clone().enumerate() {
            let cell = array.body(index)?;
            let offset = top
                .checked_sub(cell.len())
                .filter(|&offset| offset >= begin)
                .ok_or_else(|| corrupt("balanced cells do not fit on page"))?;
            bytes[offset..top].copy_from_slice(cell);
            write_half(bytes, pointers + n * 2, offset)?;
            top = offset;
        }
        if top < begin {
            return Err(corrupt("balanced cell pointers do not fit on page"));
        }
        write_half(bytes, hdr + 1, 0)?;
        write_half(bytes, hdr + 3, range.len())?;
        write_half(bytes, hdr + 5, top)?;
        bytes[hdr + 7] = 0;
        if shared.flags & BTS_FAST_SECURE != 0 {
            bytes[begin..top].fill(0);
        }
        Ok::<_, DbError>(())
    })?;
    page.cell_count = range.len() as u16;
    page.overflow = std::array::from_fn(|_| None);
    page.free_bytes = None;
    Ok(())
}

fn edit_page(
    shared: &BtSharedState,
    page: &mut MemPage,
    origin: Pgno,
    old: Range<usize>,
    new: Range<usize>,
    array: &CellArray,
) -> DbResult<()> {
    if old.start < new.start {
        page_free_array(
            shared,
            page,
            origin,
            old.start..old.end.min(new.start),
            array,
        )?;
    }
    if new.end < old.end {
        page_free_array(shared, page, origin, old.start.max(new.end)..old.end, array)?;
    }
    if !page_insert_array(shared, page, Some((origin, &old)), new.clone(), array)? {
        return rebuild_page(shared, page, new, array);
    }
    page.cell_count = new.len() as u16;
    page.overflow = std::array::from_fn(|_| None);
    page.free_bytes = None;
    Ok(())
}

pub fn btree_overwrite_content(
    shared: &mut BtSharedState,
    page: &MemPage,
    dest: Range<usize>,
    data: &[u8],
    offset: usize,
) -> DbResult<()> {
    with_page_diagnostics(|| btree_overwrite_content_inner(shared, page, dest, data, offset))
}

fn btree_overwrite_content_inner(
    shared: &mut BtSharedState,
    page: &MemPage,
    dest: Range<usize>,
    data: &[u8],
    offset: usize,
) -> DbResult<()> {
    let number = page.page_number();
    let from = offset.min(data.len());
    let count = dest.len().min(data.len() - from);
    let input = &data[from..from + count];
    let (data_changed, zero_from) = read_bytes(shared, &page.page, |bytes| {
        let old = bytes
            .get(dest.clone())
            .ok_or_else(|| corrupt_page(number, "payload write exceeds usable bytes"))?;
        Ok((
            old[..count] != *input,
            old[count..].iter().position(|&b| b != 0),
        ))
    })?;
    if let Some(first) = zero_from {
        shared.pager.write(&page.page)?;
        page.page
            .with_bytes_mut(|bytes, _| bytes[dest.start + count + first..dest.end].fill(0));
    }
    if data_changed {
        shared.pager.write(&page.page)?;
        page.page.with_bytes_mut(|bytes, _| {
            bytes[dest.start..dest.start + count].copy_from_slice(input)
        });
    }
    Ok(())
}

pub fn btree_overwrite_overflow_cell(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    payload: &BtreePayload<'_>,
) -> DbResult<()> {
    with_page_diagnostics(|| btree_overwrite_overflow_cell_inner(shared, cursor, payload))
}

fn btree_overwrite_overflow_cell_inner(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    payload: &BtreePayload<'_>,
) -> DbResult<()> {
    let BtreePayload::Table {
        data, zero_tail, ..
    } = *payload
    else {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "overflow overwrite requires table data",
        ));
    };
    let current = cursor
        .path
        .pages()
        .last()
        .ok_or_else(|| corrupt("overflow write has no cursor page"))?;
    let info = btree_parse_cell(shared, &current.page, current.index)?;
    let local = info.local_payload_range()?;
    let total = data
        .len()
        .checked_add(zero_tail)
        .filter(|&size| size == info.payload_size as usize && size > local.len())
        .ok_or_else(|| {
            corrupt_page(
                current.page.page_number(),
                "overflow overwrite changes cell length",
            )
        })?;
    btree_overwrite_content(shared, &current.page, local.clone(), data, 0)?;
    let mut number = read_bytes(shared, &current.page.page, |bytes| {
        read_word(bytes, local.end)
    })?;
    let per_page = usable(shared) - 4;
    let mut visited = HashSet::new();
    for offset in (local.len()..total).step_by(per_page) {
        check_overflow_page(shared, number, &mut visited)?;
        let page = btree_get_page(shared, number, 0)?;
        let result = (|| {
            if shared.pager.page_refcount(&page.page) != 1 || page.initialized {
                return Err(corrupt_page(
                    number,
                    "overwrite target is not an unused overflow page",
                ));
            }
            let count = per_page.min(total - offset);
            let next = if total - offset > per_page {
                read_bytes(shared, &page.page, |bytes| read_word(bytes, 0))?
            } else {
                0
            };
            btree_overwrite_content(shared, &page, 4..4 + count, data, offset)?;
            Ok(next)
        })();
        release_page_not_null(shared, page);
        number = result?;
    }
    Ok(())
}

fn right_child(shared: &BtSharedState, page: &MemPage) -> DbResult<Pgno> {
    if page.leaf {
        return Err(corrupt("leaf page has no right child"));
    }
    read_bytes(shared, &page.page, |bytes| {
        read_word(bytes, usize::from(page.header_offset) + 8)
    })
}

fn set_right_child(page: &MemPage, child: Pgno) -> DbResult<()> {
    if page.leaf || child == 0 {
        return Err(corrupt("invalid right child on B-tree page"));
    }
    page.page.with_bytes_mut(|bytes, _| {
        put_4byte(&mut bytes[usize::from(page.header_offset) + 8..], child)
    })
}

fn divider(key: u64) -> DbResult<([u8; 13], usize)> {
    let mut bytes = [0; 13];
    let width = usize::from(put_varint(&mut bytes[4..], key)?);
    Ok((bytes, 4 + width))
}

pub fn copy_node_content(
    shared: &mut BtSharedState,
    source: &MemPage,
    dest: &mut MemPage,
) -> DbResult<()> {
    with_page_diagnostics(|| copy_node_content_inner(shared, source, dest))
}

fn copy_node_content_inner(
    shared: &mut BtSharedState,
    source: &MemPage,
    dest: &mut MemPage,
) -> DbResult<()> {
    if source.page_number() == dest.page_number() {
        return Err(corrupt("cannot copy a B-tree page onto itself"));
    }
    let source_header = usize::from(source.header_offset);
    let dest_header = usize::from(dest.header_offset);
    let source_end = usize::from(source.cell_offset) + 2 * usize::from(source.cell_count);
    let end = usable(shared);
    let (top, copy) = read_bytes(shared, &source.page, |bytes| {
        let top = get_2byte_not_zero(&bytes[source_header + 5..])?;
        if source_end > top || top > end || dest_header + source_end - source_header > top {
            return Err(corrupt("B-tree node content does not fit destination"));
        }
        // A single owned snapshot avoids taking two cache guards at once.
        let mut copy = Vec::new();
        copy.try_reserve_exact(source_end - source_header + end - top)
            .map_err(|_| no_memory())?;
        copy.extend_from_slice(&bytes[source_header..source_end]);
        copy.extend_from_slice(&bytes[top..]);
        Ok((top, copy))
    })?;
    let prefix = source_end - source_header;
    shared.pager.write(&dest.page)?;
    dest.page.with_bytes_mut(|bytes, _| {
        bytes[dest_header..dest_header + prefix].copy_from_slice(&copy[..prefix]);
        bytes[top..end].copy_from_slice(&copy[prefix..]);
    });
    btree_init_page(shared, dest, false)?;
    btree_compute_free_space(shared, dest)?;
    if shared.auto_vacuum {
        let pgno = dest.page_number();
        let mut cells = CellArray::default();
        cells.collect_page(shared, dest)?;
        for i in 0..cells.cells.len() {
            let cell = cells.body(i)?;
            if !dest.leaf {
                map_put(shared, get_4byte(cell)?, PointerMapKind::Btree, pgno)?;
            }
            map_overflow(shared, dest, cell)?;
        }
        if !dest.leaf {
            let child = right_child(shared, dest)?;
            map_put(shared, child, PointerMapKind::Btree, pgno)?;
        }
    }
    Ok(())
}

pub fn balance_deeper(shared: &mut BtSharedState, root: &mut MemPage) -> DbResult<MemPage> {
    with_page_diagnostics(|| balance_deeper_inner(shared, root))
}

fn balance_deeper_inner(shared: &mut BtSharedState, root: &mut MemPage) -> DbResult<MemPage> {
    if root.overflow[0].is_none() {
        return Err(corrupt(
            "cannot deepen a B-tree root without overflow cells",
        ));
    }
    shared.pager.write(&root.page)?;
    let number = root.page_number();
    let mut child = allocate_btree_page(shared, number, AllocationMode::Any)?;
    let result = (|| {
        copy_node_content(shared, root, &mut child)?;
        let child_number = child.page_number();
        if shared.auto_vacuum {
            map_put(shared, child_number, PointerMapKind::Btree, number)?;
        }
        let flags = page_flags(shared, &child)? & !PTF_LEAF;
        child.overflow = std::mem::replace(&mut root.overflow, std::array::from_fn(|_| None));
        zero_page(shared, root, flags)?;
        set_right_child(root, child_number)
    })();
    if let Err(error) = result {
        release_page_not_null(shared, child);
        return Err(error);
    }
    Ok(child)
}

pub fn balance_quick(
    shared: &mut BtSharedState,
    parent: &mut MemPage,
    page: &MemPage,
) -> DbResult<()> {
    with_page_diagnostics(|| balance_quick_inner(shared, parent, page))
}

fn balance_quick_inner(
    shared: &mut BtSharedState,
    parent: &mut MemPage,
    page: &MemPage,
) -> DbResult<()> {
    let cell = page.overflow[0]
        .as_ref()
        .filter(|cell| {
            page.integer_key_leaf
                && cell.before == page.cell_count
                && page.overflow[1..].iter().all(Option::is_none)
                && page.cell_count != 0
        })
        .ok_or_else(|| corrupt("invalid quick balance page"))?;
    let mut array = CellArray::default();
    array.push(&cell.body, 0, None)?;
    let size = array.cached_cell_size(page, 0)?;
    let flags = page_flags(shared, page)?;
    let child = page.page_number();
    let parent_number = parent.page_number();
    let mut new_page = allocate_btree_page(shared, 0, AllocationMode::Any)?;
    let number = new_page.page_number();
    let result = (|| {
        zero_page(shared, &mut new_page, flags)?;
        rebuild_page(shared, &mut new_page, 0..1, &array)?;
        new_page.free_bytes =
            Some((usable(shared) - usize::from(new_page.cell_offset) - size - 2) as u16);
        let mut maps = Ok(());
        if shared.auto_vacuum {
            ptrmap_put(
                shared,
                number,
                PointerMapKind::Btree,
                parent_number,
                &mut maps,
            );
            ptrmap_put_ovfl_ptr(shared, &new_page, &cell.body, &mut maps);
        }
        let result = maps.and_then(|()| {
            let (key, width) = read_bytes(shared, &page.page, |bytes| {
                let cell = cell_at(page, bytes, page.cell_count - 1)?;
                let width = usize::from(get_varint(cell)?.1);
                let (_, key_width) = get_varint(&cell[width..])?;
                let key_width = usize::from(key_width);
                let mut key = [0; 13];
                key[4..4 + key_width].copy_from_slice(&cell[width..width + key_width]);
                Ok((key, 4 + key_width))
            })?;
            insert_cell(shared, parent, parent.cell_count, &key[..width], child)
        });
        let link = set_right_child(parent, number);
        result.and(link)
    })();
    release_page_not_null(shared, new_page);
    result
}

fn packed_counts(
    array: &mut CellArray,
    reference: &MemPage,
    old: &[Range<usize>],
    capacity: usize,
    leaf_data: bool,
    bulk: bool,
) -> DbResult<([usize; MAX_SIBLINGS], [i32; MAX_SIBLINGS], usize)> {
    let count = array.cells.len();
    array.populate_cell_cache(reference, 0..count)?;
    let weight = |index: usize| {
        array
            .cells
            .get(index)
            .map(|cell| i32::from(cell.size) + 2)
            .ok_or_else(|| corrupt("invalid cell boundary during B-tree balance"))
    };
    let capacity = capacity as i32;
    let mut ends = [0; MAX_SIBLINGS];
    let mut sizes = [0; MAX_SIBLINGS];
    for (i, range) in old.iter().enumerate() {
        ends[i] = range.end;
        for index in range.clone() {
            sizes[i] += weight(index)?;
        }
    }
    let mut pages = old.len();
    let mut i = 0;
    while i < pages {
        while sizes[i] > capacity {
            if i + 1 == pages {
                if pages == MAX_SIBLINGS {
                    return Err(corrupt("B-tree balance requires too many sibling pages"));
                }
                ends[pages] = count;
                pages += 1;
            }
            let displaced = ends[i]
                .checked_sub(1)
                .ok_or_else(|| corrupt("empty overfull sibling"))?;
            let size = weight(displaced)?;
            sizes[i] -= size;
            sizes[i + 1] += if leaf_data {
                size
            } else if ends[i] < count {
                weight(ends[i])?
            } else {
                0
            };
            ends[i] = displaced;
        }
        while ends[i] < count {
            let size = weight(ends[i])?;
            if sizes[i] + size > capacity {
                break;
            }
            sizes[i] += size;
            ends[i] += 1;
            let removed = if leaf_data {
                size
            } else if ends[i] < count {
                weight(ends[i])?
            } else {
                0
            };
            if removed != 0 {
                let right = sizes
                    .get_mut(i + 1)
                    .ok_or_else(|| corrupt("missing right sibling"))?;
                *right -= removed;
            }
        }
        if ends[i] >= count {
            pages = i + 1;
        } else if ends[i] <= i.checked_sub(1).map_or(0, |left| ends[left]) {
            return Err(corrupt("balanced page cannot hold its first cell"));
        }
        i += 1;
    }
    for i in (1..pages).rev() {
        let mut r = ends[i - 1]
            .checked_sub(1)
            .ok_or_else(|| corrupt("empty left sibling"))?;
        loop {
            let d = r + usize::from(!leaf_data);
            let size_r = weight(r)?;
            let size_d = weight(d)?;
            let correction = if i == pages - 1 { 2 } else { 0 };
            if sizes[i] != 0 && (bulk || sizes[i] + size_d > sizes[i - 1] - size_r + correction) {
                break;
            }
            sizes[i] += size_d;
            sizes[i - 1] -= size_r;
            ends[i - 1] = r;
            let Some(next) = r.checked_sub(1) else { break };
            r = next;
        }
        if ends[i - 1] <= i.checked_sub(2).map_or(0, |left| ends[left]) {
            return Err(corrupt("empty page after rightward B-tree redistribution"));
        }
    }
    for i in 0..pages {
        let first = if i == 0 {
            0
        } else {
            ends[i - 1] + usize::from(!leaf_data)
        };
        if first > ends[i] || !(0..=capacity).contains(&sizes[i]) {
            return Err(corrupt("invalid balanced sibling occupancy"));
        }
    }
    Ok((ends, sizes, pages))
}

fn logical_cell_index(page: &MemPage, index: usize) -> DbResult<Result<u16, usize>> {
    let mut physical = index;
    for (slot, overflow) in page.overflow.iter().enumerate() {
        if let Some(overflow) = overflow {
            if usize::from(overflow.before) == index {
                return Ok(Err(slot));
            }
            if usize::from(overflow.before) < index {
                physical -= 1;
            }
        }
    }
    if physical > usize::from(page.cell_count) {
        return Err(corrupt("B-tree child index is outside parent"));
    }
    Ok(Ok(physical as u16))
}

fn child_at(shared: &BtSharedState, parent: &MemPage, index: usize) -> DbResult<Pgno> {
    match logical_cell_index(parent, index)? {
        Ok(index) if index == parent.cell_count => right_child(shared, parent),
        Ok(index) => read_bytes(shared, &parent.page, |bytes| {
            get_4byte(cell_at(parent, bytes, index)?)
        }),
        Err(slot) => get_4byte(
            &parent.overflow[slot]
                .as_ref()
                .expect("parent overflow cell")
                .body,
        ),
    }
}

fn remove_divider(
    shared: &mut BtSharedState,
    parent: &mut MemPage,
    index: usize,
) -> DbResult<Vec<u8>> {
    match logical_cell_index(parent, index)? {
        Ok(index) => {
            let cell = read_bytes(shared, &parent.page, |bytes| {
                copy_cell(cell_at(parent, bytes, index)?)
            })?;
            drop_cell(shared, parent, index, cell.len() as u16)?;
            Ok(cell)
        }
        Err(slot) => Ok(parent.overflow[slot]
            .take()
            .expect("parent overflow cell")
            .body),
    }
}

fn set_child_at(
    shared: &BtSharedState,
    parent: &MemPage,
    index: usize,
    child: Pgno,
) -> DbResult<()> {
    if index == usize::from(parent.cell_count) {
        return set_right_child(parent, child);
    }
    let offset = read_bytes(shared, &parent.page, |bytes| {
        let cell = find_cell(parent, bytes, index as u16)?;
        cell.get(..4)
            .ok_or_else(|| corrupt("missing child pointer in parent"))?;
        Ok(bytes.len() - cell.len())
    })?;
    parent
        .page
        .with_bytes_mut(|bytes, _| put_4byte(&mut bytes[offset..], child))
}

/// Redistribute the given child and its neighbors. This consumes the current
/// cursor pin; any error after a page edit requires transaction rollback.
pub fn balance_nonroot(
    shared: &mut BtSharedState,
    parent: &mut MemPage,
    index: u16,
    current: MemPage,
    is_root: bool,
    bulk: bool,
) -> DbResult<()> {
    with_page_diagnostics(|| balance_nonroot_inner(shared, parent, index, current, is_root, bulk))
}

fn balance_nonroot_inner(
    shared: &mut BtSharedState,
    parent: &mut MemPage,
    index: u16,
    current: MemPage,
    is_root: bool,
    bulk: bool,
) -> DbResult<()> {
    let mut current = Some(current);
    let mut pages: [Option<MemPage>; MAX_SIBLINGS] = std::array::from_fn(|_| None);
    let result = (|| {
        let index = usize::from(index);
        let parent_number = parent.page_number();
        let overflow = parent.overflow.iter().flatten().count();
        if parent.leaf
            || overflow > 1
            || (overflow == 1
                && parent.overflow[0]
                    .as_ref()
                    .map(|cell| usize::from(cell.before))
                    != Some(index))
        {
            return Err(corrupt_page(
                parent_number,
                "invalid parent layout during B-tree balance",
            ));
        }
        let dividers = usize::from(parent.cell_count) + overflow;
        if index > dividers {
            return Err(corrupt_page(
                parent_number,
                "balance child index is outside parent",
            ));
        }
        let old_count = (dividers + 1).min(NB - usize::from(bulk));
        let first = index.saturating_sub(NN).min(dividers + 1 - old_count);
        let mut divider_cells: [Option<Vec<u8>>; NB - 1] = std::array::from_fn(|_| None);
        let mut number = child_at(shared, parent, first + old_count - 1)?;
        shared.pager.write(&parent.page)?;
        free_bytes(shared, parent)?;
        for i in (0..old_count).rev() {
            if !data_page(shared, number)
                || number == parent_number
                || pages
                    .iter()
                    .flatten()
                    .any(|page| page.page_number() == number)
            {
                return Err(corrupt_page(
                    parent_number,
                    "invalid or duplicate sibling page number",
                ));
            }
            let page = if first + i == index {
                if current.as_ref().expect("balance cursor pin").page_number() != number {
                    return Err(corrupt_page(
                        parent_number,
                        "cursor page does not match parent child pointer",
                    ));
                }
                current.take().expect("balance cursor pin")
            } else {
                get_and_init_page(shared, number, 0)?
            };
            pages[i] = Some(page);
            free_bytes(shared, pages[i].as_mut().expect("old sibling"))?;
            if i != 0 {
                let divider = remove_divider(shared, parent, first + i - 1)?;
                number = get_4byte(&divider)?;
                divider_cells[i - 1] = Some(divider);
            }
        }
        if parent.overflow.iter().any(Option::is_some) {
            return Err(corrupt_page(
                parent_number,
                "unconsumed parent overflow divider",
            ));
        }
        let reference = pages[0].as_ref().expect("first sibling");
        let flags = page_flags(shared, reference)?;
        let leaf = reference.leaf;
        let leaf_data = reference.integer_key_leaf;
        let capacity = usable(shared) - usize::from(reference.cell_offset);
        let mut array = CellArray::default();
        let mut ranges: [Range<usize>; NB] = std::array::from_fn(|_| 0..0);
        for i in 0..old_count {
            let page = pages[i].as_ref().expect("old sibling");
            if page_flags(shared, page)? != flags || page.integer_key != parent.integer_key {
                return Err(corrupt_page(
                    page.page_number(),
                    "incompatible B-tree sibling or parent page type",
                ));
            }
            let start = array.cells.len();
            array.collect_page(shared, page)?;
            ranges[i] = start..array.cells.len();
            if i + 1 < old_count && !leaf_data {
                let cell = divider_cells[i].as_mut().expect("old divider");
                if leaf {
                    let body = &cell[4..];
                    if body.len() < 4 {
                        array.push_with_prefix(body, &[0; 4][..4 - body.len()], 4, None)?;
                    } else {
                        array.push(body, body.len() as u16, None)?;
                    }
                } else {
                    put_4byte(cell, right_child(shared, page)?)?;
                    array.push(cell, cell.len() as u16, None)?;
                }
            }
        }
        let last_child = if leaf {
            0
        } else {
            right_child(
                shared,
                pages[old_count - 1].as_ref().expect("last old sibling"),
            )?
        };
        let (ends, sizes, new_count) = packed_counts(
            &mut array,
            reference,
            &ranges[..old_count],
            capacity,
            leaf_data,
            bulk,
        )?;
        let mut origins = [0; MAX_SIBLINGS];
        for i in 0..new_count {
            if let Some(page) = &pages[i] {
                shared.pager.write(&page.page)?;
                if shared.pager.page_refcount(&page.page) != 1 {
                    return Err(corrupt_page(
                        page.page_number(),
                        "balanced sibling has another pager reference",
                    ));
                }
            } else {
                pages[i] = Some(allocate_btree_page(
                    shared,
                    if bulk { 1 } else { number },
                    AllocationMode::Any,
                )?);
                let page = pages[i].as_mut().expect("allocated sibling");
                number = page.page_number();
                zero_page(shared, page, flags)?;
                if shared.auto_vacuum {
                    map_put(shared, number, PointerMapKind::Btree, parent_number)?;
                }
            }
            origins[i] = pages[i].as_ref().expect("new sibling").page_number();
        }
        // Cells are already snapshotted. Order the destinations without
        // moving their cache keys or their rollback-journal obligations.
        pages[..new_count]
            .sort_unstable_by_key(|page| page.as_ref().expect("new sibling").page_number());
        let last = pages[new_count - 1]
            .as_ref()
            .expect("last new sibling")
            .page_number();
        set_child_at(shared, parent, first, last)?;

        let new_range = |i: usize| {
            let start = if i == 0 {
                0
            } else {
                ends[i - 1] + usize::from(!leaf_data)
            };
            start..ends[i]
        };
        if shared.auto_vacuum {
            for (i, page) in pages[..new_count].iter().enumerate() {
                let page = page.as_ref().expect("new sibling");
                let number = page.page_number();
                for j in new_range(i) {
                    if array.cells[j]
                        .origin
                        .is_some_and(|origin| origin.page == number)
                    {
                        continue;
                    }
                    let cell = array.body(j)?;
                    if !leaf {
                        map_put(shared, get_4byte(cell)?, PointerMapKind::Btree, number)?;
                    }
                    map_overflow(shared, page, cell)?;
                }
            }
        }
        for i in 0..new_count {
            let page = pages[i].as_ref().expect("new sibling");
            if !leaf {
                let child = if i + 1 == new_count {
                    last_child
                } else {
                    get_4byte(array.body(ends[i])?)?
                };
                set_right_child(page, child)?;
            }
            if i + 1 == new_count {
                break;
            }
            let child = page.page_number();
            let slot = (first + i) as u16;
            if leaf_data {
                let index = ends[i]
                    .checked_sub(1)
                    .ok_or_else(|| corrupt("empty table leaf before divider"))?;
                let info = (page.parse_cell)(page, array.body(index)?)?;
                let (cell, width) = divider(info.key as u64)?;
                insert_cell(shared, parent, slot, &cell[..width], child)?;
            } else if leaf {
                let body = array.body(ends[i])?;
                let mut cell = Vec::new();
                cell.try_reserve_exact(4 + body.len())
                    .map_err(|_| no_memory())?;
                cell.extend_from_slice(&[0; 4]);
                cell.extend_from_slice(body);
                let width = usize::from((parent.cell_size)(parent, &cell)?);
                insert_cell(shared, parent, slot, &cell[..width], child)?;
            } else {
                insert_cell(shared, parent, slot, array.body(ends[i])?, child)?;
            }
        }

        for i in 0..new_count {
            let page = pages[i].as_mut().expect("new sibling");
            let number = page.page_number();
            let old = origins[..new_count.min(old_count)]
                .iter()
                .position(|&origin| origin == number)
                .map_or(0..0, |i| ranges[i].clone());
            edit_page(shared, page, number, old, new_range(i), &array)?;
            page.free_bytes = Some((capacity - sizes[i] as usize) as u16);
        }
        if is_root
            && parent.cell_count == 0
            && parent.overflow[0].is_none()
            && new_count == 1
            && usize::from(parent.header_offset) <= capacity - sizes[0] as usize
        {
            let child = pages[0].as_mut().expect("only child");
            defragment_page(shared, child, -1)?;
            copy_node_content(shared, child, parent)?;
            free_page(shared, child)?;
        } else if shared.auto_vacuum && !leaf {
            for page in pages[..new_count].iter().flatten() {
                let child = right_child(shared, page)?;
                map_put(shared, child, PointerMapKind::Btree, page.page_number())?;
            }
        }
        for page in pages[new_count..old_count.max(new_count)]
            .iter_mut()
            .flatten()
        {
            free_page(shared, page)?;
        }
        Ok(())
    })();
    release_page(shared, current);
    for page in pages {
        release_page(shared, page);
    }
    result
}

pub fn another_valid_cursor(
    shared: &BtSharedState,
    current: &CursorData,
    handle: Option<&BtCursor>,
) -> DbResult<()> {
    with_page_diagnostics(|| another_valid_cursor_inner(shared, current, handle))
}

fn another_valid_cursor_inner(
    shared: &BtSharedState,
    current: &CursorData,
    handle: Option<&BtCursor>,
) -> DbResult<()> {
    let page = current
        .path
        .pages()
        .last()
        .ok_or_else(|| corrupt("balance cursor has no page"))?;
    let number = page.page.page_number();
    for cursor in shared.cursors.iter().filter_map(std::sync::Weak::upgrade) {
        if handle.is_some_and(|handle| Arc::ptr_eq(&handle.data, &cursor)) {
            continue;
        }
        let cursor = cursor.lock().expect("B-tree cursor lock");
        if matches!(cursor.state, CursorState::Valid)
            && cursor
                .path
                .pages()
                .last()
                .is_some_and(|slot| slot.page.page_number() == number)
        {
            return Err(corrupt_page(
                number,
                "another valid cursor is using the page to be balanced",
            ));
        }
    }
    Ok(())
}

/// `handle` identifies the registered cursor whose data is already borrowed.
/// A detached cursor has no handle. All other cursors must be saved first.
pub fn balance(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    handle: Option<&BtCursor>,
) -> DbResult<()> {
    with_page_diagnostics(|| balance_inner(shared, cursor, handle))
}

fn balance_inner(
    shared: &mut BtSharedState,
    cursor: &mut CursorData,
    handle: Option<&BtCursor>,
) -> DbResult<()> {
    loop {
        let depth = cursor.path.pages().len();
        let current = cursor
            .path
            .pages_mut()
            .last_mut()
            .ok_or_else(|| corrupt("balance cursor has no page"))?;
        let free = free_bytes(shared, &mut current.page)?;
        let overflow = current.page.overflow[0].is_some();
        if !overflow && free * 3 <= usable(shared) * 2 {
            return Ok(());
        }
        if depth == 1 {
            if !overflow {
                return Ok(());
            }
            another_valid_cursor(shared, cursor, handle)?;
            let root = &mut cursor.path.pages_mut()[0];
            let child = balance_deeper(shared, &mut root.page)?;
            root.index = 0;
            cursor.path.push(CursorPage {
                page: child,
                index: 0,
            })?;
            continue;
        }
        if shared.pager.page_refcount(&current.page.page) != 1 {
            return Err(corrupt_page(
                current.page.page_number(),
                "non-root balance page has another pager reference",
            ));
        }
        let current = cursor.path.pop().expect("balance path child").page;
        let parent = &mut cursor.path.pages_mut()[depth - 2];
        let result = shared
            .pager
            .write(&parent.page.page)
            .and_then(|()| free_bytes(shared, &mut parent.page).map(|_| ()));
        if let Err(error) = result {
            release_page_not_null(shared, current);
            return Err(error);
        }
        if current.integer_key_leaf
            && current.overflow[0]
                .as_ref()
                .is_some_and(|cell| cell.before == current.cell_count)
            && current.overflow[1..].iter().all(Option::is_none)
            && parent.page.page_number() != 1
            && parent.page.cell_count == parent.index
        {
            let result = balance_quick(shared, &mut parent.page, &current);
            release_page_not_null(shared, current);
            result?;
        } else {
            balance_nonroot(
                shared,
                &mut parent.page,
                parent.index,
                current,
                depth == 2,
                cursor.hints & BTREE_BULKLOAD != 0,
            )?;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::page::{
        MAGIC_HEADER, btree_page_from_db_page, page_reinit, release_page_one,
    };
    use super::*;
    use crate::btreeint::{PageGeometry, TransactionState};
    use crate::pager::{
        ClosePolicy, JournalMode, PAGER_MEMORY, Pager, journal::JournalPager,
    };
    use crate::pcache::{self, CacheBackend, CacheBackendFactory, Create};
    use core::global::{SQLITE3_CONFIG, SQLITE3_PENDING_BYTE};
    use core::sqliteint::{FileName, InterruptFlag, SavepointOp};
    use std::fs::{self, File};
    use std::io;
    use std::os::unix::fs::FileExt;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    use vfs::os::{IOERR_WRITE, OpenFlags, SQLITE_DEFAULT_SECTOR_SIZE};
    use vfs::os_unix::part_01::{UnixSyscall, unix_set_system_call};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    fn isolated(case: &str) -> bool {
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
        const WORKER: &str = "SQLITE_BTREE_BALANCE_TEST";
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

    fn database(auto_vacuum: bool, reserve: u8) -> BtSharedState {
        database_at(None, auto_vacuum, reserve)
    }

    fn database_at(filename: Option<&FileName>, auto_vacuum: bool, reserve: u8) -> BtSharedState {
        let (page_size, style, flags) = if filename.is_some() {
            (SQLITE_DEFAULT_SECTOR_SIZE, LockingStyle::DotFile, 0)
        } else {
            (512, LockingStyle::None, PAGER_MEMORY)
        };
        let geometry = PageGeometry::new(page_size, reserve).unwrap();
        let mut pager = JournalPager::open(
            Arc::new(UnixVfs::new(b"balance-test", style)),
            filename,
            16,
            flags,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(move |pin| page_reinit(pin, geometry, false).unwrap()),
        )
        .unwrap();
        pager.set_page_size(page_size, Some(reserve)).unwrap();
        pager.shared_lock().unwrap();
        let page_count = pager.page_count();
        let pin = pager.get(1, 0).unwrap();
        let transaction = if page_count == 0 {
            pager.begin(false, false).unwrap();
            pager.write(&pin).unwrap();
            TransactionState::Write
        } else {
            TransactionState::Read
        };
        let mut shared = BtSharedState {
            pager: Box::new(pager),
            cursors: Vec::new(),
            page_one: None,
            open_flags: 0,
            read_only_status: None,
            auto_vacuum,
            incremental_vacuum: false,
            truncate_on_commit: false,
            transaction,
            max_one_byte_payload: 0,
            reserve_wanted: reserve,
            flags: 0,
            max_local: 0,
            min_local: 0,
            max_leaf: 0,
            min_leaf: 0,
            geometry,
            transactions: 1,
            page_count: page_count.max(1),
            schema: None,
            has_content: None,
            locks: Vec::new(),
            writer: None,
            temp_space: Vec::new(),
            preformat_size: None,
        };
        let mut one = btree_page_from_db_page(&mut shared, pin).unwrap();
        if page_count == 0 {
            zero_page(&shared, &mut one, 13).unwrap();
            if filename.is_some() {
                one.page.with_bytes_mut(|bytes, _| {
                    bytes[..16].copy_from_slice(MAGIC_HEADER);
                    bytes[16..18].copy_from_slice(&(page_size as u16).to_be_bytes());
                    bytes[18..24].copy_from_slice(&[1, 1, reserve, 64, 32, 32]);
                    put_4byte(&mut bytes[28..], 1).unwrap();
                });
            }
        } else {
            btree_init_page(&shared, &mut one, false).unwrap();
        }
        shared.page_one = Some(one);
        shared
    }

    #[test]
    fn inserting_after_savepoint_playback_uses_the_restored_cell_count() {
        if !isolated("inserting_after_savepoint_playback_uses_the_restored_cell_count") {
            return;
        }
        let mut db = database(false, 0);
        let mut cursor = edge_path(&mut db, 1, true);
        let leaf = &mut cursor.path.pages_mut()[0].page;
        let insert = |db: &mut BtSharedState, leaf: &mut MemPage, slot, rowid| {
            let cell = fill_in_cell(
                db,
                leaf,
                &BtreePayload::Table {
                    rowid,
                    data: b"data",
                    zero_tail: 0,
                },
            )
            .unwrap();
            insert_cell_fast(db, leaf, slot, &cell).unwrap();
        };
        insert(&mut db, leaf, 0, 1);
        db.pager.open_savepoints(1).unwrap();
        insert(&mut db, leaf, 1, 3);
        db.pager.savepoint(SavepointOp::Rollback, 0).unwrap();

        insert(&mut db, leaf, 1, 2);
        assert_eq!(leaf.cell_count, 2);
        let fresh = get_and_init_page(&mut db, leaf.page_number(), 0).unwrap();
        assert_eq!(fresh.cell_count, 2);
        assert_eq!(btree_parse_cell(&db, &fresh, 0).unwrap().key, 1);
        assert_eq!(btree_parse_cell(&db, &fresh, 1).unwrap().key, 2);
        release_page_not_null(&mut db, fresh);
    }

    #[test]
    fn corruption_logs_after_releasing_btree_and_cursor_guards() {
        if !isolated("corruption_logs_after_releasing_btree_and_cursor_guards") {
            return;
        }
        let mut db = database(false, 0);
        let mut cursor = edge_path(&mut db, 1, true);
        let root = &mut cursor.path.pages_mut()[0].page;
        for rowid in 1..=4 {
            let cell = fill_in_cell(
                &mut db,
                root,
                &BtreePayload::Table {
                    rowid,
                    data: &[5; 101],
                    zero_tail: 0,
                },
            )
            .unwrap();
            insert_cell_fast(&mut db, root, root.cell_count, &cell).unwrap();
        }
        assert!(root.overflow[0].is_some());
        let mut other = edge_path(&mut db, 1, true);
        other.state = CursorState::Valid;
        let other = Arc::new(Mutex::new(other));
        db.register_cursor(Arc::downgrade(&other)).unwrap();

        let shared = Arc::new(super::super::BtShared::new(db, false));
        let cursor = Arc::new(Mutex::new(cursor));
        let logs = Arc::new(Mutex::new(Vec::new()));
        let capture = Arc::clone(&logs);
        let shared_in_log = Arc::clone(&shared);
        let cursor_in_log = Arc::clone(&cursor);
        let other_in_log = Arc::clone(&other);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, message| {
            let db = shared_in_log
                .state
                .try_lock()
                .expect("B-tree data guard released");
            assert!(
                cursor_in_log.try_lock().is_ok(),
                "active cursor guard released"
            );
            assert!(
                other_in_log.try_lock().is_ok(),
                "other cursor guard released"
            );
            assert!(freelist(&db).is_ok(), "page cache guard released");
            capture.lock().unwrap().push((code, message.to_vec()));
        }));
        let result = with_page_diagnostics(|| {
            let mut db = shared.state.lock().unwrap();
            let result = balance(&mut db, &mut cursor.lock().unwrap(), None);
            assert!(logs.lock().unwrap().is_empty());
            result
        });
        let error = result.unwrap_err();
        assert_eq!(error.code, ResultCode::CORRUPT);
        assert!(error.message_bytes().starts_with(b"B-tree page 1:"));

        let error = with_page_diagnostics(|| {
            let mut db = shared.state.lock().unwrap();
            let pages = db.page_count;
            edit_header(&mut db, |bytes| put_4byte(&mut bytes[FREE_COUNT..], pages)).unwrap();
            let Err(error) = allocate_btree_page(&mut db, 0, AllocationMode::Any) else {
                panic!("accepted a freelist count equal to the database size");
            };
            assert_eq!(logs.lock().unwrap().len(), 1);
            error
        });
        assert_eq!(error.code, ResultCode::CORRUPT);
        assert!(error.message_bytes().starts_with(b"freelist page count"));
        SQLITE3_CONFIG.write().unwrap().log = None;
        let logs = logs.lock().unwrap();
        assert_eq!(logs.len(), 2);
        assert_ne!(logs[0].1, logs[1].1);
        for (code, message) in logs.iter() {
            assert_eq!(*code, ResultCode::CORRUPT);
            let line = message
                .strip_prefix(b"database corruption at line ")
                .and_then(|message| message.strip_suffix(b" of [504dde79e1]"))
                .unwrap();
            assert!(!line.is_empty() && line.iter().all(u8::is_ascii_digit));
        }
    }

    #[test]
    fn exact_trunk_reuse_promotes_first_leaf() {
        if !isolated("exact_trunk_reuse_promotes_first_leaf") {
            return;
        }
        let mut db = database(true, 0);
        for expected in [3, 4, 5, 6] {
            let mut page = allocate_btree_page(&mut db, 0, AllocationMode::Any).unwrap();
            assert_eq!(page.page_number(), expected);
            if expected == 6 {
                zero_page(&db, &mut page, 13).unwrap();
                map_put(&mut db, 6, PointerMapKind::Root, 0).unwrap();
            }
            release_page_not_null(&mut db, page);
        }
        for number in [3, 4, 5] {
            free_page2(&mut db, None, number).unwrap();
        }
        assert_eq!(freelist(&db).unwrap(), (3, 3));
        let page = allocate_btree_page(&mut db, 3, AllocationMode::Exact).unwrap();
        assert_eq!(page.page_number(), 3);
        release_page_not_null(&mut db, page);
        assert_eq!(freelist(&db).unwrap(), (4, 2));
        let page = allocate_btree_page(&mut db, 5, AllocationMode::Exact).unwrap();
        assert_eq!(page.page_number(), 5);
        release_page_not_null(&mut db, page);
        let page = allocate_btree_page(&mut db, 6, AllocationMode::AtMost).unwrap();
        assert_eq!(page.page_number(), 4);
        release_page_not_null(&mut db, page);
        assert_eq!(freelist(&db).unwrap(), (0, 0));
        assert_eq!(db.page_count, 6);
    }

    #[test]
    fn overflow_payload_rewrite_and_reclaim() {
        if !isolated("overflow_payload_rewrite_and_reclaim") {
            return;
        }
        let mut db = database(true, 8);
        let mut leaf = get_and_init_page(&mut db, 1, 0).unwrap();
        let original = [0x23; 925];
        let payload = BtreePayload::Table {
            rowid: -1,
            data: &original,
            zero_tail: 300,
        };
        let bytes = fill_in_cell(&mut db, &leaf, &payload).unwrap();
        let info = (leaf.parse_cell)(&leaf, &bytes).unwrap();
        assert_eq!((info.key, info.payload_size), (-1, 1225));
        assert_eq!(read_word(&bytes, bytes.len() - 4).unwrap(), 3);
        insert_cell_fast(&mut db, &mut leaf, 0, &bytes).unwrap();
        assert_eq!(
            ptrmap_get(&mut db, 3).unwrap(),
            (PointerMapKind::FirstOverflow, 1)
        );
        assert_eq!(
            ptrmap_get(&mut db, 4).unwrap(),
            (PointerMapKind::NextOverflow, 3)
        );
        let mut cursor = CursorData::default();
        cursor
            .path
            .push(CursorPage {
                page: leaf,
                index: 0,
            })
            .unwrap();
        let replacement = [0xf7; 708];
        let payload = BtreePayload::Table {
            rowid: -1,
            data: &replacement,
            zero_tail: 517,
        };
        btree_overwrite_overflow_cell(&mut db, &mut cursor, &payload).unwrap();
        let mut leaf = cursor.path.pop().unwrap().page;
        let info = btree_parse_cell(&db, &leaf, 0).unwrap();
        let local = usize::from(info.local_size);
        leaf.with_local_payload(&info, |data| assert_eq!(data, &replacement[..local]))
            .unwrap();
        let mut offset = local;
        let mut number = 3;
        while offset < 1225 {
            let page = btree_get_page(&mut db, number, 0).unwrap();
            let amount = (1225 - offset).min(500);
            number = read_bytes(&db, &page.page, |bytes| {
                for (i, &byte) in bytes[4..4 + amount].iter().enumerate() {
                    assert_eq!(byte, replacement.get(offset + i).copied().unwrap_or(0));
                }
                read_word(bytes, 0)
            })
            .unwrap();
            offset += amount;
            release_page_not_null(&mut db, page);
        }
        assert_eq!(number, 0);
        let cell = read_bytes(&db, &leaf.page, |bytes| {
            copy_cell(cell_at(&leaf, bytes, 0)?)
        })
        .unwrap();
        let mut truncated = cell.clone();
        truncated.pop();
        assert_eq!(
            btree_clear_cell(&mut db, &leaf, &truncated)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        assert_eq!(freelist(&db).unwrap().1, 0);
        btree_clear_cell(&mut db, &leaf, &cell).unwrap();
        drop_cell(&mut db, &mut leaf, 0, info.cell_size).unwrap();
        assert_eq!(
            freelist(&db).unwrap().1,
            (1225 - local).div_ceil(500) as u32
        );
        assert_eq!(leaf.cell_count, 0);
        assert_eq!(leaf.free_bytes, Some(396));
        release_page_one(&mut db, leaf);
    }

    fn release_path(db: &mut BtSharedState, cursor: &mut CursorData) {
        while let Some(slot) = cursor.path.pop() {
            if slot.page.page_number() == 1 {
                release_page_one(db, slot.page);
            } else {
                release_page_not_null(db, slot.page);
            }
        }
    }

    fn edge_path(db: &mut BtSharedState, root: Pgno, right: bool) -> CursorData {
        let mut cursor = CursorData {
            root,
            ..Default::default()
        };
        let mut number = root;
        loop {
            let page = get_and_init_page(db, number, 0).unwrap();
            let index = if right { page.cell_count } else { 0 };
            let leaf = page.leaf;
            if !leaf {
                number = child_at(db, &page, usize::from(index)).unwrap();
            }
            cursor.path.push(CursorPage { page, index }).unwrap();
            if leaf {
                return cursor;
            }
        }
    }

    fn count_rows(
        db: &mut BtSharedState,
        number: Pgno,
        sequence: &mut Vec<i64>,
        parent: Option<Pgno>,
    ) -> usize {
        if let Some(parent) = parent {
            if db.auto_vacuum {
                assert_eq!(
                    ptrmap_get(db, number).unwrap(),
                    (PointerMapKind::Btree, parent)
                );
            }
        }
        let page = get_and_init_page(db, number, 0).unwrap();
        let mut depth = 1;
        for index in 0..page.cell_count {
            if !page.leaf {
                let child = child_at(db, &page, usize::from(index)).unwrap();
                depth = depth.max(1 + count_rows(db, child, sequence, Some(number)));
            }
            if page.integer_key_leaf {
                sequence.push(btree_parse_cell(db, &page, index).unwrap().key);
            } else if !page.integer_key {
                let info = btree_parse_cell(db, &page, index).unwrap();
                let key = page.with_local_payload(&info, |bytes| bytes[0]).unwrap();
                sequence.push(i64::from(key));
            }
        }
        if !page.leaf {
            let child = right_child(db, &page).unwrap();
            depth = depth.max(1 + count_rows(db, child, sequence, Some(number)));
        }
        if number == 1 {
            release_page_one(db, page);
        } else {
            release_page_not_null(db, page);
        }
        depth
    }

    #[test]
    fn table_grows_redistributes_and_collapses_into_page_one() {
        if !isolated("table_grows_redistributes_and_collapses_into_page_one") {
            return;
        }
        let mut db = database(false, 0);
        for rowid in -20..60 {
            let mut cursor = edge_path(&mut db, 1, true);
            let slot = cursor.path.pages_mut().last_mut().unwrap();
            let payload = BtreePayload::Table {
                rowid,
                data: &[5; 101],
                zero_tail: 0,
            };
            let cell = fill_in_cell(&mut db, &slot.page, &payload).unwrap();
            insert_cell_fast(&mut db, &mut slot.page, slot.index, &cell).unwrap();
            balance(&mut db, &mut cursor, None).unwrap();
            release_path(&mut db, &mut cursor);
        }
        let mut rows = Vec::new();
        assert_eq!(count_rows(&mut db, 1, &mut rows, None), 2);
        assert_eq!(rows, (-20..60).collect::<Vec<_>>());
        for rowid in -20..59 {
            let mut cursor = edge_path(&mut db, 1, false);
            let slot = cursor.path.pages_mut().last_mut().unwrap();
            let cell = btree_parse_cell(&db, &slot.page, slot.index).unwrap();
            assert_eq!(cell.key, rowid);
            drop_cell(&mut db, &mut slot.page, slot.index, cell.cell_size).unwrap();
            balance(&mut db, &mut cursor, None).unwrap();
            release_path(&mut db, &mut cursor);
        }
        rows.clear();
        assert_eq!(count_rows(&mut db, 1, &mut rows, None), 1);
        assert_eq!(rows, [59]);
        assert!(freelist(&db).unwrap().1 > 0);
    }

    #[test]
    fn quick_balance_appends_only_the_new_row() {
        if !isolated("quick_balance_appends_only_the_new_row") {
            return;
        }
        let mut db = database(true, 0);
        let mut root = allocate_btree_page(&mut db, 0, AllocationMode::Any).unwrap();
        zero_page(&db, &mut root, 13).unwrap();
        let number = root.page_number();
        map_put(&mut db, number, PointerMapKind::Root, 0).unwrap();
        let mut cursor = CursorData::default();
        for rowid in -5..0 {
            let payload = BtreePayload::Table {
                rowid,
                data: &[5; 101],
                zero_tail: 0,
            };
            let cell = fill_in_cell(&mut db, &root, &payload).unwrap();
            let slot = root.cell_count;
            insert_cell_fast(&mut db, &mut root, slot, &cell).unwrap();
        }
        cursor
            .path
            .push(CursorPage {
                page: root,
                index: 4,
            })
            .unwrap();
        balance(&mut db, &mut cursor, None).unwrap();
        let root = cursor.path.pop().unwrap().page;
        assert_eq!(btree_parse_cell(&db, &root, 0).unwrap().key, -2);
        let old = child_at(&db, &root, 0).unwrap();
        let new = right_child(&db, &root).unwrap();
        let left = get_and_init_page(&mut db, old, 0).unwrap();
        let right = get_and_init_page(&mut db, new, 0).unwrap();
        assert_eq!((left.cell_count, right.cell_count), (4, 1));
        assert_eq!(btree_parse_cell(&db, &right, 0).unwrap().key, -1);
        assert_eq!(
            ptrmap_get(&mut db, new).unwrap(),
            (PointerMapKind::Btree, number)
        );
        release_page_not_null(&mut db, right);
        release_page_not_null(&mut db, left);
        release_page_not_null(&mut db, root);
    }

    fn reversed_siblings(db: &mut BtSharedState) -> (MemPage, MemPage, Pgno) {
        let mut root = allocate_btree_page(db, 0, AllocationMode::Any).unwrap();
        zero_page(db, &mut root, 5).unwrap();
        let root_number = root.page_number();
        map_put(db, root_number, PointerMapKind::Root, 0).unwrap();
        edit_header(db, |bytes| put_4byte(&mut bytes[52..], root_number)).unwrap();
        let mut right = allocate_btree_page(db, 0, AllocationMode::Any).unwrap();
        let mut left = allocate_btree_page(db, 0, AllocationMode::Any).unwrap();
        let mut overflow = 0;
        let data = vec![5; usable(db) * 110 / 512];
        let overflow_capacity = usable(db) - 4;
        for (page, keys) in [(&mut left, 1..5), (&mut right, 5..7)] {
            zero_page(db, page, 13).unwrap();
            let number = page.page_number();
            map_put(db, number, PointerMapKind::Btree, root_number).unwrap();
            for rowid in keys {
                let payload = BtreePayload::Table {
                    rowid,
                    data: &data,
                    zero_tail: if rowid == 1 { overflow_capacity } else { 0 },
                };
                let cell = fill_in_cell(db, page, &payload).unwrap();
                if rowid == 1 {
                    overflow = read_word(&cell, cell.len() - 4).unwrap();
                }
                insert_cell_fast(db, page, page.cell_count, &cell).unwrap();
            }
        }
        let (key, width) = divider(4).unwrap();
        insert_cell(db, &mut root, 0, &key[..width], left.page_number()).unwrap();
        set_right_child(&root, right.page_number()).unwrap();
        release_page_not_null(db, left);
        (root, right, overflow)
    }

    #[test]
    fn balance_orders_reversed_siblings_without_changing_key_order() {
        if !isolated("balance_orders_reversed_siblings_without_changing_key_order") {
            return;
        }
        let mut db = database(true, 0);
        let (mut root, right, overflow) = reversed_siblings(&mut db);
        balance_nonroot(&mut db, &mut root, 1, right, true, false).unwrap();
        assert_eq!(child_at(&db, &root, 0).unwrap(), 4);
        assert_eq!(right_child(&db, &root).unwrap(), 5);
        assert_eq!(
            ptrmap_get(&mut db, overflow).unwrap(),
            (PointerMapKind::FirstOverflow, 4)
        );
        let mut rows = Vec::new();
        assert_eq!(count_rows(&mut db, root.page_number(), &mut rows, None), 2);
        assert_eq!(rows, [1, 2, 3, 4, 5, 6]);
        release_page_not_null(&mut db, root);
    }

    struct RekeyFaultFactory(Arc<AtomicUsize>);

    impl CacheBackendFactory for RekeyFaultFactory {
        fn initialize(&self) -> DbResult<()> {
            pcache::default_backend().initialize()
        }

        fn create(
            &self,
            page_size: usize,
            extra_size: usize,
            purgeable: bool,
        ) -> DbResult<Box<dyn CacheBackend>> {
            let backend = pcache::default_backend().create(page_size, extra_size, purgeable)?;
            Ok(Box::new(RekeyFaultCache(backend, Arc::clone(&self.0))))
        }
    }

    struct RekeyFaultCache(Box<dyn CacheBackend>, Arc<AtomicUsize>);

    impl CacheBackend for RekeyFaultCache {
        fn set_limit(&mut self, pages: usize) {
            self.0.set_limit(pages);
        }

        fn page_count(&self) -> usize {
            self.0.page_count()
        }

        fn fetch(&mut self, pgno: Pgno, create: Create) -> DbResult<bool> {
            self.0.fetch(pgno, create)
        }

        fn with_page(&mut self, pgno: Pgno, access: &mut dyn FnMut(&mut [u8], &mut [u8])) {
            self.0.with_page(pgno, access);
        }

        fn unpin(&mut self, pgno: Pgno, discard: bool) {
            self.0.unpin(pgno, discard);
        }

        fn reserve_rekey(&mut self) -> DbResult<()> {
            let calls = self.1.fetch_add(1, Relaxed);
            if calls == 1 {
                return Err(DbError::new(
                    ResultCode::NOMEM,
                    "second rekey reservation failed",
                ));
            }
            self.0.reserve_rekey()
        }

        fn rekey(&mut self, old: Pgno, new: Pgno) {
            self.0.rekey(old, new);
        }

        fn truncate(&mut self, first: Pgno) {
            self.0.truncate(first);
        }

        fn shrink(&mut self) {
            self.0.shrink();
        }
    }

    struct TestDir(PathBuf);

    impl TestDir {
        fn new() -> Self {
            for ordinal in 0.. {
                let path = std::env::temp_dir().join(format!(
                    "sqlite-btree-balance-{}-{ordinal}",
                    std::process::id()
                ));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path.canonicalize().unwrap()),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("create balance test directory: {error}"),
                }
            }
            unreachable!()
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn close_database(mut db: BtSharedState) {
        let one = db.page_one.take().unwrap();
        release_page_one(&mut db, one);
        db.pager
            .close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
            .unwrap();
    }

    #[test]
    fn failed_sibling_balance_restores_journaled_tree_and_keeps_reserved_key_vacant() {
        if !isolated("failed_sibling_balance_restores_journaled_tree_and_keeps_reserved_key_vacant")
        {
            return;
        }
        let rekeys = Arc::new(AtomicUsize::new(0));
        pcache::register_backend(Some(Arc::new(RekeyFaultFactory(Arc::clone(&rekeys))))).unwrap();
        // Put the reserved page inside a small database, where a stray dirty
        // cache entry would not be excluded by the image size at commit.
        SQLITE3_PENDING_BYTE.store(6 * SQLITE_DEFAULT_SECTOR_SIZE, Relaxed);
        let dir = TestDir::new();
        let file = FileName {
            path: dir.0.join("db").as_os_str().as_encoded_bytes().into(),
            parameters: Vec::new(),
        };
        let mut db = database_at(Some(&file), true, 0);
        assert_eq!(db.pager.journal_mode(), JournalMode::Delete);
        let (root, right, overflow) = reversed_siblings(&mut db);
        let root_number = root.page_number();
        let right_number = right.page_number();
        let left_number = child_at(&db, &root, 0).unwrap();
        release_page_not_null(&mut db, right);
        release_page_not_null(&mut db, root);
        let free = allocate_btree_page(&mut db, 0, AllocationMode::Any).unwrap();
        let trunk = free.page_number();
        let pending = db.pager.lock_page();
        assert!(trunk > pending);
        release_page_not_null(&mut db, free);
        free_page2(&mut db, None, trunk).unwrap();
        db.pager.commit_phase_one(None, false).unwrap();
        db.pager.commit_phase_two().unwrap();
        close_database(db);

        let check_restored = |db: &mut BtSharedState| {
            assert!(db.pager.lookup(pending).is_none());
            assert_eq!(freelist(db).unwrap(), (trunk, 1));
            assert_eq!(ptrmap_get(db, trunk).unwrap(), (PointerMapKind::Free, 0));
            assert_eq!(
                ptrmap_get(db, overflow).unwrap(),
                (PointerMapKind::FirstOverflow, left_number)
            );
            let root = get_and_init_page(db, root_number, 0).unwrap();
            assert_eq!(child_at(db, &root, 0).unwrap(), left_number);
            assert_eq!(right_child(db, &root).unwrap(), right_number);
            release_page_not_null(db, root);
            let mut rows = Vec::new();
            assert_eq!(count_rows(db, root_number, &mut rows, None), 2);
            assert_eq!(rows, [1, 2, 3, 4, 5, 6]);
        };
        let mut db = database_at(Some(&file), true, 0);
        db.pager.begin(false, false).unwrap();
        db.pager.open_savepoints(1).unwrap();
        let free = allocate_btree_page(&mut db, 0, AllocationMode::Any).unwrap();
        assert_eq!(free.page_number(), trunk);
        release_page_not_null(&mut db, free);
        assert_eq!(freelist(&db).unwrap(), (0, 0));
        let mut root = get_and_init_page(&mut db, root_number, 0).unwrap();
        let right = get_and_init_page(&mut db, right_number, 0).unwrap();

        fn fail_pointer_map_journal(file: &File, bytes: &[u8], offset: u64) -> io::Result<usize> {
            if offset >= u64::from(SQLITE_DEFAULT_SECTOR_SIZE) && bytes == 2u32.to_be_bytes() {
                return Err(io::Error::other("write pointer-map journal record"));
            }
            file.write_at(bytes, offset)
        }
        unix_set_system_call(
            Some("pwrite"),
            Some(UnixSyscall::Pwrite(fail_pointer_map_journal)),
        )
        .unwrap();
        let result = balance_nonroot(&mut db, &mut root, 1, right, true, false);
        unix_set_system_call(Some("pwrite"), None).unwrap();
        let error = result.unwrap_err();
        assert_eq!(error.code, IOERR_WRITE, "{error:?}");
        assert_eq!(root.cell_count, 0);
        assert_eq!(right_child(&db, &root).unwrap(), left_number);
        assert_eq!(rekeys.load(Relaxed), 0);
        assert!(db.pager.lookup(pending).is_none());
        release_page_not_null(&mut db, root);

        db.pager.savepoint(SavepointOp::Rollback, 0).unwrap();
        check_restored(&mut db);
        db.pager.commit_phase_one(None, false).unwrap();
        db.pager.commit_phase_two().unwrap();
        close_database(db);
        let mut db = database_at(Some(&file), true, 0);
        check_restored(&mut db);
        close_database(db);
        let image = fs::read(dir.0.join("db")).unwrap();
        let page_size = SQLITE_DEFAULT_SECTOR_SIZE as usize;
        let reserved = (pending as usize - 1) * page_size;
        assert_eq!(
            image[reserved..reserved + page_size],
            [0; SQLITE_DEFAULT_SECTOR_SIZE as usize]
        );
    }

    #[test]
    fn index_dividers_move_across_levels_and_repair_pointer_maps() {
        if !isolated("index_dividers_move_across_levels_and_repair_pointer_maps") {
            return;
        }
        let mut db = database(true, 15);
        let mut root = allocate_btree_page(&mut db, 0, AllocationMode::Any).unwrap();
        zero_page(&db, &mut root, 10).unwrap();
        let number = root.page_number();
        map_put(&mut db, number, PointerMapKind::Root, 0).unwrap();
        release_page_not_null(&mut db, root);
        for key in 1..=200u8 {
            let mut cursor = edge_path(&mut db, number, true);
            if key > 50 {
                cursor.hints = BTREE_BULKLOAD;
            }
            let slot = cursor.path.pages_mut().last_mut().unwrap();
            let data = [key; 190];
            let data = &data[..match key % 3 {
                0 => 2,
                1 => 83,
                _ => 190,
            }];
            let payload = BtreePayload::Index {
                encoded_key: data,
                unpacked_key: &[],
            };
            let cell = fill_in_cell(&mut db, &slot.page, &payload).unwrap();
            insert_cell_fast(&mut db, &mut slot.page, slot.index, &cell).unwrap();
            balance(&mut db, &mut cursor, None).unwrap();
            release_path(&mut db, &mut cursor);
        }
        let mut keys = Vec::new();
        assert!(count_rows(&mut db, number, &mut keys, None) >= 3);
        assert_eq!(keys, (1..=200).collect::<Vec<_>>());
    }
}
