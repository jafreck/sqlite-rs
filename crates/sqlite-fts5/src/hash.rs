//! Pending term doclists before they are flushed to a level-0 segment.

use crate::Fts5Detail;
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::util::put_varint;

const INITIAL_SLOTS: usize = 1024;
// The flush threshold counts the source entry header on the Unix/macOS profile.
const ENTRY_HEADER_BYTES: usize = 48;
// Rowid, previous size growth, size placeholder, column marker/number, position,
// and room to finalize the new size field without another allocation.
const WRITE_SLACK: usize = 9 + 4 + 1 + 1 + 5 + 9 + 4;

/// The index owns this hash and the pending-byte counter used to trigger a flush.
pub struct Fts5Hash {
    detail: Fts5Detail,
    slots: Vec<Option<usize>>,
    entries: Vec<Fts5HashEntry>,
    scan: Option<usize>,
}

struct Fts5HashEntry {
    hash_next: Option<usize>,
    scan_next: Option<usize>,
    key_len: usize,
    bytes: Vec<u8>,
    rowid: i64,
    pending: Option<PendingPoslist>,
}

struct PendingPoslist {
    offset: usize,
    deleted: bool,
    content: bool,
    column: i32,
    position: i32,
}

impl Fts5Hash {
    pub fn new(detail: Fts5Detail) -> DbResult<Self> {
        Ok(Self {
            detail,
            slots: empty_slots(INITIAL_SLOTS)?,
            entries: Vec::new(),
            scan: None,
        })
    }

    /// Discard all entries, retaining the slot table. The index resets its own counter.
    pub fn clear(&mut self) {
        self.entries = Vec::new();
        self.slots.fill(None);
        self.scan = None;
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Append an occurrence, or mark a deletion if `column` is negative.
    pub fn write(
        &mut self,
        pending_bytes: &mut i32,
        rowid: i64,
        column: i32,
        position: i32,
        index_byte: u8,
        token: &[u8],
    ) -> DbResult<()> {
        let mut slot = hash_slot(self.slots.len(), Some(index_byte), token);
        let growth = if let Some(i) =
            self.find(slot, |key| key.split_first() == Some((&index_byte, token)))
        {
            let entry = &mut self.entries[i];
            let before = entry.bytes.len();
            entry.reserve_for_write()?;
            entry.append(self.detail, rowid, column, position)?;
            entry.bytes.len() - before
        } else {
            if self.entries.len() >= self.slots.len() / 2 {
                self.resize()?;
                slot = hash_slot(self.slots.len(), Some(index_byte), token);
            }
            let mut entry = Fts5HashEntry::new(self.detail, rowid, index_byte, token)?;
            entry.append(self.detail, rowid, column, position)?;
            let growth = ENTRY_HEADER_BYTES + entry.bytes.len();
            entry.hash_next = self.slots[slot];
            self.entries.try_reserve(1)?;
            self.slots[slot] = Some(self.entries.len());
            self.entries.push(entry);
            growth
        };
        *pending_bytes =
            (i64::from(*pending_bytes) + growth as i64).min(i64::from(i32::MAX)) as i32;
        Ok(())
    }

    /// Copy an exact key's doclist after `prefix_len` zeroed bytes, without sealing the entry.
    pub fn query(&self, prefix_len: usize, key: &[u8]) -> DbResult<Option<Vec<u8>>> {
        let slot = hash_slot(self.slots.len(), None, key);
        let Some(i) = self.find(slot, |candidate| candidate == key) else {
            return Ok(None);
        };
        let entry = &self.entries[i];
        let doclist = entry.doclist();
        let capacity = prefix_len
            .checked_add(doclist.len())
            .and_then(|n| n.checked_add(10))
            .filter(|&n| n <= SQLITE_MAX_ALLOCATION_SIZE)
            .ok_or_else(out_of_memory)?;
        let mut output = Vec::new();
        output.try_reserve_exact(capacity)?;
        output.resize(prefix_len, 0);
        output.extend_from_slice(doclist);
        if let Some(pending) = &entry.pending {
            pending.finish(
                self.detail,
                &mut output,
                prefix_len + pending.offset - entry.key_len,
            )?;
        }
        Ok(Some(output))
    }

    /// Start a scan of keys in byte order, optionally restricted to a key prefix.
    pub fn scan_init(&mut self, prefix: Option<&[u8]>) {
        // Each occupied run holds 2^i entries. Merge it when the next run arrives.
        let mut runs = [None; usize::BITS as usize];
        for i in 0..self.entries.len() {
            if prefix.is_some_and(|prefix| !self.entries[i].key().starts_with(prefix)) {
                continue;
            }
            self.entries[i].scan_next = None;
            let mut head = Some(i);
            for run in &mut runs {
                match run.take() {
                    Some(other) => head = self.merge_runs(head, Some(other)),
                    None => {
                        *run = head;
                        break;
                    }
                }
            }
        }
        self.scan = runs
            .into_iter()
            .fold(None, |head, run| self.merge_runs(head, run));
    }

    /// Borrow the current key and doclist. Reading it seals the last row.
    pub fn scan_entry(&mut self) -> DbResult<Option<(&[u8], &[u8])>> {
        let Some(i) = self.scan else {
            return Ok(None);
        };
        let entry = &mut self.entries[i];
        entry.finish(self.detail)?;
        Ok(Some((entry.key(), entry.doclist())))
    }

    pub fn scan_next(&mut self) {
        debug_assert!(!self.scan_eof());
        self.scan = self.scan.and_then(|i| self.entries[i].scan_next);
    }

    pub fn scan_eof(&self) -> bool {
        self.scan.is_none()
    }

    fn find(&self, slot: usize, matches: impl Fn(&[u8]) -> bool) -> Option<usize> {
        let mut next = self.slots[slot];
        while let Some(i) = next {
            let entry = &self.entries[i];
            if matches(entry.key()) {
                return Some(i);
            }
            next = entry.hash_next;
        }
        None
    }

    fn resize(&mut self) -> DbResult<()> {
        let count = self.slots.len().checked_mul(2).ok_or_else(out_of_memory)?;
        let mut slots = empty_slots(count)?;
        for (i, entry) in self.entries.iter_mut().enumerate() {
            let slot = hash_slot(count, None, entry.key());
            entry.hash_next = slots[slot];
            slots[slot] = Some(i);
        }
        self.slots = slots;
        Ok(())
    }

    fn merge_runs(&mut self, mut left: Option<usize>, mut right: Option<usize>) -> Option<usize> {
        let mut head = None;
        let mut tail: Option<usize> = None;
        while let (Some(a), Some(b)) = (left, right) {
            let next = if self.entries[a].key() < self.entries[b].key() {
                left = self.entries[a].scan_next;
                a
            } else {
                right = self.entries[b].scan_next;
                b
            };
            if let Some(tail) = tail {
                self.entries[tail].scan_next = Some(next);
            } else {
                head = Some(next);
            }
            tail = Some(next);
        }
        let rest = left.or(right);
        if let Some(tail) = tail {
            self.entries[tail].scan_next = rest;
            head
        } else {
            rest
        }
    }
}

impl Fts5HashEntry {
    fn new(detail: Fts5Detail, rowid: i64, index_byte: u8, token: &[u8]) -> DbResult<Self> {
        let allocation = token
            .len()
            .checked_add(ENTRY_HEADER_BYTES + 2 + 64)
            .filter(|&n| n <= SQLITE_MAX_ALLOCATION_SIZE)
            .ok_or_else(out_of_memory)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(allocation.max(128) - ENTRY_HEADER_BYTES)?;
        bytes.push(index_byte);
        bytes.extend_from_slice(token);
        let mut entry = Self {
            hash_next: None,
            scan_next: None,
            key_len: bytes.len(),
            bytes,
            rowid,
            pending: None,
        };
        entry.start_row(detail, rowid, rowid as u64)?;
        Ok(entry)
    }

    fn key(&self) -> &[u8] {
        &self.bytes[..self.key_len]
    }

    fn doclist(&self) -> &[u8] {
        &self.bytes[self.key_len..]
    }

    fn reserve_for_write(&mut self) -> DbResult<()> {
        if self.bytes.capacity() - self.bytes.len() < WRITE_SLACK {
            let allocation = (self.bytes.capacity() + ENTRY_HEADER_BYTES)
                .checked_mul(2)
                .filter(|&n| n <= SQLITE_MAX_ALLOCATION_SIZE)
                .ok_or_else(out_of_memory)?;
            self.bytes
                .try_reserve_exact(allocation - ENTRY_HEADER_BYTES - self.bytes.len())?;
        }
        Ok(())
    }

    fn start_row(&mut self, detail: Fts5Detail, rowid: i64, delta: u64) -> DbResult<()> {
        append_varint(&mut self.bytes, delta)?;
        self.rowid = rowid;
        self.pending = Some(PendingPoslist {
            offset: self.bytes.len(),
            deleted: false,
            content: false,
            column: if detail == Fts5Detail::Full { 0 } else { -1 },
            position: 0,
        });
        if detail != Fts5Detail::None {
            self.bytes.push(0);
        }
        Ok(())
    }

    fn append(
        &mut self,
        detail: Fts5Detail,
        rowid: i64,
        column: i32,
        position: i32,
    ) -> DbResult<()> {
        if rowid != self.rowid {
            let delta = (rowid as u64).wrapping_sub(self.rowid as u64);
            self.finish(detail)?;
            self.start_row(detail, rowid, delta)?;
        }
        let pending = self.pending.as_mut().ok_or_else(|| {
            DbError::new(ResultCode::MISUSE, "cannot append to a scanned FTS5 row")
        })?;
        if column < 0 {
            pending.deleted = true;
        } else {
            match detail {
                Fts5Detail::None => pending.content = true,
                Fts5Detail::Columns => {
                    if column != pending.column {
                        let delta = i64::from(column) - i64::from(pending.column.max(0));
                        append_varint(&mut self.bytes, (delta + 2) as u64)?;
                        pending.column = column;
                    }
                }
                Fts5Detail::Full => {
                    if column != pending.column {
                        self.bytes.push(1);
                        append_varint(&mut self.bytes, column as u64)?;
                        pending.column = column;
                        pending.position = 0;
                    }
                    let delta = i64::from(position) - i64::from(pending.position);
                    append_varint(&mut self.bytes, (delta + 2) as u64)?;
                    pending.position = position;
                }
            }
        }
        Ok(())
    }

    fn finish(&mut self, detail: Fts5Detail) -> DbResult<()> {
        if let Some(pending) = &self.pending {
            pending.finish(detail, &mut self.bytes, pending.offset)?;
            self.pending = None;
        }
        Ok(())
    }
}

impl PendingPoslist {
    fn finish(&self, detail: Fts5Detail, bytes: &mut Vec<u8>, offset: usize) -> DbResult<()> {
        if detail == Fts5Detail::None {
            if self.deleted {
                bytes.push(0);
                if self.content {
                    bytes.push(0);
                }
            }
        } else {
            let end = bytes.len();
            let size = (end - offset - 1) as u64 * 2 + u64::from(self.deleted);
            let mut field = [0; 9];
            let width = usize::from(put_varint(&mut field, size)?);
            if width > 1 {
                bytes.resize(end + width - 1, 0);
                bytes.copy_within(offset + 1..end, offset + width);
            }
            bytes[offset..offset + width].copy_from_slice(&field[..width]);
        }
        Ok(())
    }
}

fn append_varint(bytes: &mut Vec<u8>, value: u64) -> DbResult<()> {
    let mut field = [0; 9];
    let width = usize::from(put_varint(&mut field, value)?);
    bytes.extend_from_slice(&field[..width]);
    Ok(())
}

fn hash_slot(slots: usize, index_byte: Option<u8>, term: &[u8]) -> usize {
    let hash = term
        .iter()
        .rev()
        .copied()
        .chain(index_byte)
        .fold(13_u32, |h, byte| (h << 3) ^ h ^ u32::from(byte));
    hash as usize % slots
}

fn empty_slots(count: usize) -> DbResult<Vec<Option<usize>>> {
    if count > SQLITE_MAX_ALLOCATION_SIZE / size_of::<Option<usize>>() {
        return Err(out_of_memory());
    }
    let mut slots = Vec::new();
    slots.try_reserve_exact(count)?;
    slots.resize(count, None);
    Ok(slots)
}

fn out_of_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_detail_encodes_columns_and_deltas_without_sealing_queries() {
        let mut hash = Fts5Hash::new(Fts5Detail::Full).unwrap();
        let mut bytes = 0;
        hash.write(&mut bytes, 7, -1, 0, b'0', b"term").unwrap();
        hash.write(&mut bytes, 7, 0, 0, b'0', b"term").unwrap();
        assert_eq!(hash.query(2, b"0term").unwrap(), Some(vec![0, 0, 7, 3, 2]));
        hash.write(&mut bytes, 7, 0, 0, b'0', b"term").unwrap();
        hash.write(&mut bytes, 7, 2, 5, b'0', b"term").unwrap();
        hash.write(&mut bytes, 9, -1, 0, b'0', b"term").unwrap();
        assert_eq!(
            hash.query(0, b"0term").unwrap(),
            Some(vec![7, 11, 2, 2, 1, 2, 7, 2, 1])
        );
        assert_eq!(bytes, 62);
    }

    #[test]
    fn detail_columns_deduplicates_occurrences_and_resets_on_new_rows() {
        let mut hash = Fts5Hash::new(Fts5Detail::Columns).unwrap();
        let mut bytes = 0;
        for (rowid, col, pos) in [(3, 3, 10), (3, 3, 99), (3, 130, 1), (4, 0, 10)] {
            hash.write(&mut bytes, rowid, col, pos, b'0', b"x").unwrap();
        }
        assert_eq!(
            hash.query(0, b"0x").unwrap(),
            Some(vec![3, 6, 5, 0x81, 1, 1, 2, 2])
        );
    }

    #[test]
    fn detail_none_uses_delete_markers_and_unsigned_rowid_deltas() {
        let mut hash = Fts5Hash::new(Fts5Detail::None).unwrap();
        let mut bytes = 0;
        for (rowid, col) in [
            (i64::MIN, 0),
            (i64::MIN, -1),
            (i64::MIN + 1, -1),
            (i64::MAX, 2),
        ] {
            hash.write(&mut bytes, rowid, col, 0, b'0', b"x").unwrap();
        }
        assert_eq!(
            hash.query(0, b"0x").unwrap(),
            Some(vec![
                0xc0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00, 0, 0, 1, 0, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
            ])
        );
    }

    #[test]
    fn scan_seals_expanded_poslist_once_and_allows_a_new_row() {
        let mut hash = Fts5Hash::new(Fts5Detail::Full).unwrap();
        let mut bytes = 0;
        hash.write(&mut bytes, 1, -1, 0, b'0', b"x").unwrap();
        for pos in 0..63 {
            hash.write(&mut bytes, 1, 0, pos, b'0', b"x").unwrap();
        }
        assert_eq!(hash.query(0, b"0x").unwrap().unwrap()[..3], [1, 127, 2]);
        hash.write(&mut bytes, 1, 0, 63, b'0', b"x").unwrap();
        let mut expected = vec![1, 0x81, 1, 2];
        expected.extend_from_slice(&[3; 63]);
        assert_eq!(&hash.query(1, b"0x").unwrap().unwrap()[1..], &expected);
        let before_scan = bytes;
        hash.scan_init(None);
        assert_eq!(
            hash.scan_entry().unwrap(),
            Some((&b"0x"[..], &expected[..]))
        );
        assert_eq!(
            hash.scan_entry().unwrap(),
            Some((&b"0x"[..], &expected[..]))
        );
        assert_eq!(
            hash.write(&mut bytes, 1, 0, 64, b'0', b"x")
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        hash.write(&mut bytes, 2, 0, 0, b'0', b"x").unwrap();
        assert_eq!(bytes, before_scan + 3);
        expected.extend_from_slice(&[1, 2, 2]);
        assert_eq!(hash.query(0, b"0x").unwrap(), Some(expected));
        hash.scan_next();
        assert!(hash.scan_eof());
        assert_eq!(hash.scan_entry().unwrap(), None);
    }

    #[test]
    fn new_row_preserves_a_three_byte_poslist_size() {
        let mut hash = Fts5Hash::new(Fts5Detail::Full).unwrap();
        let mut bytes = 0;
        for pos in 0..8192 {
            hash.write(&mut bytes, 127, 0, pos, b'0', b"x").unwrap();
        }
        let before = bytes;
        hash.write(&mut bytes, 255, 0, 0, b'0', b"x").unwrap();

        let doclist = hash.query(0, b"0x").unwrap().unwrap();
        assert_eq!(&doclist[..5], &[0x7f, 0x81, 0x80, 0, 2]);
        assert_eq!(&doclist[5..8196], &[3; 8191]);
        assert_eq!(&doclist[8196..], &[0x81, 0, 2, 2]);
        assert_eq!(bytes - before, 6);
    }

    #[test]
    fn resize_preserves_exact_lookup_and_binary_prefix_scan() {
        let mut hash = Fts5Hash::new(Fts5Detail::None).unwrap();
        let mut bytes = 0;
        hash.write(&mut bytes, 1, 0, 0, b'0', b"\xff").unwrap();
        for i in (0..=512_u16).rev() {
            let [hi, lo] = i.to_be_bytes();
            hash.write(&mut bytes, i64::from(i) + 1, 0, 0, b'0', &[0xff, hi, lo])
                .unwrap();
        }
        hash.write(&mut bytes, 1, 0, 0, b'1', b"\xff").unwrap();
        assert_eq!(hash.query(0, b"0\xff\x02\0").unwrap(), Some(vec![0x84, 1]));
        hash.scan_init(Some(b"0\xff"));
        assert_eq!(hash.scan_entry().unwrap(), Some((&b"0\xff"[..], &[1][..])));
        hash.scan_next();
        for i in 0..=512_u16 {
            let [hi, lo] = i.to_be_bytes();
            let (key, _) = hash.scan_entry().unwrap().unwrap();
            assert_eq!(key, &[b'0', 0xff, hi, lo]);
            hash.scan_next();
        }
        assert!(hash.scan_eof());
        hash.scan_init(Some(b"1"));
        assert!(!hash.scan_eof());
        hash.clear();
        assert!(hash.scan_eof());
        assert!(hash.is_empty());
        hash.write(&mut bytes, 3, 0, 0, b'1', b"\xff").unwrap();
        assert_eq!(hash.query(0, b"1\xff").unwrap(), Some(vec![3]));
    }

    #[test]
    fn lookup_size_overflow_is_nomem_and_accounting_saturates() {
        let mut hash = Fts5Hash::new(Fts5Detail::Full).unwrap();
        let mut bytes = i32::MAX - 1;
        hash.write(&mut bytes, 1, 0, 0, b'0', b"x").unwrap();
        assert_eq!(bytes, i32::MAX);
        assert_eq!(hash.query(usize::MAX, b"0missing").unwrap(), None);
        assert_eq!(
            hash.query(usize::MAX, b"0x").unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(hash.query(0, b"0x").unwrap(), Some(vec![1, 2, 2]));
    }
}
