//! Batched rowid membership and ordered, duplicate-free extraction.

use crate::malloc::{global_heap, Allocation, ConnectionMemory};
use crate::sqliteint::{DbError, DbResult, ResultCode, RowSet as RowSetOps, RowSetFactory};

const ROWSET_ALLOCATION_SIZE: usize = 1024;
const ROWSET_ENTRY_PER_CHUNK: usize =
    (ROWSET_ALLOCATION_SIZE - size_of::<usize>()) / size_of::<Entry>();
// Charge the SQLite RowSet header, not the Rust handle, to connection memory.
const ROWSET_HEADER_SIZE: usize = (6 * size_of::<usize>() + 8).next_multiple_of(8);
const ROWSET_SORTED: u8 = 1;
const ROWSET_NEXT: u8 = 2;
const NONE: usize = usize::MAX;
const LEVELS: usize = usize::BITS as usize;

struct Entry {
    rowid: i64,
    left: usize,
    right: usize,
}

pub struct RowSet {
    entries: Vec<Entry>,
    chunks: Vec<Allocation>,
    memory: Option<ConnectionMemory>,
    _header: Option<Allocation>,
    entry_limit: usize,
    head: usize,
    last: usize,
    forest: [usize; LEVELS],
    flags: u8,
    batch: i32,
}

impl Default for RowSet {
    fn default() -> Self {
        Self::new()
    }
}

impl RowSet {
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            chunks: Vec::new(),
            memory: None,
            _header: None,
            entry_limit: 0,
            head: NONE,
            last: NONE,
            forest: [NONE; LEVELS],
            flags: ROWSET_SORTED,
            batch: 0,
        }
    }

    pub fn with_memory(memory: ConnectionMemory) -> DbResult<Self> {
        let header = memory.allocate(ROWSET_HEADER_SIZE)?;
        let entry_limit = (header.size() - ROWSET_HEADER_SIZE) / size_of::<Entry>();
        let mut entries = Vec::new();
        entries.try_reserve_exact(entry_limit).inspect_err(|_| {
            memory.oom_fault();
        })?;
        Ok(Self {
            entries,
            memory: Some(memory),
            _header: Some(header),
            entry_limit,
            ..Self::new()
        })
    }

    pub fn clear(&mut self) {
        self.entries = Vec::new();
        self.chunks = Vec::new();
        self.entry_limit = 0;
        self.head = NONE;
        self.last = NONE;
        self.forest.fill(NONE);
        self.flags = ROWSET_SORTED;
    }

    pub fn insert(&mut self, rowid: i64) -> DbResult<()> {
        assert_eq!(self.flags & ROWSET_NEXT, 0);
        if self.entries.len() == self.entry_limit {
            let chunk = match &self.memory {
                Some(memory) => memory.allocate(ROWSET_ALLOCATION_SIZE)?,
                None => global_heap().allocate(ROWSET_ALLOCATION_SIZE)?,
            };
            self.chunks
                .try_reserve(1)
                .and_then(|()| self.entries.try_reserve(ROWSET_ENTRY_PER_CHUNK))
                .map_err(|_| {
                    if let Some(memory) = &self.memory {
                        memory.oom_fault();
                    }
                    DbError::new(ResultCode::NOMEM, "rowset allocation failed")
                })?;
            self.chunks.push(chunk);
            self.entry_limit += ROWSET_ENTRY_PER_CHUNK;
        }
        let next = self.entries.len();
        self.entries.push(Entry {
            rowid,
            left: NONE,
            right: NONE,
        });
        if self.last == NONE {
            self.head = next;
        } else {
            let last = &mut self.entries[self.last];
            if rowid <= last.rowid {
                self.flags &= !ROWSET_SORTED;
            }
            last.right = next;
        }
        self.last = next;
        Ok(())
    }

    fn merge(&mut self, mut a: usize, mut b: usize) -> usize {
        let mut head = NONE;
        let mut tail = NONE;
        while a != NONE && b != NONE {
            let av = self.entries[a].rowid;
            let bv = self.entries[b].rowid;
            let node = if av < bv {
                let node = a;
                a = self.entries[a].right;
                node
            } else {
                if av == bv {
                    a = self.entries[a].right;
                }
                let node = b;
                b = self.entries[b].right;
                node
            };
            if tail == NONE {
                head = node;
            } else {
                self.entries[tail].right = node;
            }
            tail = node;
        }
        let rest = if a == NONE { b } else { a };
        if tail == NONE {
            rest
        } else {
            self.entries[tail].right = rest;
            head
        }
    }

    fn sort_pending(&mut self) {
        if self.flags & ROWSET_SORTED != 0 {
            return;
        }
        let mut list = self.head;
        let mut buckets = [NONE; LEVELS];
        while list != NONE {
            let mut run = list;
            list = self.entries[list].right;
            self.entries[run].right = NONE;
            for bucket in &mut buckets {
                if *bucket == NONE {
                    *bucket = run;
                    break;
                }
                run = self.merge(*bucket, run);
                *bucket = NONE;
            }
        }
        self.head = buckets
            .into_iter()
            .fold(NONE, |run, bucket| self.merge(run, bucket));
        self.flags |= ROWSET_SORTED;
    }

    fn tree_to_list(&mut self, root: usize, successor: usize) -> usize {
        if root == NONE {
            return successor;
        }
        let Entry { left, right, .. } = self.entries[root];
        self.entries[root].right = self.tree_to_list(right, successor);
        self.tree_to_list(left, root)
    }

    fn take_node(&mut self, list: &mut usize) -> usize {
        let root = *list;
        *list = self.entries[root].right;
        self.entries[root].left = NONE;
        self.entries[root].right = NONE;
        root
    }

    fn take_subtree(&mut self, list: &mut usize, depth: usize) -> usize {
        if *list == NONE || depth == 0 {
            return NONE;
        }
        let left = self.take_subtree(list, depth - 1);
        if *list == NONE {
            return left;
        }
        let root = self.take_node(list);
        self.entries[root].left = left;
        self.entries[root].right = self.take_subtree(list, depth - 1);
        root
    }

    fn list_to_tree(&mut self, mut list: usize) -> usize {
        let mut root = self.take_node(&mut list);
        let mut depth = 1;
        while list != NONE {
            let left = root;
            root = self.take_node(&mut list);
            self.entries[root].left = left;
            self.entries[root].right = self.take_subtree(&mut list, depth);
            depth += 1;
        }
        root
    }

    pub fn test(&mut self, batch: i32, rowid: i64) -> bool {
        assert_eq!(self.flags & ROWSET_NEXT, 0);
        if batch != self.batch {
            if self.head != NONE {
                self.sort_pending();
                let mut run = self.head;
                for level in 0..LEVELS {
                    let tree = std::mem::replace(&mut self.forest[level], NONE);
                    if tree == NONE {
                        self.forest[level] = self.list_to_tree(run);
                        break;
                    }
                    let list = self.tree_to_list(tree, NONE);
                    run = self.merge(list, run);
                }
                self.head = NONE;
                self.last = NONE;
            }
            self.batch = batch;
        }
        self.forest.iter().any(|&root| {
            let mut node = root;
            while node != NONE {
                let entry = &self.entries[node];
                node = match rowid.cmp(&entry.rowid) {
                    std::cmp::Ordering::Less => entry.left,
                    std::cmp::Ordering::Greater => entry.right,
                    std::cmp::Ordering::Equal => return true,
                };
            }
            false
        })
    }

    pub fn next_rowid(&mut self) -> Option<i64> {
        assert!(self.forest.iter().all(|&root| root == NONE));
        if self.flags & ROWSET_NEXT == 0 {
            self.sort_pending();
            self.flags |= ROWSET_NEXT;
        }
        let entry = self.entries.get(self.head)?;
        let rowid = entry.rowid;
        self.head = entry.right;
        if self.head == NONE {
            self.clear();
        }
        Some(rowid)
    }
}

impl RowSetOps for RowSet {
    fn clear(&mut self) {
        self.clear();
    }

    fn insert(&mut self, rowid: i64) -> DbResult<()> {
        self.insert(rowid)
    }

    fn test(&mut self, batch: i32, rowid: i64) -> bool {
        self.test(batch, rowid)
    }

    fn next_rowid(&mut self) -> Option<i64> {
        self.next_rowid()
    }
}

pub struct NativeRowSetFactory {
    memory: ConnectionMemory,
}

impl NativeRowSetFactory {
    pub fn new(memory: ConnectionMemory) -> Self {
        Self { memory }
    }
}

impl RowSetFactory for NativeRowSetFactory {
    type Set = RowSet;

    fn row_set_init(&mut self) -> DbResult<RowSet> {
        RowSet::with_memory(self.memory.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::{DbMemory, Heap, GLOBAL_HEAP_TEST};
    use crate::status::SQLITE_STATUS_MEMORY_USED;

    #[test]
    fn drains_in_signed_order_and_releases_storage() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut rows = RowSet::new();
        for id in (0..100).rev().chain([i64::MAX, 42, i64::MIN, 42]) {
            rows.insert(id).unwrap();
        }
        for expected in [i64::MIN].into_iter().chain(0..100).chain([i64::MAX]) {
            assert_eq!(rows.next_rowid(), Some(expected));
        }
        assert_eq!(rows.entries.capacity(), 0);
        assert_eq!(rows.next_rowid(), None);
    }

    #[test]
    fn batch_changes_publish_pending_rows_and_clear_keeps_batch() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut rows = RowSet::new();
        for batch in 0..16 {
            rows.insert(-i64::from(batch)).unwrap();
            rows.insert(-i64::from(batch)).unwrap();
            assert!(!rows.test(batch, -i64::from(batch)));
            assert!(rows.test(batch + 1, -i64::from(batch)));
            for previous in 0..=batch {
                assert!(rows.test(batch + 1, -i64::from(previous)));
            }
        }
        rows.clear();
        rows.insert(i64::MAX).unwrap();
        assert!(!rows.test(16, 0));
        assert!(!rows.test(16, i64::MAX));
        assert!(rows.test(-1, i64::MAX));
    }

    #[test]
    fn hard_limit_rejects_growth_without_publishing_a_row_and_drain_releases_the_charge() {
        let heap = Heap::new(true);
        let db = DbMemory::new(heap.clone(), Default::default());
        heap.hard_heap_limit((ROWSET_ALLOCATION_SIZE * 2) as i64);
        let mut rows = RowSet::with_memory(db.memory()).unwrap();
        for rowid in 0..ROWSET_ENTRY_PER_CHUNK as i64 {
            rows.insert(rowid).unwrap();
        }
        let used = || heap.status().value(SQLITE_STATUS_MEMORY_USED);
        assert_eq!(used(), (ROWSET_HEADER_SIZE + ROWSET_ALLOCATION_SIZE) as i64);
        assert_eq!(rows.insert(-1).unwrap_err().code, ResultCode::NOMEM);
        assert!(db.malloc_failed());
        for rowid in 0..ROWSET_ENTRY_PER_CHUNK as i64 {
            assert_eq!(rows.next_rowid(), Some(rowid));
        }
        assert_eq!(rows.next_rowid(), None);
        assert_eq!(used(), ROWSET_HEADER_SIZE as i64);
        drop(rows);
        assert_eq!(used(), 0);
    }

    #[test]
    fn rowset_reuses_its_small_lookaside_slot_when_heap_growth_is_denied() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Default::default());
        db.configure_lookaside(128, 1).unwrap();
        let used = || heap.status().value(SQLITE_STATUS_MEMORY_USED);
        let backing_charge = used();
        heap.hard_heap_limit(backing_charge);
        let mut rows = NativeRowSetFactory::new(db.memory())
            .row_set_init()
            .unwrap();
        for id in [42, 3, 5] {
            rows.insert(id).unwrap();
        }
        assert_eq!(db.lookaside_status(false).0, 1);
        assert_eq!(used(), backing_charge);
        assert!(!db.malloc_failed());
        assert_eq!(rows.insert(11).unwrap_err().code, ResultCode::NOMEM);
        assert!(db.malloc_failed());
        for expected in [3, 5, 42] {
            assert_eq!(rows.next_rowid(), Some(expected));
        }
        assert_eq!(rows.next_rowid(), None);
        assert_eq!(db.lookaside_status(false).0, 1);
        drop(rows);
        assert_eq!(db.lookaside_status(false).0, 0);
    }
}
