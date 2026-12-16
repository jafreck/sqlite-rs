//! Storage and iteration contract for SQLite's case-insensitive schema hash.

use crate::fault::with_benign_malloc;
use crate::malloc::{global_heap, Allocation, AllocationMeasure};
use crate::sqliteint::{DbError, SQLITE_MALLOC_SOFT_LIMIT};
use crate::util::{str_i_cmp, terminated};

// Reference heap charges: links and a padded u32 for each entry or bucket.
const ENTRY_BYTES: usize = 5 * size_of::<usize>();
const BUCKET_BYTES: usize = 2 * size_of::<usize>();

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HashElemId(pub usize);

#[derive(Debug)]
pub struct HashElem<T> {
    pub next: Option<HashElemId>,
    pub prev: Option<HashElemId>,
    pub data: T,
    pub key: Box<[u8]>,
    pub hash: u32,
    allocation: Allocation,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct HashBucket {
    pub count: usize,
    pub chain: Option<HashElemId>,
}

#[derive(Debug)]
pub struct Hash<T> {
    pub first: Option<HashElemId>,
    pub count: usize,
    pub slots: Vec<Option<HashElem<T>>>,
    pub free_slots: Vec<HashElemId>,
    pub buckets: Vec<HashBucket>,
    bucket_allocation: Option<Allocation>,
}

impl<T> Default for Hash<T> {
    fn default() -> Self {
        Self {
            first: None,
            count: 0,
            slots: Vec::new(),
            free_slots: Vec::new(),
            buckets: Vec::new(),
            bucket_allocation: None,
        }
    }
}

impl<T> Hash<T> {
    pub fn first(&self) -> Option<&HashElem<T>> {
        self.first.map(|id| self.element(id))
    }

    pub fn next(&self, elem: &HashElem<T>) -> Option<&HashElem<T>> {
        elem.next.map(|id| self.element(id))
    }

    pub fn element(&self, id: HashElemId) -> &HashElem<T> {
        self.slots[id.0].as_ref().expect("live hash element")
    }

    pub fn count(&self) -> usize {
        self.count
    }

    pub fn iter(&self) -> impl Iterator<Item = &HashElem<T>> {
        std::iter::successors(self.first(), |elem| self.next(elem))
    }

    pub fn measure_allocations(&self, measure: &mut AllocationMeasure<'_>) {
        if let Some(buckets) = &self.bucket_allocation {
            measure.add(buckets);
        }
        for entry in self.iter() {
            measure.add(&entry.allocation);
            measure.add_bytes(entry.key.len() as i32);
        }
    }

    fn element_mut(&mut self, id: HashElemId) -> &mut HashElem<T> {
        self.slots[id.0].as_mut().expect("live hash element")
    }

    fn find_element_with_hash(&self, key: &[u8], hash: u32) -> Option<HashElemId> {
        let (mut next, count) = if self.buckets.is_empty() {
            (self.first, self.count)
        } else {
            let bucket = self.buckets[hash as usize % self.buckets.len()];
            (bucket.chain, bucket.count)
        };
        for _ in 0..count {
            let id = next.expect("hash chain length");
            let elem = self.element(id);
            if elem.hash == hash && str_i_cmp(&elem.key, key) == 0 {
                return Some(id);
            }
            next = elem.next;
        }
        None
    }

    fn insert_element(&mut self, id: HashElemId) {
        let head = if self.buckets.is_empty() {
            None
        } else {
            let i = self.element(id).hash as usize % self.buckets.len();
            let bucket = &mut self.buckets[i];
            let head = bucket.chain;
            bucket.count += 1;
            bucket.chain = Some(id);
            head
        };
        let prev = head.and_then(|head| self.element(head).prev);
        let next = head.or(self.first);
        let elem = self.element_mut(id);
        elem.next = next;
        elem.prev = prev;
        if let Some(prev) = prev {
            self.element_mut(prev).next = Some(id);
        } else {
            self.first = Some(id);
        }
        if let Some(next) = next {
            self.element_mut(next).prev = Some(id);
        }
    }

    fn rehash(&mut self, size: usize) {
        let size = size.min(SQLITE_MALLOC_SOFT_LIMIT / BUCKET_BYTES);
        if size == 0 || size == self.buckets.len() {
            return;
        }
        let reserve = with_benign_malloc(|| {
            let allocation = global_heap().allocate(size * BUCKET_BYTES)?;
            let size = allocation.size() / BUCKET_BYTES;
            let mut buckets = Vec::new();
            buckets.try_reserve_exact(size)?;
            buckets.resize(size, HashBucket::default());
            Ok::<_, DbError>((allocation, buckets))
        });
        // Resizing only improves lookup speed. Keep the old chains on OOM.
        let Ok((allocation, buckets)) = reserve else {
            return;
        };
        self.bucket_allocation = Some(allocation);
        self.buckets = buckets;
        let mut elem = self.first.take();
        while let Some(id) = elem {
            elem = self.element(id).next;
            self.insert_element(id);
        }
    }

    fn remove_element(&mut self, id: HashElemId) -> T {
        let elem = self.slots[id.0].take().expect("live hash element");
        if let Some(prev) = elem.prev {
            self.element_mut(prev).next = elem.next;
        } else {
            self.first = elem.next;
        }
        if let Some(next) = elem.next {
            self.element_mut(next).prev = elem.prev;
        }
        if !self.buckets.is_empty() {
            let i = elem.hash as usize % self.buckets.len();
            let bucket = &mut self.buckets[i];
            bucket.count -= 1;
            if bucket.chain == Some(id) {
                bucket.chain = if bucket.count == 0 { None } else { elem.next };
            }
        }
        drop(elem.allocation);
        self.count -= 1;
        if self.count == 0 {
            self.clear();
        } else {
            self.free_slots.push(id);
        }
        elem.data
    }

    pub(crate) fn find_entry(&self, key: &[u8]) -> Option<&HashElem<T>> {
        self.find_element_with_hash(key, str_hash(key))
            .map(|id| self.element(id))
    }

    pub fn find(&self, key: &[u8]) -> Option<&T> {
        self.find_entry(key).map(HashElem::data)
    }

    pub fn find_mut(&mut self, key: &[u8]) -> Option<&mut T> {
        let id = self.find_element_with_hash(key, str_hash(key))?;
        Some(&mut self.element_mut(id).data)
    }

    pub fn remove(&mut self, key: &[u8]) -> Option<T> {
        let id = self.find_element_with_hash(key, str_hash(key))?;
        Some(self.remove_element(id))
    }

    /// `None` removes a key. On allocation failure, return the rejected value.
    pub fn insert(&mut self, key: Box<[u8]>, value: Option<T>) -> Result<Option<T>, (DbError, T)> {
        let hash = str_hash(&key);
        if let Some(id) = self.find_element_with_hash(&key, hash) {
            return Ok(Some(match value {
                Some(value) => {
                    let elem = self.element_mut(id);
                    elem.key = key;
                    std::mem::replace(&mut elem.data, value)
                }
                None => self.remove_element(id),
            }));
        }
        let Some(data) = value else { return Ok(None) };
        let reserve = (|| {
            let allocation = global_heap().allocate(ENTRY_BYTES)?;
            if self.free_slots.is_empty() {
                // Reserve one free-list entry per slot so removal never allocates.
                self.free_slots.try_reserve(self.slots.len() + 1)?;
                self.slots.try_reserve(1)?;
            }
            Ok(allocation)
        })();
        let allocation = match reserve {
            Ok(allocation) => allocation,
            Err(error) => return Err((error, data)),
        };
        let count = self.count + 1;
        if count >= 5 && count > 2 * self.buckets.len() {
            self.rehash(count.saturating_mul(3));
        }
        let elem = HashElem {
            next: None,
            prev: None,
            data,
            key,
            hash,
            allocation,
        };
        let id = if let Some(id) = self.free_slots.pop() {
            self.slots[id.0] = Some(elem);
            id
        } else {
            let id = HashElemId(self.slots.len());
            self.slots.push(Some(elem));
            id
        };
        self.insert_element(id);
        self.count = count;
        Ok(None)
    }

    pub fn clear(&mut self) {
        let mut next = self.first.take();
        self.bucket_allocation = None;
        while let Some(id) = next {
            let elem = self.slots[id.0].take().expect("live hash element");
            next = elem.next;
        }
        *self = Self::default();
    }
}

fn str_hash(key: &[u8]) -> u32 {
    terminated(key).iter().fold(0u32, |hash, &byte| {
        hash.wrapping_add(u32::from(byte & 0xdf))
            .wrapping_mul(0x9e37_79b1)
    })
}

impl<T> HashElem<T> {
    pub fn data(&self) -> &T {
        &self.data
    }
}

/// Host interface for SQLite's schema hash.
pub trait HashOperations<T> {
    fn hash_init(&self) -> Hash<T>;
    fn hash_find<'a>(&self, table: &'a Hash<T>, key: &[u8]) -> Option<&'a T>;
    /// `None` removes a key. On allocation failure, return the rejected value.
    fn hash_insert(
        &self,
        table: &mut Hash<T>,
        key: Box<[u8]>,
        value: Option<T>,
    ) -> Result<Option<T>, (DbError, T)>;
    fn hash_clear(&self, table: &mut Hash<T>);
}

#[derive(Debug, Default)]
pub struct SchemaHash;

impl<T> HashOperations<T> for SchemaHash {
    fn hash_init(&self) -> Hash<T> {
        Hash::default()
    }

    fn hash_find<'a>(&self, table: &'a Hash<T>, key: &[u8]) -> Option<&'a T> {
        table.find(key)
    }

    fn hash_insert(
        &self,
        table: &mut Hash<T>,
        key: Box<[u8]>,
        value: Option<T>,
    ) -> Result<Option<T>, (DbError, T)> {
        table.insert(key, value)
    }

    fn hash_clear(&self, table: &mut Hash<T>) {
        table.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::DbMemory;
    use crate::malloc::GLOBAL_HEAP_TEST;
    use crate::sqliteint::{Allocator, ResultCode};
    use crate::status::SQLITE_STATUS_MALLOC_COUNT;
    use std::sync::{Arc, Mutex};
    use std::thread;

    #[test]
    fn iteration_follows_link_order_not_slot_order() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut hash = Hash::default();
        assert!(hash.iter().next().is_none());
        hash.insert(Box::from(*b"second"), Some(2)).unwrap();
        hash.insert(Box::from(*b"first"), Some(1)).unwrap();
        assert_eq!(hash.count(), 2);
        assert!(hash.iter().map(HashElem::data).copied().eq([1, 2]));
    }

    #[test]
    fn rehash_keeps_each_bucket_contiguous_and_replacement_keeps_its_slot() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut hash = Hash::default();
        for (index, key) in [b"a", b"b", b"c", b"d", b"e", b"f", b"g"]
            .iter()
            .enumerate()
        {
            assert_eq!(hash.insert(Box::from(&key[..]), Some(index)), Ok(None));
        }
        assert_eq!(
            hash.iter().map(|elem| elem.data).collect::<Vec<_>>(),
            [6, 5, 4, 0, 1, 2, 3]
        );
        assert_eq!(
            hash.insert(Box::from(&b"E\0tail"[..]), Some(10)),
            Ok(Some(4))
        );
        assert_eq!(hash.find(b"e"), Some(&10));
        assert_eq!(hash.insert(Box::from(&b"b"[..]), None), Ok(Some(1)));
        assert_eq!(hash.find(b"c"), Some(&2));
        let slots = hash.slots.len();
        hash.insert(Box::from(&b"h"[..]), Some(11)).unwrap();
        assert_eq!(hash.slots.len(), slots);
        for key in b"acdefgh" {
            assert!(hash.insert(Box::from([*key]), None).unwrap().is_some());
        }
        assert!(hash.first().is_none());
        assert!(hash.buckets.is_empty());
    }

    #[test]
    fn entries_and_buckets_are_charged_until_removed() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let allocations = || global_heap().status().value(SQLITE_STATUS_MALLOC_COUNT);
        let baseline = allocations();
        let mut hash = Hash::default();
        for &key in b"abcde" {
            hash.insert(Box::from([key]), Some(key)).unwrap();
        }
        assert_eq!(allocations() - baseline, 6);
        hash.insert(Box::from(*b"A"), Some(b'A')).unwrap();
        assert_eq!(allocations() - baseline, 6);
        hash.insert(Box::from(*b"b"), None).unwrap();
        assert_eq!(allocations() - baseline, 5);
        hash.clear();
        assert_eq!(allocations(), baseline);
    }

    #[test]
    fn allocation_fault_is_benign_for_rehash_and_automatic_lookaside() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let owner = thread::current().id();
        let mut hash = Hash::default();
        for &key in b"abcd" {
            hash.insert(Box::from([key]), Some(key)).unwrap();
        }
        let events = Arc::new(Mutex::new(Vec::new()));
        let record = |event| -> crate::fault::BenignMallocHook {
            let events = events.clone();
            Arc::new(move || {
                if thread::current().id() == owner {
                    events.lock().unwrap().push(event);
                }
            })
        };
        let hook: crate::malloc::AllocationFault = Arc::new({
            let events = events.clone();
            move |_| {
                if thread::current().id() != owner {
                    return false;
                }
                let mut events = events.lock().unwrap();
                let fail = !events.is_empty();
                events.push("allocate");
                fail
            }
        });
        let old = global_heap().set_allocation_fault(Some(hook));
        let mut db = DbMemory::default();
        db.allocator()
            .benign_malloc_hooks(Some(record("begin")), Some(record("end")));
        let disabled = db.configure_lookaside(0, 0);
        let resized = hash.insert(Box::from(*b"e"), Some(b'e'));
        let rejected = hash.insert(Box::from(*b"f"), Some(b'f'));
        let lookaside = db.configure_lookaside(16, 1);
        let mut allocator = db.allocator();
        allocator.begin_benign_malloc();
        allocator.end_benign_malloc();
        allocator.benign_malloc_hooks(None, None);
        global_heap().set_allocation_fault(old);
        assert_eq!(
            *events.lock().unwrap(),
            [
                "allocate", "begin", "allocate", "end", "allocate", "begin", "allocate", "end",
                "begin", "end"
            ]
        );
        assert_eq!(disabled, Ok(()));
        assert_eq!(lookaside, Ok(()));
        assert!(!db.malloc_failed());
        assert_eq!(resized, Ok(None));
        let (error, value) = rejected.unwrap_err();
        assert_eq!((error.code, value), (ResultCode::NOMEM, b'f'));
        assert!(hash.buckets.is_empty());
        assert_eq!(hash.count(), 5);
        assert_eq!(hash.find(b"A"), Some(&b'a'));
        assert_eq!(hash.find(b"E"), Some(&b'e'));
        assert_eq!(hash.find(b"f"), None);
    }
}
