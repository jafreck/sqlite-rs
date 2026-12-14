use core::sqliteint::{DbError, DbResult, ResultCode};
use std::borrow::Cow;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum HashKeyClass {
    String = 1,
    Binary = 2,
}

pub const FTS3_HASH_STRING: HashKeyClass = HashKeyClass::String;
pub const FTS3_HASH_BINARY: HashKeyClass = HashKeyClass::Binary;

#[derive(Debug)]
pub struct Fts3HashElem<'key, T> {
    key: Cow<'key, [u8]>,
    data: T,
    next: Option<usize>,
    prev: Option<usize>,
}

impl<T> Fts3HashElem<'_, T> {
    pub fn key(&self) -> &[u8] {
        &self.key
    }

    pub fn key_size(&self) -> usize {
        self.key.len()
    }

    pub fn data(&self) -> &T {
        &self.data
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct Bucket {
    count: usize,
    chain: Option<usize>,
}

#[derive(Debug)]
enum Slot<'key, T> {
    Occupied(Fts3HashElem<'key, T>),
    Free(Option<usize>),
}

#[derive(Debug)]
pub struct Fts3Hash<'key, T> {
    key_class: HashKeyClass,
    count: usize,
    first: Option<usize>,
    free: Option<usize>,
    buckets: Vec<Bucket>,
    slots: Vec<Slot<'key, T>>,
}

impl<'key, T> Fts3Hash<'key, T> {
    pub const fn new(key_class: HashKeyClass) -> Self {
        Self {
            key_class,
            count: 0,
            first: None,
            free: None,
            buckets: Vec::new(),
            slots: Vec::new(),
        }
    }

    pub fn clear(&mut self) {
        *self = Self::new(self.key_class);
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn first(&self) -> Option<&Fts3HashElem<'key, T>> {
        self.first.map(|index| self.entry(index))
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Fts3HashElem<'key, T>> {
        let mut next = self.first;
        (0..self.count).map(move |_| {
            let entry = self.entry(next.expect("hash entry in iteration order"));
            next = entry.next;
            entry
        })
    }

    pub fn find_elem(&self, key: &[u8]) -> Option<&Fts3HashElem<'key, T>> {
        self.find_index(key, hash(key))
            .map(|index| self.entry(index))
    }

    pub fn find(&self, key: &[u8]) -> Option<&T> {
        self.find_elem(key).map(Fts3HashElem::data)
    }

    pub fn find_mut(&mut self, key: &[u8]) -> Option<&mut T> {
        let index = self.find_index(key, hash(key))?;
        Some(&mut self.entry_mut(index).data)
    }

    /// Keep a borrowed key or take ownership of an already allocated key.
    /// `None` removes an entry. Replacing a value keeps its original key.
    pub fn insert(&mut self, key: Cow<'key, [u8]>, data: Option<T>) -> DbResult<Option<T>> {
        let raw = hash(&key);
        if let Some(index) = self.find_index(&key, raw) {
            return Ok(Some(self.replace(index, raw, data)));
        }
        if let Some(data) = data {
            self.insert_new(raw, key, data)?;
        }
        Ok(None)
    }

    /// Copy the key only if a new entry is needed.
    pub fn insert_copy(&mut self, key: &[u8], data: Option<T>) -> DbResult<Option<T>> {
        let raw = hash(key);
        if let Some(index) = self.find_index(key, raw) {
            return Ok(Some(self.replace(index, raw, data)));
        }
        if let Some(data) = data {
            if key.is_empty() {
                return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
            }
            let mut copy = Vec::new();
            copy.try_reserve_exact(key.len())?;
            copy.extend_from_slice(key);
            self.insert_new(raw, Cow::Owned(copy), data)?;
        }
        Ok(None)
    }

    fn entry(&self, index: usize) -> &Fts3HashElem<'key, T> {
        match &self.slots[index] {
            Slot::Occupied(entry) => entry,
            Slot::Free(_) => unreachable!("linked hash slot must be occupied"),
        }
    }

    fn entry_mut(&mut self, index: usize) -> &mut Fts3HashElem<'key, T> {
        match &mut self.slots[index] {
            Slot::Occupied(entry) => entry,
            Slot::Free(_) => unreachable!("linked hash slot must be occupied"),
        }
    }

    fn find_index(&self, key: &[u8], raw: usize) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket = self.buckets[raw & (self.buckets.len() - 1)];
        let mut next = bucket.chain;
        for _ in 0..bucket.count {
            let index = next?;
            let entry = self.entry(index);
            if keys_equal(self.key_class, &entry.key, key) {
                return Some(index);
            }
            next = entry.next;
        }
        None
    }

    fn link(&mut self, index: usize, bucket_index: usize) {
        let head = self.buckets[bucket_index].chain;
        let next = head.or(self.first);
        let prev = head.and_then(|head| self.entry(head).prev);
        let entry = self.entry_mut(index);
        entry.next = next;
        entry.prev = prev;
        if let Some(next) = next {
            self.entry_mut(next).prev = Some(index);
        }
        if let Some(prev) = prev {
            self.entry_mut(prev).next = Some(index);
        } else {
            self.first = Some(index);
        }
        let bucket = &mut self.buckets[bucket_index];
        bucket.count += 1;
        bucket.chain = Some(index);
    }

    fn rehash(&mut self, size: usize) -> DbResult<()> {
        let mut buckets = Vec::new();
        buckets.try_reserve_exact(size)?;
        buckets.resize(size, Bucket::default());
        self.buckets = buckets;
        let mut next = self.first.take();
        while let Some(index) = next {
            let entry = self.entry(index);
            next = entry.next;
            let bucket = hash(&entry.key) & (size - 1);
            self.link(index, bucket);
        }
        Ok(())
    }

    fn insert_new(&mut self, raw: usize, key: Cow<'key, [u8]>, data: T) -> DbResult<()> {
        if self.free.is_none() {
            self.slots.try_reserve(1)?;
        }
        if self.buckets.is_empty() {
            self.rehash(8)?;
        } else if self.count >= self.buckets.len() {
            let size = self.buckets.len().checked_mul(2).ok_or_else(|| {
                DbError::new(ResultCode::NOMEM, "FTS3 hash bucket count overflow")
            })?;
            self.rehash(size)?;
        }
        let slot = Slot::Occupied(Fts3HashElem {
            key,
            data,
            next: None,
            prev: None,
        });
        let index = if let Some(index) = self.free {
            let Slot::Free(next) = std::mem::replace(&mut self.slots[index], slot) else {
                unreachable!("free-list slot must be free")
            };
            self.free = next;
            index
        } else {
            let index = self.slots.len();
            self.slots.push(slot);
            index
        };
        self.link(index, raw & (self.buckets.len() - 1));
        self.count += 1;
        Ok(())
    }

    fn replace(&mut self, index: usize, raw: usize, data: Option<T>) -> T {
        if let Some(data) = data {
            return std::mem::replace(&mut self.entry_mut(index).data, data);
        }
        let Slot::Occupied(entry) =
            std::mem::replace(&mut self.slots[index], Slot::Free(self.free))
        else {
            unreachable!("removed hash slot must be occupied")
        };
        self.free = Some(index);
        if let Some(prev) = entry.prev {
            self.entry_mut(prev).next = entry.next;
        } else {
            self.first = entry.next;
        }
        if let Some(next) = entry.next {
            self.entry_mut(next).prev = entry.prev;
        }
        let bucket_index = raw & (self.buckets.len() - 1);
        let bucket = &mut self.buckets[bucket_index];
        bucket.count -= 1;
        if bucket.count == 0 {
            bucket.chain = None;
        } else if bucket.chain == Some(index) {
            bucket.chain = entry.next;
        }
        self.count -= 1;
        if self.is_empty() {
            self.clear();
        }
        entry.data
    }
}

fn hash(key: &[u8]) -> usize {
    let raw = key
        .iter()
        .fold(0u32, |hash, &byte| (hash << 3) ^ hash ^ (byte as i8 as u32));
    (raw & 0x7fff_ffff) as usize
}

fn keys_equal(class: HashKeyClass, a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    match class {
        HashKeyClass::Binary => a == b,
        HashKeyClass::String => string_keys_equal(a, b),
    }
}

fn string_keys_equal(a: &[u8], b: &[u8]) -> bool {
    for (&a, &b) in a.iter().zip(b) {
        if a != b {
            return false;
        }
        if a == 0 {
            break;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_sign_extends_high_bytes() {
        assert_eq!(hash(b"\xffa"), 0x66);
    }

    #[test]
    fn preserves_bucket_chain_order_through_growth_and_removal() {
        let mut table = Fts3Hash::new(FTS3_HASH_BINARY);
        for key in b'a'..=b'i' {
            assert_eq!(table.insert_copy(&[key], Some(key)).unwrap(), None);
        }
        let order =
            |table: &Fts3Hash<'_, u8>| table.iter().map(|elem| *elem.data()).collect::<Vec<_>>();
        assert_eq!(order(&table), b"iabcdefgh");
        assert_eq!(table.insert_copy(b"e", Some(b'!')).unwrap(), Some(b'e'));
        assert_eq!(table.insert_copy(b"a", None).unwrap(), Some(b'a'));
        assert_eq!(table.insert_copy(b"y", Some(b'y')).unwrap(), None);
        assert_eq!(order(&table), b"yibcd!fgh");
    }

    #[test]
    fn distinguishes_binary_and_c_string_comparisons_and_copies_keys() {
        let mut strings = Fts3Hash::new(FTS3_HASH_STRING);
        let mut binary = Fts3Hash::new(FTS3_HASH_BINARY);
        let mut key = *b"a\0x";
        strings.insert_copy(&key, Some(1)).unwrap();
        binary.insert_copy(&key, Some(2)).unwrap();
        key[2] = b'p'; // Same low three hash bits, different bytes after NUL.
        assert_eq!(strings.find(&key), Some(&1));
        assert_eq!(binary.find(&key), None);
        assert_eq!(strings.find(b"a"), None);
        assert_eq!(strings.first().unwrap().key(), b"a\0x");
        assert_eq!(strings.insert_copy(&key, None).unwrap(), Some(1));
        assert!(strings.is_empty());
        assert_eq!(
            strings.insert_copy(b"", Some(3)).unwrap_err().code,
            ResultCode::NOMEM
        );
    }
}
