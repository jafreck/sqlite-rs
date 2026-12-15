//! Pager-facing page cache and scoped references.

#![forbid(unsafe_code)]

use crate::pager::Pgno;
use crate::pcache1::{self, oom, PCacheGlobal};
use core::sqliteint::{DbError, DbResult, ResultCode};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{Arc, Mutex, MutexGuard, Weak};

pub const PGHDR_CLEAN: u16 = 0x001;
pub const PGHDR_DIRTY: u16 = 0x002;
pub const PGHDR_WRITEABLE: u16 = 0x004;
pub const PGHDR_NEED_SYNC: u16 = 0x008;
pub const PGHDR_DONT_WRITE: u16 = 0x010;
pub const PGHDR_MMAP: u16 = 0x020;
pub const PGHDR_WAL_APPEND: u16 = 0x040;

pub use pcache1::{
    buffer_setup, configured_backend, default_backend, initialize, page_free, page_malloc,
    register_backend, set_default, shutdown,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Create {
    Lookup = 0,
    Easy = 1,
    Force = 2,
}

/// Safe equivalent of the application page-cache methods. The C-ABI adapter
/// owns any foreign buffers and must marshal them into scoped mutable slices.
pub trait CacheBackend: Send {
    fn set_limit(&mut self, pages: usize);
    fn page_count(&self) -> usize;
    /// Hit or allocate a page and pin it (without a reference count). On a
    /// new allocation, zero the first pointer-sized word of the extra bytes.
    fn fetch(&mut self, pgno: Pgno, create: Create) -> DbResult<bool>;
    /// Call `access` exactly once with the pinned page and its extra bytes,
    /// of the sizes requested at creation.
    fn with_page(&mut self, pgno: Pgno, access: &mut dyn FnMut(&mut [u8], &mut [u8]));
    fn unpin(&mut self, pgno: Pgno, discard: bool);
    /// Prepare one infallible rekey. A relocation may reserve for multiple
    /// rekeys before changing any keys.
    fn reserve_rekey(&mut self) -> DbResult<()> {
        Ok(())
    }
    /// Move a pinned page to an unoccupied key.
    fn rekey(&mut self, old: Pgno, new: Pgno);
    /// Discard all pages whose keys are greater than or equal to `first`.
    fn truncate(&mut self, first: Pgno);
    fn shrink(&mut self);
}

/// One page-cache method table. Initialize it before creating backends, and
/// drop all backends (xDestroy) before calling shutdown (xShutdown).
pub trait CacheBackendFactory: Send + Sync {
    fn initialize(&self) -> DbResult<()>;
    fn shutdown(&self) {}
    fn create(
        &self,
        page_size: usize,
        extra_size: usize,
        purgeable: bool,
    ) -> DbResult<Box<dyn CacheBackend>>;
}

pub const fn header_size() -> usize {
    // Eight pointer-sized fields, the aligned reference count, and pgno/flags.
    (size_of::<[usize; 8]>() + size_of::<u64>() + size_of::<Pgno>() + size_of::<u16>() + 7) & !7
}

#[derive(Clone, Copy, Debug)]
pub struct PgHdr {
    pub pgno: Pgno,
    pub flags: u16,
    pub references: u64,
}

struct Header {
    number: Arc<AtomicU32>,
    references: u64,
    flags: u16,
    older: Option<Pgno>,
    newer: Option<Pgno>,
}

impl Header {
    fn new(pgno: Pgno) -> Self {
        Self {
            number: Arc::new(AtomicU32::new(pgno)),
            references: 0,
            flags: PGHDR_CLEAN,
            older: None,
            newer: None,
        }
    }

    fn info(&self, pgno: Pgno) -> PgHdr {
        PgHdr {
            pgno,
            flags: self.flags,
            references: self.references,
        }
    }
}

struct CacheState {
    backend: Box<dyn CacheBackend>,
    global: Arc<PCacheGlobal>,
    headers: HashMap<Pgno, Header>,
    generation: u64,
    newest: Option<Pgno>,
    oldest: Option<Pgno>,
    synced: Option<Pgno>,
    dirty_count: usize,
    references: u64,
    page_size: usize,
    extra_size: usize,
    cache_size: i32,
    spill_size: i32,
    purgeable: bool,
    #[cfg(test)]
    fail_header_allocation: bool,
}

impl CacheState {
    fn header(&self, pgno: Pgno) -> &Header {
        &self.headers[&pgno]
    }

    fn header_mut(&mut self, pgno: Pgno) -> &mut Header {
        self.headers.get_mut(&pgno).expect("page is pinned")
    }

    fn with_page<R>(
        &mut self,
        pgno: Pgno,
        use_page: impl FnOnce(&mut [u8], &mut [u8], &mut [u8]) -> R,
    ) -> R {
        let mut use_page = Some(use_page);
        let mut result = None;
        self.backend.with_page(pgno, &mut |data, extra| {
            let (header, extra) = extra.split_at_mut(header_size());
            result = Some(use_page.take().expect("single page access")(
                data, extra, header,
            ));
        });
        result.expect("backend must provide a pinned page")
    }

    fn unpin(&mut self, pgno: Pgno) {
        if self.purgeable {
            let header = self.headers.remove(&pgno).expect("page is pinned");
            // Unpinned pages may be evicted without notice. Keep their clean
            // flags with the backend allocation, not in the live header map.
            self.with_page(pgno, |_, _, bytes| {
                bytes[..2].copy_from_slice(&header.flags.to_ne_bytes());
            });
            self.backend.unpin(pgno, false);
        }
    }

    fn remove_dirty(&mut self, pgno: Pgno) {
        let header = self.header(pgno);
        let (older, newer) = (header.older, header.newer);
        if self.synced == Some(pgno) {
            self.synced = newer;
        }
        if let Some(older) = older {
            self.header_mut(older).newer = newer;
        } else {
            self.oldest = newer;
        }
        if let Some(newer) = newer {
            self.header_mut(newer).older = older;
        } else {
            self.newest = older;
        }
        self.dirty_count -= 1;
    }

    fn add_dirty(&mut self, pgno: Pgno) {
        let older = self.newest.replace(pgno);
        let header = self.header_mut(pgno);
        header.older = older;
        header.newer = None;
        let needs_sync = header.flags & PGHDR_NEED_SYNC != 0;
        if let Some(older) = older {
            self.header_mut(older).newer = Some(pgno);
        } else {
            self.oldest = Some(pgno);
        }
        if self.synced.is_none() && !needs_sync {
            self.synced = Some(pgno);
        }
        self.dirty_count += 1;
    }

    fn refresh_dirty(&mut self, pgno: Pgno) {
        self.remove_dirty(pgno);
        self.add_dirty(pgno);
    }

    fn clean(&mut self, pgno: Pgno) {
        if self
            .headers
            .get(&pgno)
            .is_none_or(|h| h.flags & PGHDR_DIRTY == 0)
        {
            return;
        }
        self.remove_dirty(pgno);
        let header = self.header_mut(pgno);
        header.flags &= !(PGHDR_DIRTY | PGHDR_NEED_SYNC | PGHDR_WRITEABLE);
        header.flags |= PGHDR_CLEAN;
        if header.references == 0 {
            self.unpin(pgno);
        }
    }

    fn dirty(&mut self, pgno: Pgno) {
        let header = self.header_mut(pgno);
        header.flags &= !PGHDR_DONT_WRITE;
        if header.flags & PGHDR_CLEAN != 0 {
            header.flags = (header.flags & !PGHDR_CLEAN) | PGHDR_DIRTY;
            self.add_dirty(pgno);
        }
    }

    fn ref_page(&mut self, pgno: Pgno) {
        self.header_mut(pgno).references += 1;
        self.references += 1;
    }

    fn release(&mut self, pgno: Pgno) {
        self.references -= 1;
        let header = self.header_mut(pgno);
        header.references -= 1;
        if header.references == 0 {
            if header.flags & PGHDR_DIRTY != 0 {
                self.refresh_dirty(pgno);
            } else {
                self.unpin(pgno);
            }
        }
    }

    fn remove(&mut self, pgno: Pgno) {
        if self
            .headers
            .get(&pgno)
            .is_some_and(|h| h.flags & PGHDR_DIRTY != 0)
        {
            self.remove_dirty(pgno);
        }
        self.headers.remove(&pgno);
        self.backend.unpin(pgno, true);
    }

    #[cfg(test)]
    fn rekey(&mut self, old: Pgno, new: Pgno) -> DbResult<()> {
        self.headers.try_reserve(1).map_err(|_| oom())?;
        self.backend.reserve_rekey()?;
        if self.backend.fetch(new, Create::Lookup)? {
            self.remove(new);
        }
        self.rekey_to_vacant(old, new);
        Ok(())
    }

    fn rekey_to_vacant(&mut self, old: Pgno, new: Pgno) {
        self.backend.rekey(old, new);

        let header = self.header(old);
        let flags = header.flags;
        if flags & PGHDR_DIRTY != 0 {
            let (older, newer) = (header.older, header.newer);
            if self.synced == Some(old) {
                self.synced = Some(new);
            }
            if let Some(older) = older {
                self.header_mut(older).newer = Some(new);
            } else {
                self.oldest = Some(new);
            }
            if let Some(newer) = newer {
                self.header_mut(newer).older = Some(new);
            } else {
                self.newest = Some(new);
            }
        }
        let header = self.headers.remove(&old).expect("page is pinned");
        header.number.store(new, Relaxed);
        self.headers.insert(new, header);
        if flags & (PGHDR_DIRTY | PGHDR_NEED_SYNC) == PGHDR_DIRTY | PGHDR_NEED_SYNC {
            self.refresh_dirty(new);
        }
    }

    fn spare_key(&mut self, after: Pgno) -> DbResult<Pgno> {
        let mut candidate = after.checked_add(1).unwrap_or(1);
        let first = candidate;
        loop {
            if !self.headers.contains_key(&candidate) {
                if !self.backend.fetch(candidate, Create::Lookup)? {
                    return Ok(candidate);
                }
                if self.purgeable {
                    self.backend.unpin(candidate, false);
                }
            }
            candidate = candidate.checked_add(1).unwrap_or(1);
            if candidate == first {
                return Err(DbError::new(
                    ResultCode::FULL,
                    "no spare cache key for page move",
                ));
            }
        }
    }

    fn pages_for(&self, setting: i32) -> u64 {
        if setting >= 0 {
            setting as u64
        } else {
            (-1024 * i64::from(setting)) as u64 / (self.page_size + self.extra_size) as u64
        }
    }

    fn cache_pages(&self) -> usize {
        let pages = self.pages_for(self.cache_size);
        if self.cache_size < 0 {
            pages.min(1_000_000_000) as usize
        } else {
            pages as usize
        }
    }

    fn spill_candidate(&mut self) -> Option<Pgno> {
        if !self.purgeable
            || (self.spill_size >= 0 && self.backend.page_count() <= self.spill_size as usize)
        {
            return None;
        }
        let mut candidate = self.synced;
        while let Some(pgno) = candidate {
            let header = self.header(pgno);
            if header.references == 0 && header.flags & PGHDR_NEED_SYNC == 0 {
                break;
            }
            candidate = header.newer;
        }
        self.synced = candidate;
        candidate = candidate.or(self.oldest);
        while let Some(pgno) = candidate {
            let header = self.header(pgno);
            if header.references == 0 {
                return Some(pgno);
            }
            candidate = header.newer;
        }
        None
    }
}

/// Pager-owned middleware cache. Pins keep entries resident independently of
/// clean/dirty state, and continue to refer to the same entry after rekeying.
pub(crate) struct PCache {
    state: Arc<Mutex<CacheState>>,
}

pub(crate) struct FetchedPage {
    pub pin: PagePin,
    pub is_new: bool,
}

/// Invalidated pins can still be dropped, but their infallible accessors panic.
pub(crate) struct PagePin {
    cache: Arc<Mutex<CacheState>>,
    number: Option<Arc<AtomicU32>>,
    generation: u64,
    // Fetch-backed snapshots have their own cache but share the pager's lifetime.
    origin: Option<PinOrigin>,
}

#[derive(Clone)]
struct PinOrigin {
    cache: Weak<Mutex<CacheState>>,
    generation: u64,
}

fn lock(cache: &Mutex<CacheState>) -> MutexGuard<'_, CacheState> {
    cache.lock().expect("page cache lock")
}

fn validate_size(page_size: usize, extra_size: usize) -> DbResult<()> {
    if !(512..=65_536).contains(&page_size)
        || !page_size.is_power_of_two()
        || !(8..300 - header_size()).contains(&extra_size)
    {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "invalid page cache layout",
        ));
    }
    Ok(())
}

fn validate_number(pgno: Pgno) -> DbResult<()> {
    if pgno == 0 {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "page zero is not cacheable",
        ));
    }
    Ok(())
}

fn invalidated_pin() -> DbError {
    DbError::new(ResultCode::MISUSE, "page pin has been invalidated")
}

impl PCache {
    pub(crate) fn is_pin_owner(&self, pin: &PagePin) -> bool {
        Arc::ptr_eq(&self.state, &pin.cache)
    }

    pub(crate) fn owns_pin(&self, pin: &PagePin) -> bool {
        self.is_pin_owner(pin) && pin.generation == lock(&self.state).generation
    }

    pub(crate) fn owns_snapshot(&self, pin: &PagePin) -> bool {
        self.owns_pin(pin)
            || pin.origin.as_ref().is_some_and(|origin| {
                Weak::ptr_eq(&origin.cache, &Arc::downgrade(&self.state))
            })
    }

    pub(crate) fn bind_snapshot(&self, pin: &mut PagePin) {
        assert!(!Arc::ptr_eq(&self.state, &pin.cache));
        pin.origin = Some(PinOrigin {
            cache: Arc::downgrade(&self.state),
            generation: lock(&self.state).generation,
        });
    }

    /// Discard even pinned entries after close.
    /// Releases from the old generation must not affect newly fetched pages.
    pub(crate) fn invalidate_pins(&self) {
        let mut state = lock(&self.state);
        state.generation = state.generation.checked_add(1).expect("cache generation");
        state.backend.truncate(1);
        state.headers.clear();
        state.newest = None;
        state.oldest = None;
        state.synced = None;
        state.dirty_count = 0;
        state.references = 0;
    }

    /// Move a page and, for temporary databases, retain the overwritten
    /// cache entry at the old key. Return whether the pager must reload the
    /// old key to restore its journal sync obligation.
    pub(crate) fn relocate_for_pager(
        &self,
        page: &PagePin,
        new: Pgno,
        preserve_destination_after: Option<Pgno>,
        is_commit: bool,
    ) -> DbResult<bool> {
        // Drop the temporary pin only after releasing the cache guard.
        let mut destination;
        let mut state = lock(&self.state);
        let old = page.live_number(&state)?;
        destination = self
            .fetch_locked(&mut state, new, Create::Lookup)?
            .map(|page| page.pin);
        let destination_sync = if destination.is_some() {
            let header = state.header(new);
            if header.references != 1 {
                return Err(DbError::new(
                    ResultCode::CORRUPT,
                    "page move destination is pinned",
                ));
            }
            header.flags & PGHDR_NEED_SYNC
        } else {
            0
        };
        let spare = match preserve_destination_after {
            Some(size) if destination.is_some() => Some(state.spare_key(size)?),
            _ => None,
        };
        state.headers.try_reserve(1).map_err(|_| oom())?;
        let rekeys = if spare.is_some() { 3 } else { 1 };
        for _ in 0..rekeys {
            state.backend.reserve_rekey()?;
        }

        let flags = &mut state.header_mut(old).flags;
        let old_needs_sync = !is_commit && *flags & PGHDR_NEED_SYNC != 0;
        *flags = (*flags & !PGHDR_NEED_SYNC) | destination_sync;
        if let Some(spare) = spare {
            state.rekey_to_vacant(new, spare);
            state.rekey_to_vacant(old, new);
            state.rekey_to_vacant(spare, old);
            if old_needs_sync {
                state.header_mut(old).flags |= PGHDR_NEED_SYNC;
                state.dirty(old);
            }
        } else {
            if let Some(destination) = &mut destination {
                state.remove(new);
                state.references -= 1;
                destination.number = None;
            }
            state.rekey_to_vacant(old, new);
        }
        state.dirty(new);
        Ok(old_needs_sync && spare.is_none())
    }

    pub fn new(page_size: usize, extra_size: usize, purgeable: bool) -> DbResult<Self> {
        Self::with_config(page_size, extra_size, purgeable, initialize()?)
    }

    pub fn with_config(
        page_size: usize,
        extra_size: usize,
        purgeable: bool,
        global: Arc<PCacheGlobal>,
    ) -> DbResult<Self> {
        validate_size(page_size, extra_size)?;
        let mut backend = global.create(page_size, extra_size + header_size(), purgeable)?;
        backend.set_limit(100);
        Ok(Self {
            state: Arc::new(Mutex::new(CacheState {
                backend,
                global,
                headers: HashMap::new(),
                generation: 0,
                newest: None,
                oldest: None,
                synced: None,
                dirty_count: 0,
                references: 0,
                page_size,
                extra_size,
                cache_size: 100,
                spill_size: 1,
                purgeable,
                #[cfg(test)]
                fail_header_allocation: false,
            })),
        })
    }

    pub fn set_page_size(&self, page_size: usize) -> DbResult<()> {
        let mut state = lock(&self.state);
        validate_size(page_size, state.extra_size)?;
        if state.references != 0 || state.dirty_count != 0 {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "cache still has pinned or dirty pages",
            ));
        }
        let mut backend =
            state
                .global
                .create(page_size, state.extra_size + header_size(), state.purgeable)?;
        backend.set_limit(state.cache_pages());
        state.backend = backend;
        state.headers.clear();
        state.page_size = page_size;
        Ok(())
    }

    fn fetch_locked(
        &self,
        state: &mut CacheState,
        pgno: Pgno,
        create: Create,
    ) -> DbResult<Option<FetchedPage>> {
        if !state.backend.fetch(pgno, create)? {
            return if create == Create::Force {
                Err(oom())
            } else {
                Ok(None)
            };
        }
        let is_new = if !state.headers.contains_key(&pgno) {
            #[cfg(test)]
            if state.fail_header_allocation {
                state.backend.unpin(pgno, !state.purgeable);
                return Err(oom());
            }
            if state.headers.try_reserve(1).is_err() {
                state.backend.unpin(pgno, !state.purgeable);
                return Err(oom());
            }
            let mut header = Header::new(pgno);
            let flags = state.with_page(pgno, |_, extra, bytes| {
                let flags = u16::from_ne_bytes([bytes[0], bytes[1]]);
                if flags == 0 {
                    bytes[..2].copy_from_slice(&PGHDR_CLEAN.to_ne_bytes());
                    extra[..8].fill(0);
                }
                flags
            });
            if flags != 0 {
                header.flags = flags;
            }
            state.headers.insert(pgno, header);
            flags == 0
        } else {
            false
        };
        Ok(Some(FetchedPage {
            pin: self.pin_resident(state, pgno),
            is_new,
        }))
    }

    fn pin_resident(&self, state: &mut CacheState, pgno: Pgno) -> PagePin {
        state.ref_page(pgno);
        PagePin {
            cache: Arc::clone(&self.state),
            number: Some(Arc::clone(&state.header(pgno).number)),
            generation: state.generation,
            origin: None,
        }
    }

    /// Drop an unreferenced undo victim without allocating a cache header.
    /// Referenced entries are already pinned in the backend.
    pub(crate) fn pin_for_undo(&self, pgno: Pgno) -> DbResult<Option<PagePin>> {
        validate_number(pgno)?;
        let mut state = lock(&self.state);
        if let Some(header) = state.headers.get(&pgno) {
            if header.references != 0 {
                return Ok(Some(self.pin_resident(&mut state, pgno)));
            }
            state.remove(pgno);
        } else if state.backend.fetch(pgno, Create::Lookup)? {
            state.backend.unpin(pgno, true);
        }
        Ok(None)
    }

    pub(crate) fn next_dirty_page_number(&self, after: Pgno) -> Option<Pgno> {
        let state = lock(&self.state);
        let mut next = None;
        let mut page = state.newest;
        while let Some(number) = page {
            if number > after && next.is_none_or(|next| number < next) {
                next = Some(number);
            }
            page = state.header(number).older;
        }
        next
    }

    #[cfg(test)]
    pub(crate) fn fail_header_allocation(&self, fail: bool) {
        lock(&self.state).fail_header_allocation = fail;
    }

    pub fn fetch(&self, pgno: Pgno, create: bool) -> DbResult<Option<FetchedPage>> {
        validate_number(pgno)?;
        let mut state = lock(&self.state);
        let create = if !create {
            Create::Lookup
        } else if state.purgeable && state.dirty_count != 0 {
            Create::Easy
        } else {
            Create::Force
        };
        self.fetch_locked(&mut state, pgno, create)
    }

    /// Called after an inexpensive fetch misses. The callback runs with no
    /// cache data guard and may sync the journal, clean the page, or decline.
    #[cfg(test)]
    pub fn fetch_stress(
        &self,
        pgno: Pgno,
        stress: impl FnOnce(Pgno) -> DbResult<()>,
    ) -> DbResult<FetchedPage> {
        validate_number(pgno)?;
        if let Some(candidate) = self.spill_candidate() {
            match stress(candidate) {
                Ok(()) => {}
                Err(error) if error.code == ResultCode::BUSY => {}
                Err(error) => return Err(error),
            }
        }
        self.fetch_after_stress(pgno)
    }

    pub fn spill_candidate(&self) -> Option<Pgno> {
        lock(&self.state).spill_candidate()
    }

    pub fn fetch_after_stress(&self, pgno: Pgno) -> DbResult<FetchedPage> {
        validate_number(pgno)?;
        self.fetch_locked(&mut lock(&self.state), pgno, Create::Force)?
            .ok_or_else(oom)
    }

    /// Access an entry selected for spill without changing its reference count
    /// or recency. The pager serializes selection and use of the candidate.
    pub fn with_dirty_page<R>(&self, pgno: Pgno, f: impl FnOnce(PgHdr, &[u8]) -> R) -> Option<R> {
        let mut state = lock(&self.state);
        let hdr = state.headers.get(&pgno)?.info(pgno);
        (hdr.flags & PGHDR_DIRTY != 0).then(|| state.with_page(pgno, |data, _, _| f(hdr, data)))
    }

    pub fn clean_page(&self, pgno: Pgno) {
        lock(&self.state).clean(pgno);
    }

    pub fn clean_all(&self) {
        let mut state = lock(&self.state);
        while let Some(pgno) = state.newest {
            state.clean(pgno);
        }
    }

    fn clear_dirty_flags(&self, flags: u16) {
        let mut state = lock(&self.state);
        let mut pgno = state.newest;
        while let Some(number) = pgno {
            let header = state.header_mut(number);
            header.flags &= !flags;
            pgno = header.older;
        }
        state.synced = state.oldest;
    }

    pub fn clear_sync_flags(&self) {
        self.clear_dirty_flags(PGHDR_NEED_SYNC);
    }

    pub fn clear_writable(&self) {
        self.clear_dirty_flags(PGHDR_NEED_SYNC | PGHDR_WRITEABLE);
    }

    pub fn truncate(&self, mut last: Pgno) -> DbResult<()> {
        let mut state = lock(&self.state);
        if state.references != 0
            && state.headers.iter().any(|(&pgno, header)| {
                pgno > last && !(last == 0 && pgno == 1) && header.references != 0
            })
        {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "truncate would discard a pinned page",
            ));
        }
        let mut pgno = state.newest;
        while let Some(number) = pgno {
            pgno = state.header(number).older;
            if number > last {
                state.clean(number);
            }
        }
        if last == 0 && state.references != 0 {
            assert!(state.backend.fetch(1, Create::Lookup)?);
            state.with_page(1, |data, _, _| data.fill(0));
            last = 1;
        }
        if let Some(first) = last.checked_add(1) {
            state.backend.truncate(first);
            state.headers.retain(|&pgno, _| pgno < first);
        }
        Ok(())
    }

    pub fn clear(&self) -> DbResult<()> {
        self.truncate(0)
    }

    pub fn dirty_list(&self) -> DbResult<Vec<Pgno>> {
        let state = lock(&self.state);
        let mut result = Vec::new();
        result
            .try_reserve_exact(state.dirty_count)
            .map_err(|_| oom())?;
        let mut pgno = state.newest;
        while let Some(number) = pgno {
            result.push(number);
            pgno = state.header(number).older;
        }
        result.sort_unstable();
        Ok(result)
    }

    pub fn reference_count(&self) -> u64 {
        lock(&self.state).references
    }

    pub fn page_count(&self) -> usize {
        lock(&self.state).backend.page_count()
    }

    #[cfg(test)]
    pub fn cache_pages(&self) -> usize {
        lock(&self.state).cache_pages()
    }

    pub fn set_cache_size(&self, pages_or_kib: i32) {
        let mut state = lock(&self.state);
        state.cache_size = pages_or_kib;
        let pages = state.cache_pages();
        state.backend.set_limit(pages);
    }

    pub fn set_spill_size(&self, pages_or_kib: i32) -> usize {
        let mut state = lock(&self.state);
        if pages_or_kib != 0 {
            state.spill_size = state.pages_for(pages_or_kib) as i32;
        }
        state.cache_pages().max(state.spill_size.max(0) as usize)
    }

    pub fn shrink(&self) {
        lock(&self.state).backend.shrink();
    }

    pub fn percent_dirty(&self) -> u64 {
        let state = lock(&self.state);
        (state.dirty_count as u64 * 100)
            .checked_div(state.cache_pages() as u64)
            .unwrap_or(0)
    }

    pub fn is_dirty(&self) -> bool {
        lock(&self.state).dirty_count != 0
    }
}

impl PagePin {
    fn live_number(&self, state: &CacheState) -> DbResult<Pgno> {
        if self.generation != state.generation {
            return Err(invalidated_pin());
        }
        Ok(self
            .number
            .as_ref()
            .expect("page pin is live")
            .load(Relaxed))
    }

    fn access<R>(&self, f: impl FnOnce(&mut CacheState, Pgno) -> R) -> DbResult<R> {
        let owner = self
            .origin
            .as_ref()
            .map(|origin| {
                origin
                    .cache
                    .upgrade()
                    .map(|cache| (cache, origin.generation))
                    .ok_or_else(invalidated_pin)
            })
            .transpose()?;
        // Keep the pager's generation stable until any borrowed snapshot view ends.
        let _owner = if let Some((cache, generation)) = &owner {
            let guard = lock(cache);
            if guard.generation != *generation {
                return Err(invalidated_pin());
            }
            Some(guard)
        } else {
            None
        };
        let mut state = lock(&self.cache);
        let pgno = self.live_number(&state)?;
        Ok(f(&mut state, pgno))
    }

    pub fn page_number(&self) -> Pgno {
        self.access(|_, pgno| pgno).expect("live page pin")
    }

    pub fn header(&self) -> PgHdr {
        self.try_header().expect("live page pin")
    }

    pub(crate) fn try_header(&self) -> DbResult<PgHdr> {
        self.access(|state, pgno| state.header(pgno).info(pgno))
    }

    pub fn with_bytes<R>(&self, f: impl FnOnce(&[u8], &[u8]) -> R) -> R {
        self.try_with_bytes(f).expect("live page pin")
    }

    pub(crate) fn try_with_bytes<R>(&self, f: impl FnOnce(&[u8], &[u8]) -> R) -> DbResult<R> {
        self.access(|state, pgno| state.with_page(pgno, |data, extra, _| f(data, extra)))
    }

    /// Scope access to the page and its pager-private metadata. The closure
    /// must not reenter a page cache or invoke application callbacks.
    pub(crate) fn with_bytes_mut<R>(&self, f: impl FnOnce(&mut [u8], &mut [u8]) -> R) -> R {
        self.access(|state, pgno| state.with_page(pgno, |data, extra, _| f(data, extra)))
            .expect("live page pin")
    }

    pub(crate) fn make_dirty(&self) {
        self.access(|state, pgno| state.dirty(pgno))
            .expect("live page pin");
    }

    #[cfg(test)]
    pub(crate) fn make_clean(&self) {
        self.access(|state, pgno| state.clean(pgno))
            .expect("live page pin");
    }

    pub(crate) fn update_flags(&self, set: u16, clear: u16) -> DbResult<()> {
        self.access(|state, pgno| {
            let header = state.header_mut(pgno);
            let flags = (header.flags & !clear) | set;
            if (set | clear) & (PGHDR_DIRTY | PGHDR_CLEAN) != 0
                || (flags & PGHDR_WRITEABLE != 0 && flags & PGHDR_DIRTY == 0)
            {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "invalid page cache flag transition",
                ));
            }
            header.flags = flags;
            Ok(())
        })?
    }

    #[cfg(test)]
    pub(crate) fn rekey(&self, new: Pgno) -> DbResult<()> {
        validate_number(new)?;
        self.access(|state, old| {
            if old == new {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "rekey requires a different page number",
                ));
            }
            if let Some(header) = state.headers.get(&new) {
                if header.references != 0 {
                    return Err(DbError::new(
                        ResultCode::MISUSE,
                        "rekey destination is pinned",
                    ));
                }
            }
            state.rekey(old, new)
        })?
    }

    pub(crate) fn discard(mut self) -> DbResult<()> {
        self.access(|state, pgno| {
            if state.header(pgno).references != 1 {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "discard requires the only page pin",
                ));
            }
            state.remove(pgno);
            state.references -= 1;
            Ok(())
        })??;
        self.number = None;
        Ok(())
    }
}

impl Clone for PagePin {
    fn clone(&self) -> Self {
        self.access(|state, pgno| state.ref_page(pgno))
            .expect("live page pin");
        Self {
            cache: Arc::clone(&self.cache),
            number: self.number.clone(),
            generation: self.generation,
            origin: self.origin.clone(),
        }
    }
}

impl Drop for PagePin {
    fn drop(&mut self) {
        if let Some(number) = &self.number {
            let mut state = lock(&self.cache);
            if self.generation == state.generation {
                state.release(number.load(Relaxed));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cache(purgeable: bool) -> PCache {
        PCache::with_config(512, 16, purgeable, Arc::new(PCacheGlobal::local_bulk(0))).unwrap()
    }

    fn fetch(cache: &PCache, pgno: Pgno) -> PagePin {
        cache.fetch(pgno, true).unwrap().unwrap().pin
    }

    #[test]
    fn lru_recycling_preserves_live_pins_and_reinitializes_extra() {
        let cache = cache(true);
        cache.set_cache_size(3);
        let first = fetch(&cache, 1);
        first.with_bytes_mut(|data, extra| {
            data[0] = 42;
            extra[..8].fill(99);
        });
        let second = fetch(&cache, 2);
        drop(first);
        let reused = cache.fetch(3, true).unwrap().unwrap();
        assert!(reused.is_new);
        reused.pin.with_bytes(|data, extra| {
            assert_eq!(data[0], 42);
            assert_eq!(&extra[..8], &[0; 8]);
        });
        assert!(cache.fetch(1, false).unwrap().is_none());
        assert_eq!(second.header().references, 1);
        cache.shrink();
        assert_eq!(cache.page_count(), 2);
    }

    #[test]
    fn prefers_synced_spill_and_propagates_nonbusy_error() {
        let cache = cache(true);
        cache.set_cache_size(2);
        let a = fetch(&cache, 9);
        let b = fetch(&cache, 2);
        a.make_dirty();
        a.update_flags(PGHDR_NEED_SYNC | PGHDR_WRITEABLE, 0)
            .unwrap();
        drop(a);
        b.make_dirty();
        drop(b);
        let pinned = cache
            .fetch_stress(3, |pgno| {
                assert_eq!(pgno, 2);
                assert_eq!(cache.with_dirty_page(pgno, |h, _| h.references), Some(0));
                Err(DbError::new(ResultCode::BUSY, "blocked"))
            })
            .unwrap()
            .pin;
        assert_eq!(cache.dirty_list().unwrap(), [2, 9]);
        assert!(cache.fetch(4, true).unwrap().is_none());
        let result = cache.fetch_stress(4, |pgno| {
            assert_eq!(pgno, 2);
            Err(DbError::new(ResultCode::IOERR, "write failed"))
        });
        assert!(matches!(result, Err(error) if error.code == ResultCode::IOERR));
        drop(pinned);
        cache.clear_writable();
        assert_eq!(cache.spill_candidate(), Some(9));
    }

    #[test]
    fn rekey_keeps_all_pins_and_zero_truncate_preserves_page_one() {
        let cache = cache(false);
        let one = fetch(&cache, 1);
        let two = fetch(&cache, 2);
        let reference = two.clone();
        two.make_dirty();
        assert_eq!(two.rekey(1).unwrap_err().code, ResultCode::MISUSE);
        drop(fetch(&cache, 5));
        two.rekey(5).unwrap();
        assert_eq!(reference.page_number(), 5);
        assert_eq!(cache.dirty_list().unwrap(), [5]);
        assert_eq!(cache.reference_count(), 3);
        assert_eq!(cache.clear().unwrap_err().code, ResultCode::MISUSE);
        one.with_bytes_mut(|data, extra| {
            data[511] = 7;
            extra[0] = 8;
        });
        drop(two);
        drop(reference);
        cache.clear().unwrap();
        one.with_bytes(|data, extra| {
            assert!(data.iter().all(|&byte| byte == 0));
            assert_eq!(extra[0], 8);
        });
        assert_eq!(cache.page_count(), 1);
        assert!(!cache.is_dirty());
    }

    #[test]
    fn negative_limits_include_only_pager_extra_and_memory_pages_do_not_purge() {
        let cache = cache(false);
        cache.set_cache_size(-3);
        assert_eq!(cache.cache_pages(), 5);
        assert_eq!(cache.set_spill_size(-4), 7);
        assert_eq!(cache.set_spill_size(0), 7);
        cache.set_cache_size(0);
        assert_eq!(cache.set_spill_size(i32::MIN), 0);
        drop(fetch(&cache, 10));
        cache.shrink();
        assert_eq!(cache.page_count(), 1);
    }
}
