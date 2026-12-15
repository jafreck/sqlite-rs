//! Default page-cache backend: LRU groups, recycling, and page buffers.

#![forbid(unsafe_code)]

use crate::pager::Pgno;
use crate::pcache::{CacheBackend, CacheBackendFactory, Create};
use core::fault::{begin_benign_malloc, end_benign_malloc};
use core::global::SQLITE3_CONFIG;
use core::malloc::{heap_nearly_full, malloc_init, sqlite3_malloc64, Allocation};
use core::mutex::{mutex_alloc, MutexHandle, SQLITE_MUTEX_STATIC_PMEM};
use core::sqliteint::{DbError, DbResult, PageCacheBacking, ResultCode, SQLITE_DEFAULT_PCACHE_INITSZ};
use core::status::{
    global_status, set_page_cache_mutex, SQLITE_STATUS_PAGECACHE_OVERFLOW,
    SQLITE_STATUS_PAGECACHE_SIZE, SQLITE_STATUS_PAGECACHE_USED,
};
use std::collections::HashMap;
use std::sync::{Arc, Condvar, LazyLock, Mutex};
use std::thread::{self, ThreadId};

// SQLite's default backend header charge: the prefix and six machine words.
// This is a configuration size, not the layout of the safe Rust entry.
pub const fn header_size() -> usize {
    8 + 6 * size_of::<usize>()
}

pub(super) fn oom() -> DbError {
    DbError::new(ResultCode::NOMEM, "cannot allocate page cache storage")
}

fn benign<T>(f: impl FnOnce() -> T) -> T {
    struct End;
    impl Drop for End {
        fn drop(&mut self) {
            end_benign_malloc();
        }
    }
    begin_benign_malloc();
    let _end = End;
    f()
}

struct ConfiguredSlot {
    index: usize,
    bytes: Vec<u8>,
}

enum FreeSlots {
    Configured {
        original: Vec<u8>,
        free: Vec<ConfiguredSlot>,
    },
    Bulk {
        bytes: Allocation,
        free: Vec<usize>,
    },
    External(Vec<usize>),
}

struct SlotPool {
    size: usize,
    reserve: usize,
    status: Option<MutexHandle>,
    slots: Mutex<FreeSlots>,
    external: Option<Arc<dyn PageCacheBacking>>,
}

impl SlotPool {
    fn free_slots(count: usize) -> DbResult<Vec<usize>> {
        let mut free = Vec::new();
        free.try_reserve_exact(count).map_err(|_| oom())?;
        free.extend(0..count);
        Ok(free)
    }

    fn new(slots: FreeSlots, size: usize) -> Self {
        let count = match &slots {
            FreeSlots::Configured { free, .. } => free.len(),
            FreeSlots::Bulk { free, .. } => free.len(),
            FreeSlots::External(free) => free.len(),
        };
        Self {
            size,
            reserve: if count > 90 { 10 } else { count / 10 + 1 },
            status: None,
            slots: Mutex::new(slots),
            external: None,
        }
    }

    fn allocate(self: &Arc<Self>, len: usize) -> Option<PageBuffer> {
        if len > self.size {
            return None;
        }
        let _status = self.status.as_ref().map(MutexHandle::lock);
        let (index, lease) = match &mut *self.slots.lock().expect("page buffer pool lock") {
            FreeSlots::Configured { free, .. } => {
                let slot = free.pop()?;
                (slot.index, Some(slot.bytes))
            }
            FreeSlots::Bulk { free, .. } => (free.pop()?, None),
            FreeSlots::External(free) => (free.pop()?, None),
        };
        if lease.is_some() || self.external.is_some() {
            global_status().highwater(SQLITE_STATUS_PAGECACHE_SIZE, len as i64);
            global_status().up(SQLITE_STATUS_PAGECACHE_USED, 1);
        }
        Some(PageBuffer {
            len,
            storage: BufferStorage::Slot {
                pool: Arc::clone(self),
                index,
                lease,
            },
            generation: None,
        })
    }

    fn under_pressure(&self) -> bool {
        let slots = self.slots.lock().expect("page buffer pool lock");
        let available = match &*slots {
            FreeSlots::Configured { free, .. } => free.len(),
            FreeSlots::Bulk { free, .. } => free.len(),
            FreeSlots::External(free) => free.len(),
        };
        available < self.reserve
    }
}

enum BufferStorage {
    Heap {
        bytes: Allocation,
        status: Option<MutexHandle>,
    },
    Slot {
        pool: Arc<SlotPool>,
        index: usize,
        lease: Option<Vec<u8>>,
    },
}

/// An owned page allocation or an exclusive lease on a configured buffer slot.
pub struct PageBuffer {
    len: usize,
    storage: BufferStorage,
    // Drop the allocation and its status charge before releasing this lease.
    generation: Option<Arc<PCacheGlobal>>,
}

impl PageBuffer {
    pub fn with_bytes<R>(&mut self, f: impl FnOnce(&mut [u8]) -> R) -> R {
        match &mut self.storage {
            BufferStorage::Heap { bytes, .. } => f(&mut bytes.as_mut()[..self.len]),
            BufferStorage::Slot {
                lease: Some(bytes), ..
            } => f(&mut bytes[..self.len]),
            BufferStorage::Slot {
                pool,
                index,
                lease: None,
            } => {
                if let Some(external) = &pool.external {
                    let mut f = Some(f);
                    let mut result = None;
                    external.with_slot(*index, self.len, &mut |bytes| {
                        result = Some(f.take().expect("single slot visit")(bytes));
                    });
                    return result.expect("external slot was visited");
                }
                let mut slots = pool.slots.lock().expect("page buffer pool lock");
                let FreeSlots::Bulk { bytes, .. } = &mut *slots else {
                    unreachable!("configured slots own their bytes");
                };
                let start = *index * pool.size;
                f(&mut bytes.as_mut()[start..start + self.len])
            }
        }
    }
}

impl Drop for PageBuffer {
    fn drop(&mut self) {
        match &mut self.storage {
            BufferStorage::Heap { bytes, status } => {
                let _status = status.as_ref().map(MutexHandle::lock);
                global_status().down(SQLITE_STATUS_PAGECACHE_OVERFLOW, bytes.size() as i64);
            }
            BufferStorage::Slot { pool, index, lease } => {
                let _status = pool.status.as_ref().map(MutexHandle::lock);
                match &mut *pool.slots.lock().expect("page buffer pool lock") {
                    FreeSlots::Configured { free, .. } => {
                        free.push(ConfiguredSlot {
                            index: *index,
                            bytes: lease.take().expect("configured slot lease"),
                        });
                        global_status().down(SQLITE_STATUS_PAGECACHE_USED, 1);
                    }
                    FreeSlots::Bulk { free, .. } => free.push(*index),
                    FreeSlots::External(free) => {
                        free.push(*index);
                        global_status().down(SQLITE_STATUS_PAGECACHE_USED, 1);
                    }
                }
            }
        }
    }
}

struct BufferConfig {
    pool: Option<Arc<SlotPool>>,
    unused_setup_buffer: Option<Vec<u8>>,
    bulk_pages: i32,
    from_core: bool,
    started: bool,
}

impl BufferConfig {
    fn take_pool_bytes(&mut self) -> Option<Vec<u8>> {
        let pool = Arc::into_inner(self.pool.take()?).expect("no live page buffer slots");
        if pool.external.is_some() {
            return None;
        }
        let FreeSlots::Configured { mut original, free } =
            pool.slots.into_inner().expect("page buffer pool lock")
        else {
            unreachable!("startup pool is a configured buffer");
        };
        for ConfiguredSlot { index, bytes } in free {
            let start = index * pool.size;
            original[start..start + pool.size].copy_from_slice(&bytes);
        }
        Some(original)
    }

    fn take_setup_buffer(&mut self) -> Option<Vec<u8>> {
        if self.from_core {
            return None;
        }
        self.take_pool_bytes()
            .or_else(|| self.unused_setup_buffer.take())
    }

    fn restore_core_buffer(&mut self) {
        if self.from_core {
            let bytes = self
                .take_pool_bytes()
                .expect("core-configured page cache buffer");
            SQLITE3_CONFIG
                .write()
                .expect("SQLite configuration lock")
                .page_buffer = Some(bytes.into_boxed_slice());
            self.from_core = false;
        }
    }
}

impl Drop for BufferConfig {
    fn drop(&mut self) {
        self.restore_core_buffer();
    }
}

/// One initialized generation, shared by its caches and standalone buffers.
pub struct PCacheGlobal {
    buffer: Mutex<BufferConfig>,
    factory: Option<Arc<dyn CacheBackendFactory>>,
    // Retain the raw allocator while this generation has caches or scratch pages.
    builtin_memory: Option<Arc<PCacheGlobal>>,
    status: Option<MutexHandle>,
    unified: Option<Arc<Mutex<SharedLru>>>,
}

impl Default for PCacheGlobal {
    fn default() -> Self {
        Self::local_bulk(SQLITE_DEFAULT_PCACHE_INITSZ)
    }
}

impl PCacheGlobal {
    pub const fn local_bulk(pages_or_kib: i32) -> Self {
        Self {
            buffer: Mutex::new(BufferConfig {
                pool: None,
                unused_setup_buffer: None,
                bulk_pages: pages_or_kib,
                from_core: false,
                started: false,
            }),
            factory: None,
            builtin_memory: None,
            status: None,
            unified: None,
        }
    }

    pub fn with_buffer(bytes: Vec<u8>, slot_size: usize, count: usize) -> DbResult<Self> {
        let config = Self::local_bulk(0);
        if count != 0 {
            config.install_buffer(bytes, slot_size, count)?;
        }
        Ok(config)
    }

    fn prepare_buffer(
        original: &[u8],
        slot_size: usize,
        count: usize,
    ) -> DbResult<(usize, Vec<ConfiguredSlot>)> {
        let size = slot_size & !7;
        if size < 8
            || size
                .checked_mul(count)
                .is_none_or(|needed| needed > original.len())
        {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid page cache buffer",
            ));
        }
        // Safe Rust cannot lend disjoint leases from a single growable buffer.
        // Split the usable bytes at setup and merge them when returning it.
        let mut free = Vec::new();
        free.try_reserve_exact(count).map_err(|_| oom())?;
        for (index, source) in original.chunks_exact(size).take(count).enumerate() {
            let mut bytes = Vec::new();
            bytes.try_reserve_exact(size).map_err(|_| oom())?;
            bytes.extend_from_slice(source);
            free.push(ConfiguredSlot { index, bytes });
        }
        Ok((size, free))
    }

    fn install_buffer(&self, bytes: Vec<u8>, slot_size: usize, count: usize) -> DbResult<()> {
        let mut buffer = self.buffer.lock().expect("page cache buffer setup lock");
        if buffer.started {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page cache allocations have begun",
            ));
        }
        let (pool, unused_setup_buffer) = if count == 0 {
            (None, Some(bytes))
        } else {
            let (size, free) = Self::prepare_buffer(&bytes, slot_size, count)?;
            let mut pool = SlotPool::new(
                FreeSlots::Configured {
                    original: bytes,
                    free,
                },
                size,
            );
            pool.status = self.status.clone();
            (Some(Arc::new(pool)), None)
        };
        buffer.restore_core_buffer();
        buffer.pool = pool;
        buffer.unused_setup_buffer = unused_setup_buffer;
        if buffer.pool.is_some() {
            buffer.bulk_pages = 0;
        }
        Ok(())
    }

    pub(super) fn create(
        self: &Arc<Self>,
        page_size: usize,
        extra_size: usize,
        purgeable: bool,
    ) -> DbResult<Box<dyn CacheBackend>> {
        match &self.factory {
            Some(factory) => factory.create(page_size, extra_size, purgeable),
            None => Ok(Box::new(PCache1::new(
                page_size,
                extra_size,
                purgeable,
                Arc::clone(self),
            )?)),
        }
    }

    fn bulk_pages(&self) -> i32 {
        let mut buffer = self.buffer.lock().expect("page cache buffer setup lock");
        buffer.started = true;
        buffer.bulk_pages
    }

    fn allocate(&self, len: usize) -> DbResult<PageBuffer> {
        let pool = {
            let mut buffer = self.buffer.lock().expect("page cache buffer setup lock");
            buffer.started = true;
            buffer.pool.clone()
        };
        if let Some(page) = pool.and_then(|pool| pool.allocate(len)) {
            return Ok(page);
        }
        let bytes = sqlite3_malloc64(len as u64)?.ok_or_else(oom)?;
        let _status = self.status.as_ref().map(MutexHandle::lock);
        global_status().highwater(SQLITE_STATUS_PAGECACHE_SIZE, len as i64);
        global_status().up(SQLITE_STATUS_PAGECACHE_OVERFLOW, bytes.size() as i64);
        Ok(PageBuffer {
            len,
            storage: BufferStorage::Heap {
                bytes,
                status: self.status.clone(),
            },
            generation: None,
        })
    }

    fn under_pressure(&self, page_and_extra: usize) -> bool {
        {
            let buffer = self.buffer.lock().expect("page cache buffer setup lock");
            if let Some(pool) = &buffer.pool {
                if page_and_extra <= pool.size {
                    return pool.under_pressure();
                }
            }
        }
        heap_nearly_full()
    }
}

#[derive(Default)]
struct BuiltinFactory {
    memory: Mutex<Option<Arc<PCacheGlobal>>>,
}

impl BuiltinFactory {
    fn memory(&self) -> Option<Arc<PCacheGlobal>> {
        self.memory
            .lock()
            .expect("built-in page cache lock")
            .clone()
    }
}

impl CacheBackendFactory for BuiltinFactory {
    fn initialize(&self) -> DbResult<()> {
        malloc_init()?;
        let status = mutex_alloc(SQLITE_MUTEX_STATIC_PMEM)?;
        let use_external = configured_backend().is_none();
        let mut memory = self.memory.lock().expect("built-in page cache lock");
        if memory.is_some() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "built-in page cache is already initialized",
            ));
        }

        let mut cache = PCacheGlobal {
            status,
            ..PCacheGlobal::default()
        };
        let buffer = cache
            .buffer
            .get_mut()
            .expect("page cache buffer setup lock");
        let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
        let external = config.external_page_buffer.as_ref();
        if (config.page_buffer.is_some() || (use_external && external.is_some())) && !config.core_mutex {
            cache.unified = Some(Arc::new(Mutex::new(SharedLru::default())));
        }
        if let Some(external) = external {
            buffer.bulk_pages = 0;
            if use_external && config.page_count > 0 && config.page_size >= 8 {
                let free = SlotPool::free_slots(config.page_count as usize)?;
                let mut pool = SlotPool::new(FreeSlots::External(free), config.page_size as usize & !7);
                pool.status = cache.status.clone();
                pool.external = Some(Arc::clone(external));
                buffer.pool = Some(Arc::new(pool));
            }
        } else if let Some(bytes) = config.page_buffer.as_ref() {
            buffer.bulk_pages = 0;
            if config.page_count > 0 {
                let (size, free) = PCacheGlobal::prepare_buffer(
                    bytes,
                    config.page_size as usize,
                    config.page_count as usize,
                )?;
                let bytes = config
                    .page_buffer
                    .take()
                    .expect("core-configured page cache buffer");
                let mut pool = SlotPool::new(
                    FreeSlots::Configured {
                        original: bytes.into_vec(),
                        free,
                    },
                    size,
                );
                pool.status = cache.status.clone();
                buffer.pool = Some(Arc::new(pool));
                buffer.from_core = true;
            }
        } else {
            buffer.bulk_pages = config.page_count;
        }
        *memory = Some(Arc::new(cache));
        Ok(())
    }

    fn shutdown(&self) {
        let memory = self.memory.lock().expect("built-in page cache lock").take();
        drop(memory);
    }

    fn create(
        &self,
        page_size: usize,
        extra_size: usize,
        purgeable: bool,
    ) -> DbResult<Box<dyn CacheBackend>> {
        let memory = self.memory().ok_or_else(|| {
            DbError::new(ResultCode::MISUSE, "built-in page cache is not initialized")
        })?;
        Ok(Box::new(PCache1::new(
            page_size, extra_size, purgeable, memory,
        )?))
    }
}

static BUILTIN: LazyLock<Arc<BuiltinFactory>> = LazyLock::new(Default::default);

/// Retrieve the built-in method table independently of the registered backend.
/// A wrapper can forward lifecycle and raw cache operations to this table.
pub fn default_backend() -> Arc<dyn CacheBackendFactory> {
    BUILTIN.clone()
}

#[derive(Default)]
enum Phase {
    #[default]
    Idle,
    Changing(ThreadId),
    Ready(Arc<PCacheGlobal>),
}

#[derive(Default)]
struct Global {
    application: Option<Arc<dyn CacheBackendFactory>>,
    phase: Phase,
}

static GLOBAL: LazyLock<(Mutex<Global>, Condvar)> = LazyLock::new(Default::default);

struct PhaseChange(ThreadId);

impl Drop for PhaseChange {
    fn drop(&mut self) {
        let mut state = GLOBAL.0.lock().expect("page cache configuration lock");
        if matches!(state.phase, Phase::Changing(owner) if owner == self.0) {
            state.phase = Phase::Idle;
        }
        GLOBAL.1.notify_all();
    }
}

/// Register methods before initialization. `None` represents a null xInit
/// and selects the built-in backend, as for SQLITE_CONFIG_PCACHE2.
pub fn register_backend(application: Option<Arc<dyn CacheBackendFactory>>) -> DbResult<()> {
    let replaced = {
        let mut state = GLOBAL.0.lock().expect("page cache configuration lock");
        if !matches!(state.phase, Phase::Idle) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page cache is already initialized",
            ));
        }
        std::mem::replace(&mut state.application, application)
    };
    drop(replaced);
    Ok(())
}

/// Retrieve the registered override. With no override, use [`default_backend`]
/// for the effective method table.
pub fn configured_backend() -> Option<Arc<dyn CacheBackendFactory>> {
    GLOBAL
        .0
        .lock()
        .expect("page cache configuration lock")
        .application
        .clone()
}

pub fn set_default() -> DbResult<()> {
    register_backend(None)
}

pub fn initialize() -> DbResult<Arc<PCacheGlobal>> {
    let current = thread::current().id();
    let (application, _change) = {
        let mut state = GLOBAL.0.lock().expect("page cache configuration lock");
        loop {
            match &state.phase {
                Phase::Ready(cache) => return Ok(Arc::clone(cache)),
                Phase::Changing(owner) if *owner == current => {
                    return Err(DbError::new(
                        ResultCode::MISUSE,
                        "recursive page cache lifecycle",
                    ));
                }
                Phase::Changing(_) => {
                    state = GLOBAL.1.wait(state).expect("page cache configuration lock");
                }
                Phase::Idle => {
                    state.phase = Phase::Changing(current);
                    break (state.application.clone(), PhaseChange(current));
                }
            }
        }
    };

    malloc_init()?;
    let factory = application.unwrap_or_else(default_backend);
    factory.initialize()?;
    let builtin_memory = BUILTIN.memory();
    let status = match &builtin_memory {
        Some(memory) => memory.status.clone(),
        None => match mutex_alloc(SQLITE_MUTEX_STATIC_PMEM) {
            Ok(status) => status,
            Err(error) => {
                factory.shutdown();
                return Err(error);
            }
        },
    };
    let cache = Arc::new(PCacheGlobal {
        factory: Some(factory),
        builtin_memory,
        status,
        ..PCacheGlobal::default()
    });
    set_page_cache_mutex(cache.status.clone());
    GLOBAL
        .0
        .lock()
        .expect("page cache configuration lock")
        .phase = Phase::Ready(Arc::clone(&cache));
    Ok(cache)
}

/// Install the buffer during serialized startup, after backend initialization.
pub fn buffer_setup(bytes: Vec<u8>, slot_size: usize, count: usize) -> DbResult<()> {
    let cache = {
        let state = GLOBAL.0.lock().expect("page cache configuration lock");
        let Phase::Ready(cache) = &state.phase else {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page cache is not initialized",
            ));
        };
        Arc::clone(cache)
    };
    if let Some(memory) = &cache.builtin_memory {
        memory.install_buffer(bytes, slot_size, count)?;
    } else {
        cache
            .buffer
            .lock()
            .expect("page cache buffer setup lock")
            .unused_setup_buffer = Some(bytes);
    }
    Ok(())
}

pub fn shutdown() -> DbResult<()> {
    shutdown_impl(false).map(drop)
}

/// Shut down the cache and return the buffer supplied to [`buffer_setup`], if
/// any. Returns `BUSY` without releasing the buffer while caches are in use.
/// A buffer supplied through core configuration is restored there instead.
pub fn shutdown_with_buffer() -> DbResult<Option<Vec<u8>>> {
    shutdown_impl(true)
}

fn shutdown_impl(return_buffer: bool) -> DbResult<Option<Vec<u8>>> {
    let current = thread::current().id();
    let (mut cache, buffer, _change) = {
        let mut state = GLOBAL.0.lock().expect("page cache configuration lock");
        let previous = std::mem::replace(&mut state.phase, Phase::Changing(current));
        let cache = match previous {
            Phase::Ready(cache) => cache,
            Phase::Idle => {
                state.phase = Phase::Idle;
                return Ok(None);
            }
            Phase::Changing(owner) => {
                state.phase = Phase::Changing(owner);
                return Err(DbError::new(
                    ResultCode::BUSY,
                    "page cache lifecycle is in progress",
                ));
            }
        };
        // Raw built-in caches hold the allocator directly, not the outer
        // generation. Prevent new raw leases until the buffer is detached.
        let builtin =
            return_buffer.then(|| BUILTIN.memory.lock().expect("built-in page cache lock"));
        let raw_cache_in_use = match (&builtin, &cache.builtin_memory) {
            (Some(builtin), Some(memory)) => {
                let factory_ref = builtin.as_ref().is_some_and(|b| Arc::ptr_eq(b, memory));
                Arc::strong_count(memory) > 1 + usize::from(factory_ref)
            }
            _ => false,
        };
        let cache = if raw_cache_in_use {
            Err(cache)
        } else {
            Arc::try_unwrap(cache)
        }
        .map_err(|cache| {
            state.phase = Phase::Ready(cache);
            DbError::new(ResultCode::BUSY, "page cache is still in use")
        })?;
        let buffer = if return_buffer {
            cache
                .builtin_memory
                .as_deref()
                .unwrap_or(&cache)
                .buffer
                .lock()
                .expect("page cache buffer setup lock")
                .take_setup_buffer()
        } else {
            None
        };
        (cache, buffer, PhaseChange(current))
    };
    let factory = cache.factory.take();
    drop(cache);
    set_page_cache_mutex(None);
    if let Some(factory) = factory {
        factory.shutdown();
    }
    Ok(buffer)
}

pub fn stats_mutex() -> Option<MutexHandle> {
    let state = GLOBAL.0.lock().expect("page cache configuration lock");
    match &state.phase {
        Phase::Ready(cache) => cache.status.clone(),
        _ => None,
    }
}

pub fn page_malloc(size: usize) -> DbResult<Option<PageBuffer>> {
    match size {
        0 => Ok(None),
        1..=65544 => {
            let generation = initialize()?;
            let mut page = generation
                .builtin_memory
                .as_ref()
                .unwrap_or(&generation)
                .allocate(size)?;
            page.generation = Some(generation);
            Ok(Some(page))
        }
        _ => Err(DbError::new(
            ResultCode::MISUSE,
            "invalid page allocation size",
        )),
    }
}

pub fn page_free(page: Option<PageBuffer>) {
    drop(page);
}

#[derive(Clone, Copy)]
struct Links<K = Pgno> {
    older: Option<K>,
    newer: Option<K>,
}

struct PgHdr1 {
    buffer: PageBuffer,
    lru: Option<Links>,
}

#[derive(Default)]
struct PGroup {
    newest: Option<Pgno>,
    oldest: Option<Pgno>,
    recyclable: usize,
    max: usize,
}

type CacheKey = (usize, Pgno);

struct SharedPage {
    buffer: PageBuffer,
    links: Links<CacheKey>,
}

/// Only clean, unpinned pages are shared. A pinned page remains in its cache,
/// so accessing bytes never requires holding the group lock across a callback.
#[derive(Default)]
struct SharedLru {
    entries: HashMap<CacheKey, SharedPage>,
    recyclable: HashMap<usize, usize>,
    newest: Option<CacheKey>,
    oldest: Option<CacheKey>,
    next_cache: usize,
    pinned: usize,
    max: usize,
}

impl SharedLru {
    fn register(&mut self) -> DbResult<usize> {
        self.recyclable.try_reserve(1)?;
        let id = self.next_cache;
        self.next_cache = id.checked_add(1).ok_or_else(oom)?;
        self.recyclable.insert(id, 0);
        Ok(id)
    }

    fn insert(&mut self, key: CacheKey, buffer: PageBuffer) {
        let links = Links {
            older: self.newest,
            newer: None,
        };
        assert!(self
            .entries
            .insert(key, SharedPage { buffer, links })
            .is_none());
        if let Some(previous) = self.newest.replace(key) {
            self.entries.get_mut(&previous).unwrap().links.newer = Some(key);
        } else {
            self.oldest = Some(key);
        }
        *self.recyclable.get_mut(&key.0).unwrap() += 1;
    }

    fn remove(&mut self, key: CacheKey) -> Option<PageBuffer> {
        let page = self.entries.remove(&key)?;
        let Links { older, newer } = page.links;
        if let Some(older) = older {
            self.entries.get_mut(&older).unwrap().links.newer = newer;
        } else {
            self.oldest = newer;
        }
        if let Some(newer) = newer {
            self.entries.get_mut(&newer).unwrap().links.older = older;
        } else {
            self.newest = older;
        }
        *self.recyclable.get_mut(&key.0).unwrap() -= 1;
        Some(page.buffer)
    }

    fn truncate(&mut self, owner: usize, first: Pgno) {
        let mut next = self.oldest;
        while let Some(key) = next {
            next = self.entries[&key].links.newer;
            if key.0 == owner && key.1 >= first {
                self.remove(key);
            }
        }
    }

    fn enforce(&mut self, max: usize) {
        while self.entries.len() + self.pinned > max {
            let Some(oldest) = self.oldest else { break };
            self.remove(oldest);
        }
    }

    fn max_pinned(&self) -> usize {
        (self.max as u32)
            .wrapping_add(10)
            .wrapping_sub((self.recyclable.len() as u32).wrapping_mul(10)) as usize
    }
}

struct PCache1 {
    entries: HashMap<Pgno, PgHdr1>,
    group: PGroup,
    page_size: usize,
    extra_size: usize,
    allocation_size: usize,
    purgeable: bool,
    global: Arc<PCacheGlobal>,
    bulk: Option<Arc<SlotPool>>,
    shared_id: Option<usize>,
}

impl PCache1 {
    fn new(
        page_size: usize,
        extra_size: usize,
        purgeable: bool,
        global: Arc<PCacheGlobal>,
    ) -> DbResult<Self> {
        let mut entries = HashMap::new();
        entries.try_reserve(256).map_err(|_| oom())?;
        let allocation_size = page_size
            .checked_add(extra_size)
            .and_then(|size| size.checked_add(header_size()))
            .ok_or_else(oom)?;
        let shared_id = global
            .unified
            .as_ref()
            .filter(|_| purgeable)
            .map(|lru| lru.lock().expect("shared page cache group").register())
            .transpose()?;
        Ok(Self {
            entries,
            group: PGroup::default(),
            page_size,
            extra_size,
            allocation_size,
            purgeable,
            global,
            bulk: None,
            shared_id,
        })
    }

    fn len(&self) -> usize {
        self.entries.len()
            + self.shared_id.map_or(0, |id| {
                self.shared_lru()
                    .lock()
                    .expect("shared page cache group")
                    .recyclable[&id]
            })
    }

    fn shared_lru(&self) -> Arc<Mutex<SharedLru>> {
        Arc::clone(
            self.global
                .unified
                .as_ref()
                .expect("shared page cache group"),
        )
    }

    fn insert_pinned(&mut self, pgno: Pgno, mut buffer: PageBuffer, new: bool) {
        if new {
            buffer.with_bytes(|bytes| bytes[self.page_size..][..size_of::<usize>()].fill(0));
        }
        self.entries.insert(pgno, PgHdr1 { buffer, lru: None });
    }

    fn fetch_shared(&mut self, id: usize, pgno: Pgno, create: Create) -> DbResult<bool> {
        let group = self.shared_lru();
        let pressure = create != Create::Lookup
            && self.global.under_pressure(self.page_size + self.extra_size);
        let mut lru = group.lock().expect("shared page cache group");
        let key = (id, pgno);
        let hit = lru.entries.contains_key(&key);
        let recyclable = lru.recyclable[&id];
        let pinned = self.entries.len();
        let ninety_percent = (self.group.max as u32).wrapping_mul(9) / 10;
        if !hit
            && (create == Create::Lookup
                || (create == Create::Easy
                    && (pinned >= lru.max_pinned()
                        || pinned >= ninety_percent as usize
                        || (pressure && recyclable < pinned))))
        {
            return Ok(false);
        }
        // Reserve for all outstanding pins so that returning one to the
        // group later cannot fail, including when a lookup pins an LRU entry.
        let additional = lru.pinned + 1;
        let reserve = self
            .entries
            .try_reserve(1)
            .and_then(|()| lru.entries.try_reserve(additional));
        if let Err(error) = reserve {
            return if create == Create::Easy && !hit {
                Ok(false)
            } else {
                Err(error.into())
            };
        }
        let mut buffer = if hit {
            lru.remove(key)
        } else if pinned + recyclable + 1 >= self.group.max || pressure {
            lru.oldest.and_then(|oldest| lru.remove(oldest))
        } else {
            None
        };
        lru.pinned += 1;
        drop(lru);
        if buffer
            .as_ref()
            .is_some_and(|buffer| buffer.len != self.allocation_size)
        {
            buffer = None;
        }
        let buffer = match buffer.map_or_else(|| self.allocate_page(create), Ok) {
            Ok(buffer) => buffer,
            Err(error) => {
                group.lock().expect("shared page cache group").pinned -= 1;
                return if create == Create::Easy && error.code == ResultCode::NOMEM {
                    Ok(false)
                } else {
                    Err(error)
                };
            }
        };
        self.insert_pinned(pgno, buffer, !hit);
        Ok(true)
    }

    fn enforce_max(&mut self, max: usize) {
        while self.len() > max {
            let Some(oldest) = self.group.oldest else {
                break;
            };
            self.remove(oldest);
        }
        if self.entries.is_empty() {
            self.bulk = None;
        }
    }

    fn init_bulk(&mut self) {
        let requested = i64::from(self.global.bulk_pages());
        if requested == 0 || self.group.max < 3 {
            return;
        }
        let count = if requested > 0 {
            requested as usize
        } else {
            ((-requested * 1024) as u64 / self.allocation_size as u64) as usize
        }
        .min(self.group.max);
        if count == 0 {
            return;
        }
        // Bulk is an optimization. Failure falls through to a single-page allocation.
        self.bulk = benign(|| {
            let size = self.allocation_size.checked_mul(count)?;
            let bytes = sqlite3_malloc64(size as u64).ok()??;
            let free = SlotPool::free_slots(count).ok()?;
            Some(Arc::new(SlotPool::new(
                FreeSlots::Bulk { bytes, free },
                self.allocation_size,
            )))
        });
    }

    fn allocate_page(&mut self, create: Create) -> DbResult<PageBuffer> {
        if self.bulk.is_none() && self.entries.is_empty() {
            self.init_bulk();
        }
        if let Some(page) = self
            .bulk
            .as_ref()
            .and_then(|pool| pool.allocate(self.allocation_size))
        {
            return Ok(page);
        }
        if create == Create::Easy {
            benign(|| self.global.allocate(self.allocation_size))
        } else {
            self.global.allocate(self.allocation_size)
        }
    }

    fn remove(&mut self, pgno: Pgno) -> Option<PgHdr1> {
        if self.entries.contains_key(&pgno) {
            self.pin(pgno);
        }
        self.entries.remove(&pgno)
    }
}

impl CacheBackend for PCache1 {
    fn page_count(&self) -> usize {
        self.len()
    }

    fn set_limit(&mut self, max: usize) {
        if self.purgeable {
            let max = max.min(0x7fff0000);
            if self.shared_id.is_some() {
                let group = self.shared_lru();
                let mut lru = group.lock().expect("shared page cache group");
                lru.max = lru.max - self.group.max + max;
                let total = lru.max;
                lru.enforce(total);
            } else {
                self.enforce_max(max);
            }
            self.group.max = max;
        }
    }

    fn shrink(&mut self) {
        if self.purgeable {
            if self.shared_id.is_some() {
                self.shared_lru()
                    .lock()
                    .expect("shared page cache group")
                    .enforce(0);
            } else {
                self.enforce_max(0);
            }
        }
    }

    fn fetch(&mut self, pgno: Pgno, create: Create) -> DbResult<bool> {
        if self.entries.contains_key(&pgno) {
            self.pin(pgno);
            return Ok(true);
        }
        if let Some(id) = self.shared_id {
            return self.fetch_shared(id, pgno, create);
        }
        if create == Create::Lookup {
            return Ok(false);
        }
        let pressure = self.global.under_pressure(self.page_size + self.extra_size);
        let pinned = self.len() - self.group.recyclable;
        let ninety_percent = (self.group.max as u32).wrapping_mul(9) / 10;
        if create == Create::Easy
            && (pinned >= ninety_percent as usize || (pressure && self.group.recyclable < pinned))
        {
            return Ok(false);
        }
        let recycle = self
            .group
            .oldest
            .filter(|_| self.purgeable && (self.len() + 1 >= self.group.max || pressure));
        if self.entries.len() == self.entries.capacity()
            && benign(|| self.entries.try_reserve(1)).is_err()
        {
            return if create == Create::Easy {
                Ok(false)
            } else {
                Err(oom())
            };
        }
        let buffer = if let Some(oldest) = recycle {
            self.remove(oldest).expect("oldest page in cache").buffer
        } else {
            match self.allocate_page(create) {
                Ok(buffer) => buffer,
                Err(error) if create == Create::Easy && error.code == ResultCode::NOMEM => {
                    return Ok(false);
                }
                Err(error) => return Err(error),
            }
        };
        self.insert_pinned(pgno, buffer, true);
        Ok(true)
    }

    fn with_page(&mut self, pgno: Pgno, access: &mut dyn FnMut(&mut [u8], &mut [u8])) {
        let entry = self.entries.get_mut(&pgno).expect("pinned page");
        debug_assert!(entry.lru.is_none());
        entry.buffer.with_bytes(|bytes| {
            let (data, extra) = bytes.split_at_mut(self.page_size);
            access(data, &mut extra[..self.extra_size]);
        });
    }

    fn unpin(&mut self, pgno: Pgno, discard: bool) {
        if let Some(id) = self.shared_id {
            let page = self.entries.remove(&pgno).expect("cache page was pinned");
            let group = self.shared_lru();
            let mut lru = group.lock().expect("shared page cache group");
            lru.pinned -= 1;
            if !discard && lru.entries.len() + lru.pinned < lru.max {
                lru.insert((id, pgno), page.buffer);
            }
            return;
        }
        if discard {
            self.remove(pgno);
            return;
        }
        if !self.purgeable {
            return;
        }
        if self.len() > self.group.max {
            self.remove(pgno);
            return;
        }
        let links = Links {
            older: self.group.newest,
            newer: None,
        };
        assert!(self
            .entries
            .get_mut(&pgno)
            .unwrap()
            .lru
            .replace(links)
            .is_none());
        if let Some(previous) = self.group.newest.replace(pgno) {
            self.entries
                .get_mut(&previous)
                .unwrap()
                .lru
                .as_mut()
                .unwrap()
                .newer = Some(pgno);
        } else {
            self.group.oldest = Some(pgno);
        }
        self.group.recyclable += 1;
    }

    fn reserve_rekey(&mut self) -> DbResult<()> {
        self.entries.try_reserve(1).map_err(|_| oom())
    }

    fn rekey(&mut self, old: Pgno, new: Pgno) {
        let page = self.entries.remove(&old).expect("rekeyed page in cache");
        assert!(page.lru.is_none());
        assert!(self.entries.insert(new, page).is_none());
    }

    fn truncate(&mut self, first: Pgno) {
        if let Some(id) = self.shared_id {
            let group = self.shared_lru();
            let mut lru = group.lock().expect("shared page cache group");
            lru.truncate(id, first);
            let previous = self.entries.len();
            self.entries.retain(|&pgno, _| pgno < first);
            lru.pinned -= previous - self.entries.len();
            return;
        }
        let mut next = self.group.oldest;
        while let Some(pgno) = next {
            next = self.entries[&pgno].lru.unwrap().newer;
            if pgno >= first {
                self.remove(pgno);
            }
        }
        self.entries.retain(|&pgno, _| pgno < first);
    }
}

impl Drop for PCache1 {
    fn drop(&mut self) {
        if let Some(id) = self.shared_id {
            let group = self.shared_lru();
            let mut lru = group.lock().expect("shared page cache group");
            lru.truncate(id, 0);
            lru.pinned -= self.entries.len();
            lru.recyclable.remove(&id);
            lru.max -= self.group.max;
            let total = lru.max;
            lru.enforce(total);
        }
    }
}

impl PCache1 {
    fn pin(&mut self, pgno: Pgno) {
        let Some(links) = self.entries.get_mut(&pgno).expect("cached page").lru.take() else {
            return;
        };
        if let Some(older) = links.older {
            self.entries
                .get_mut(&older)
                .unwrap()
                .lru
                .as_mut()
                .unwrap()
                .newer = links.newer;
        } else {
            self.group.oldest = links.newer;
        }
        if let Some(newer) = links.newer {
            self.entries
                .get_mut(&newer)
                .unwrap()
                .lru
                .as_mut()
                .unwrap()
                .older = links.older;
        } else {
            self.group.newest = links.older;
        }
        self.group.recyclable -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcache::{PCache, PGHDR_DONT_WRITE};

    static LIFECYCLE_TEST: Mutex<()> = Mutex::new(());

    #[test]
    fn configured_slots_round_down_then_fall_back_and_return_to_the_pool() {
        assert!(matches!(
            PCacheGlobal::with_buffer(vec![0; 127], 65, 2),
            Err(error) if error.code == ResultCode::MISUSE
        ));
        let config = PCacheGlobal::with_buffer(vec![0; 128], 65, 2).unwrap();
        let mut first = config.allocate(64).unwrap();
        let mut second = config.allocate(64).unwrap();
        first.with_bytes(|page| page[0] = 47);
        second.with_bytes(|page| page[0] = 89);
        assert!(config.under_pressure(64));
        let fallback = config.allocate(64).unwrap();
        assert!(matches!(fallback.storage, BufferStorage::Heap { .. }));

        drop(first);
        assert!(!config.under_pressure(64));
        let mut reused = config.allocate(64).unwrap();
        reused.with_bytes(|page| assert_eq!(page[0], 47));
        second.with_bytes(|page| assert_eq!(page[0], 89));
    }

    #[test]
    fn configured_slot_access_can_nest_other_slot_access_and_allocation() {
        let config = PCacheGlobal::with_buffer(vec![0; 192], 64, 3).unwrap();
        let mut first = config.allocate(64).unwrap();
        let mut second = config.allocate(64).unwrap();
        first.with_bytes(|first| {
            second.with_bytes(|second| {
                let mut third = config.allocate(64).unwrap();
                assert!(matches!(third.storage, BufferStorage::Slot { .. }));
                third.with_bytes(|third| third[0] = 42);
                first[0] = 10;
                second[0] = 20;
            });
            let mut reused = config.allocate(64).unwrap();
            reused.with_bytes(|bytes| assert_eq!(bytes[0], 42));
        });
        second.with_bytes(|bytes| assert_eq!(bytes[0], 20));
        first.with_bytes(|bytes| assert_eq!(bytes[0], 10));
    }

    #[test]
    fn local_bulk_respects_kibibyte_limit_and_frees_empty_pool_on_shrink() {
        let config = Arc::new(PCacheGlobal::local_bulk(-1));
        let mut cache = PCache1::new(512, 16, true, config).unwrap();
        cache.set_limit(4);
        assert!(cache.fetch(1, Create::Force).unwrap());
        assert!(cache.fetch(2, Create::Force).unwrap());
        assert!(matches!(
            cache.entries[&1].buffer.storage,
            BufferStorage::Slot { .. }
        ));
        assert!(matches!(
            cache.entries[&2].buffer.storage,
            BufferStorage::Heap { .. }
        ));
        cache.unpin(1, false);
        cache.unpin(2, false);
        cache.shrink();
        assert_eq!(cache.len(), 0);
        assert!(cache.bulk.is_none());
    }

    #[test]
    fn startup_buffer_installation_and_heap_fallback_share_generation_lifetime() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        set_default().unwrap();
        let generation = initialize().unwrap();
        buffer_setup(vec![0; 512], 519, 1).unwrap();
        let mut slot = page_malloc(512).unwrap().unwrap();
        assert!(matches!(slot.storage, BufferStorage::Slot { .. }));
        slot.with_bytes(|bytes| bytes[0] = 81);
        let mut fallback = page_malloc(512).unwrap().unwrap();
        assert!(matches!(fallback.storage, BufferStorage::Heap { .. }));
        drop(generation);
        assert_eq!(shutdown().unwrap_err().code, ResultCode::BUSY);
        assert_eq!(
            buffer_setup(vec![], 0, 0).unwrap_err().code,
            ResultCode::MISUSE
        );

        page_free(Some(slot));
        let mut reused = page_malloc(512).unwrap().unwrap();
        reused.with_bytes(|bytes| assert_eq!(bytes[0], 81));
        drop(reused);
        assert_eq!(shutdown().unwrap_err().code, ResultCode::BUSY);
        fallback.with_bytes(|bytes| assert_eq!(bytes.len(), 512));
        drop(fallback);
        shutdown().unwrap();
    }

    #[test]
    fn shutdown_returns_the_startup_buffer_for_reinitialization() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        set_default().unwrap();
        drop(initialize().unwrap());
        let mut bytes = Vec::with_capacity(1024);
        bytes.resize(512, 0);
        let capacity = bytes.capacity();
        buffer_setup(bytes, 512, 1).unwrap();

        let mut raw = default_backend().create(256, 0, true).unwrap();
        assert!(raw.fetch(1, Create::Force).unwrap());
        raw.with_page(1, &mut |data, _| data[7] = 81);
        assert_eq!(shutdown_with_buffer().unwrap_err().code, ResultCode::BUSY);
        drop(raw);

        let mut scratch = page_malloc(512).unwrap().unwrap();
        scratch.with_bytes(|bytes| assert_eq!(bytes[7], 81));
        assert_eq!(shutdown_with_buffer().unwrap_err().code, ResultCode::BUSY);
        drop(scratch);

        let bytes = shutdown_with_buffer().unwrap().unwrap();
        assert_eq!(bytes.len(), 512);
        assert_eq!(bytes.capacity(), capacity);
        assert_eq!(bytes[7], 81);
        assert_eq!(shutdown_with_buffer().unwrap(), None);

        drop(initialize().unwrap());
        buffer_setup(bytes, 512, 1).unwrap();
        let mut scratch = page_malloc(512).unwrap().unwrap();
        scratch.with_bytes(|bytes| assert_eq!(bytes[7], 81));
        drop(scratch);
        shutdown().unwrap();
    }

    #[test]
    fn shutdown_returns_a_startup_buffer_with_no_slots() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        set_default().unwrap();
        drop(initialize().unwrap());
        buffer_setup(vec![12; 512], 512, 0).unwrap();
        let scratch = page_malloc(512).unwrap().unwrap();
        assert!(matches!(scratch.storage, BufferStorage::Heap { .. }));
        drop(scratch);
        assert_eq!(shutdown_with_buffer().unwrap(), Some(vec![12; 512]));
    }

    #[test]
    fn singlethread_caches_recycle_the_oldest_unpinned_slot_across_caches() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        set_default().unwrap();
        malloc_init().unwrap();
        let slot_size = 512 + 16 + header_size();
        let prior = {
            let mut config = SQLITE3_CONFIG.write().unwrap();
            (
                config
                    .page_buffer
                    .replace(vec![0; 2 * slot_size].into_boxed_slice()),
                std::mem::replace(&mut config.page_size, slot_size as i32),
                std::mem::replace(&mut config.page_count, 2),
                std::mem::replace(&mut config.core_mutex, false),
            )
        };
        let generation = initialize().unwrap();
        let memory = generation.builtin_memory.as_ref().unwrap();
        let mut donor = PCache1::new(512, 16, true, memory.clone()).unwrap();
        let mut receiver = PCache1::new(512, 16, true, memory.clone()).unwrap();
        donor.set_limit(20);
        receiver.set_limit(20);
        for pgno in [1, 2] {
            assert!(donor.fetch(pgno, Create::Force).unwrap());
            donor.with_page(pgno, &mut |data, _| data[0] = pgno as u8);
            donor.unpin(pgno, false);
        }
        assert!(receiver.fetch(1, Create::Force).unwrap());
        assert!(matches!(
            receiver.entries[&1].buffer.storage,
            BufferStorage::Slot { lease: Some(_), .. }
        ));
        receiver.with_page(1, &mut |data, _| assert_eq!(data[0], 1));
        assert_eq!(donor.page_count(), 1);
        assert!(!donor.fetch(1, Create::Lookup).unwrap());
        assert!(donor.fetch(2, Create::Lookup).unwrap());
        donor.with_page(2, &mut |data, _| assert_eq!(data[0], 2));
        donor.unpin(2, false);
        receiver.shrink();
        assert_eq!(donor.page_count(), 0);
        assert_eq!(receiver.page_count(), 1); // Pinned pages are never recycled.

        drop((donor, receiver, generation));
        shutdown().unwrap();
        let mut config = SQLITE3_CONFIG.write().unwrap();
        (
            config.page_buffer,
            config.page_size,
            config.page_count,
            config.core_mutex,
        ) = prior;
    }

    #[test]
    fn core_configured_buffer_with_zero_slots_is_disabled_at_startup() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        set_default().unwrap();
        // Isolate page-cache startup from the allocator's config normalization.
        malloc_init().unwrap();
        for size in [0, 512] {
            let prior = {
                let mut config = SQLITE3_CONFIG.write().unwrap();
                (
                    config.page_buffer.replace(vec![12; 512].into_boxed_slice()),
                    std::mem::replace(&mut config.page_size, size),
                    std::mem::replace(&mut config.page_count, 0),
                )
            };
            let cache = initialize().unwrap();
            let memory = cache.builtin_memory.as_ref().unwrap();
            assert!(!memory.under_pressure(512));
            let mut pager_cache = PCache1::new(512, 16, true, memory.clone()).unwrap();
            pager_cache.set_limit(4);
            assert!(pager_cache.fetch(1, Create::Force).unwrap());
            assert!(matches!(
                pager_cache.entries[&1].buffer.storage,
                BufferStorage::Heap { .. }
            ));
            let scratch = page_malloc(512).unwrap().unwrap();
            assert!(matches!(scratch.storage, BufferStorage::Heap { .. }));
            drop(pager_cache);
            drop(scratch);
            drop(cache);
            shutdown().unwrap();
            let mut config = SQLITE3_CONFIG.write().unwrap();
            assert_eq!(
                config.page_buffer.take().as_deref(),
                Some([12; 512].as_slice())
            );
            (config.page_buffer, config.page_size, config.page_count) = prior;
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Init,
        Create(usize, usize, bool),
        Limit(usize),
        Fetch(Pgno, Create),
        Unpin(Pgno, bool),
        Rekey(Pgno, Pgno),
        Truncate(Pgno),
        Count,
        Shrink,
        Destroy,
        Shutdown,
    }

    type Events = Arc<Mutex<Vec<Event>>>;

    struct ApplicationFactory {
        events: Events,
        delegate: Option<Arc<dyn CacheBackendFactory>>,
    }

    impl CacheBackendFactory for ApplicationFactory {
        fn initialize(&self) -> DbResult<()> {
            assert!(configured_backend().is_some());
            self.events.lock().unwrap().push(Event::Init);
            if let Some(delegate) = &self.delegate {
                delegate.initialize()?;
            }
            Ok(())
        }

        fn shutdown(&self) {
            assert!(configured_backend().is_some());
            if let Some(delegate) = &self.delegate {
                delegate.shutdown();
            }
            self.events.lock().unwrap().push(Event::Shutdown);
        }

        fn create(
            &self,
            page_size: usize,
            extra_size: usize,
            purgeable: bool,
        ) -> DbResult<Box<dyn CacheBackend>> {
            self.events
                .lock()
                .unwrap()
                .push(Event::Create(page_size, extra_size, purgeable));
            let cache = match &self.delegate {
                Some(delegate) => delegate.create(page_size, extra_size, purgeable)?,
                None => Box::new(PCache1::new(
                    page_size,
                    extra_size,
                    purgeable,
                    Arc::new(PCacheGlobal::local_bulk(0)),
                )?),
            };
            Ok(Box::new(ApplicationCache(cache, Arc::clone(&self.events))))
        }
    }

    struct ApplicationCache(Box<dyn CacheBackend>, Events);

    impl CacheBackend for ApplicationCache {
        fn set_limit(&mut self, pages: usize) {
            self.1.lock().unwrap().push(Event::Limit(pages));
            self.0.set_limit(pages);
        }

        fn page_count(&self) -> usize {
            self.1.lock().unwrap().push(Event::Count);
            self.0.page_count()
        }

        fn fetch(&mut self, pgno: Pgno, create: Create) -> DbResult<bool> {
            self.1.lock().unwrap().push(Event::Fetch(pgno, create));
            self.0.fetch(pgno, create)
        }

        fn with_page(&mut self, pgno: Pgno, access: &mut dyn FnMut(&mut [u8], &mut [u8])) {
            self.0.with_page(pgno, access);
        }

        fn unpin(&mut self, pgno: Pgno, discard: bool) {
            self.1.lock().unwrap().push(Event::Unpin(pgno, discard));
            self.0.unpin(pgno, discard);
        }

        fn reserve_rekey(&mut self) -> DbResult<()> {
            self.0.reserve_rekey()
        }

        fn rekey(&mut self, old: Pgno, new: Pgno) {
            self.1.lock().unwrap().push(Event::Rekey(old, new));
            self.0.rekey(old, new)
        }

        fn truncate(&mut self, first: Pgno) {
            self.1.lock().unwrap().push(Event::Truncate(first));
            self.0.truncate(first);
        }

        fn shrink(&mut self) {
            self.1.lock().unwrap().push(Event::Shrink);
            self.0.shrink();
        }
    }

    impl Drop for ApplicationCache {
        fn drop(&mut self) {
            self.1.lock().unwrap().push(Event::Destroy);
        }
    }

    #[test]
    fn registered_backend_receives_cache_operations_and_balanced_lifecycle() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        let events = Arc::new(Mutex::new(Vec::new()));
        register_backend(Some(Arc::new(ApplicationFactory {
            events: Arc::clone(&events),
            delegate: None,
        })))
        .unwrap();
        drop(initialize().unwrap());
        buffer_setup(vec![53; 512], 512, 1).unwrap();
        let scratch = page_malloc(512).unwrap().unwrap();
        assert!(matches!(scratch.storage, BufferStorage::Heap { .. }));
        drop(scratch);

        let cache = PCache::new(512, 16, true).unwrap();
        assert_eq!(set_default().unwrap_err().code, ResultCode::MISUSE);
        let first = cache.fetch(2, true).unwrap().unwrap();
        assert!(first.is_new);
        first.pin.update_flags(PGHDR_DONT_WRITE, 0).unwrap();
        first.pin.with_bytes_mut(|data, extra| {
            data[7] = 80;
            extra[9] = 71;
        });
        drop(first);
        cache.clean_page(2);
        let hit = cache.fetch(2, false).unwrap().unwrap();
        assert!(!hit.is_new);
        assert_ne!(hit.pin.header().flags & PGHDR_DONT_WRITE, 0);
        hit.pin.with_bytes(|data, extra| {
            assert_eq!(data[7], 80);
            assert_eq!(extra[9], 71);
        });
        hit.pin.rekey(7).unwrap();
        cache.truncate(7).unwrap();
        assert_eq!(cache.page_count(), 1);
        cache.shrink();
        drop(cache);
        assert_eq!(shutdown().unwrap_err().code, ResultCode::BUSY);
        hit.pin.discard().unwrap();
        assert_eq!(shutdown_with_buffer().unwrap(), Some(vec![53; 512]));
        assert!(configured_backend().is_some());
        set_default().unwrap();
        assert!(configured_backend().is_none());
        assert_eq!(
            *events.lock().unwrap(),
            [
                Event::Init,
                Event::Create(512, 16 + crate::pcache::header_size(), true),
                Event::Limit(100),
                Event::Fetch(2, Create::Force),
                Event::Unpin(2, false),
                Event::Fetch(2, Create::Lookup),
                Event::Fetch(7, Create::Lookup),
                Event::Rekey(2, 7),
                Event::Truncate(8),
                Event::Count,
                Event::Shrink,
                Event::Unpin(7, true),
                Event::Destroy,
                Event::Shutdown,
            ]
        );
    }

    #[test]
    fn retrieved_builtin_supports_delegation_and_raw_page_operations() {
        let _serialized = LIFECYCLE_TEST.lock().unwrap();
        set_default().unwrap();
        let builtin = crate::pcache::default_backend();
        let events = Arc::new(Mutex::new(Vec::new()));
        register_backend(Some(Arc::new(ApplicationFactory {
            events: Arc::clone(&events),
            delegate: Some(Arc::clone(&builtin)),
        })))
        .unwrap();
        drop(initialize().unwrap());
        let slot_size = 512 + 16 + crate::pcache::header_size() + header_size();
        buffer_setup(vec![0; slot_size], slot_size, 1).unwrap();

        let cache = PCache::new(512, 16, true).unwrap();
        let page = cache.fetch(2, true).unwrap().unwrap().pin;
        page.with_bytes_mut(|data, _| data[0] = 42);
        drop(page);
        let scratch = page_malloc(512).unwrap().unwrap();
        assert!(matches!(scratch.storage, BufferStorage::Heap { .. }));
        drop(scratch);
        drop(cache);

        let mut raw = builtin.create(512, 16, true).unwrap();
        assert!(!raw.fetch(2, Create::Lookup).unwrap());
        assert!(!raw.fetch(2, Create::Easy).unwrap());
        assert!(raw.fetch(2, Create::Force).unwrap());
        raw.with_page(2, &mut |data, extra| {
            assert_eq!(data.len(), 512);
            assert_eq!(data[0], 42);
            assert_eq!(extra.len(), 16);
            assert_eq!(extra[..size_of::<usize>()], [0; size_of::<usize>()]);
        });
        raw.unpin(2, true);
        assert_eq!(raw.page_count(), 0);
        drop(raw);
        shutdown().unwrap();
        assert!(matches!(
            builtin.create(512, 16, true),
            Err(error) if error.code == ResultCode::MISUSE
        ));
        set_default().unwrap();
        assert_eq!(
            *events.lock().unwrap(),
            [
                Event::Init,
                Event::Create(512, 16 + crate::pcache::header_size(), true),
                Event::Limit(100),
                Event::Fetch(2, Create::Force),
                Event::Unpin(2, false),
                Event::Destroy,
                Event::Shutdown,
            ]
        );
    }
}
