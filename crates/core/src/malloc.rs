//! Heap accounting, connection lookaside and sticky allocation errors.

use crate::fault::{self, with_benign_malloc, BenignMallocHook};
use crate::global::{is_space, SQLITE3_CONFIG};
use crate::mem1::NativeHeap;
use crate::mutex::{self, MutexHandle, SQLITE_MUTEX_STATIC_MAIN, SQLITE_MUTEX_STATIC_MEM};
use crate::printf::{sqlite3_log, PrintfArg, PrintfContext};
use crate::sqliteint::{
    round_down_8, Allocator, DbError, DbResult, InterruptFlag, Lookaside, LookasideSlot, Parse,
    ResultCode, LOOKASIDE_SMALL,
};
use crate::sqlitelimit::{SQLITE_MAX_ALLOCATION_SIZE, SQLITE_MAX_MEMORY};
use crate::status::{
    self, LookasideEvent, StatusCounters, SQLITE_STATUS_MALLOC_COUNT, SQLITE_STATUS_MALLOC_SIZE,
    SQLITE_STATUS_MEMORY_USED,
};
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, LazyLock, Mutex, RwLock};

fn no_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn valid_request(bytes: u64) -> DbResult<usize> {
    if bytes == 0 || bytes > SQLITE_MAX_ALLOCATION_SIZE as u64 {
        return Err(no_memory());
    }
    Ok(bytes as usize)
}

/// Implementations return initialized storage and preserve it unchanged on a resize failure.
/// Allocation and resize requests of size zero must fail with NOMEM.
pub trait HeapBackend: Send + Sync {
    fn init(&self) -> DbResult<()>;
    fn end(&self);
    fn roundup(&self, bytes: usize) -> usize;
    fn allocate(&self, bytes: usize) -> DbResult<Vec<u8>>;
    fn resize(&self, data: &mut Vec<u8>, bytes: usize) -> DbResult<()>;
    fn free(&self, data: Vec<u8>);
}

#[derive(Clone, Default)]
enum HeapMethods {
    #[default]
    Native,
    Custom(Arc<dyn HeapBackend>),
}

impl HeapMethods {
    fn backend(&self) -> &dyn HeapBackend {
        match self {
            Self::Native => &NativeHeap,
            Self::Custom(backend) => &**backend,
        }
    }
}

struct Mem0Global {
    alarm_threshold: i64,
    hard_limit: i64,
    mutex: Option<MutexHandle>,
}

struct HeapInner {
    mem: Mutex<Mem0Global>,
    nearly_full: AtomicBool,
    status: StatusCounters,
    methods: RwLock<HeapMethods>,
    memory_status: Option<bool>,
    allocation_fault: RwLock<Option<AllocationFault>>,
}

pub type AllocationFault = Arc<dyn Fn(usize) -> bool + Send + Sync>;

#[derive(Clone)]
pub struct Heap(Arc<HeapInner>);

impl Heap {
    /// An independent heap is useful for a host supplying its own memory budget.
    pub fn new(memory_status: bool) -> Self {
        Self::create(Some(memory_status), HeapMethods::Native)
    }

    pub fn with_backend(memory_status: bool, backend: Arc<dyn HeapBackend>) -> Self {
        Self::create(Some(memory_status), HeapMethods::Custom(backend))
    }

    fn create(memory_status: Option<bool>, methods: HeapMethods) -> Self {
        Self(Arc::new(HeapInner {
            mem: Mutex::new(Mem0Global {
                alarm_threshold: SQLITE_MAX_MEMORY,
                hard_limit: SQLITE_MAX_MEMORY,
                mutex: None,
            }),
            nearly_full: AtomicBool::new(false),
            status: StatusCounters::default(),
            methods: RwLock::new(methods),
            memory_status,
            allocation_fault: RwLock::new(None),
        }))
    }

    /// Inject failures for requests that need the heap, independently of sqlite3FaultSim.
    pub fn set_allocation_fault(&self, hook: Option<AllocationFault>) -> Option<AllocationFault> {
        std::mem::replace(
            &mut *self
                .0
                .allocation_fault
                .write()
                .expect("allocation fault lock"),
            hook,
        )
    }

    fn allocation_fault(&self, bytes: usize) -> DbResult<()> {
        let hook = self
            .0
            .allocation_fault
            .read()
            .expect("allocation fault lock")
            .clone();
        if hook.is_some_and(|hook| hook(bytes)) {
            return Err(no_memory());
        }
        Ok(())
    }

    fn methods(&self) -> HeapMethods {
        self.0.methods.read().expect("heap method lock").clone()
    }

    fn set_methods(&self, methods: HeapMethods) {
        let old = std::mem::replace(
            &mut *self.0.methods.write().expect("heap method lock"),
            methods,
        );
        drop(old);
    }

    pub fn init(&self) -> DbResult<()> {
        if let Err(error) = self.methods().backend().init() {
            self.reset_limits();
            return Err(error);
        }
        Ok(())
    }

    pub fn end(&self) {
        self.methods().backend().end();
        self.reset_limits();
    }

    fn reset_limits(&self) {
        *self.0.mem.lock().expect("heap configuration lock") = Mem0Global {
            alarm_threshold: 0,
            hard_limit: 0,
            mutex: None,
        };
        self.0.nearly_full.store(false, Ordering::Relaxed);
    }

    pub fn status(&self) -> &StatusCounters {
        &self.0.status
    }

    pub fn malloc_mutex(&self) -> Option<MutexHandle> {
        self.0
            .mem
            .lock()
            .expect("heap configuration lock")
            .mutex
            .clone()
    }

    pub fn heap_nearly_full(&self) -> bool {
        self.0.nearly_full.load(Ordering::Relaxed)
    }

    fn memory_status(&self) -> bool {
        self.0.memory_status.unwrap_or_else(|| {
            SQLITE3_CONFIG
                .read()
                .expect("SQLite configuration lock")
                .memory_status
        })
    }

    pub fn soft_heap_limit(&self, requested: i64) -> i64 {
        let mutex = self.malloc_mutex();
        let guard = mutex.as_ref().map(MutexHandle::lock);
        let mut mem = self.0.mem.lock().expect("heap configuration lock");
        let prior = mem.alarm_threshold;
        if requested < 0 {
            return prior;
        }
        let limit = if mem.hard_limit > 0 && (requested == 0 || requested > mem.hard_limit) {
            mem.hard_limit
        } else {
            requested
        };
        mem.alarm_threshold = limit;
        self.0.nearly_full.store(
            limit > 0 && self.status().value(SQLITE_STATUS_MEMORY_USED) >= limit,
            Ordering::Relaxed,
        );
        drop(mem);
        drop(guard);
        let excess = self.status().value(SQLITE_STATUS_MEMORY_USED) - limit;
        if excess > 0 {
            sqlite3_release_memory((excess & 0x7fff_ffff) as i32);
        }
        prior
    }

    pub fn hard_heap_limit(&self, requested: i64) -> i64 {
        let mutex = self.malloc_mutex();
        let _guard = mutex.as_ref().map(MutexHandle::lock);
        let mut mem = self.0.mem.lock().expect("heap configuration lock");
        let prior = mem.hard_limit;
        if requested >= 0 {
            mem.hard_limit = requested;
            if requested < mem.alarm_threshold || mem.alarm_threshold == 0 {
                mem.alarm_threshold = requested;
            }
        }
        prior
    }

    pub fn roundup(&self, bytes: usize) -> usize {
        self.methods().backend().roundup(bytes)
    }

    fn checked_roundup(methods: &HeapMethods, bytes: usize) -> DbResult<usize> {
        match methods.backend().roundup(bytes) {
            0 => Ok(0),
            size if (bytes..=i32::MAX as usize).contains(&size) => Ok(size),
            _ => Err(DbError::new(
                ResultCode::MISUSE,
                "invalid allocator roundup",
            )),
        }
    }

    fn update<T>(
        &self,
        with: impl FnOnce(&Mem0Global, &mut status::StatValues) -> DbResult<T>,
    ) -> DbResult<T> {
        let mutex = self.malloc_mutex();
        let _guard = mutex.as_ref().map(MutexHandle::lock);
        let mem = self.0.mem.lock().expect("heap configuration lock");
        self.status().with_allocator(|stats| with(&mem, stats))
    }

    pub fn allocate(&self, bytes: usize) -> DbResult<Allocation> {
        let bytes = valid_request(bytes as u64)?;
        let tracked = self.memory_status();
        self.allocation_fault(bytes)?;
        let methods = self.methods();
        let backend = methods.backend();
        let mut failed = None;
        let mut allocate = |size| {
            let data = backend.allocate(size).map_err(|_| {
                failed = Some(size);
                no_memory()
            })?;
            if size == 0 || data.len() < size {
                backend.free(data);
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    if size == 0 {
                        "allocator accepted a zero-size allocation"
                    } else {
                        "allocator returned a short buffer"
                    },
                ));
            }
            Ok(data)
        };
        let result = if tracked {
            self.update(|mem, stats| {
                let size = Self::checked_roundup(&methods, bytes)?;
                stats.highwater(SQLITE_STATUS_MALLOC_SIZE, bytes as i64);
                let used = stats.value(SQLITE_STATUS_MEMORY_USED);
                if mem.alarm_threshold > 0 {
                    let nearly_full = used >= mem.alarm_threshold - size as i64;
                    self.0.nearly_full.store(nearly_full, Ordering::Relaxed);
                    if nearly_full {
                        sqlite3_release_memory(size as i32);
                        if mem.hard_limit > 0 && used >= mem.hard_limit - size as i64 {
                            return Err(no_memory());
                        }
                    }
                }
                let data = allocate(size)?;
                stats.up(SQLITE_STATUS_MEMORY_USED, data.len() as i64);
                stats.up(SQLITE_STATUS_MALLOC_COUNT, 1);
                Ok(data)
            })
        } else {
            allocate(bytes)
        };
        if let (HeapMethods::Native, Some(size)) = (&methods, failed) {
            self.log_failure(
                b"failed to allocate %u bytes of memory",
                &[PrintfArg::Unsigned(size as u64)],
            );
        }
        let data = result?;
        Ok(Allocation {
            owner: Some(AllocationOwner::Heap(HeapCharge {
                heap: self.clone(),
                methods,
                size: data.len(),
                tracked,
            })),
            bytes: AllocationBytes::Owned(data),
        })
    }

    pub fn allocate_zeroed(&self, bytes: usize) -> DbResult<Allocation> {
        let mut allocation = self.allocate(bytes)?;
        allocation.bytes[..bytes].fill(0);
        Ok(allocation)
    }

    pub(crate) fn reallocate(&self, allocation: &mut Allocation, bytes: usize) -> DbResult<()> {
        if allocation.owner.is_none() {
            if bytes != 0 {
                *allocation = self.allocate(bytes)?;
            }
            return Ok(());
        }
        if !matches!(allocation.owner, Some(AllocationOwner::Heap(_))) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "lookaside allocation is not a heap allocation",
            ));
        }
        if bytes == 0 {
            *allocation = Allocation::empty();
            return Ok(());
        }
        let bytes = valid_request(bytes as u64)?;
        let Some(AllocationOwner::Heap(charge)) = &mut allocation.owner else {
            unreachable!()
        };
        let heap = &charge.heap;
        let rounded = Self::checked_roundup(&charge.methods, bytes)?;
        let old = charge.size;
        if rounded == old {
            return Ok(());
        }
        heap.allocation_fault(bytes)?;
        let AllocationBytes::Owned(data) = &mut allocation.bytes else {
            unreachable!("heap storage is owned")
        };
        let mut failed = false;
        let mut resize = || {
            charge
                .methods
                .backend()
                .resize(data, rounded)
                .map_err(|_| {
                    failed = true;
                    no_memory()
                })?;
            assert_ne!(rounded, 0, "allocator accepted a zero-size resize");
            assert!(data.len() >= rounded, "allocator returned a short buffer");
            Ok(data.len())
        };
        let result = if charge.tracked {
            heap.update(|mem, stats| {
                stats.highwater(SQLITE_STATUS_MALLOC_SIZE, bytes as i64);
                let delta = rounded as i64 - old as i64;
                let used = stats.value(SQLITE_STATUS_MEMORY_USED);
                if delta > 0 && used >= mem.alarm_threshold - delta {
                    if mem.alarm_threshold > 0 {
                        sqlite3_release_memory(delta as i32);
                    }
                    if mem.hard_limit > 0 && used >= mem.hard_limit - delta {
                        return Err(no_memory());
                    }
                }
                let size = resize()?;
                stats.up(SQLITE_STATUS_MEMORY_USED, size as i64 - old as i64);
                Ok(size)
            })
        } else {
            resize()
        };
        if failed && matches!(charge.methods, HeapMethods::Native) {
            heap.log_failure(
                b"failed memory resize %u to %u bytes",
                &[
                    PrintfArg::Unsigned(old as u64),
                    PrintfArg::Unsigned(rounded as u64),
                ],
            );
        }
        charge.size = result?;
        Ok(())
    }

    fn log_failure(&self, format: &[u8], args: &[PrintfArg<'_>]) {
        if self.0.memory_status.is_none() {
            sqlite3_log(
                ResultCode::NOMEM,
                format,
                args,
                &mut PrintfContext::default(),
            )
            .expect("allocation diagnostics fit in the stack log buffer");
        }
    }

    fn fault_sim(&self, id: i32) -> ResultCode {
        if self.0.memory_status.is_some() {
            return ResultCode::OK;
        }
        let hook = SQLITE3_CONFIG
            .read()
            .expect("SQLite configuration lock")
            .fault_hook
            .clone();
        hook.map_or(ResultCode::OK, |hook| hook(id))
    }
}

struct HeapCharge {
    heap: Heap,
    methods: HeapMethods,
    size: usize,
    tracked: bool,
}

impl HeapCharge {
    fn release(self, bytes: Vec<u8>) {
        let release = || self.methods.backend().free(bytes);
        if self.tracked {
            let mutex = self.heap.malloc_mutex();
            let _guard = mutex.as_ref().map(MutexHandle::lock);
            self.heap.status().with_allocator(|stats| {
                stats.down(SQLITE_STATUS_MEMORY_USED, self.size as i64);
                stats.down(SQLITE_STATUS_MALLOC_COUNT, 1);
                release();
            });
        } else {
            release();
        }
    }
}

enum AllocationOwner {
    Heap(HeapCharge),
    Slot {
        pool: Arc<Mutex<LookasidePool>>,
        index: usize,
    },
}

/// An exclusive lease of caller-owned lookaside bytes. The buffer must remain
/// valid until the lease drops, even if an allocation outlives the connection.
pub trait LookasideBuffer: AsRef<[u8]> + AsMut<[u8]> + Send + Sync {}
impl<T: AsRef<[u8]> + AsMut<[u8]> + Send + Sync> LookasideBuffer for T {}

/// Lends disjoint slots in order without transferring ownership of the backing
/// memory. A foreign-memory adapter implements the lease outside core.
pub trait LookasideBacking {
    fn available(&self) -> usize;
    fn take_slot(&mut self, size: usize) -> DbResult<Box<dyn LookasideBuffer>>;
}

/// Reusable native backing for a single lookaside pool. Native leases stage
/// disjoint ranges and write them back on drop: safe Rust cannot rejoin split
/// mutable slices when the next configuration uses different slot sizes.
pub struct LookasideSlice(Arc<Mutex<LookasideSliceState>>);

struct LookasideSliceState {
    bytes: &'static mut [u8],
    next: usize,
    leases: usize,
}

impl LookasideSlice {
    pub fn new(bytes: &'static mut [u8]) -> Self {
        Self(Arc::new(Mutex::new(LookasideSliceState {
            bytes,
            next: 0,
            leases: 0,
        })))
    }
}

struct LookasideSliceLease {
    owner: Arc<Mutex<LookasideSliceState>>,
    offset: usize,
    bytes: Vec<u8>,
}

impl AsRef<[u8]> for LookasideSliceLease {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsMut<[u8]> for LookasideSliceLease {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}

impl Drop for LookasideSliceLease {
    fn drop(&mut self) {
        let mut owner = self.owner.lock().expect("lookaside slice lock");
        owner.bytes[self.offset..self.offset + self.bytes.len()].copy_from_slice(&self.bytes);
        owner.leases -= 1;
        if owner.leases == 0 {
            owner.next = 0;
        }
    }
}

impl LookasideBacking for LookasideSlice {
    fn available(&self) -> usize {
        let state = self.0.lock().expect("lookaside slice lock");
        state.bytes.len() - state.next
    }

    fn take_slot(&mut self, size: usize) -> DbResult<Box<dyn LookasideBuffer>> {
        let mut state = self.0.lock().expect("lookaside slice lock");
        let offset = state.next;
        if size > state.bytes.len() - offset {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "short lookaside backing buffer",
            ));
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(size)?;
        bytes.extend_from_slice(&state.bytes[offset..offset + size]);
        state.next += size;
        state.leases += 1;
        Ok(Box::new(LookasideSliceLease {
            owner: Arc::clone(&self.0),
            offset,
            bytes,
        }))
    }
}

enum AllocationBytes {
    Owned(Vec<u8>),
    Caller(Box<dyn LookasideBuffer>),
}

impl Deref for AllocationBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Caller(bytes) => (**bytes).as_ref(),
        }
    }
}

impl DerefMut for AllocationBytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Caller(bytes) => (**bytes).as_mut(),
        }
    }
}

/// A uniquely owned allocation. Dropping it frees the heap block or returns the slot.
pub struct Allocation {
    bytes: AllocationBytes,
    owner: Option<AllocationOwner>,
}

impl Allocation {
    const fn empty() -> Self {
        Self {
            bytes: AllocationBytes::Owned(Vec::new()),
            owner: None,
        }
    }

    pub fn size(&self) -> usize {
        self.bytes.len()
    }

    pub(crate) fn is_lookaside(&self) -> bool {
        matches!(self.owner, Some(AllocationOwner::Slot { .. }))
    }
}

impl std::fmt::Debug for Allocation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Allocation")
            .field("size", &self.size())
            .finish()
    }
}

impl AsRef<[u8]> for Allocation {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsMut<[u8]> for Allocation {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}

impl Drop for Allocation {
    fn drop(&mut self) {
        match self.owner.take() {
            Some(AllocationOwner::Heap(charge)) => {
                let AllocationBytes::Owned(bytes) = &mut self.bytes else {
                    unreachable!("heap storage is owned")
                };
                charge.release(std::mem::take(bytes));
            }
            Some(AllocationOwner::Slot { pool, index }) => {
                pool.lock().expect("lookaside lock").put(
                    index,
                    std::mem::replace(&mut self.bytes, AllocationBytes::Owned(Vec::new())),
                );
            }
            None => {}
        }
    }
}

static HEAP: LazyLock<Heap> = LazyLock::new(|| Heap::create(None, HeapMethods::Native));
static INIT: Mutex<()> = Mutex::new(());
#[cfg(test)]
pub(crate) static GLOBAL_HEAP_TEST: Mutex<()> = Mutex::new(());

pub fn global_heap() -> &'static Heap {
    &HEAP
}

/// Return the configured allocator or the native default without initializing it.
pub fn configured_heap_backend() -> Arc<dyn HeapBackend> {
    static NATIVE: LazyLock<Arc<dyn HeapBackend>> = LazyLock::new(|| Arc::new(NativeHeap));

    match global_heap().methods() {
        HeapMethods::Native => Arc::clone(&NATIVE),
        HeapMethods::Custom(backend) => backend,
    }
}

pub fn configure_heap_backend(backend: Option<Arc<dyn HeapBackend>>) -> DbResult<()> {
    let _init = INIT.lock().expect("allocator initialization lock");
    let config = SQLITE3_CONFIG.read().expect("SQLite configuration lock");
    if config.allocator_initialized || config.initialized || config.init_in_progress {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "allocator already initialized",
        ));
    }
    drop(config);
    global_heap().set_methods(backend.map_or(HeapMethods::Native, HeapMethods::Custom));
    Ok(())
}

pub fn malloc_init() -> DbResult<()> {
    if SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .allocator_initialized
    {
        return Ok(());
    }
    if !SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .mutex_initialized
    {
        mutex::mutex_init()?;
    }
    let main = mutex::mutex_alloc(SQLITE_MUTEX_STATIC_MAIN)?;
    let _guard = main.as_ref().map(MutexHandle::lock);
    malloc_init_with_main_held()
}

/// Initialize the allocator when the host has already initialized mutexes
/// and holds SQLITE_MUTEX_STATIC_MAIN (if core mutexes are enabled).
pub fn malloc_init_with_main_held() -> DbResult<()> {
    let _init = INIT.lock().expect("allocator initialization lock");
    if SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .allocator_initialized
    {
        return Ok(());
    }
    let mutex = mutex::mutex_alloc(SQLITE_MUTEX_STATIC_MEM)?;
    let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
    if (config.page_buffer.is_none() && config.external_page_buffer.is_none())
        || config.page_size < 512
        || config.page_count <= 0
    {
        config.page_buffer = None;
        config.page_size = 0;
    }
    drop(config);
    global_heap()
        .0
        .mem
        .lock()
        .expect("heap configuration lock")
        .mutex = mutex;
    global_heap().init()?;
    SQLITE3_CONFIG
        .write()
        .expect("SQLite configuration lock")
        .allocator_initialized = true;
    Ok(())
}

pub fn malloc_end() {
    let _init = INIT.lock().expect("allocator initialization lock");
    global_heap().end();
    SQLITE3_CONFIG
        .write()
        .expect("SQLite configuration lock")
        .allocator_initialized = false;
}

pub fn malloc_mutex() -> Option<MutexHandle> {
    global_heap().malloc_mutex()
}

pub fn heap_nearly_full() -> bool {
    global_heap().heap_nearly_full()
}

pub fn sqlite3_release_memory(_bytes: i32) -> i32 {
    // The active profile does not enable SQLITE_ENABLE_MEMORY_MANAGEMENT.
    0
}

pub type MemoryAlarm<'a> = &'a mut dyn FnMut(i64, i32);

pub fn sqlite3_memory_alarm(_callback: Option<MemoryAlarm<'_>>, _threshold: i64) -> ResultCode {
    ResultCode::OK
}

pub fn sqlite3_soft_heap_limit64(bytes: i64) -> i64 {
    if malloc_init().is_err() {
        -1
    } else {
        global_heap().soft_heap_limit(bytes)
    }
}

pub fn sqlite3_soft_heap_limit(bytes: i32) {
    sqlite3_soft_heap_limit64(i64::from(bytes.max(0)));
}

pub fn sqlite3_hard_heap_limit64(bytes: i64) -> i64 {
    if malloc_init().is_err() {
        -1
    } else {
        global_heap().hard_heap_limit(bytes)
    }
}

pub fn sqlite3_memory_used() -> i64 {
    status::sqlite3_status64(SQLITE_STATUS_MEMORY_USED, false)
        .expect("valid memory status ID")
        .0
}

pub fn sqlite3_memory_highwater(reset: bool) -> i64 {
    status::sqlite3_status64(SQLITE_STATUS_MEMORY_USED, reset)
        .expect("valid memory status ID")
        .1
}

pub fn sqlite3_malloc(bytes: i32) -> DbResult<Option<Allocation>> {
    sqlite3_malloc64(bytes.max(0) as u64)
}

pub fn sqlite3_malloc64(bytes: u64) -> DbResult<Option<Allocation>> {
    malloc_init()?;
    if bytes == 0 {
        return Ok(None);
    }
    global_heap().allocate(valid_request(bytes)?).map(Some)
}

pub fn sqlite3_msize(allocation: Option<&Allocation>) -> usize {
    allocation.map_or(0, Allocation::size)
}

pub fn sqlite3_free(allocation: Option<Allocation>) {
    drop(allocation);
}

pub fn sqlite3_realloc(allocation: &mut Option<Allocation>, bytes: i32) -> DbResult<()> {
    sqlite3_realloc64(allocation, bytes.max(0) as u64)
}

pub fn sqlite3_realloc64(allocation: &mut Option<Allocation>, bytes: u64) -> DbResult<()> {
    malloc_init()?;
    if bytes == 0 {
        *allocation = None;
    } else {
        let bytes = valid_request(bytes)?;
        if let Some(allocation) = allocation {
            global_heap().reallocate(allocation, bytes)?;
        } else {
            *allocation = Some(global_heap().allocate(bytes)?);
        }
    }
    Ok(())
}

pub struct AllocationMeasure<'a> {
    heap: &'a Heap,
    bytes: i32,
}

impl<'a> AllocationMeasure<'a> {
    pub const fn new(heap: &'a Heap) -> Self {
        Self { heap, bytes: 0 }
    }

    pub fn add(&mut self, allocation: &Allocation) {
        self.add_bytes(allocation.size() as i32);
    }

    pub fn add_bytes(&mut self, bytes: i32) {
        self.bytes = self.bytes.wrapping_add(bytes);
    }

    pub fn add_hash_entries(&mut self, count: u32, entry_size: usize) {
        self.add_bytes((self.heap.roundup(entry_size) as i32).wrapping_mul(count as i32));
    }

    pub const fn bytes(&self) -> i32 {
        self.bytes
    }
}

#[derive(Default)]
struct LookasidePool {
    lists: Lookaside,
    slots: Vec<Option<AllocationBytes>>,
    backing: Option<Allocation>,
}

impl LookasidePool {
    fn disabled() -> Self {
        let mut pool = Self::default();
        pool.lists.disable();
        pool
    }

    fn configure(
        heap: &Heap,
        slot_size: u16,
        count: u32,
        mut caller: Option<&mut dyn LookasideBacking>,
    ) -> DbResult<Self> {
        let size = round_down_8(usize::from(slot_size));
        if size <= std::mem::size_of::<usize>() || count == 0 {
            return Ok(Self::disabled());
        }
        let count = (count as usize).min(0x7fff_0000 / size);
        let requested = count * size;
        let backing = if let Some(caller) = &caller {
            if caller.available() < requested {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "short lookaside backing buffer",
                ));
            }
            None
        } else {
            Some(with_benign_malloc(|| heap.allocate(requested))?)
        };
        let total = backing.as_ref().map_or(requested, Allocation::size);
        let (big, small) = if size >= 2 * LOOKASIDE_SMALL {
            let ratio = if size >= 3 * LOOKASIDE_SMALL { 3 } else { 1 };
            let big = total / (size + ratio * LOOKASIDE_SMALL);
            (big, (total - big * size) / LOOKASIDE_SMALL)
        } else {
            (total / size, 0)
        };
        let mut pool = Self {
            lists: Lookaside::new(size as u16),
            slots: Vec::new(),
            backing: None,
        };
        pool.lists.small_pool_start = big * size;
        pool.slots.try_reserve_exact(big + small)?;
        pool.lists.slots.try_reserve_exact(big + small)?;
        for (count, size, offset, head) in [
            (big, size, 0, &mut pool.lists.unused),
            (
                small,
                LOOKASIDE_SMALL,
                pool.lists.small_pool_start,
                &mut pool.lists.small_unused,
            ),
        ] {
            for i in 0..count {
                let offset = offset + i * size;
                let index = pool.lists.slots.len();
                let bytes = if let Some(caller) = caller.as_deref_mut() {
                    let slot = caller.take_slot(size)?;
                    if (*slot).as_ref().len() != size {
                        return Err(DbError::new(
                            ResultCode::MISUSE,
                            "invalid lookaside slot size",
                        ));
                    }
                    AllocationBytes::Caller(slot)
                } else {
                    // Checked-out allocations own their bytes independently of the pool lock.
                    let mut bytes = Vec::new();
                    bytes.try_reserve_exact(size)?;
                    let backing = backing.as_ref().expect("automatic lookaside backing");
                    bytes.extend_from_slice(&backing.as_ref()[offset..offset + size]);
                    AllocationBytes::Owned(bytes)
                };
                pool.slots.push(Some(bytes));
                pool.lists.slots.push(LookasideSlot {
                    offset,
                    next: *head,
                });
                *head = Some(index);
            }
        }
        pool.backing = backing;
        Ok(pool)
    }

    fn take(&mut self, bytes: usize) -> Option<(usize, AllocationBytes)> {
        if bytes > usize::from(self.lists.slot_size()) {
            if self.lists.slot_size() != 0 {
                self.event(LookasideEvent::MissSize);
            }
            return None;
        }
        let small = (bytes <= LOOKASIDE_SMALL)
            .then(|| self.lists.small_free.or(self.lists.small_unused))
            .flatten();
        let Some(index) = small.or(self.lists.free).or(self.lists.unused) else {
            self.event(LookasideEvent::MissFull);
            return None;
        };
        let head = if small.is_some() {
            if self.lists.small_free.is_some() {
                &mut self.lists.small_free
            } else {
                &mut self.lists.small_unused
            }
        } else if self.lists.free.is_some() {
            &mut self.lists.free
        } else {
            &mut self.lists.unused
        };
        *head = self.lists.slots[index].next.take();
        self.event(LookasideEvent::Hit);
        Some((
            index,
            self.slots[index].take().expect("available lookaside slot"),
        ))
    }

    fn put(&mut self, index: usize, bytes: AllocationBytes) {
        let slot = &mut self.lists.slots[index];
        let free = if slot.offset >= self.lists.small_pool_start {
            &mut self.lists.small_free
        } else {
            &mut self.lists.free
        };
        slot.next = free.replace(index);
        self.slots[index] = Some(bytes);
    }

    fn event(&mut self, event: LookasideEvent) {
        let counter = &mut self.lists.stats[event as usize];
        *counter = counter.wrapping_add(1);
    }
}

impl Drop for LookasidePool {
    fn drop(&mut self) {
        if let Some(backing) = &mut self.backing {
            // All slots are returned by the time the last pool owner drops.
            for (slot, bytes) in self.lists.slots.iter().zip(&self.slots) {
                let bytes = bytes.as_deref().expect("returned lookaside slot");
                backing.as_mut()[slot.offset..slot.offset + bytes.len()].copy_from_slice(bytes);
            }
        }
    }
}

#[derive(Default)]
struct OomState {
    failed: bool,
    vm_depth: u32,
    benign: u32,
}

struct ConnectionMemoryInner {
    heap: Heap,
    pool: Arc<Mutex<LookasidePool>>,
    interrupt: Arc<InterruptFlag>,
    oom: Mutex<OomState>,
}

/// A connection's allocation budget, lookaside and sticky OOM state. Live VM
/// resources may retain it without borrowing the connection or its parser.
/// The host still provides connection admission for VM and configuration calls.
#[derive(Clone)]
pub struct ConnectionMemory(Arc<ConnectionMemoryInner>);

impl ConnectionMemory {
    pub fn allocate(&self, bytes: usize) -> DbResult<Allocation> {
        self.allocate_raw(bytes).inspect_err(|error| {
            if error.code == ResultCode::NOMEM {
                self.oom_fault();
            }
        })
    }

    pub(crate) fn grow(&self, allocation: &mut Allocation, bytes: usize) -> DbResult<()> {
        if bytes <= allocation.size() {
            return Ok(());
        }
        if self.malloc_failed() {
            return Err(no_memory());
        }
        if allocation.is_lookaside() {
            let mut replacement = self.allocate(bytes)?;
            replacement.as_mut()[..allocation.size()].copy_from_slice(allocation.as_ref());
            *allocation = replacement;
            Ok(())
        } else {
            self.0
                .heap
                .reallocate(allocation, bytes)
                .inspect_err(|error| {
                    if error.code == ResultCode::NOMEM {
                        self.oom_fault();
                    }
                })
        }
    }

    fn allocate_raw(&self, bytes: usize) -> DbResult<Allocation> {
        if self.malloc_failed() {
            return Err(no_memory());
        }
        let slot = self.0.pool.lock().expect("lookaside lock").take(bytes);
        match slot {
            Some((index, bytes)) => Ok(Allocation {
                bytes,
                owner: Some(AllocationOwner::Slot {
                    pool: Arc::clone(&self.0.pool),
                    index,
                }),
            }),
            None => self.0.heap.allocate(bytes),
        }
    }

    pub fn malloc_failed(&self) -> bool {
        self.0.oom.lock().expect("connection OOM lock").failed
    }

    pub fn oom_fault(&self) -> bool {
        let mut state = self.0.oom.lock().expect("connection OOM lock");
        if state.failed || state.benign != 0 {
            return false;
        }
        state.failed = true;
        if state.vm_depth != 0 {
            self.0.interrupt.store(true);
        }
        self.0.pool.lock().expect("lookaside lock").lists.disable();
        true
    }

    fn oom_clear(&self) {
        let mut state = self.0.oom.lock().expect("connection OOM lock");
        if state.failed && state.vm_depth == 0 {
            state.failed = false;
            self.0.interrupt.store(false);
            self.0.pool.lock().expect("lookaside lock").lists.enable();
        }
    }
}

pub struct DbMemory {
    memory: ConnectionMemory,
    error_mask: i32,
    error_code: ResultCode,
}

impl Default for DbMemory {
    fn default() -> Self {
        Self::new(global_heap().clone(), Arc::default())
    }
}

impl DbMemory {
    pub fn new(heap: Heap, interrupt: Arc<InterruptFlag>) -> Self {
        Self {
            memory: ConnectionMemory(Arc::new(ConnectionMemoryInner {
                heap,
                pool: Arc::new(Mutex::new(LookasidePool::disabled())),
                interrupt,
                oom: Mutex::default(),
            })),
            error_mask: 0xff,
            error_code: ResultCode::OK,
        }
    }

    pub fn configure_lookaside(&mut self, slot_size: u16, count: u32) -> DbResult<()> {
        self.replace_lookaside(slot_size, count, None)
    }

    /// Configure using caller-owned memory rather than allocating heap backing.
    /// BUSY leaves both the installed pool and the supplied backing untouched.
    pub fn configure_lookaside_with_buffer(
        &mut self,
        slot_size: u16,
        count: u32,
        backing: &mut dyn LookasideBacking,
    ) -> DbResult<()> {
        self.replace_lookaside(slot_size, count, Some(backing))
    }

    fn replace_lookaside(
        &mut self,
        slot_size: u16,
        count: u32,
        backing: Option<&mut dyn LookasideBacking>,
    ) -> DbResult<()> {
        let old = {
            let mut pool = self.memory.0.pool.lock().expect("lookaside lock");
            if status::lookaside_used(&pool.lists).0 != 0 {
                return Err(DbError::new(
                    ResultCode::BUSY,
                    "lookaside allocations are outstanding",
                ));
            }
            let mut disabled = LookasidePool::disabled();
            disabled.lists.stats = pool.lists.stats;
            std::mem::replace(&mut *pool, disabled)
        };
        let stats = old.lists.stats;
        drop(old);
        let automatic = backing.is_none();
        let mut replacement =
            match LookasidePool::configure(&self.memory.0.heap, slot_size, count, backing) {
                Ok(pool) => pool,
                Err(error) if automatic && error.code == ResultCode::NOMEM => return Ok(()),
                Err(error) => return Err(error),
            };
        replacement.lists.stats = stats;
        let state = self.memory.0.oom.lock().expect("connection OOM lock");
        if state.failed {
            replacement.lists.disable();
        }
        *self.memory.0.pool.lock().expect("lookaside lock") = replacement;
        Ok(())
    }

    pub fn memory(&self) -> ConnectionMemory {
        self.memory.clone()
    }

    pub fn lookaside_disable(&mut self) {
        self.memory
            .0
            .pool
            .lock()
            .expect("lookaside lock")
            .lists
            .disable();
    }

    pub fn lookaside_enable(&mut self) {
        self.memory
            .0
            .pool
            .lock()
            .expect("lookaside lock")
            .lists
            .enable();
    }

    pub fn lookaside_status(&self, reset: bool) -> (u32, u32) {
        status::lookaside_status(
            &mut self.memory.0.pool.lock().expect("lookaside lock").lists,
            reset,
        )
    }

    pub fn lookaside_event(&self, event: LookasideEvent, reset: bool) -> u32 {
        status::lookaside_event(
            &mut self.memory.0.pool.lock().expect("lookaside lock").lists,
            event,
            reset,
        )
    }

    pub fn set_vm_depth(&mut self, depth: u32) {
        self.memory
            .0
            .oom
            .lock()
            .expect("connection OOM lock")
            .vm_depth = depth;
    }

    pub fn malloc_failed(&self) -> bool {
        self.memory.malloc_failed()
    }

    pub fn set_extended_results(&mut self, enabled: bool) {
        self.error_mask = if enabled { -1 } else { 0xff };
    }

    pub const fn error_code(&self) -> ResultCode {
        self.error_code
    }

    pub fn allocator(&mut self) -> DbAllocator<'_, '_, '_> {
        DbAllocator {
            db: self,
            parsers: &mut [],
        }
    }

    /// Parser views are ordered from the active parser to the outermost.
    pub fn allocator_with_parsers<'a, 'parse, 'sql>(
        &'a mut self,
        parsers: &'a mut [&'parse mut Parse<'sql>],
    ) -> DbAllocator<'a, 'parse, 'sql> {
        DbAllocator { db: self, parsers }
    }
}

pub struct DbAllocator<'a, 'parse, 'sql> {
    db: &'a mut DbMemory,
    parsers: &'a mut [&'parse mut Parse<'sql>],
}

impl DbAllocator<'_, '_, '_> {
    pub fn heap(&self) -> &Heap {
        &self.db.memory.0.heap
    }

    pub fn lookaside_used(&self) -> (u32, u32) {
        self.db.lookaside_status(false)
    }

    fn db_realloc_finish(
        &mut self,
        mut allocation: Allocation,
        bytes: usize,
    ) -> Result<Allocation, (DbError, Allocation)> {
        if self.db.malloc_failed() {
            return Err((no_memory(), allocation));
        }
        if matches!(allocation.owner, Some(AllocationOwner::Slot { .. })) {
            match self.db_malloc_raw_nn(bytes) {
                Ok(mut new) => {
                    new.bytes[..allocation.size()].copy_from_slice(&allocation.bytes);
                    Ok(new)
                }
                Err(error) => Err((error, allocation)),
            }
        } else {
            if let Err(error) = self.heap().reallocate(&mut allocation, bytes) {
                if error.code == ResultCode::NOMEM {
                    self.oom_fault();
                }
                return Err((error, allocation));
            }
            if allocation.owner.is_none() {
                self.oom_fault();
                Err((no_memory(), allocation))
            } else {
                Ok(allocation)
            }
        }
    }

    pub fn api_exit(&mut self, code: ResultCode) -> ResultCode {
        if self.db.malloc_failed() || code == ResultCode::IOERR_NOMEM {
            self.oom_clear();
            self.db.error_code = ResultCode::NOMEM;
            ResultCode::NOMEM
        } else {
            ResultCode(code.0 & self.db.error_mask)
        }
    }

    pub fn set_string(
        &mut self,
        destination: &mut Option<Allocation>,
        source: Option<&[u8]>,
    ) -> DbResult<()> {
        let replacement = source.map(|text| self.db_str_dup(text)).transpose();
        *destination = None;
        *destination = replacement?;
        Ok(())
    }
}

impl Allocator for DbAllocator<'_, '_, '_> {
    type Allocation = Allocation;

    fn malloc_init(&mut self) -> DbResult<()> {
        if self.heap().0.memory_status.is_none() {
            malloc_init()
        } else {
            self.heap().init()
        }
    }

    fn malloc_end(&mut self) {
        if self.heap().0.memory_status.is_none() {
            malloc_end()
        } else {
            self.heap().end()
        }
    }

    fn malloc(&mut self, bytes: usize) -> DbResult<Allocation> {
        self.heap().allocate(bytes)
    }

    fn malloc_zero(&mut self, bytes: usize) -> DbResult<Allocation> {
        self.heap().allocate_zeroed(bytes)
    }

    fn realloc(
        &mut self,
        mut allocation: Allocation,
        bytes: usize,
    ) -> Result<Allocation, (DbError, Allocation)> {
        match self.heap().reallocate(&mut allocation, bytes) {
            Ok(()) => Ok(allocation),
            Err(error) => Err((error, allocation)),
        }
    }

    fn malloc_size(&self, allocation: &Allocation) -> usize {
        allocation.size()
    }

    fn mem_set_default(&mut self) -> DbResult<()> {
        if self.heap().0.memory_status.is_none() {
            return configure_heap_backend(None);
        }
        self.heap().set_methods(HeapMethods::Native);
        Ok(())
    }

    fn heap_nearly_full(&self) -> bool {
        self.heap().heap_nearly_full()
    }

    fn page_malloc(&mut self, bytes: usize) -> DbResult<Allocation> {
        self.malloc(bytes)
    }

    fn page_free(&mut self, allocation: Allocation) {
        drop(allocation);
    }

    fn db_malloc_zero(&mut self, bytes: usize) -> DbResult<Allocation> {
        let mut allocation = self.db_malloc_raw_nn(bytes)?;
        allocation.bytes[..bytes].fill(0);
        Ok(allocation)
    }

    fn db_malloc_raw(&mut self, bytes: usize) -> DbResult<Allocation> {
        self.db_malloc_raw_nn(bytes)
    }

    fn db_malloc_raw_nn(&mut self, bytes: usize) -> DbResult<Allocation> {
        self.db.memory.allocate_raw(bytes).inspect_err(|error| {
            if error.code == ResultCode::NOMEM {
                self.oom_fault();
            }
        })
    }

    fn db_realloc(
        &mut self,
        allocation: Allocation,
        bytes: usize,
    ) -> Result<Allocation, (DbError, Allocation)> {
        match &allocation.owner {
            None => self
                .db_malloc_raw_nn(bytes)
                .map_err(|error| (error, allocation)),
            Some(AllocationOwner::Slot { pool, .. })
                if !Arc::ptr_eq(pool, &self.db.memory.0.pool) =>
            {
                Err((
                    DbError::new(
                        ResultCode::MISUSE,
                        "lookaside allocation belongs to another connection",
                    ),
                    allocation,
                ))
            }
            Some(AllocationOwner::Slot { .. }) if bytes <= allocation.size() => Ok(allocation),
            _ => self.db_realloc_finish(allocation, bytes),
        }
    }

    fn db_realloc_or_free(&mut self, allocation: Allocation, bytes: usize) -> DbResult<Allocation> {
        self.db_realloc(allocation, bytes)
            .map_err(|(error, _allocation)| error)
    }

    fn db_malloc_size(&self, allocation: &Allocation) -> usize {
        allocation.size()
    }

    fn db_str_dup(&mut self, text: &[u8]) -> DbResult<Allocation> {
        let end = text
            .iter()
            .position(|&byte| byte == 0)
            .unwrap_or(text.len());
        self.db_str_n_dup(text, end)
    }

    fn db_str_n_dup(&mut self, text: &[u8], bytes: usize) -> DbResult<Allocation> {
        let source = text
            .get(..bytes)
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "string length exceeds input"))?;
        let size = bytes.saturating_add(1);
        let mut allocation = self.db_malloc_raw_nn(size)?;
        allocation.bytes[..bytes].copy_from_slice(source);
        allocation.bytes[bytes] = 0;
        Ok(allocation)
    }

    fn db_span_dup(&mut self, span: &[u8]) -> DbResult<Allocation> {
        let start = span
            .iter()
            .position(|&byte| !is_space(byte))
            .unwrap_or(span.len());
        let end = span
            .iter()
            .rposition(|&byte| !is_space(byte))
            .map_or(start, |index| index + 1);
        self.db_str_n_dup(&span[start..end], end - start)
    }

    fn db_free(&mut self, allocation: Option<Allocation>) {
        drop(allocation);
    }

    fn db_free_nn(&mut self, allocation: Allocation) {
        drop(allocation);
    }

    fn db_nn_free_nn(&mut self, allocation: Allocation) {
        drop(allocation);
    }

    fn oom_fault(&mut self) {
        if !self.db.memory.oom_fault() {
            return;
        }
        if let Some((active, outer)) = self.parsers.split_first_mut() {
            active.tail.with = None;
            active.errors = active.errors.wrapping_add(1);
            active.error = Some(no_memory());
            for parse in outer {
                parse.errors = parse.errors.wrapping_add(1);
                parse
                    .error
                    .get_or_insert_with(|| DbError::new(ResultCode::NOMEM, ""))
                    .code = ResultCode::NOMEM;
            }
        }
    }

    fn oom_clear(&mut self) {
        self.db.memory.oom_clear();
    }

    fn report_accumulator_too_big(&mut self) {
        if let Some(active) = self.parsers.first_mut() {
            active.errors = active.errors.wrapping_add(1);
            active
                .error
                .get_or_insert_with(|| DbError::new(ResultCode::TOOBIG, ""))
                .code = ResultCode::TOOBIG;
        }
    }

    fn fault_sim(&mut self, id: i32) -> ResultCode {
        self.heap().fault_sim(id)
    }

    fn benign_malloc_hooks(
        &mut self,
        begin: Option<BenignMallocHook>,
        end: Option<BenignMallocHook>,
    ) {
        fault::benign_malloc_hooks(begin, end);
    }

    fn begin_benign_malloc(&mut self) {
        {
            let mut state = self.db.memory.0.oom.lock().expect("connection OOM lock");
            state.benign = state
                .benign
                .checked_add(1)
                .expect("benign allocation depth");
        }
        fault::begin_benign_malloc();
    }

    fn end_benign_malloc(&mut self) {
        {
            let mut state = self.db.memory.0.oom.lock().expect("connection OOM lock");
            state.benign = state
                .benign
                .checked_sub(1)
                .expect("unmatched benign allocation end");
        }
        fault::end_benign_malloc();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mutex::{mutex_held, sqlite3_default_mutex, MutexBackend, MutexMethods};
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn public_realloc_preserves_a_block_on_failure_and_frees_nonpositive_requests() {
        let _test = GLOBAL_HEAP_TEST.lock().unwrap();
        assert!(sqlite3_malloc(-1).unwrap().is_none());
        assert!(sqlite3_malloc64(0).unwrap().is_none());
        let mut block = None;
        sqlite3_realloc64(&mut block, 5).unwrap();
        block.as_mut().unwrap().as_mut()[..5].copy_from_slice(b"hello");
        assert_eq!(
            sqlite3_realloc64(&mut block, u64::MAX).unwrap_err().code,
            ResultCode::NOMEM
        );
        sqlite3_realloc(&mut block, 24).unwrap();
        assert_eq!(&block.as_ref().unwrap().as_ref()[..5], b"hello");
        assert!(sqlite3_msize(block.as_ref()) >= 24);
        sqlite3_realloc(&mut block, -3).unwrap();
        assert_eq!(sqlite3_msize(block.as_ref()), 0);
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum HeapCall {
        BeginBenign,
        EndBenign,
        Allocate(usize),
        Resize(usize),
        Free(usize),
    }

    #[derive(Default)]
    struct RecordingHeap {
        zero_roundup_for: Option<usize>,
        reject_size: Option<usize>,
        calls: Arc<Mutex<Vec<HeapCall>>>,
    }

    impl HeapBackend for RecordingHeap {
        fn init(&self) -> DbResult<()> {
            Ok(())
        }

        fn end(&self) {}

        fn roundup(&self, bytes: usize) -> usize {
            if self.zero_roundup_for == Some(bytes) {
                0
            } else {
                NativeHeap.roundup(bytes)
            }
        }

        fn allocate(&self, bytes: usize) -> DbResult<Vec<u8>> {
            self.calls.lock().unwrap().push(HeapCall::Allocate(bytes));
            if self.reject_size == Some(bytes) {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "backend refused allocation",
                ));
            }
            NativeHeap.allocate(bytes)
        }

        fn resize(&self, data: &mut Vec<u8>, bytes: usize) -> DbResult<()> {
            self.calls.lock().unwrap().push(HeapCall::Resize(bytes));
            if self.reject_size == Some(bytes) {
                return Err(DbError::new(ResultCode::ERROR, "backend refused resize"));
            }
            NativeHeap.resize(data, bytes)
        }

        fn free(&self, data: Vec<u8>) {
            self.calls.lock().unwrap().push(HeapCall::Free(data.len()));
        }
    }

    #[test]
    fn zero_roundup_is_dispatched_without_freeing_the_original_block() {
        let backend = Arc::new(RecordingHeap {
            zero_roundup_for: Some(9),
            ..RecordingHeap::default()
        });
        let heap = Heap::with_backend(true, backend.clone());
        assert_eq!(heap.allocate(9).unwrap_err().code, ResultCode::NOMEM);
        let mut block = heap.allocate(4).unwrap();
        block.as_mut()[..4].copy_from_slice(b"keep");
        assert_eq!(
            heap.reallocate(&mut block, 9).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(block.size(), 8);
        assert_eq!(&block.as_ref()[..4], b"keep");
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 8);
        assert_eq!(
            *backend.calls.lock().unwrap(),
            [
                HeapCall::Allocate(0),
                HeapCall::Allocate(8),
                HeapCall::Resize(0)
            ]
        );
    }

    #[test]
    fn automatic_lookaside_uses_and_releases_the_backend_without_sticky_oom() {
        let _test = GLOBAL_HEAP_TEST.lock().unwrap();
        let owner = std::thread::current().id();
        let backend = Arc::new(RecordingHeap {
            reject_size: Some(48),
            ..RecordingHeap::default()
        });
        let heap = Heap::with_backend(true, backend.clone());
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        let hook = |event| {
            let calls = Arc::clone(&backend.calls);
            Arc::new(move || {
                if std::thread::current().id() == owner {
                    calls.lock().unwrap().push(event);
                }
            }) as BenignMallocHook
        };
        db.allocator().benign_malloc_hooks(
            Some(hook(HeapCall::BeginBenign)),
            Some(hook(HeapCall::EndBenign)),
        );

        db.configure_lookaside(16, 2).unwrap();
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 32);
        let slot = db.allocator().db_malloc_raw_nn(8).unwrap();
        assert_eq!(slot.size(), 16);
        assert_eq!(
            db.configure_lookaside(16, 3).unwrap_err().code,
            ResultCode::BUSY
        );
        drop(slot);

        db.configure_lookaside(16, 3).unwrap();
        assert_eq!(db.lookaside_status(false), (0, 0));
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 0);
        assert!(!db.malloc_failed());
        let fallback = db.allocator().db_malloc_raw_nn(8).unwrap();
        assert_eq!(fallback.size(), 8);
        drop(fallback);
        db.allocator().benign_malloc_hooks(None, None);
        assert_eq!(
            *backend.calls.lock().unwrap(),
            [
                HeapCall::BeginBenign,
                HeapCall::Allocate(32),
                HeapCall::EndBenign,
                HeapCall::Free(32),
                HeapCall::BeginBenign,
                HeapCall::Allocate(48),
                HeapCall::EndBenign,
                HeapCall::Allocate(8),
                HeapCall::Free(8),
            ]
        );
    }

    #[test]
    fn global_custom_heap_uses_configured_mutexes_and_does_not_log_on_its_behalf() {
        struct LockMethods {
            main: MutexHandle,
            memory: MutexHandle,
            inits: Arc<AtomicUsize>,
        }

        impl MutexBackend for LockMethods {
            fn init(&self) -> DbResult<()> {
                self.inits.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }

            fn end(&self) -> DbResult<()> {
                Ok(())
            }

            fn alloc(&self, kind: i32) -> DbResult<MutexHandle> {
                assert_ne!(self.inits.load(Ordering::Relaxed), 0);
                match kind {
                    SQLITE_MUTEX_STATIC_MAIN => Ok(self.main.clone()),
                    SQLITE_MUTEX_STATIC_MEM => Ok(self.memory.clone()),
                    _ => sqlite3_default_mutex().alloc(kind),
                }
            }
        }

        struct CheckingHeap {
            main: MutexHandle,
            memory: MutexHandle,
            inits: AtomicUsize,
            ends: AtomicUsize,
        }

        impl HeapBackend for CheckingHeap {
            fn init(&self) -> DbResult<()> {
                assert!(mutex_held(Some(&self.main)));
                self.inits.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }

            fn end(&self) {
                self.ends.fetch_add(1, Ordering::Relaxed);
            }

            fn roundup(&self, bytes: usize) -> usize {
                if matches!(bytes, 9 | 17) {
                    assert!(mutex_held(Some(&self.memory)));
                }
                NativeHeap.roundup(bytes)
            }

            fn allocate(&self, bytes: usize) -> DbResult<Vec<u8>> {
                if matches!(bytes, 24 | 80) {
                    return Err(no_memory());
                }
                NativeHeap.allocate(bytes)
            }

            fn resize(&self, _data: &mut Vec<u8>, bytes: usize) -> DbResult<()> {
                assert_eq!(bytes, 32);
                Err(no_memory())
            }

            fn free(&self, _data: Vec<u8>) {}
        }

        let _test = GLOBAL_HEAP_TEST.lock().unwrap();
        malloc_end();
        mutex::mutex_end().unwrap();
        let main = sqlite3_default_mutex()
            .alloc(mutex::SQLITE_MUTEX_STATIC_OPEN)
            .unwrap();
        let memory = sqlite3_default_mutex()
            .alloc(mutex::SQLITE_MUTEX_STATIC_LRU)
            .unwrap();
        let lock_backend = |inits| -> Arc<dyn MutexBackend> {
            Arc::new(LockMethods {
                main: main.clone(),
                memory: memory.clone(),
                inits,
            })
        };
        let static_inits = Arc::new(AtomicUsize::new(0));
        mutex::configure_mutex_methods(MutexMethods::Custom(lock_backend(static_inits.clone())))
            .unwrap();
        let static_lock = mutex::sqlite3_mutex_alloc(mutex::SQLITE_MUTEX_STATIC_APP1).unwrap();
        assert_eq!(static_inits.load(Ordering::Relaxed), 1);
        let mutex_inits = Arc::new(AtomicUsize::new(0));
        let mutex_backend = lock_backend(mutex_inits.clone());
        mutex::configure_mutex_methods(MutexMethods::Custom(mutex_backend.clone())).unwrap();
        let Some(MutexMethods::Custom(configured)) = mutex::configured_mutex_methods() else {
            panic!("expected the configured custom mutex methods");
        };
        assert!(Arc::ptr_eq(&configured, &mutex_backend));
        assert_eq!(mutex_inits.load(Ordering::Relaxed), 0);
        drop(static_lock);
        let backend = Arc::new(CheckingHeap {
            main: main.clone(),
            memory: memory.clone(),
            inits: AtomicUsize::new(0),
            ends: AtomicUsize::new(0),
        });
        let heap_backend: Arc<dyn HeapBackend> = backend.clone();
        configure_heap_backend(Some(heap_backend.clone())).unwrap();
        assert!(Arc::ptr_eq(&configured_heap_backend(), &heap_backend));
        assert_eq!(backend.inits.load(Ordering::Relaxed), 0);
        let log_calls = Arc::new(AtomicUsize::new(0));
        let calls = Arc::clone(&log_calls);
        let old_log = SQLITE3_CONFIG
            .write()
            .unwrap()
            .log
            .replace(Arc::new(move |_, _| {
                calls.fetch_add(1, Ordering::Relaxed);
            }));

        drop(mutex::sqlite3_mutex_alloc(mutex::SQLITE_MUTEX_FAST).unwrap());
        assert_eq!(
            mutex::configure_mutex_methods(MutexMethods::Custom(lock_backend(Arc::new(
                AtomicUsize::new(0),
            ))))
            .unwrap_err()
            .code,
            ResultCode::MISUSE,
        );
        drop(mutex::sqlite3_mutex_alloc(mutex::SQLITE_MUTEX_FAST).unwrap());
        let mut block = sqlite3_malloc64(9).unwrap();
        assert_eq!(mutex_inits.load(Ordering::Relaxed), 1);
        let configured = mutex::sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_MAIN).unwrap();
        {
            let _guard = configured.lock();
            assert!(mutex_held(Some(&backend.main)));
        }
        assert_eq!(backend.inits.load(Ordering::Relaxed), 1);
        assert_eq!(
            DbMemory::default()
                .allocator()
                .mem_set_default()
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(sqlite3_malloc64(17).unwrap_err().code, ResultCode::NOMEM);
        assert_eq!(
            crate::printf::sqlite3_mprintf(
                b"1234567890123456",
                &[],
                &mut PrintfContext::default(),
            )
            .unwrap_err()
            .code,
            ResultCode::NOMEM,
        );
        let text = [b'a'; 72];
        let mut buffer = [0xaa; 100];
        assert_eq!(
            crate::printf::sqlite3_snprintf(
                &mut buffer,
                b"prefix:%q",
                &[PrintfArg::Text(Some(&text))],
                &mut PrintfContext::default(),
            )
            .unwrap_err()
            .code,
            ResultCode::NOMEM,
        );
        assert_eq!(&buffer[..8], b"prefix:\0");

        let used = sqlite3_memory_used();
        assert_eq!(
            crate::printf::sqlite3_rc_str_new(8).unwrap_err().code,
            ResultCode::NOMEM,
        );
        let string = crate::printf::sqlite3_rc_str_new(7).unwrap();
        let shared = crate::printf::sqlite3_rc_str_ref(&string);
        crate::printf::sqlite3_rc_str_unref(string);
        assert_eq!(sqlite3_memory_used(), used + 16);
        assert_eq!(
            crate::printf::sqlite3_rc_str_resize(shared, 16)
                .unwrap_err()
                .code,
            ResultCode::NOMEM,
        );
        assert_eq!(sqlite3_memory_used(), used);
        assert_eq!(
            sqlite3_realloc64(&mut block, 25).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(block.as_ref().unwrap().size(), 16);
        assert_eq!(log_calls.load(Ordering::Relaxed), 0);
        drop(block);

        malloc_end();
        assert_eq!(backend.ends.load(Ordering::Relaxed), 1);
        let main = mutex::mutex_alloc(SQLITE_MUTEX_STATIC_MAIN)
            .unwrap()
            .unwrap();
        {
            let _main = main.lock();
            malloc_init_with_main_held().unwrap();
        }
        assert_eq!(backend.inits.load(Ordering::Relaxed), 2);

        malloc_end();
        assert_eq!(backend.ends.load(Ordering::Relaxed), 2);
        mutex::mutex_end().unwrap();
        configure_heap_backend(None).unwrap();
        assert_eq!(configured_heap_backend().roundup(9), 16);
        mutex::configure_mutex_methods(sqlite3_default_mutex().clone()).unwrap();
        SQLITE3_CONFIG.write().unwrap().log = old_log;
    }

    #[test]
    fn hard_limit_rejects_equality_and_keeps_the_original_reallocation() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        let mut alloc = db.allocator();
        assert_eq!(heap.hard_heap_limit(32), 0);
        assert_eq!(heap.soft_heap_limit(0), 32);
        assert_eq!(heap.soft_heap_limit(-1), 32);

        let mut block = alloc.malloc_zero(9).unwrap();
        assert_eq!(block.size(), 16);
        block.as_mut()[..4].copy_from_slice(b"keep");
        assert!(!heap.heap_nearly_full());
        assert_eq!(alloc.malloc(16).unwrap_err().code, ResultCode::NOMEM);
        assert!(heap.heap_nearly_full());

        let (error, block) = alloc.realloc(block, 25).unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert_eq!(&block.as_ref()[..4], b"keep");
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 16);
        assert_eq!(heap.status().value(SQLITE_STATUS_MALLOC_COUNT), 1);

        let block = alloc.realloc(block, 17).unwrap();
        assert_eq!(&block.as_ref()[..4], b"keep");
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 24);
        drop(block);
        assert_eq!(
            heap.status()
                .status64(SQLITE_STATUS_MEMORY_USED, true)
                .unwrap(),
            (0, 24)
        );
        assert_eq!(
            heap.status()
                .status64(SQLITE_STATUS_MEMORY_USED, false)
                .unwrap(),
            (0, 0)
        );
        assert_eq!(
            heap.status()
                .status64(SQLITE_STATUS_MALLOC_SIZE, false)
                .unwrap(),
            (0, 25)
        );
        assert_eq!(heap.hard_heap_limit(0), 32);
        assert_eq!(heap.soft_heap_limit(-1), 0);
    }

    #[test]
    fn fault_install_probe_does_not_inject_allocator_failures() {
        let _test = GLOBAL_HEAP_TEST.lock().unwrap();
        let owner = std::thread::current().id();
        let probes = Arc::new(AtomicUsize::new(0));
        let old = SQLITE3_CONFIG
            .write()
            .unwrap()
            .fault_hook
            .replace(Arc::new({
                let probes = probes.clone();
                move |id| {
                    if id == 0 && std::thread::current().id() == owner {
                        probes.fetch_add(1, Ordering::Relaxed);
                        return ResultCode::ERROR;
                    }
                    ResultCode::OK
                }
            }));
        let probe = crate::util::fault_sim(0);
        let mut block = sqlite3_malloc64(8);
        let resize = block.as_mut().map(|block| sqlite3_realloc64(block, 24));
        SQLITE3_CONFIG.write().unwrap().fault_hook = old;
        assert_eq!(probe, ResultCode::ERROR);
        assert_eq!(resize.unwrap(), Ok(()));
        assert_eq!(block.unwrap().unwrap().size(), 24);
        assert_eq!(probes.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn backend_allocation_and_resize_failures_are_sticky_until_api_exit() {
        let backend = Arc::new(RecordingHeap {
            reject_size: Some(24),
            ..RecordingHeap::default()
        });
        let interrupt = Arc::new(InterruptFlag::default());
        let mut db = DbMemory::new(Heap::with_backend(true, backend.clone()), interrupt.clone());
        db.set_vm_depth(1);
        let mut block = db.allocator().db_malloc_raw_nn(8).unwrap();
        block.as_mut()[..4].copy_from_slice(b"keep");
        let (error, block) = db.allocator().db_realloc(block, 24).unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert_eq!(&block.as_ref()[..4], b"keep");
        assert!(db.malloc_failed());
        assert!(interrupt.load());
        assert_eq!(
            db.allocator().db_malloc_raw_nn(8).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(
            *backend.calls.lock().unwrap(),
            [HeapCall::Allocate(8), HeapCall::Resize(24)]
        );
        db.set_vm_depth(0);
        assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);
        assert!(!interrupt.load());
        assert_eq!(
            db.allocator().db_malloc_raw_nn(24).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        assert_eq!(
            db.allocator().db_malloc_raw_nn(8).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);
        assert!(db.allocator().db_malloc_raw_nn(8).is_ok());
    }

    #[test]
    fn caller_lookaside_uses_the_lent_bytes_without_heap_and_survives_busy() {
        type BufferOwner = Arc<Mutex<Option<[u8; 16]>>>;
        struct Backing(BufferOwner);
        struct Lease {
            owner: BufferOwner,
            bytes: [u8; 16],
        }
        impl AsRef<[u8]> for Lease {
            fn as_ref(&self) -> &[u8] {
                &self.bytes
            }
        }
        impl AsMut<[u8]> for Lease {
            fn as_mut(&mut self) -> &mut [u8] {
                &mut self.bytes
            }
        }
        impl Drop for Lease {
            fn drop(&mut self) {
                *self.owner.lock().unwrap() = Some(self.bytes);
            }
        }
        impl LookasideBacking for Backing {
            fn available(&self) -> usize {
                self.0
                    .lock()
                    .unwrap()
                    .as_ref()
                    .map_or(0, |bytes| bytes.len())
            }
            fn take_slot(&mut self, size: usize) -> DbResult<Box<dyn LookasideBuffer>> {
                assert_eq!(size, 16);
                Ok(Box::new(Lease {
                    owner: self.0.clone(),
                    bytes: self.0.lock().unwrap().take().unwrap(),
                }))
            }
        }
        let backend = Arc::new(RecordingHeap {
            reject_size: Some(16),
            ..RecordingHeap::default()
        });
        let mut db = DbMemory::new(Heap::with_backend(true, backend.clone()), Arc::default());
        db.configure_lookaside(16, 1).unwrap();
        assert_eq!(*backend.calls.lock().unwrap(), [HeapCall::Allocate(16)]);
        let mut backing = Backing(Arc::new(Mutex::new(Some([b'a'; 16]))));
        let mut other = Backing(Arc::new(Mutex::new(Some([b'b'; 16]))));
        db.configure_lookaside_with_buffer(16, 1, &mut backing)
            .unwrap();
        let mut slot = db.allocator().db_malloc_raw_nn(16).unwrap();
        assert_eq!(slot.as_ref(), b"aaaaaaaaaaaaaaaa");
        slot.as_mut()[0] = b'c';
        assert_eq!(
            db.configure_lookaside_with_buffer(16, 1, &mut other)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        assert_eq!(other.available(), 16);
        drop(slot);
        let slot = db.allocator().db_malloc_raw_nn(16).unwrap();
        assert_eq!(slot.as_ref()[0], b'c');
        drop(db);
        assert_eq!(backing.available(), 0);
        drop(slot);
        assert_eq!(backing.0.lock().unwrap().unwrap()[0], b'c');
        assert_eq!(*backend.calls.lock().unwrap(), [HeapCall::Allocate(16)]);
    }

    #[test]
    fn caller_lookaside_can_reconfigure_with_the_same_slice() {
        let heap = Heap::new(true);
        heap.hard_heap_limit(1);
        let mut db = DbMemory::new(heap, Arc::default());
        let mut backing = LookasideSlice::new(Box::leak(Box::new([b'a'; 16])));

        db.configure_lookaside_with_buffer(16, 1, &mut backing)
            .unwrap();
        let mut slot = db.memory().allocate(16).unwrap();
        slot.as_mut()[0] = b'c';
        drop(slot);

        db.configure_lookaside_with_buffer(16, 1, &mut backing)
            .unwrap();
        let slot = db.memory().allocate(16).unwrap();
        assert_eq!(slot.as_ref(), b"caaaaaaaaaaaaaaa");
        drop(db);
        assert_eq!(backing.available(), 0);
        drop(slot);
        assert_eq!(backing.available(), 16);
    }

    #[test]
    fn untracked_heap_does_not_enforce_limits_or_update_statistics() {
        let heap = Heap::new(false);
        heap.hard_heap_limit(1);
        let block = heap.allocate(13).unwrap();
        assert_eq!(block.size(), 13);
        assert_eq!(
            heap.status()
                .status64(SQLITE_STATUS_MALLOC_SIZE, false)
                .unwrap(),
            (0, 0)
        );
        assert_eq!(heap.allocate(0).unwrap_err().code, ResultCode::NOMEM);
        assert_eq!(
            heap.allocate(SQLITE_MAX_ALLOCATION_SIZE + 1)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn lookaside_prefers_small_slots_and_reset_counts_only_live_slots() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(384, 2).unwrap();
        let mut small = db.allocator().db_malloc_raw_nn(3).unwrap();
        assert_eq!(small.size(), 128);
        small.as_mut()[..4].copy_from_slice(b"data");
        drop(small);

        let big = db.allocator().db_malloc_raw_nn(129).unwrap();
        assert_eq!(big.size(), 384);
        assert_eq!(
            db.configure_lookaside(0, 0).unwrap_err().code,
            ResultCode::BUSY
        );
        assert_eq!(db.lookaside_status(true), (1, 2));
        assert_eq!(db.lookaside_status(false), (1, 1));
        let zeroed = db.allocator().db_malloc_zero(3).unwrap();
        assert_eq!(&zeroed.as_ref()[..4], b"\0\0\0a");
        assert_eq!(db.lookaside_event(LookasideEvent::Hit, true), 3);
        assert_eq!(db.lookaside_event(LookasideEvent::Hit, false), 0);

        let heap_fallback = db.allocator().db_malloc_raw_nn(200).unwrap();
        assert_eq!(heap_fallback.size(), 200);
        assert_eq!(db.lookaside_event(LookasideEvent::MissFull, false), 1);
        let grown = db.allocator().db_realloc(zeroed, 400).unwrap();
        assert_eq!(&grown.as_ref()[..4], b"\0\0\0a");
        assert_eq!(db.lookaside_event(LookasideEvent::MissSize, false), 1);
        assert_eq!(db.lookaside_status(false).0, 1);
        drop((big, grown, heap_fallback));
        db.configure_lookaside(0, 0).unwrap();
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 0);
    }

    #[test]
    fn oom_marks_parsers_and_only_clears_after_the_last_executing_vm() {
        let heap = Heap::new(true);
        heap.hard_heap_limit(8);
        let interrupt = Arc::new(InterruptFlag::default());
        let mut db = DbMemory::new(heap.clone(), Arc::clone(&interrupt));
        let mut active = Parse::default();
        let mut outer = Parse {
            error: Some(DbError::from_bytes(ResultCode::ERROR, &b"outer \xff"[..])),
            errors: 2,
            ..Parse::default()
        };
        let mut outermost = Parse::default();
        db.set_vm_depth(1);
        {
            let mut parsers = [&mut active, &mut outer, &mut outermost];
            let mut alloc = db.allocator_with_parsers(&mut parsers);
            alloc.begin_benign_malloc();
            assert_eq!(
                alloc.db_malloc_raw_nn(1).unwrap_err().code,
                ResultCode::NOMEM
            );
            alloc.end_benign_malloc();
            assert!(!interrupt.load());
            assert_eq!(alloc.api_exit(ResultCode::OK), ResultCode::OK);
            assert_eq!(
                alloc.db_malloc_raw_nn(1).unwrap_err().code,
                ResultCode::NOMEM
            );
            assert_eq!(alloc.api_exit(ResultCode::OK), ResultCode::NOMEM);
        }
        assert_eq!(active.error.unwrap().message_bytes(), b"out of memory");
        let diagnostic = outer.error.unwrap();
        assert_eq!(diagnostic.code, ResultCode::NOMEM);
        assert_eq!(diagnostic.message_bytes(), b"outer \xff");
        let diagnostic = outermost.error.unwrap();
        assert_eq!(diagnostic.code, ResultCode::NOMEM);
        assert!(diagnostic.message_bytes().is_empty());
        assert_eq!((active.errors, outer.errors, outermost.errors), (1, 3, 1));
        assert!(db.malloc_failed() && interrupt.load());
        assert_eq!(db.error_code(), ResultCode::NOMEM);
        heap.hard_heap_limit(0);
        assert_eq!(
            db.allocator().db_malloc_raw_nn(1).unwrap_err().code,
            ResultCode::NOMEM
        );
        db.set_vm_depth(0);
        assert_eq!(
            db.allocator().api_exit(ResultCode::IOERR_NOMEM),
            ResultCode::NOMEM
        );
        assert!(!db.malloc_failed() && !interrupt.load());
        assert!(db.allocator().db_malloc_raw_nn(1).is_ok());
        assert_eq!(
            db.allocator().api_exit(ResultCode::CONSTRAINT_TRIGGER),
            ResultCode::CONSTRAINT
        );
        db.set_extended_results(true);
        assert_eq!(
            db.allocator().api_exit(ResultCode::CONSTRAINT_TRIGGER),
            ResultCode::CONSTRAINT_TRIGGER
        );
    }

    #[test]
    fn string_helpers_honor_nuls_exact_lengths_and_sqlite_whitespace() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        let mut alloc = db.allocator();
        let mut string = Some(alloc.db_str_dup(b"a\0b").unwrap());
        assert_eq!(&string.as_ref().unwrap().as_ref()[..2], b"a\0");
        let exact = alloc.db_str_n_dup(b"a\0b", 3).unwrap();
        assert_eq!(&exact.as_ref()[..4], b"a\0b\0");
        let span = alloc.db_span_dup(b" \x0b\xff\r\t ").unwrap();
        assert_eq!(&span.as_ref()[..2], b"\xff\0");
        heap.hard_heap_limit(heap.status().value(SQLITE_STATUS_MEMORY_USED));
        assert_eq!(
            alloc
                .set_string(&mut string, Some(b"replacement"))
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert!(string.is_none());
    }
}
