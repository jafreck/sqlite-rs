//! The C allocator owns C buffers; native engine buffers remain Rust-owned.

use super::{code, log, misuse, CallbackArg};
use crate::sqlite3::sqlite3_mem_methods;
use core::global::SQLITE3_CONFIG;
use core::malloc::{configured_heap_backend, global_heap, HeapBackend};
use core::mutex::MutexHandle;
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::status::{
    self, SQLITE_STATUS_MALLOC_COUNT, SQLITE_STATUS_MALLOC_SIZE, SQLITE_STATUS_MEMORY_USED,
};
use engine::main::part_01::{self as main, LibraryConfig};
use std::alloc::{alloc, dealloc, realloc, Layout};
use std::ffi::{c_int, c_void};
use std::ptr::{self, NonNull};
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy)]
pub(super) struct Methods(sqlite3_mem_methods);

// The copied table is immutable and the caller owns the callback context.
unsafe impl Send for Methods {}
unsafe impl Sync for Methods {}

struct Lifecycle {
    methods: Methods,
    native: Arc<dyn HeapBackend>,
}

impl HeapBackend for Lifecycle {
    fn init(&self) -> DbResult<()> {
        self.native.init()?;
        if let Some(init) = self.methods.0.xInit {
            let rc = ResultCode(unsafe { init(self.methods.0.pAppData) });
            if rc != ResultCode::OK {
                self.native.end();
                return Err(DbError::new(rc, main::sqlite3_errstr(rc)));
            }
        }
        Ok(())
    }

    fn end(&self) {
        if let Some(shutdown) = self.methods.0.xShutdown {
            unsafe { shutdown(self.methods.0.pAppData) };
        }
        self.native.end();
    }

    fn roundup(&self, size: usize) -> usize {
        self.native.roundup(size)
    }

    fn allocate(&self, size: usize) -> DbResult<Vec<u8>> {
        self.native.allocate(size)
    }

    fn resize(&self, data: &mut Vec<u8>, size: usize) -> DbResult<()> {
        self.native.resize(data, size)
    }

    fn free(&self, data: Vec<u8>) {
        self.native.free(data);
    }
}

static CONFIGURED: Mutex<Option<Arc<Lifecycle>>> = Mutex::new(None);

pub(super) fn configured() -> Option<Methods> {
    CONFIGURED
        .lock()
        .expect("C allocator configuration")
        .as_ref()
        .map(|state| state.methods)
}

pub(crate) unsafe fn configure(table: *mut sqlite3_mem_methods, get: bool) -> c_int {
    if table.is_null() {
        return misuse("sqlite3_config requires an allocator method table");
    }
    if get {
        let mut backend = None;
        let result = main::sqlite3_config(LibraryConfig::GetMalloc(&mut backend));
        if result.is_ok() {
            unsafe { table.write(configured().map_or(DEFAULT, |methods| methods.0)) };
        }
        return code(result);
    }
    let table = unsafe { table.read() };
    let mut configured = CONFIGURED.lock().expect("C allocator configuration");
    let backend = if table.xMalloc.is_none() {
        None
    } else {
        if table.xFree.is_none()
            || table.xSize.is_none()
            || table.xRealloc.is_none()
            || table.xRoundup.is_none()
        {
            drop(configured);
            return misuse("incomplete C allocator method table");
        }
        let native = configured
            .as_ref()
            .map_or_else(configured_heap_backend, |old| Arc::clone(&old.native));
        Some(Arc::new(Lifecycle {
            methods: Methods(table),
            native,
        }))
    };
    let result = main::sqlite3_config(LibraryConfig::Malloc(
        backend
            .clone()
            .map(|backend| -> Arc<dyn HeapBackend> { backend }),
    ));
    if result.is_ok() {
        *configured = backend;
    }
    code(result)
}

#[derive(Debug)]
pub(crate) struct ForeignBlock {
    data: CallbackArg,
    tracked_size: Option<usize>,
    free: unsafe extern "C" fn(*mut c_void),
    methods: Methods,
}

pub(super) enum BlockSize {
    Known(usize),
    Query(CallbackArg, unsafe extern "C" fn(*mut c_void) -> c_int),
}

impl BlockSize {
    /// A queried allocation must remain live while calling its allocator.
    pub(super) unsafe fn read(self) -> usize {
        match self {
            Self::Known(size) => size,
            Self::Query(data, size) => usize::try_from(unsafe { size(data.get()) })
                .expect("negative C xSize"),
        }
    }
}

impl std::fmt::Debug for Methods {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("C allocator methods")
    }
}

impl Methods {
    fn request(self, size: c_int, previous: usize, limit: Option<i64>) -> Option<c_int> {
        let rounded = unsafe { self.0.xRoundup.expect("configured C xRoundup")(size) };
        if rounded < size {
            return None;
        }
        if let Some(hard_limit) = limit {
            let stats = status::global_status();
            stats.highwater(SQLITE_STATUS_MALLOC_SIZE, i64::from(size));
            let used = stats.value(SQLITE_STATUS_MEMORY_USED);
            if hard_limit > 0
                && used.saturating_sub(previous as i64) + i64::from(rounded) > hard_limit
            {
                return None;
            }
        }
        Some(rounded)
    }

    pub(super) fn allocate(self, size: u64) -> Option<ForeignBlock> {
        let size = allocation_size(size)?;
        let tracked = SQLITE3_CONFIG
            .read()
            .expect("SQLite configuration")
            .memory_status;
        let hard_limit = tracked.then(|| global_heap().hard_heap_limit(-1));
        let mutex = tracked.then(|| global_heap().malloc_mutex()).flatten();
        let guard = mutex.as_ref().map(MutexHandle::lock);
        let size = if tracked {
            self.request(size, 0, hard_limit)?
        } else {
            size
        };
        let data = unsafe { self.0.xMalloc.expect("configured C xMalloc")(size) };
        let data = CallbackArg(NonNull::new(data)?.as_ptr());
        let free = self.0.xFree.expect("configured C xFree");
        let actual =
            tracked.then(|| unsafe { self.0.xSize.expect("configured C xSize")(data.get()) });
        if actual.is_some_and(|actual| actual < size) || !data.get().cast::<u64>().is_aligned() {
            unsafe { free(data.get()) };
            drop(guard);
            log(
                ResultCode::MISUSE,
                b"C allocator returned an invalid buffer",
            );
            return None;
        }
        if let Some(actual) = actual {
            status::global_status().up(SQLITE_STATUS_MEMORY_USED, i64::from(actual));
            status::global_status().up(SQLITE_STATUS_MALLOC_COUNT, 1);
        }
        Some(ForeignBlock {
            data,
            tracked_size: actual.map(|size| size as usize),
            free,
            methods: self,
        })
    }
}

fn allocation_size(size: u64) -> Option<c_int> {
    (size != 0 && size <= SQLITE_MAX_ALLOCATION_SIZE as u64).then_some(size as c_int)
}

impl ForeignBlock {
    pub(super) fn size_query(&self) -> BlockSize {
        match self.tracked_size {
            Some(size) => BlockSize::Known(size),
            None => BlockSize::Query(self.data, self.methods.0.xSize.expect("configured C xSize")),
        }
    }

    pub(super) fn pointer(&self) -> *mut c_void {
        self.data.get()
    }

    pub(super) fn resize(&mut self, size: u64) -> bool {
        let Some(size) = allocation_size(size) else {
            return false;
        };
        let previous = unsafe { self.size_query().read() };
        let tracked = self.tracked_size.is_some();
        let hard_limit = tracked.then(|| global_heap().hard_heap_limit(-1));
        let mutex = tracked.then(|| global_heap().malloc_mutex()).flatten();
        let _guard = mutex.as_ref().map(MutexHandle::lock);
        let Some(size) = self.methods.request(size, previous, hard_limit) else {
            return false;
        };
        if size as usize == previous {
            return true;
        }
        let methods = self.methods.0;
        let pointer =
            unsafe { methods.xRealloc.expect("configured C xRealloc")(self.pointer(), size) };
        if pointer.is_null() {
            return false;
        }
        assert!(pointer.cast::<u64>().is_aligned(), "invalid C xRealloc buffer");
        if tracked {
            let actual = unsafe { methods.xSize.expect("configured C xSize")(pointer) };
            assert!(actual >= size, "undersized C xRealloc buffer");
            status::global_status().up(
                SQLITE_STATUS_MEMORY_USED,
                i64::from(actual) - previous as i64,
            );
            self.tracked_size = Some(actual as usize);
        }
        self.data = CallbackArg(pointer);
        true
    }
}

impl Drop for ForeignBlock {
    fn drop(&mut self) {
        let mutex = self.tracked_size.and_then(|_| global_heap().malloc_mutex());
        let _guard = mutex.as_ref().map(MutexHandle::lock);
        unsafe { (self.free)(self.pointer()) };
        if let Some(size) = self.tracked_size {
            status::global_status().down(SQLITE_STATUS_MEMORY_USED, size as i64);
            status::global_status().down(SQLITE_STATUS_MALLOC_COUNT, 1);
        }
    }
}

const HEADER: usize = 16;

fn layout(size: usize) -> Layout {
    Layout::from_size_align(size + HEADER, HEADER).expect("C allocator layout")
}

unsafe extern "C" fn default_malloc(size: c_int) -> *mut c_void {
    if size <= 0 {
        return ptr::null_mut();
    }
    let head = unsafe { alloc(layout(size as usize)) };
    if head.is_null() {
        return ptr::null_mut();
    }
    unsafe {
        head.cast::<c_int>().write(size);
        head.add(HEADER).cast()
    }
}

unsafe extern "C" fn default_free(data: *mut c_void) {
    let head = unsafe { data.cast::<u8>().sub(HEADER) };
    let size = unsafe { head.cast::<c_int>().read() };
    unsafe { dealloc(head, layout(size as usize)) };
}

unsafe extern "C" fn default_realloc(data: *mut c_void, size: c_int) -> *mut c_void {
    if size <= 0 {
        return ptr::null_mut();
    }
    let head = unsafe { data.cast::<u8>().sub(HEADER) };
    let previous = unsafe { head.cast::<c_int>().read() };
    let next = unsafe { realloc(head, layout(previous as usize), size as usize + HEADER) };
    if next.is_null() {
        return ptr::null_mut();
    }
    unsafe {
        next.cast::<c_int>().write(size);
        next.add(HEADER).cast()
    }
}

unsafe extern "C" fn default_size(data: *mut c_void) -> c_int {
    unsafe { data.cast::<u8>().sub(HEADER).cast::<c_int>().read() }
}

unsafe extern "C" fn default_roundup(size: c_int) -> c_int {
    size.checked_add(7).map_or(0, |size| size & !7)
}

unsafe extern "C" fn default_init(_: *mut c_void) -> c_int {
    ResultCode::OK.0
}

unsafe extern "C" fn default_shutdown(_: *mut c_void) {}

const DEFAULT: sqlite3_mem_methods = sqlite3_mem_methods {
    xMalloc: Some(default_malloc),
    xFree: Some(default_free),
    xRealloc: Some(default_realloc),
    xSize: Some(default_size),
    xRoundup: Some(default_roundup),
    xInit: Some(default_init),
    xShutdown: Some(default_shutdown),
    pAppData: ptr::null_mut(),
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sqlite3 as abi;
    use crate::sqlite3::{
        sqlite3_config, sqlite3_free, sqlite3_malloc, sqlite3_msize, sqlite3_realloc,
        sqlite3_shutdown, SQLITE_CONFIG_GETMALLOC, SQLITE_CONFIG_MALLOC, SQLITE_CONFIG_MEMSTATUS,
        SQLITE_OK,
    };
    use std::cell::Cell;
    use std::mem::MaybeUninit;

    thread_local! {
        static ALLOCATED: Cell<*mut c_void> = const { Cell::new(ptr::null_mut()) };
        static REQUEST: Cell<c_int> = const { Cell::new(0) };
        static ROUNDUPS: Cell<usize> = const { Cell::new(0) };
        static SIZE_CALLS: Cell<usize> = const { Cell::new(0) };
        static RESIZE_LIMIT: Cell<c_int> = const { Cell::new(256) };
    }

    unsafe extern "C" fn allocate(size: c_int) -> *mut c_void {
        REQUEST.set(size);
        if !ALLOCATED.get().is_null() {
            return ptr::null_mut();
        }
        let data = unsafe { default_malloc(size) };
        ALLOCATED.set(data);
        data
    }

    unsafe extern "C" fn roundup(size: c_int) -> c_int {
        ROUNDUPS.set(ROUNDUPS.get() + 1);
        unsafe { default_roundup(size) }
    }

    unsafe extern "C" fn actual_size(data: *mut c_void) -> c_int {
        SIZE_CALLS.set(SIZE_CALLS.get() + 1);
        unsafe { default_size(data) }
    }

    unsafe extern "C" fn release(data: *mut c_void) {
        assert_eq!(ALLOCATED.replace(ptr::null_mut()), data);
        unsafe { default_free(data) };
    }

    unsafe extern "C" fn resize(data: *mut c_void, size: c_int) -> *mut c_void {
        assert_eq!(ALLOCATED.get(), data);
        if size > RESIZE_LIMIT.get() {
            return ptr::null_mut();
        }
        let resized = unsafe { default_realloc(data, size) };
        assert!(!resized.is_null());
        ALLOCATED.set(resized);
        resized
    }

    unsafe extern "C" fn initialize(arg: *mut c_void) -> c_int {
        unsafe { &*arg.cast::<Cell<c_int>>() }.set(1);
        SQLITE_OK
    }

    unsafe extern "C" fn shutdown(arg: *mut c_void) {
        unsafe { &*arg.cast::<Cell<c_int>>() }.set(2);
    }

    #[test]
    fn configured_allocator_owns_public_buffers_and_failed_realloc_preserves_them() {
        const CHILD: &str = "SQLITE_CAPI_ALLOCATOR_CHILD";
        const TEST: &str = "library::allocator_config::tests::configured_allocator_owns_public_buffers_and_failed_realloc_preserves_them";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", TEST])
                .env(CHILD, "1")
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }

        unsafe {
            let mut methods = MaybeUninit::<sqlite3_mem_methods>::uninit();
            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_GETMALLOC, methods.as_mut_ptr()),
                SQLITE_OK
            );
            let lifecycle = Cell::new(0);
            let mut custom = sqlite3_mem_methods {
                xMalloc: Some(allocate),
                xFree: Some(release),
                xRealloc: Some(resize),
                xRoundup: Some(roundup),
                xSize: Some(actual_size),
                xInit: Some(initialize),
                xShutdown: Some(shutdown),
                pAppData: ptr::from_ref(&lifecycle).cast_mut().cast(),
            };
            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_MALLOC, ptr::from_mut(&mut custom)),
                SQLITE_OK
            );
            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_GETMALLOC, methods.as_mut_ptr()),
                SQLITE_OK
            );
            assert_eq!(methods.assume_init().pAppData, custom.pAppData);

            let data = sqlite3_malloc(19);
            assert_ne!(data, ptr::null_mut());
            assert_eq!(ALLOCATED.get(), data);
            assert_eq!(lifecycle.get(), 1);
            assert_eq!(sqlite3_msize(data), 24);
            data.cast::<u8>().write(97);
            assert!(sqlite3_realloc(data, 500).is_null());
            assert_eq!(data.cast::<u8>().read(), 97);
            let data = sqlite3_realloc(data, 40);
            assert_eq!(ALLOCATED.get(), data);
            assert_eq!(sqlite3_msize(data), 40);
            assert_eq!(data.cast::<u8>().read(), 97);
            sqlite3_free(data);
            assert!(ALLOCATED.get().is_null());
            assert_eq!(sqlite3_shutdown(), SQLITE_OK);
            assert_eq!(lifecycle.get(), 2);

            assert_eq!(sqlite3_config(SQLITE_CONFIG_MEMSTATUS, 0), SQLITE_OK);
            ROUNDUPS.set(0);
            SIZE_CALLS.set(0);
            let data = sqlite3_malloc(17);
            assert!(!data.is_null());
            assert_eq!((REQUEST.get(), ROUNDUPS.get(), SIZE_CALLS.get()), (17, 0, 0));
            let data = sqlite3_realloc(data, 25);
            assert!(!data.is_null());
            assert_eq!((ROUNDUPS.get(), SIZE_CALLS.get()), (1, 1));
            assert_eq!(sqlite3_msize(data), 32);
            sqlite3_free(data);

            let mut db = ptr::null_mut();
            assert_eq!(abi::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let exec = |sql: &std::ffi::CStr| {
                abi::sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut())
            };
            assert_eq!(exec(c"CREATE TABLE t(data)"), SQLITE_OK);
            let mut size = 0;
            let image = abi::sqlite3_serialize(db, ptr::null(), &mut size, 0);
            assert!(!image.is_null());
            assert_eq!(
                abi::sqlite3_deserialize(
                    db,
                    ptr::null(),
                    image,
                    size,
                    size,
                    (abi::SQLITE_DESERIALIZE_FREEONCLOSE | abi::SQLITE_DESERIALIZE_RESIZEABLE) as u32,
                ),
                SQLITE_OK
            );
            let mut size_after = 0;
            let current_image = |size| {
                abi::sqlite3_serialize(db, ptr::null(), size, abi::SQLITE_SERIALIZE_NOCOPY as u32)
            };
            assert_eq!(current_image(&mut size_after), image);
            let insert = c"INSERT INTO t VALUES (zeroblob(65536))";
            let roundup_before = ROUNDUPS.get();
            assert_ne!(exec(insert), SQLITE_OK);
            assert!(ROUNDUPS.get() > roundup_before);
            assert_eq!(current_image(&mut size_after), image);
            assert_eq!(size_after, size);
            assert_eq!(ALLOCATED.get(), image.cast());

            RESIZE_LIMIT.set(c_int::MAX);
            assert_eq!(exec(insert), SQLITE_OK);
            assert_eq!(current_image(&mut size_after).cast(), ALLOCATED.get());
            assert!(size_after > size);
            assert_eq!(abi::sqlite3_close(db), SQLITE_OK);
            assert!(ALLOCATED.get().is_null());
            assert_eq!(sqlite3_shutdown(), SQLITE_OK);
        }
    }
}
