//! C page-cache method tables and callback-owned page buffers.

use crate::library::{code, log, misuse, CallbackArg};
use crate::sqlite3::{sqlite3_pcache, sqlite3_pcache_methods2, sqlite3_pcache_page};
use core::sqliteint::{DbError, DbResult, ResultCode};
use engine::main::part_01::{self as main, LibraryConfig};
use std::collections::HashMap;
use std::ffi::{c_int, c_void};
use std::ptr;
use std::slice;
use std::sync::{Arc, Mutex};
use storage::pager::Pgno;
use storage::pcache::{CacheBackend, CacheBackendFactory, Create};
use storage::pcache1::default_backend;

#[derive(Clone, Copy)]
struct Methods {
    table: sqlite3_pcache_methods2,
}

// The record is immutable. pArg remains owned and synchronized by the application.
unsafe impl Send for Methods {}
unsafe impl Sync for Methods {}

impl Methods {
    fn new(table: sqlite3_pcache_methods2) -> DbResult<Self> {
        if table.xCreate.is_none()
            || table.xCachesize.is_none()
            || table.xPagecount.is_none()
            || table.xFetch.is_none()
            || table.xUnpin.is_none()
            || table.xRekey.is_none()
            || table.xTruncate.is_none()
            || table.xDestroy.is_none()
            || table.xShrink.is_none()
        {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "incomplete C page-cache method table",
            ));
        }
        Ok(Self { table })
    }

    fn callback(&self, run: impl FnOnce(&sqlite3_pcache_methods2) -> c_int) -> DbResult<()> {
        let rc = ResultCode(run(&self.table));
        if rc == ResultCode::OK {
            Ok(())
        } else {
            Err(DbError::new(rc, main::sqlite3_errstr(rc)))
        }
    }
}

impl CacheBackendFactory for Methods {
    fn initialize(&self) -> DbResult<()> {
        self.callback(|table| unsafe { table.xInit.expect("C page-cache init")(table.pArg) })
    }

    fn shutdown(&self) {
        if let Some(shutdown) = self.table.xShutdown {
            unsafe { shutdown(self.table.pArg) };
        }
    }

    fn create(
        &self,
        page_size: usize,
        extra_size: usize,
        purgeable: bool,
    ) -> DbResult<Box<dyn CacheBackend>> {
        let size = |size| {
            c_int::try_from(size)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "C page-cache dimensions exceed int"))
        };
        let create = self.table.xCreate.expect("C page-cache create");
        let cache = unsafe { create(size(page_size)?, size(extra_size)?, purgeable.into()) };
        if cache.is_null() {
            return Err(DbError::new(
                ResultCode::NOMEM,
                "C page-cache creation failed",
            ));
        }
        Ok(Box::new(ForeignCache {
            methods: *self,
            cache: CallbackArg(cache.cast()),
            page_size,
            extra_size,
            pinned: HashMap::new(),
        }))
    }
}

struct ForeignCache {
    methods: Methods,
    cache: CallbackArg,
    page_size: usize,
    extra_size: usize,
    pinned: HashMap<Pgno, CallbackArg>,
}

impl ForeignCache {
    fn cache(&self) -> *mut sqlite3_pcache {
        self.cache.get().cast()
    }
}

impl Drop for ForeignCache {
    fn drop(&mut self) {
        unsafe { self.methods.table.xDestroy.expect("C page-cache destroy")(self.cache()) };
    }
}

impl CacheBackend for ForeignCache {
    fn set_limit(&mut self, pages: usize) {
        let pages = c_int::try_from(pages).unwrap_or(c_int::MAX);
        unsafe { self.methods.table.xCachesize.expect("C page-cache limit")(self.cache(), pages) };
    }

    fn page_count(&self) -> usize {
        let count = unsafe { self.methods.table.xPagecount.expect("C page count")(self.cache()) };
        usize::try_from(count).unwrap_or_else(|_| {
            misuse("C page cache returned a negative page count");
            0
        })
    }

    fn fetch(&mut self, pgno: Pgno, create: Create) -> DbResult<bool> {
        let current = self.pinned.get(&pgno).copied();
        if current.is_none() && self.pinned.try_reserve(1).is_err() {
            return if create == Create::Force {
                Err(DbError::new(
                    ResultCode::NOMEM,
                    "cannot track a pinned C cache page",
                ))
            } else {
                Ok(false)
            };
        }
        let table = &self.methods.table;
        let page =
            unsafe { table.xFetch.expect("C page fetch")(self.cache(), pgno, create as c_int) };
        if let Some(current) = current {
            return if current.get() == page.cast() {
                Ok(true)
            } else {
                Err(DbError::new(
                    ResultCode::MISUSE,
                    "C page cache changed a pinned page",
                ))
            };
        }
        if page.is_null() {
            return Ok(false);
        }
        // A new or recycled C page guarantees only that the first word of
        // pExtra is zero. Initialize the rest before lending Rust slices.
        unsafe {
            let sqlite3_pcache_page { pBuf, pExtra } = page.read();
            if pBuf.is_null() || pExtra.is_null() {
                table.xUnpin.expect("C page unpin")(self.cache(), page, 1);
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "C page cache returned null storage",
                ));
            }
            if pExtra.cast::<u16>().read_unaligned() == 0 {
                pBuf.cast::<u8>().write_bytes(0, self.page_size);
                pExtra.cast::<u8>().write_bytes(0, self.extra_size);
            }
        }
        self.pinned.insert(pgno, CallbackArg(page.cast()));
        Ok(true)
    }

    fn with_page(&mut self, pgno: Pgno, access: &mut dyn FnMut(&mut [u8], &mut [u8])) {
        let page = self.pinned[&pgno].get().cast::<sqlite3_pcache_page>();
        // The application guarantees exclusive, non-overlapping storage
        // until xUnpin, xTruncate or xDestroy.
        unsafe {
            let sqlite3_pcache_page { pBuf, pExtra } = page.read();
            access(
                slice::from_raw_parts_mut(pBuf.cast(), self.page_size),
                slice::from_raw_parts_mut(pExtra.cast(), self.extra_size),
            );
        }
    }

    fn unpin(&mut self, pgno: Pgno, discard: bool) {
        let page = self.pinned.remove(&pgno).expect("pinned C cache page");
        let unpin = self.methods.table.xUnpin.expect("C page unpin");
        unsafe { unpin(self.cache(), page.get().cast(), discard.into()) };
    }

    fn reserve_rekey(&mut self) -> DbResult<()> {
        self.pinned.try_reserve(1)?;
        Ok(())
    }

    fn rekey(&mut self, old: Pgno, new: Pgno) {
        let page = self.pinned.remove(&old).expect("pinned C cache page");
        let rekey = self.methods.table.xRekey.expect("C page rekey");
        unsafe { rekey(self.cache(), page.get().cast(), old, new) };
        self.pinned.insert(new, page);
    }

    fn truncate(&mut self, first: Pgno) {
        self.pinned.retain(|&pgno, _| pgno < first);
        unsafe { self.methods.table.xTruncate.expect("C cache truncate")(self.cache(), first) };
    }

    fn shrink(&mut self) {
        unsafe { self.methods.table.xShrink.expect("C cache shrink")(self.cache()) };
    }
}

static CONFIGURED: Mutex<Option<Arc<Methods>>> = Mutex::new(None);

struct DefaultCache {
    backend: Box<dyn CacheBackend>,
    pinned: HashMap<Pgno, Box<DefaultPage>>,
    size: usize,
    extra: usize,
}

struct DefaultPage {
    abi: sqlite3_pcache_page,
    bytes: Vec<u8>,
}

unsafe fn default_cache<'a>(cache: *mut sqlite3_pcache) -> &'a mut DefaultCache {
    unsafe { &mut *cache.cast() }
}

unsafe extern "C" fn default_init(_: *mut c_void) -> c_int {
    code(default_backend().initialize())
}

unsafe extern "C" fn default_shutdown(_: *mut c_void) {
    default_backend().shutdown();
}

unsafe extern "C" fn default_create(
    size: c_int,
    extra: c_int,
    purgeable: c_int,
) -> *mut sqlite3_pcache {
    let (Ok(size), Ok(extra)) = (usize::try_from(size), usize::try_from(extra)) else {
        misuse("negative page-cache dimensions");
        return ptr::null_mut();
    };
    match default_backend().create(size, extra, purgeable != 0) {
        Ok(backend) => Box::into_raw(Box::new(DefaultCache {
            backend, pinned: HashMap::new(), size, extra,
        })).cast(),
        Err(error) => {
            log(error.code, error.message_bytes());
            ptr::null_mut()
        }
    }
}

unsafe extern "C" fn default_limit(cache: *mut sqlite3_pcache, limit: c_int) {
    unsafe { default_cache(cache) }.backend.set_limit(limit.max(0) as usize);
}

unsafe extern "C" fn default_count(cache: *mut sqlite3_pcache) -> c_int {
    c_int::try_from(unsafe { default_cache(cache) }.backend.page_count()).unwrap_or(c_int::MAX)
}

unsafe extern "C" fn default_fetch(
    cache: *mut sqlite3_pcache,
    key: Pgno,
    create: c_int,
) -> *mut sqlite3_pcache_page {
    let cache = unsafe { default_cache(cache) };
    if let Some(page) = cache.pinned.get_mut(&key) {
        return ptr::from_mut(&mut page.abi);
    }
    let create = match create {
        0 => Create::Lookup,
        1 => Create::Easy,
        2 => Create::Force,
        _ => {
            misuse("invalid page-cache fetch flag");
            return ptr::null_mut();
        }
    };
    let mut bytes = Vec::new();
    let Some(len) = cache.size.checked_add(cache.extra) else {
        return ptr::null_mut();
    };
    if cache.pinned.try_reserve(1).is_err() || bytes.try_reserve_exact(len).is_err() {
        return ptr::null_mut();
    }
    match cache.backend.fetch(key, create) {
        Ok(true) => {
            // The native backend lends slices only during with_page. Keep
            // separate, stable buffers for C for the full lifetime of the pin.
            cache.backend.with_page(key, &mut |data, extra| {
                bytes.extend_from_slice(data);
                bytes.extend_from_slice(extra);
            });
            let data = bytes.as_mut_ptr();
            let mut page = Box::new(DefaultPage {
                abi: sqlite3_pcache_page {
                    pBuf: data.cast(),
                    pExtra: unsafe { data.add(cache.size) }.cast(),
                },
                bytes,
            });
            let pointer = ptr::from_mut(&mut page.abi);
            cache.pinned.insert(key, page);
            pointer
        }
        Ok(false) => ptr::null_mut(),
        Err(error) => {
            log(error.code, error.message_bytes());
            ptr::null_mut()
        }
    }
}

unsafe extern "C" fn default_unpin(cache: *mut sqlite3_pcache, page: *mut sqlite3_pcache_page, discard: c_int) {
    let cache = unsafe { default_cache(cache) };
    let key = cache.pinned.iter().find_map(|(&key, record)| ptr::eq(&record.abi, page).then_some(key));
    if let Some(key) = key {
        let record = cache.pinned.remove(&key).expect("identified cache page");
        if discard == 0 {
            let (body, header) = record.bytes.split_at(cache.size);
            cache.backend.with_page(key, &mut |data, extra| {
                data.copy_from_slice(body);
                extra.copy_from_slice(header);
            });
        }
        cache.backend.unpin(key, discard != 0);
    } else {
        misuse("cannot unpin an unrecognized page-cache page");
    }
}

unsafe extern "C" fn default_rekey(
    cache: *mut sqlite3_pcache,
    page: *mut sqlite3_pcache_page,
    old: Pgno,
    new: Pgno,
) {
    let cache = unsafe { default_cache(cache) };
    if !cache.pinned.get(&old).is_some_and(|record| ptr::eq(&record.abi, page)) {
        misuse("cannot rekey an unrecognized page-cache page");
        return;
    }
    if old == new {
        return;
    }
    if cache.pinned.contains_key(&new) {
        misuse("cannot replace a pinned page-cache page");
        return;
    }
    match cache.backend.fetch(new, Create::Lookup) {
        Ok(true) => cache.backend.unpin(new, true),
        Ok(false) => {}
        Err(error) => {
            log(error.code, error.message_bytes());
            return;
        }
    }
    let record = cache.pinned.remove(&old).expect("identified cache page");
    cache.backend.rekey(old, new);
    cache.pinned.insert(new, record);
}

unsafe extern "C" fn default_truncate(cache: *mut sqlite3_pcache, first: Pgno) {
    let cache = unsafe { default_cache(cache) };
    cache.pinned.retain(|&key, _| key < first);
    cache.backend.truncate(first);
}

unsafe extern "C" fn default_destroy(cache: *mut sqlite3_pcache) {
    drop(unsafe { Box::from_raw(cache.cast::<DefaultCache>()) });
}

unsafe extern "C" fn default_shrink(cache: *mut sqlite3_pcache) {
    unsafe { default_cache(cache) }.backend.shrink();
}

const DEFAULT_METHODS: sqlite3_pcache_methods2 = sqlite3_pcache_methods2 {
    iVersion: 1,
    pArg: ptr::null_mut(),
    xInit: Some(default_init),
    xShutdown: Some(default_shutdown),
    xCreate: Some(default_create),
    xCachesize: Some(default_limit),
    xPagecount: Some(default_count),
    xFetch: Some(default_fetch),
    xUnpin: Some(default_unpin),
    xRekey: Some(default_rekey),
    xTruncate: Some(default_truncate),
    xDestroy: Some(default_destroy),
    xShrink: Some(default_shrink),
};

pub(super) unsafe fn configure(methods: *mut sqlite3_pcache_methods2, get: bool) -> c_int {
    if methods.is_null() {
        return misuse("sqlite3_config requires a page-cache method table");
    }
    let result = (|| -> DbResult<()> {
        if get {
            let mut active = None;
            main::sqlite3_config(LibraryConfig::GetPageCache(&mut active))?;
            let active = active.expect("effective page-cache backend");
            let configured = CONFIGURED.lock().expect("C page-cache configuration");
            let table = configured
                .as_ref()
                .filter(|methods| {
                    let backend = Arc::clone(*methods);
                    let backend: Arc<dyn CacheBackendFactory> = backend;
                    Arc::ptr_eq(&backend, &active)
                })
                .map(|methods| methods.table)
                .or_else(|| Arc::ptr_eq(&active, &default_backend()).then_some(DEFAULT_METHODS))
                .ok_or_else(|| DbError::new(ResultCode::ERROR, "active page cache has no C table"))?;
            unsafe { methods.write(table) };
        } else {
            let table = unsafe { methods.read() };
            let registered = if table.xInit.is_some() {
                Some(Arc::new(Methods::new(table)?))
            } else {
                None
            };
            let backend = registered
                .clone()
                .map(|methods| -> Arc<dyn CacheBackendFactory> { methods });
            main::sqlite3_config(LibraryConfig::PageCache(backend))?;
            *CONFIGURED.lock().expect("C page-cache configuration") = registered;
        }
        Ok(())
    })();
    if let Err(error) = &result {
        log(error.code, error.message_bytes());
    }
    code(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sqlite3::{
        sqlite3_close, sqlite3_config, sqlite3_exec, sqlite3_open, sqlite3_shutdown,
        SQLITE_CONFIG_GETPCACHE2, SQLITE_CONFIG_PCACHE2, SQLITE_MISUSE, SQLITE_OK,
    };
    use std::cell::Cell;
    use std::ffi::{c_uint, c_void};
    use std::mem::MaybeUninit;
    use std::ptr;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    static LIVE: AtomicUsize = AtomicUsize::new(0);
    static FETCHED: AtomicUsize = AtomicUsize::new(0);

    struct TestCache {
        sizes: (usize, usize),
        pages: HashMap<c_uint, *mut TestPage>,
    }

    #[repr(C)]
    struct TestPage {
        base: sqlite3_pcache_page,
        _bytes: Box<[MaybeUninit<u8>]>,
    }

    impl Drop for TestCache {
        fn drop(&mut self) {
            for page in self.pages.values() {
                drop(unsafe { Box::from_raw(*page) });
            }
        }
    }

    unsafe extern "C" fn init(arg: *mut c_void) -> c_int {
        unsafe { &*arg.cast::<Cell<u32>>() }.set(1);
        SQLITE_OK
    }

    unsafe extern "C" fn shutdown(arg: *mut c_void) {
        assert_eq!(LIVE.load(Relaxed), 0);
        unsafe { &*arg.cast::<Cell<u32>>() }.set(2);
    }

    unsafe extern "C" fn create(page: c_int, extra: c_int, _: c_int) -> *mut sqlite3_pcache {
        LIVE.fetch_add(1, Relaxed);
        Box::into_raw(Box::new(TestCache {
            sizes: (page as usize, extra as usize),
            pages: HashMap::new(),
        }))
        .cast()
    }

    unsafe extern "C" fn limit(_: *mut sqlite3_pcache, _: c_int) {}

    unsafe extern "C" fn count(cache: *mut sqlite3_pcache) -> c_int {
        unsafe { (&*cache.cast::<TestCache>()).pages.len() as c_int }
    }

    unsafe extern "C" fn fetch(
        cache: *mut sqlite3_pcache,
        page: c_uint,
        flag: c_int,
    ) -> *mut sqlite3_pcache_page {
        let cache = unsafe { &mut *cache.cast::<TestCache>() };
        FETCHED.fetch_add(1, Relaxed);
        if let Some(&page) = cache.pages.get(&page) {
            return page.cast();
        }
        if flag == 0 {
            return ptr::null_mut();
        }
        let (size, extra) = cache.sizes;
        let mut bytes = Box::new_uninit_slice(size + extra);
        let data = bytes.as_mut_ptr();
        let header = unsafe { data.add(size) };
        unsafe { header.write_bytes(0, size_of::<usize>()) };
        let allocation = Box::into_raw(Box::new(TestPage {
            base: sqlite3_pcache_page {
                pBuf: data.cast(),
                pExtra: header.cast(),
            },
            _bytes: bytes,
        }));
        cache.pages.insert(page, allocation);
        allocation.cast()
    }

    unsafe extern "C" fn unpin(
        cache: *mut sqlite3_pcache,
        page: *mut sqlite3_pcache_page,
        discard: c_int,
    ) {
        if discard != 0 {
            let cache = unsafe { &mut *cache.cast::<TestCache>() };
            cache.pages.retain(|_, allocation| {
                let keep = allocation.cast::<sqlite3_pcache_page>() != page;
                if !keep {
                    drop(unsafe { Box::from_raw(*allocation) });
                }
                keep
            });
        }
    }

    unsafe extern "C" fn rekey(
        cache: *mut sqlite3_pcache,
        page: *mut sqlite3_pcache_page,
        old: c_uint,
        new: c_uint,
    ) {
        let cache = unsafe { &mut *cache.cast::<TestCache>() };
        assert_eq!(cache.pages.remove(&old), Some(page.cast()));
        assert!(cache.pages.insert(new, page.cast()).is_none());
    }

    unsafe extern "C" fn truncate(cache: *mut sqlite3_pcache, first: c_uint) {
        let cache = unsafe { &mut *cache.cast::<TestCache>() };
        cache.pages.retain(|&pgno, page| {
            if pgno < first {
                true
            } else {
                drop(unsafe { Box::from_raw(*page) });
                false
            }
        });
    }

    unsafe extern "C" fn destroy(cache: *mut sqlite3_pcache) {
        drop(unsafe { Box::from_raw(cache.cast::<TestCache>()) });
        LIVE.fetch_sub(1, Relaxed);
    }

    unsafe extern "C" fn shrink(_: *mut sqlite3_pcache) {}

    #[test]
    fn configured_c_page_cache_serves_sql_and_owns_its_lifecycle() {
        const CHILD: &str = "SQLITE_CAPI_PCACHE_TEST_CHILD";
        const TEST: &str = "variadic::page_cache::tests::configured_c_page_cache_serves_sql_and_owns_its_lifecycle";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", TEST])
                .env(CHILD, "1")
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }

        let lifecycle = Cell::new(0u32);
        let mut methods = sqlite3_pcache_methods2 {
            iVersion: 1,
            pArg: ptr::from_ref(&lifecycle).cast_mut().cast(),
            xInit: Some(init),
            xShutdown: Some(shutdown),
            xCreate: Some(create),
            xCachesize: Some(limit),
            xPagecount: Some(count),
            xFetch: Some(fetch),
            xUnpin: Some(unpin),
            xRekey: Some(rekey),
            xTruncate: Some(truncate),
            xDestroy: Some(destroy),
            xShrink: Some(shrink),
        };
        unsafe {
            let mut default = MaybeUninit::<sqlite3_pcache_methods2>::uninit();
            assert_eq!(sqlite3_config(SQLITE_CONFIG_GETPCACHE2, default.as_mut_ptr()), SQLITE_OK);
            let default = default.assume_init();
            assert_eq!(default.xInit.unwrap()(default.pArg), SQLITE_OK);
            let cache = default.xCreate.unwrap()(1024, 64, 1);
            assert!(!cache.is_null());
            default.xCachesize.unwrap()(cache, 8);
            let fetch = default.xFetch.unwrap();
            let page = fetch(cache, 7, 2);
            assert!(!page.is_null());
            (*page).pBuf.cast::<u8>().write(65);
            (*page).pExtra.cast::<u8>().write(12);
            default.xRekey.unwrap()(cache, page, 7, 8);
            default.xUnpin.unwrap()(cache, page, 0);
            assert!(fetch(cache, 7, 0).is_null());
            let page = fetch(cache, 8, 0);
            assert!(!page.is_null());
            assert_eq!((*page).pBuf.cast::<u8>().read(), 65);
            assert_eq!((*page).pExtra.cast::<u8>().read(), 12);
            default.xUnpin.unwrap()(cache, page, 1);
            assert_eq!(default.xPagecount.unwrap()(cache), 0);
            default.xDestroy.unwrap()(cache);
            default.xShutdown.unwrap()(default.pArg);

            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_PCACHE2, ptr::from_mut(&mut methods)),
                SQLITE_OK
            );
            let arg = methods.pArg;
            methods.pArg = ptr::null_mut();
            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_GETPCACHE2, ptr::from_mut(&mut methods)),
                SQLITE_OK
            );
            assert_eq!(methods.pArg, arg);
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(lifecycle.get(), 1);
            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_GETPCACHE2, ptr::from_mut(&mut methods)),
                SQLITE_MISUSE
            );
            let sql = c"CREATE TABLE t(x); INSERT INTO t VALUES (1), (2); SELECT sum(x) FROM t";
            let mut sum_matches = false;
            unsafe extern "C" fn result(
                arg: *mut c_void,
                _: c_int,
                values: *mut *mut std::ffi::c_char,
                _: *mut *mut std::ffi::c_char,
            ) -> c_int {
                let sum = unsafe { crate::library::c_bytes(values.read()) };
                unsafe { arg.cast::<bool>().write(sum == Some(b"3")) };
                0
            }
            assert_eq!(
                sqlite3_exec(
                    db,
                    sql.as_ptr(),
                    Some(result),
                    ptr::from_mut(&mut sum_matches).cast(),
                    ptr::null_mut()
                ),
                SQLITE_OK
            );
            assert!(sum_matches);
            assert!(FETCHED.load(Relaxed) > 0);
            assert_eq!(sqlite3_close(db), SQLITE_OK);
            assert_eq!(sqlite3_shutdown(), SQLITE_OK);
            assert_eq!(lifecycle.get(), 2);
            methods.xInit = None;
            assert_eq!(
                sqlite3_config(SQLITE_CONFIG_PCACHE2, ptr::from_mut(&mut methods)),
                SQLITE_OK
            );
        }
    }
}
