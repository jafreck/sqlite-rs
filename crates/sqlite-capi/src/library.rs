//! Process-wide C entry points backed by the native library.

use crate::sqlite3::{
    sqlite3_data_directory, sqlite3_temp_directory, DestructorCallback, SQLITE_ABORT_ROLLBACK,
};
use core::malloc::{self, Allocation};
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::random::{self, EntropySource};
use core::sqliteint::{DbResult, FuncDestructor, ResultCode};
use core::{status, util};
use engine::main::{part_01 as main, part_02};
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_uint, c_void, CStr, CString, OsStr};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::ptr;
use std::sync::{LazyLock, Mutex};

#[path = "allocator_config.rs"]
pub(crate) mod allocator_config;

pub(super) fn code(result: DbResult<()>) -> c_int {
    result.map_or_else(|error| error.code.0, |()| ResultCode::OK.0)
}

pub(super) fn misuse(message: &'static str) -> c_int {
    log(ResultCode::MISUSE, message.as_bytes());
    ResultCode::MISUSE.0
}

pub(super) fn log(code: ResultCode, message: &[u8]) {
    sqlite3_log(
        code,
        b"%s",
        &[PrintfArg::Text(Some(message))],
        &mut PrintfContext::default(),
    )
    .expect("fixed log format");
}

static C_TEMP_OVERRIDE: Mutex<bool> = Mutex::new(false);

pub(super) fn import_temp_directory() -> Option<PathBuf> {
    // Applications must serialize direct writes against all SQLite activity.
    let mut overridden = C_TEMP_OVERRIDE.lock().expect("C temporary directory setting");
    let native = main::sqlite3_temp_directory();
    if let Some(path) = unsafe { c_bytes(sqlite3_temp_directory) } {
        let path = Path::new(OsStr::from_bytes(path));
        *overridden = true;
        if native.as_deref() != Some(path) {
            let path = path.to_path_buf();
            main::set_sqlite3_temp_directory(Some(path.clone()));
            return Some(path);
        }
    } else if std::mem::take(&mut *overridden) {
        main::set_sqlite3_temp_directory(None);
        return None;
    }
    native
}

pub(super) fn publish_temp_directory(previous: Option<&Path>) {
    let current = main::sqlite3_temp_directory();
    if current.as_deref() == previous {
        return;
    }
    let bytes = current.as_deref().map(|path| path.as_os_str().as_bytes());
    let old = {
        let mut overridden = C_TEMP_OVERRIDE.lock().expect("C temporary directory setting");
        if unsafe { c_bytes(sqlite3_temp_directory) } == bytes {
            return;
        }
        *overridden = false;
        unsafe { ptr::replace(&raw mut sqlite3_temp_directory, ptr::null_mut()) }
    };
    unsafe { sqlite3_free(old.cast()) };

    let replacement = bytes.map_or(ptr::null_mut(), alloc_string);
    let mut overridden = C_TEMP_OVERRIDE.lock().expect("C temporary directory setting");
    *overridden = !replacement.is_null();
    unsafe { sqlite3_temp_directory = replacement };
    if replacement.is_null() && bytes.is_some() {
        // This is a global allocation, not part of the PRAGMA's result.
        main::set_sqlite3_temp_directory(None);
    }
}

pub(super) fn initialize_platform() -> DbResult<()> {
    crate::extensions::install_loader()?;
    import_temp_directory();
    #[cfg(target_os = "macos")]
    {
        use std::fs::File;
        use std::io;
        use std::os::fd::{AsFd, AsRawFd};
        use std::sync::OnceLock;
        use vfs::os_unix::part_01::install_builtin_unix_file_sync;

        unsafe extern "C" {
            fn fsync(fd: c_int) -> c_int;
        }

        fn sync(file: &File, full: bool) -> io::Result<()> {
            // Both Rust std sync methods use F_FULLFSYNC on Darwin.
            if full && file.sync_all().is_ok() {
                return Ok(());
            }
            // The borrowed descriptor remains valid for the synchronous call.
            if unsafe { fsync(file.as_fd().as_raw_fd()) } == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        }

        static INSTALLED: OnceLock<DbResult<()>> = OnceLock::new();
        INSTALLED
            .get_or_init(|| install_builtin_unix_file_sync(sync))
            .clone()
    }
    #[cfg(not(target_os = "macos"))]
    Ok(())
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_os_init() -> c_int {
    code(initialize_platform().and_then(|()| vfs::os::sqlite3_os_init()))
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_os_end() -> c_int {
    vfs::os::sqlite3_os_end();
    ResultCode::OK.0
}

/// The caller supplies a C string that is valid for the duration of the borrow.
pub(super) unsafe fn c_bytes<'a>(text: *const c_char) -> Option<&'a [u8]> {
    if text.is_null() {
        None
    } else {
        Some(unsafe { CStr::from_ptr(text) }.to_bytes())
    }
}

pub(super) unsafe fn c_utf16<'a>(text: *const c_void) -> Option<&'a [u8]> {
    if text.is_null() {
        return None;
    }
    let mut units = 0;
    let text = text.cast::<u16>();
    while unsafe { text.add(units).read_unaligned() } != 0 {
        units += 1;
    }
    Some(unsafe { std::slice::from_raw_parts(text.cast(), units * 2) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_compileoption_used(option: *const c_char) -> c_int {
    c_int::from(unsafe { c_bytes(option) }.is_some_and(part_02::sqlite3_compileoption_used))
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_compileoption_get(index: c_int) -> *const c_char {
    static OPTIONS: LazyLock<Vec<CString>> = LazyLock::new(|| {
        core::ctime::compile_options()
            .iter()
            .map(|&name| CString::new(name).expect("compile option has no NUL bytes"))
            .collect()
    });
    usize::try_from(index).ok()
        .and_then(|index| OPTIONS.get(index))
        .map_or(ptr::null(), |option| option.as_ptr())
}

pub(super) fn terminated(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(bytes.len() + 1)?;
    buffer.extend_from_slice(bytes);
    buffer.push(0);
    Ok(buffer)
}

pub(super) fn alloc_string(bytes: &[u8]) -> *mut c_char {
    let text = sqlite3_malloc64(bytes.len() as u64 + 1).cast::<c_char>();
    if !text.is_null() {
        // The SQLite allocation is writable for the requested size.
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), text.cast(), bytes.len());
            text.add(bytes.len()).write(0);
        }
    }
    text
}

#[derive(Clone, Copy, Debug)]
pub(super) struct CallbackArg(pub(super) *mut c_void);

// SQLite does not dereference this pointer. The caller is responsible for
// keeping the opaque argument valid for callbacks on the connection's thread.
unsafe impl Send for CallbackArg {}
unsafe impl Sync for CallbackArg {}

impl CallbackArg {
    pub(super) fn get(self) -> *mut c_void {
        self.0
    }

    pub(super) fn destructor(self, callback: Option<DestructorCallback>) -> Option<FuncDestructor> {
        callback.map(|callback| FuncDestructor::new(move || unsafe { callback(self.get()) }))
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_initialize() -> c_int {
    code(initialize_platform().and_then(|()| main::sqlite3_initialize()))
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_threadsafe() -> c_int {
    main::sqlite3_threadsafe()
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_global_recover() -> c_int {
    part_02::sqlite3_global_recover().0
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_memory_alarm(
    _alarm: Option<unsafe extern "C" fn(*mut c_void, i64, c_int)>,
    _arg: *mut c_void,
    threshold: i64,
) -> c_int {
    malloc::sqlite3_memory_alarm(None, threshold).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_randomness(size: c_int, output: *mut c_void) {
    let result = initialize_platform()
        .and_then(|()| main::sqlite3_initialize())
        .and_then(|()| {
            if size <= 0 || output.is_null() {
                return random::sqlite3_randomness(None, None);
            }
            let vfs = vfs::os::vfs_find(None)?;
            let entropy = vfs.as_deref().map(vfs::os::VfsEntropy);
            let output = output.cast::<u8>();
            let output = unsafe {
                output.write_bytes(0, size as usize);
                std::slice::from_raw_parts_mut(output, size as usize)
            };
            random::sqlite3_randomness(
                entropy.as_ref().map(|source| source as &dyn EntropySource),
                Some(output),
            )
        });
    if let Err(error) = result {
        log(error.code, error.message_bytes());
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_shutdown() -> c_int {
    code(main::sqlite3_shutdown().map(|()| {
        crate::mutex::clear_public_static();
        crate::extensions::clear_auto_extensions();
        // As with the native shutdown, the caller must exclude all other users.
        let mut overridden = C_TEMP_OVERRIDE.lock().expect("C temporary directory setting");
        *overridden = false;
        unsafe {
            sqlite3_temp_directory = ptr::null_mut();
            sqlite3_data_directory = ptr::null_mut();
        }
    }))
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_enable_shared_cache(enabled: c_int) -> c_int {
    storage::btree::page::sqlite3_enable_shared_cache(enabled != 0).0
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_sleep(ms: c_int) -> c_int {
    match main::sqlite3_initialize().and_then(|()| part_02::sqlite3_sleep(ms)) {
        Ok(elapsed) => elapsed,
        Err(error) => {
            log(error.code, error.message_bytes());
            0
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_complete(sql: *const c_char) -> c_int {
    syntax::complete::sqlite3_complete(unsafe { c_bytes(sql) }).into()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_complete16(sql: *const c_void) -> c_int {
    let rc = sqlite3_initialize();
    if rc != ResultCode::OK.0 {
        return rc;
    }
    syntax::complete::sqlite3_complete16(unsafe { c_utf16(sql) })
        .map_or_else(|error| error.code.primary().0, c_int::from)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_incomplete(sql: *const c_char) -> i64 {
    syntax::complete::sqlite3_incomplete(unsafe { c_bytes(sql) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_stricmp(left: *const c_char, right: *const c_char) -> c_int {
    util::stricmp(unsafe { c_bytes(left) }, unsafe { c_bytes(right) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_strnicmp(
    left: *const c_char,
    right: *const c_char,
    size: c_int,
) -> c_int {
    if left.is_null() || right.is_null() {
        return c_int::from(right.is_null()) - c_int::from(left.is_null());
    }
    for index in 0..size {
        let left = core::global::to_lower(unsafe { left.add(index as usize).read() } as u8);
        let right = core::global::to_lower(unsafe { right.add(index as usize).read() } as u8);
        if left == 0 || left != right {
            return c_int::from(left) - c_int::from(right);
        }
    }
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_strglob(pattern: *const c_char, text: *const c_char) -> c_int {
    functions::func::sqlite3_strglob(unsafe { c_bytes(pattern) }, unsafe { c_bytes(text) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_strlike(
    pattern: *const c_char,
    text: *const c_char,
    escape: c_uint,
) -> c_int {
    functions::func::sqlite3_strlike(unsafe { c_bytes(pattern) }, unsafe { c_bytes(text) }, escape)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_keyword_count() -> c_int {
    syntax::keywordhash::sqlite3_keyword_count()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_keyword_name(
    index: c_int,
    name: *mut *const c_char,
    length: *mut c_int,
) -> c_int {
    if name.is_null() || length.is_null() {
        return misuse("keyword_name requires two output pointers");
    }
    match syntax::keywordhash::sqlite3_keyword_name(index) {
        Ok(keyword) => {
            unsafe {
                name.write(keyword.as_ptr().cast());
                length.write(keyword.len() as c_int);
            }
            ResultCode::OK.0
        }
        Err(error) => error.code.0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_keyword_check(word: *const c_char, length: c_int) -> c_int {
    let Ok(length) = usize::try_from(length) else {
        misuse("keyword_check requires a nonnegative length");
        return 0;
    };
    if length == 0 {
        return 0;
    }
    if word.is_null() {
        misuse("keyword_check requires input bytes");
        return 0;
    }
    c_int::from(syntax::keywordhash::sqlite3_keyword_check(unsafe {
        std::slice::from_raw_parts(word.cast(), length)
    }))
}

const ERROR_STRING_SIZE: usize = 40;

const fn c_error(code: i32) -> [c_char; ERROR_STRING_SIZE] {
    let message = main::sqlite3_errstr(ResultCode(code)).as_bytes();
    assert!(message.len() < ERROR_STRING_SIZE);
    let mut buffer = [0; ERROR_STRING_SIZE];
    let mut i = 0;
    while i < message.len() {
        buffer[i] = message[i] as c_char;
        i += 1;
    }
    buffer
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_errstr(code: c_int) -> *const c_char {
    static MESSAGES: [[c_char; ERROR_STRING_SIZE]; 29] = {
        let mut messages = [[0; ERROR_STRING_SIZE]; 29];
        let mut i = 0;
        while i < messages.len() {
            messages[i] = c_error(i as i32);
            i += 1;
        }
        messages
    };
    static ROW: [c_char; ERROR_STRING_SIZE] = c_error(ResultCode::ROW.0);
    static DONE: [c_char; ERROR_STRING_SIZE] = c_error(ResultCode::DONE.0);
    static ROLLBACK: [c_char; ERROR_STRING_SIZE] = c_error(SQLITE_ABORT_ROLLBACK);
    static UNKNOWN: [c_char; ERROR_STRING_SIZE] = c_error(255);
    match ResultCode(code) {
        ResultCode::ROW => ROW.as_ptr(),
        ResultCode::DONE => DONE.as_ptr(),
        ResultCode(SQLITE_ABORT_ROLLBACK) => ROLLBACK.as_ptr(),
        code => MESSAGES
            .get(code.primary().0 as usize)
            .unwrap_or(&UNKNOWN)
            .as_ptr(),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_release_memory(bytes: c_int) -> c_int {
    malloc::sqlite3_release_memory(bytes)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_soft_heap_limit64(bytes: i64) -> i64 {
    if main::sqlite3_initialize().is_err() {
        return -1;
    }
    malloc::sqlite3_soft_heap_limit64(bytes)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_soft_heap_limit(bytes: c_int) {
    sqlite3_soft_heap_limit64(i64::from(bytes.max(0)));
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_thread_cleanup() {
    part_02::sqlite3_thread_cleanup();
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_hard_heap_limit64(bytes: i64) -> i64 {
    if main::sqlite3_initialize().is_err() {
        return -1;
    }
    malloc::sqlite3_hard_heap_limit64(bytes)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_memory_used() -> i64 {
    malloc::sqlite3_memory_used()
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_memory_highwater(reset: c_int) -> i64 {
    malloc::sqlite3_memory_highwater(reset != 0)
}

macro_rules! status_api {
    ($name:ident, $output:ty) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            op: c_int,
            current: *mut $output,
            highwater: *mut $output,
            reset: c_int,
        ) -> c_int {
            if current.is_null() || highwater.is_null() {
                return misuse("status requires two output pointers");
            }
            match status::$name(op, reset != 0) {
                Ok((now, peak)) => {
                    // The C caller lends writable outputs; they may alias.
                    unsafe {
                        current.write(now);
                        highwater.write(peak);
                    }
                    ResultCode::OK.0
                }
                Err(error) => {
                    if error.code == ResultCode::MISUSE {
                        log(error.code, error.message_bytes());
                    }
                    error.code.0
                }
            }
        }
    };
}

status_api!(sqlite3_status, c_int);
status_api!(sqlite3_status64, i64);

// Keep the native allocation (including its heap charge) alive until C
// releases it. The address is only a key; never rebuild pointers from it.
#[derive(Default)]
struct AllocationRegistry {
    blocks: HashMap<usize, CAllocation>,
    resizing: usize,
}

#[derive(Debug)]
pub(super) enum CAllocation {
    Rust(Allocation),
    Foreign(allocator_config::ForeignBlock),
}

impl CAllocation {
    pub(super) fn size(&self) -> usize {
        unsafe { self.size_query().read() }
    }

    fn size_query(&self) -> allocator_config::BlockSize {
        match self {
            Self::Rust(allocation) => allocator_config::BlockSize::Known(allocation.size()),
            Self::Foreign(allocation) => allocation.size_query(),
        }
    }

    pub(super) fn pointer(&mut self) -> *mut c_void {
        match self {
            Self::Rust(allocation) => allocation.as_mut().as_mut_ptr().cast(),
            Self::Foreign(allocation) => allocation.pointer(),
        }
    }

    // Both backends keep the original allocation on a failed nonzero resize.
    pub(super) fn resize(self, size: u64) -> (Self, bool) {
        assert_ne!(size, 0);
        match self {
            Self::Rust(allocation) => {
                let mut allocation = Some(allocation);
                let result = malloc::sqlite3_realloc64(&mut allocation, size);
                (
                    Self::Rust(allocation.expect("nonzero realloc retains an allocation")),
                    result.is_ok(),
                )
            }
            Self::Foreign(mut allocation) => {
                let resized = allocation.resize(size);
                (Self::Foreign(allocation), resized)
            }
        }
    }
}

static ALLOCATIONS: LazyLock<Mutex<AllocationRegistry>> = LazyLock::new(Mutex::default);

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_malloc(size: c_int) -> *mut c_void {
    sqlite3_malloc64(size.max(0) as u64)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_malloc64(size: u64) -> *mut c_void {
    if main::sqlite3_initialize().is_err() {
        return ptr::null_mut();
    }
    if let Some(methods) = allocator_config::configured() {
        return methods.allocate(size).map_or(ptr::null_mut(), |buf| register(CAllocation::Foreign(buf)));
    }
    match malloc::sqlite3_malloc64(size) {
        Ok(Some(allocation)) => register(CAllocation::Rust(allocation)),
        _ => ptr::null_mut(),
    }
}

pub(super) fn register_allocation(allocation: Allocation) -> *mut c_void {
    if let Some(methods) = allocator_config::configured() {
        return methods.allocate(allocation.size() as u64).map_or(ptr::null_mut(), |block| {
            unsafe {
                ptr::copy_nonoverlapping(allocation.as_ref().as_ptr(), block.pointer().cast(), allocation.size());
            }
            register(CAllocation::Foreign(block))
        });
    }
    register(CAllocation::Rust(allocation))
}

fn register(mut allocation: CAllocation) -> *mut c_void {
    let data = allocation.pointer();
    // The Unix default allocator returns malloc-aligned memory. Do not
    // expose a buffer from a Rust allocator that does not meet the C ABI.
    if !data.cast::<u64>().is_aligned() {
        log(ResultCode::NOMEM, b"native heap block is not C-aligned");
        return ptr::null_mut();
    }
    let mut registry = ALLOCATIONS.lock().expect("C allocation registry");
    let reserve = registry.resizing + 1;
    if registry.blocks.try_reserve(reserve).is_err() {
        return ptr::null_mut();
    }
    registry.blocks.insert(data.addr(), allocation);
    data.cast()
}

pub(super) fn take_allocation(data: *mut c_void) -> Option<CAllocation> {
    ALLOCATIONS
        .lock()
        .expect("C allocation registry")
        .blocks
        .remove(&data.addr())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_realloc(data: *mut c_void, size: c_int) -> *mut c_void {
    unsafe { sqlite3_realloc64(data, size.max(0) as u64) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_realloc64(data: *mut c_void, size: u64) -> *mut c_void {
    if data.is_null() {
        return sqlite3_malloc64(size);
    }
    if size == 0 {
        unsafe { sqlite3_free(data) };
        return ptr::null_mut();
    }

    let mut registry = ALLOCATIONS.lock().expect("C allocation registry");
    if !registry.blocks.contains_key(&data.addr()) {
        drop(registry);
        misuse("sqlite3_realloc requires a SQLite allocation");
        return ptr::null_mut();
    }
    // Keep an insertion slot even on failure, without holding the registry
    // lock across an allocator callback.
    let reserve = registry.resizing + 1;
    if registry.blocks.try_reserve(reserve).is_err() {
        return ptr::null_mut();
    }
    registry.resizing = reserve;
    let allocation = registry.blocks.remove(&data.addr()).expect("registered C allocation");
    drop(registry);

    let (mut allocation, resized) = allocation.resize(size);
    let pointer = allocation.pointer();
    let mut registry = ALLOCATIONS.lock().expect("C allocation registry");
    registry.blocks.insert(pointer.addr(), allocation);
    registry.resizing -= 1;
    if resized {
        pointer
    } else {
        ptr::null_mut()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_free(data: *mut c_void) {
    if !data.is_null() {
        let allocation = take_allocation(data);
        if allocation.is_none() {
            misuse("sqlite3_free requires a SQLite allocation");
        }
        drop(allocation);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_msize(data: *mut c_void) -> u64 {
    if data.is_null() {
        return 0;
    }
    let size = ALLOCATIONS
        .lock()
        .expect("C allocation registry")
        .blocks
        .get(&data.addr())
        .map(CAllocation::size_query);
    match size {
        // The caller keeps the allocation live. Do not hold the registry
        // lock across an allocator callback.
        Some(size) => unsafe { size.read() as u64 },
        None => {
            misuse("sqlite3_msize requires a SQLite allocation");
            0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{sqlite3_close, sqlite3_errmsg, sqlite3_open};
    use crate::exec::sqlite3_exec;
    use crate::sqlite3::SQLITE_OK;
    use crate::statement::{sqlite3_finalize, sqlite3_prepare_v2};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    #[test]
    fn temp_directory_pragma_publishes_and_clears_the_c_override() {
        const CHILD: &str = "SQLITE_CAPI_TEMP_DIRECTORY_TEST_CHILD";
        const TEST: &str = "library::tests::temp_directory_pragma_publishes_and_clears_the_c_override";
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
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            sqlite3_temp_directory = alloc_string(b".");
            let prepare = |sql: &CStr| {
                let mut stmt = ptr::null_mut();
                assert_eq!(
                    sqlite3_prepare_v2(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()),
                    SQLITE_OK,
                    "{:?}", c_bytes(sqlite3_errmsg(db)),
                );
                assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            };
            let dir = std::env::temp_dir();
            let path = dir.as_os_str().as_bytes();
            let mut sql = b"PRAGMA temp_store_directory = '".to_vec();
            for &byte in path {
                if byte == b'\'' {
                    sql.push(byte);
                }
                sql.push(byte);
            }
            sql.push(b'\'');
            let sql = CString::new(sql).unwrap();
            prepare(&sql);
            let published = sqlite3_temp_directory;
            assert_eq!(c_bytes(published), Some(path));
            assert!(sqlite3_msize(published.cast()) > 0);
            prepare(c"PRAGMA temp_store_directory = ''");
            assert!(sqlite3_temp_directory.is_null());
            sqlite3_temp_directory = alloc_string(path);
            assert_eq!(
                sqlite3_exec(
                    db, c"PRAGMA temp_store_directory = ''".as_ptr(),
                    None, ptr::null_mut(), ptr::null_mut(),
                ),
                SQLITE_OK,
            );
            assert!(sqlite3_temp_directory.is_null());

            for use_exec in [false, true] {
                sqlite3_temp_directory = alloc_string(b".");
                let old = sqlite3_temp_directory.addr();
                let expected_size = path.len() + 1;
                let failures = Arc::new(AtomicUsize::new(0));
                let hits = Arc::clone(&failures);
                let previous_fault = malloc::global_heap().set_allocation_fault(Some(Arc::new(move |size| {
                    if size == expected_size
                        && sqlite3_temp_directory.is_null()
                        && !ALLOCATIONS.lock().unwrap().blocks.contains_key(&old)
                    {
                        hits.fetch_add(1, Ordering::Relaxed);
                        return true;
                    }
                    false
                })));
                if use_exec {
                    assert_eq!(
                        sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut()),
                        SQLITE_OK,
                    );
                } else {
                    prepare(&sql);
                }
                malloc::global_heap().set_allocation_fault(previous_fault);
                assert_eq!(failures.load(Ordering::Relaxed), 1);
                assert!(sqlite3_temp_directory.is_null());
                assert!(main::sqlite3_temp_directory().is_none());
            }
            assert_eq!(sqlite3_close(db), SQLITE_OK);
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert!(main::sqlite3_temp_directory().is_none());
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }
}
