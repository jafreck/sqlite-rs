//! Opaque public handles for native mutex admission.

use crate::library::{code, log, misuse, CallbackArg};
use crate::sqlite3::{sqlite3_mutex, sqlite3_mutex_methods};
use core::mutex::{self, MutexBackend, MutexHandle, MutexLock, MutexMethods};
use core::sqliteint::{DbError, DbResult, ResultCode};
use engine::main::part_01::{self as main, LibraryConfig};
use std::ffi::c_int;
use std::ptr;
use std::sync::{Arc, Mutex, OnceLock};

const STATIC_COUNT: usize =
    (mutex::SQLITE_MUTEX_STATIC_VFS3 - mutex::SQLITE_MUTEX_STATIC_MAIN + 1) as usize;
type StaticLocks = Mutex<[Option<Box<CMutex>>; STATIC_COUNT]>;
static PUBLIC_STATIC: StaticLocks = Mutex::new([const { None }; STATIC_COUNT]);
static CONFIGURED: Mutex<Option<Arc<ConfiguredMutexes>>> = Mutex::new(None);

pub(super) fn clear_public_static() {
    *PUBLIC_STATIC.lock().expect("C static mutexes") = [const { None }; STATIC_COUNT];
}

pub(super) struct CMutex {
    lock: MutexHandle,
    owned: bool,
}

impl CMutex {
    pub(super) fn borrowed(lock: MutexHandle) -> Self {
        Self { lock, owned: false }
    }

    pub(super) fn lock(&self) -> &MutexHandle {
        &self.lock
    }
}

unsafe fn get<'a>(mutex: *mut sqlite3_mutex) -> Option<&'a CMutex> {
    unsafe { mutex.cast::<CMutex>().as_ref() }
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_mutex_alloc(kind: c_int) -> *mut sqlite3_mutex {
    if kind <= mutex::SQLITE_MUTEX_RECURSIVE
        && crate::library::sqlite3_initialize() != ResultCode::OK.0
    {
        return ptr::null_mut();
    }
    allocate(kind, &PUBLIC_STATIC, || mutex::sqlite3_mutex_alloc(kind))
}

fn allocate(
    kind: c_int,
    cache: &StaticLocks,
    alloc: impl FnOnce() -> DbResult<MutexHandle>,
) -> *mut sqlite3_mutex {
    let static_index = kind
        .checked_sub(mutex::SQLITE_MUTEX_STATIC_MAIN)
        .map(|i| i as usize)
        .filter(|&i| i < STATIC_COUNT);
    if let Some(i) = static_index {
        if let Some(handle) = &cache.lock().expect("C static mutexes")[i] {
            return ptr::from_ref(&**handle).cast_mut().cast();
        }
    }
    match alloc() {
        Ok(lock) => {
            if let Some(i) = static_index {
                let mut cache = cache.lock().expect("C static mutexes");
                let handle = cache[i].get_or_insert_with(|| Box::new(CMutex::borrowed(lock)));
                ptr::from_ref(&**handle).cast_mut().cast()
            } else {
                Box::into_raw(Box::new(CMutex { lock, owned: true })).cast()
            }
        }
        Err(error) => {
            log(error.code, error.message_bytes());
            ptr::null_mut()
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_free(mutex: *mut sqlite3_mutex) {
    if unsafe { get(mutex) }.is_some_and(|handle| handle.owned) {
        drop(unsafe { Box::from_raw(mutex.cast::<CMutex>()) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_enter(mutex: *mut sqlite3_mutex) {
    mutex::sqlite3_mutex_enter(unsafe { get(mutex) }.map(CMutex::lock));
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_try(mutex: *mut sqlite3_mutex) -> c_int {
    mutex::sqlite3_mutex_try(unsafe { get(mutex) }.map(CMutex::lock)).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_leave(mutex: *mut sqlite3_mutex) {
    mutex::sqlite3_mutex_leave(unsafe { get(mutex) }.map(CMutex::lock));
}

struct ConfiguredMutexes {
    methods: sqlite3_mutex_methods,
    default: OnceLock<bool>,
}

impl ConfiguredMutexes {
    fn fallback(&self) -> &'static MutexMethods {
        let noop = *self.default.get_or_init(|| {
            !core::global::SQLITE3_CONFIG
                .read()
                .expect("SQLite configuration lock")
                .core_mutex
        });
        builtin(noop)
    }
}

fn callback_result(rc: c_int) -> DbResult<()> {
    if rc == ResultCode::OK.0 {
        Ok(())
    } else {
        let rc = ResultCode(rc);
        Err(DbError::new(rc, main::sqlite3_errstr(rc)))
    }
}

impl MutexBackend for ConfiguredMutexes {
    fn init(&self) -> DbResult<()> {
        if self.methods.xMutexAlloc.is_none() {
            return self.fallback().init();
        }
        self.methods
            .xMutexInit
            .map_or(Ok(()), |init| callback_result(unsafe { init() }))
    }

    fn end(&self) -> DbResult<()> {
        if self.methods.xMutexAlloc.is_none() {
            return self.fallback().end();
        }
        self.methods
            .xMutexEnd
            .map_or(Ok(()), |end| callback_result(unsafe { end() }))
    }

    fn alloc(&self, kind: c_int) -> DbResult<MutexHandle> {
        let Some(alloc) = self.methods.xMutexAlloc else {
            return self.fallback().alloc(kind);
        };
        let mutex = unsafe { alloc(kind) };
        if mutex.is_null() {
            return Err(DbError::new(ResultCode::NOMEM, "C mutex allocation failed"));
        }
        Ok(MutexHandle::from_shared(Arc::new(ForeignMutex {
            address: CallbackArg(mutex.cast()),
            methods: self.methods,
            dynamic: kind < mutex::SQLITE_MUTEX_STATIC_MAIN,
        })))
    }
}

struct ForeignMutex {
    address: CallbackArg,
    methods: sqlite3_mutex_methods,
    dynamic: bool,
}

impl MutexLock for ForeignMutex {
    fn enter(&self) {
        unsafe {
            self.methods.xMutexEnter.expect("validated method table")(self.address.get().cast())
        };
    }

    fn try_enter(&self) -> ResultCode {
        let call = self.methods.xMutexTry.expect("validated method table");
        ResultCode(unsafe { call(self.address.get().cast()) })
    }

    fn leave(&self) {
        unsafe {
            self.methods.xMutexLeave.expect("validated method table")(self.address.get().cast())
        };
    }

    fn held(&self) -> bool {
        self.methods
            .xMutexHeld
            .is_none_or(|held| unsafe { held(self.address.get().cast()) != 0 })
    }
}

impl Drop for ForeignMutex {
    fn drop(&mut self) {
        if self.dynamic {
            let free = self.methods.xMutexFree.expect("validated method table");
            unsafe { free(self.address.get().cast()) };
        }
    }
}

fn builtin(noop: bool) -> &'static MutexMethods {
    if noop {
        mutex::sqlite3_noop_mutex()
    } else {
        mutex::sqlite3_default_mutex()
    }
}

unsafe extern "C" fn builtin_init<const NOOP: bool>() -> c_int {
    code(builtin(NOOP).init())
}

unsafe extern "C" fn builtin_end<const NOOP: bool>() -> c_int {
    code(builtin(NOOP).end())
}

unsafe extern "C" fn builtin_alloc<const NOOP: bool>(kind: c_int) -> *mut sqlite3_mutex {
    static NATIVE_STATIC: StaticLocks = Mutex::new([const { None }; STATIC_COUNT]);
    static NOOP_STATIC: StaticLocks = Mutex::new([const { None }; STATIC_COUNT]);
    allocate(
        kind,
        if NOOP { &NOOP_STATIC } else { &NATIVE_STATIC },
        || builtin(NOOP).alloc(kind),
    )
}

fn builtin_record<const NOOP: bool>() -> sqlite3_mutex_methods {
    sqlite3_mutex_methods {
        xMutexInit: Some(builtin_init::<NOOP>),
        xMutexEnd: Some(builtin_end::<NOOP>),
        xMutexAlloc: Some(builtin_alloc::<NOOP>),
        xMutexFree: Some(sqlite3_mutex_free),
        xMutexEnter: Some(sqlite3_mutex_enter),
        xMutexTry: Some(sqlite3_mutex_try),
        xMutexLeave: Some(sqlite3_mutex_leave),
        xMutexHeld: None,
        xMutexNotheld: None,
    }
}

fn builtin_table(noop: bool) -> sqlite3_mutex_methods {
    if noop {
        builtin_record::<true>()
    } else {
        builtin_record::<false>()
    }
}

pub(super) unsafe fn configure(out: *mut sqlite3_mutex_methods, get: bool) -> c_int {
    if out.is_null() {
        return misuse("sqlite3_config requires a mutex method table");
    }
    code((|| {
        if get {
            let mut installed = None;
            main::sqlite3_config(LibraryConfig::GetMutex(&mut installed))?;
            let record = match installed {
                None => sqlite3_mutex_methods::default(),
                Some(MutexMethods::Builtin(backend)) => {
                    let MutexMethods::Builtin(noop) = builtin(true) else {
                        unreachable!()
                    };
                    builtin_table(ptr::eq(backend, *noop))
                }
                Some(MutexMethods::Custom(active)) => {
                    let configured = CONFIGURED.lock().expect("C mutex method table");
                    let configured = configured
                        .as_ref()
                        .filter(|registered| {
                            let backend: Arc<dyn MutexBackend> = (*registered).clone();
                            Arc::ptr_eq(&active, &backend)
                        })
                        .ok_or_else(|| {
                            DbError::new(
                                ResultCode::ERROR,
                                "configured mutexes have no C method table",
                            )
                        })?;
                    configured
                        .default
                        .get()
                        .map_or(configured.methods, |&noop| builtin_table(noop))
                }
            };
            unsafe { out.write(record) };
        } else {
            let methods = unsafe { out.read() };
            if methods.xMutexAlloc.is_some()
                && (methods.xMutexFree.is_none()
                    || methods.xMutexEnter.is_none()
                    || methods.xMutexTry.is_none()
                    || methods.xMutexLeave.is_none())
            {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "incomplete C mutex method table",
                ));
            }
            let custom = Arc::new(ConfiguredMutexes {
                methods,
                default: OnceLock::new(),
            });
            main::sqlite3_config(LibraryConfig::Mutex(MutexMethods::Custom(custom.clone())))?;
            *CONFIGURED.lock().expect("C mutex method table") = Some(custom);
            clear_public_static();
        }
        Ok(())
    })())
}
