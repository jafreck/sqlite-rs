//! SQLite's mutex method dispatch and logical lock handles.

use crate::global::SQLITE3_CONFIG;
use crate::sqliteint::{DbError, DbResult, MutexOperations, ResultCode};
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

pub use crate::mutex_noop::sqlite3_noop_mutex;
pub use crate::mutex_unix::{sqlite3_default_mutex, sqlite3_memory_barrier};

pub const SQLITE_MUTEX_FAST: i32 = 0;
pub const SQLITE_MUTEX_RECURSIVE: i32 = 1;
pub const SQLITE_MUTEX_STATIC_MAIN: i32 = 2;
pub const SQLITE_MUTEX_STATIC_MEM: i32 = 3;
pub const SQLITE_MUTEX_STATIC_OPEN: i32 = 4;
pub const SQLITE_MUTEX_STATIC_PRNG: i32 = 5;
pub const SQLITE_MUTEX_STATIC_LRU: i32 = 6;
pub const SQLITE_MUTEX_STATIC_PMEM: i32 = 7;
pub const SQLITE_MUTEX_STATIC_APP1: i32 = 8;
pub const SQLITE_MUTEX_STATIC_APP2: i32 = 9;
pub const SQLITE_MUTEX_STATIC_APP3: i32 = 10;
pub const SQLITE_MUTEX_STATIC_VFS1: i32 = 11;
pub const SQLITE_MUTEX_STATIC_VFS2: i32 = 12;
pub const SQLITE_MUTEX_STATIC_VFS3: i32 = 13;
pub const SQLITE_MUTEX_STATIC_MASTER: i32 = SQLITE_MUTEX_STATIC_MAIN;
pub const SQLITE_MUTEX_STATIC_MEM2: i32 = SQLITE_MUTEX_STATIC_OPEN;
pub const SQLITE_MUTEX_STATIC_LRU2: i32 = SQLITE_MUTEX_STATIC_PMEM;

pub trait MutexLock: Send + Sync {
    fn enter(&self);
    fn try_enter(&self) -> ResultCode;
    fn leave(&self);
    fn held(&self) -> bool;
}

#[derive(Clone)]
enum Lock {
    Static(&'static dyn MutexLock),
    Shared(Arc<dyn MutexLock>),
}

#[derive(Clone)]
pub struct MutexHandle(Lock);

impl MutexHandle {
    pub const fn from_static(lock: &'static dyn MutexLock) -> Self {
        Self(Lock::Static(lock))
    }

    pub fn from_shared(lock: Arc<dyn MutexLock>) -> Self {
        Self(Lock::Shared(lock))
    }

    fn inner(&self) -> &dyn MutexLock {
        match &self.0 {
            Lock::Static(lock) => *lock,
            Lock::Shared(lock) => &**lock,
        }
    }

    pub fn lock(&self) -> MutexGuard<'_> {
        self.inner().enter();
        MutexGuard(self, PhantomData)
    }

    pub fn try_lock(&self) -> Result<MutexGuard<'_>, ResultCode> {
        let result = self.inner().try_enter();
        if result == ResultCode::OK {
            Ok(MutexGuard(self, PhantomData))
        } else {
            Err(result)
        }
    }
}

pub struct MutexGuard<'a>(&'a MutexHandle, PhantomData<Rc<()>>);

impl Drop for MutexGuard<'_> {
    fn drop(&mut self) {
        self.0.inner().leave();
    }
}

pub trait MutexBackend: Send + Sync {
    fn init(&self) -> DbResult<()>;
    fn end(&self) -> DbResult<()>;
    fn alloc(&self, kind: i32) -> DbResult<MutexHandle>;
}

#[derive(Clone)]
pub enum MutexMethods {
    Builtin(&'static dyn MutexBackend),
    Custom(Arc<dyn MutexBackend>),
}

impl MutexMethods {
    fn backend(&self) -> &dyn MutexBackend {
        match self {
            Self::Builtin(backend) => *backend,
            Self::Custom(backend) => &**backend,
        }
    }

    pub fn init(&self) -> DbResult<()> {
        self.backend().init()
    }

    pub fn end(&self) -> DbResult<()> {
        self.backend().end()
    }

    pub fn alloc(&self, kind: i32) -> DbResult<MutexHandle> {
        if !(SQLITE_MUTEX_FAST..=SQLITE_MUTEX_STATIC_VFS3).contains(&kind) {
            return Err(DbError::new(ResultCode::MISUSE, "invalid mutex ID"));
        }
        self.backend().alloc(kind)
    }
}

static METHODS: Mutex<Option<MutexMethods>> = Mutex::new(None);

/// Return the installed methods, or `None` if no methods have been installed yet.
/// This does not install default methods or initialize mutexes.
pub fn configured_mutex_methods() -> Option<MutexMethods> {
    METHODS.lock().expect("mutex method lock").clone()
}

/// Install methods before allocator or library initialization.
/// Bootstrapping static mutexes alone does not prevent replacement.
pub fn configure_mutex_methods(methods: MutexMethods) -> DbResult<()> {
    let config = SQLITE3_CONFIG.read().expect("SQLite configuration lock");
    if config.initialized || config.init_in_progress || config.allocator_initialized {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "SQLite library already initialized",
        ));
    }
    *METHODS.lock().expect("mutex method lock") = Some(methods);
    Ok(())
}

fn methods_for_init() -> MutexMethods {
    let config = SQLITE3_CONFIG.read().expect("SQLite configuration lock");
    METHODS
        .lock()
        .expect("mutex method lock")
        .get_or_insert_with(|| {
            if config.core_mutex {
                sqlite3_default_mutex().clone()
            } else {
                sqlite3_noop_mutex().clone()
            }
        })
        .clone()
}

pub fn mutex_init() -> DbResult<()> {
    methods_for_init().init()?;
    SQLITE3_CONFIG
        .write()
        .expect("SQLite configuration lock")
        .mutex_initialized = true;
    Ok(())
}

pub fn mutex_end() -> DbResult<()> {
    let result = configured_mutex_methods().map_or(Ok(()), |methods| methods.end());
    SQLITE3_CONFIG
        .write()
        .expect("SQLite configuration lock")
        .mutex_initialized = false;
    result
}

pub fn sqlite3_mutex_alloc(kind: i32) -> DbResult<MutexHandle> {
    if (SQLITE_MUTEX_FAST..=SQLITE_MUTEX_RECURSIVE).contains(&kind) {
        crate::malloc::malloc_init()?;
        methods_for_init().alloc(kind)
    } else {
        // A public static lock bootstraps the methods without marking the
        // library's mutex subsystem initialized for normal allocations.
        let methods = methods_for_init();
        methods.init()?;
        methods.alloc(kind)
    }
}

pub fn mutex_alloc(kind: i32) -> DbResult<Option<MutexHandle>> {
    if !SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .core_mutex
    {
        return Ok(None);
    }
    methods_for_init().alloc(kind).map(Some)
}

pub fn sqlite3_mutex_free(handle: Option<MutexHandle>) {
    drop(handle);
}

pub fn sqlite3_mutex_enter(handle: Option<&MutexHandle>) {
    if let Some(handle) = handle {
        handle.inner().enter();
    }
}

pub fn sqlite3_mutex_try(handle: Option<&MutexHandle>) -> ResultCode {
    handle.map_or(ResultCode::OK, |handle| handle.inner().try_enter())
}

pub fn sqlite3_mutex_leave(handle: Option<&MutexHandle>) {
    if let Some(handle) = handle {
        handle.inner().leave();
    }
}

pub fn mutex_held(handle: Option<&MutexHandle>) -> bool {
    handle.is_none_or(|handle| handle.inner().held())
}

pub struct MutexSystem {
    methods: MutexMethods,
    core_mutex: bool,
    memory: Option<MutexHandle>,
    page_cache: Option<MutexHandle>,
}

impl MutexSystem {
    pub const fn new(methods: MutexMethods, core_mutex: bool) -> Self {
        Self {
            methods,
            core_mutex,
            memory: None,
            page_cache: None,
        }
    }
}

impl MutexOperations for MutexSystem {
    type Mutex = Option<MutexHandle>;
    type Methods = MutexMethods;

    fn default_mutex(&self) -> &MutexMethods {
        sqlite3_default_mutex()
    }
    fn noop_mutex(&self) -> &MutexMethods {
        sqlite3_noop_mutex()
    }
    fn mutex_alloc(&mut self, kind: i32) -> DbResult<Self::Mutex> {
        if self.core_mutex {
            self.methods.alloc(kind).map(Some)
        } else {
            Ok(None)
        }
    }
    fn mutex_init(&mut self) -> DbResult<()> {
        self.methods.init()?;
        if self.core_mutex {
            let memory = self.methods.alloc(SQLITE_MUTEX_STATIC_MEM)?;
            let page_cache = self.methods.alloc(SQLITE_MUTEX_STATIC_PMEM)?;
            self.memory = Some(memory);
            self.page_cache = Some(page_cache);
        }
        Ok(())
    }
    fn mutex_end(&mut self) -> DbResult<()> {
        self.memory = None;
        self.page_cache = None;
        self.methods.end()
    }
    fn memory_barrier(&self) {
        sqlite3_memory_barrier();
    }
    fn pcache_mutex(&self) -> &Self::Mutex {
        &self.page_cache
    }
    fn malloc_mutex(&self) -> &Self::Mutex {
        &self.memory
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::GLOBAL_HEAP_TEST;

    #[test]
    fn reading_unconfigured_mutex_methods_does_not_install_defaults() {
        let _test = GLOBAL_HEAP_TEST.lock().unwrap();
        let previous = METHODS.lock().unwrap().take();
        let configured = configured_mutex_methods();
        let installed = std::mem::replace(&mut *METHODS.lock().unwrap(), previous);

        assert!(configured.is_none());
        assert!(installed.is_none());
    }
}
