//! The single-threaded runtime mutex backend.

use crate::mutex::{MutexBackend, MutexHandle, MutexLock, MutexMethods};
use crate::sqliteint::{DbResult, ResultCode};

struct NoopMutex;

impl MutexLock for NoopMutex {
    fn enter(&self) {}

    fn try_enter(&self) -> ResultCode {
        ResultCode::OK
    }

    fn leave(&self) {}

    fn held(&self) -> bool {
        true
    }
}

impl MutexBackend for NoopMutex {
    fn init(&self) -> DbResult<()> {
        Ok(())
    }

    fn end(&self) -> DbResult<()> {
        Ok(())
    }

    fn alloc(&self, _kind: i32) -> DbResult<MutexHandle> {
        Ok(MutexHandle::from_static(&NoopMutex))
    }
}

static METHODS: MutexMethods = MutexMethods::Builtin(&NoopMutex);

pub const fn sqlite3_noop_mutex() -> &'static MutexMethods {
    &METHODS
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mutex::{sqlite3_mutex_try, SQLITE_MUTEX_FAST};

    #[test]
    fn null_and_noop_locks_do_not_block_or_report_busy() {
        let handle = sqlite3_noop_mutex().alloc(SQLITE_MUTEX_FAST).unwrap();
        let _guard = handle.lock();
        assert!(handle.try_lock().is_ok());
        assert_eq!(sqlite3_mutex_try(None), ResultCode::OK);
    }
}
