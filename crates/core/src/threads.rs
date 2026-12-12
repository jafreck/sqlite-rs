//! SQLite's worker-thread admission and join for the native threaded profile.

use crate::global::SQLITE3_CONFIG;
use crate::malloc::{global_heap, Allocation};
use crate::sqliteint::{DbError, DbResult, ResultCode};

pub use crate::sqliteint::SQLiteThread;

pub const SQLITE_THREADS_IMPLEMENTED: bool = cfg!(unix);

#[derive(Debug)]
pub struct WorkerThread<T> {
    worker: SQLiteThread<T>,
    _allocation: Allocation,
}

pub fn thread_create<I, T>(
    task: impl FnOnce(I) -> T + Send + 'static,
    input: I,
) -> DbResult<WorkerThread<T>>
where
    I: Send + 'static,
    T: Send + 'static,
{
    // The native Rust handle does not determine the reference heap charge.
    let allocation = global_heap().allocate(size_of::<(usize, i32, usize, usize, usize)>())?;
    let fault = {
        let config = SQLITE3_CONFIG.read().expect("SQLite configuration lock");
        debug_assert!(config.core_mutex, "SQLite workers require core mutexes");
        config.fault_hook.clone()
    };
    Ok(WorkerThread {
        worker: SQLiteThread::start(move || task(input), fault.as_ref()),
        _allocation: allocation,
    })
}

pub fn thread_join<T: Send + 'static>(thread: Option<WorkerThread<T>>) -> DbResult<T> {
    let thread =
        thread.ok_or_else(|| DbError::new(ResultCode::NOMEM, "no SQLite worker to join"))?;
    thread.worker.join()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::GLOBAL_HEAP_TEST;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Mutex};
    use std::thread;

    #[test]
    fn joins_worker_result_and_reports_missing_thread() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let creator = thread::current().id();
        let worker = thread_create(|input| (thread::current().id(), input * 2), 21).unwrap();
        let (execution, result) = thread_join(Some(worker)).unwrap();
        assert_ne!(execution, creator);
        assert_eq!(result, 42);
        assert_eq!(thread_join::<()>(None).unwrap_err().code, ResultCode::NOMEM);
    }

    #[test]
    fn worker_fault_runs_the_task_inline_after_allocation() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let creator = thread::current().id();
        let calls = Arc::new(Mutex::new(Vec::new()));
        let hook: crate::sqliteint::FaultHook = Arc::new({
            let calls = calls.clone();
            move |id| {
                if thread::current().id() == creator {
                    calls.lock().unwrap().push(id);
                    if id == 200 {
                        return ResultCode::ERROR;
                    }
                }
                ResultCode::OK
            }
        });
        let old = SQLITE3_CONFIG.write().unwrap().fault_hook.replace(hook);
        let worker = thread_create(|()| thread::current().id(), ());
        SQLITE3_CONFIG.write().unwrap().fault_hook = old;
        assert_eq!(*calls.lock().unwrap(), [200]);
        assert_eq!(thread_join(Some(worker.unwrap())), Ok(creator));
    }

    #[test]
    fn rejected_handle_allocation_does_not_consult_worker_fault_or_run_task() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let creator = thread::current().id();
        let calls = Arc::new(Mutex::new(Vec::new()));
        let hook: crate::sqliteint::FaultHook = Arc::new({
            let calls = calls.clone();
            move |id| {
                if thread::current().id() == creator {
                    calls.lock().unwrap().push(id);
                }
                ResultCode::OK
            }
        });
        let old = SQLITE3_CONFIG.write().unwrap().fault_hook.replace(hook);
        let old_alloc = global_heap()
            .set_allocation_fault(Some(Arc::new(move |_| thread::current().id() == creator)));
        let ran = Arc::new(AtomicBool::new(false));
        let task_ran = ran.clone();
        let result = thread_create(move |()| task_ran.store(true, Ordering::Relaxed), ());
        SQLITE3_CONFIG.write().unwrap().fault_hook = old;
        global_heap().set_allocation_fault(old_alloc);
        assert_eq!(result.unwrap_err().code, ResultCode::NOMEM);
        assert!(calls.lock().unwrap().is_empty());
        assert!(!ran.load(Ordering::Relaxed));
    }
}
