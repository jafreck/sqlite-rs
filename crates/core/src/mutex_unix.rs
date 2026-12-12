//! Unix-profile mutexes, implemented using safe standard-library synchronization.

use crate::malloc::{global_heap, Allocation};
use crate::mutex::{
    MutexBackend, MutexHandle, MutexLock, MutexMethods, SQLITE_MUTEX_FAST, SQLITE_MUTEX_RECURSIVE,
    SQLITE_MUTEX_STATIC_MAIN, SQLITE_MUTEX_STATIC_VFS3,
};
use crate::sqliteint::{DbResult, ResultCode};
use std::sync::atomic::{fence, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};

fn thread_token() -> usize {
    static NEXT_TOKEN: AtomicUsize = AtomicUsize::new(1);
    thread_local! {
        static TOKEN: usize = NEXT_TOKEN
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |token| token.checked_add(1))
            .expect("SQLite mutex thread tokens exhausted");
    }
    TOKEN.with(|token| *token)
}

struct UnixMutex {
    owner: AtomicUsize,
    // Only the owner accesses depth; wait_lock coordinates sleeping and final release.
    depth: AtomicUsize,
    wait_lock: Mutex<()>,
    released: Condvar,
    recursive: bool,
    _allocation: Option<Allocation>,
}

impl UnixMutex {
    const fn new(recursive: bool, allocation: Option<Allocation>) -> Self {
        Self {
            owner: AtomicUsize::new(0),
            depth: AtomicUsize::new(0),
            wait_lock: Mutex::new(()),
            released: Condvar::new(),
            recursive,
            _allocation: allocation,
        }
    }

    fn acquire(&self, token: usize) -> bool {
        let claim = self
            .owner
            .compare_exchange(0, token, Ordering::Acquire, Ordering::Relaxed);
        let depth = match claim {
            Ok(_) => 1,
            Err(owner) if self.recursive && owner == token => self
                .depth
                .load(Ordering::Relaxed)
                .checked_add(1)
                .expect("recursive mutex depth"),
            Err(_) => return false,
        };
        self.depth.store(depth, Ordering::Relaxed);
        true
    }
}

impl MutexLock for UnixMutex {
    fn enter(&self) {
        let token = thread_token();
        if self.acquire(token) {
            return;
        }
        assert_ne!(
            self.owner.load(Ordering::Relaxed),
            token,
            "non-recursive SQLite mutex entered twice"
        );
        let mut waiting = self.wait_lock.lock().expect("mutex wait lock");
        while !self.acquire(token) {
            waiting = self.released.wait(waiting).expect("mutex wait lock");
        }
    }

    fn try_enter(&self) -> ResultCode {
        if self.acquire(thread_token()) {
            ResultCode::OK
        } else {
            ResultCode::BUSY
        }
    }

    fn leave(&self) {
        assert_eq!(
            self.owner.load(Ordering::Relaxed),
            thread_token(),
            "SQLite mutex left by a non-owner"
        );
        let depth = self.depth.load(Ordering::Relaxed) - 1;
        self.depth.store(depth, Ordering::Relaxed);
        if depth == 0 {
            let _waiting = self.wait_lock.lock().expect("mutex wait lock");
            self.owner.store(0, Ordering::Release);
            self.released.notify_one();
        }
    }

    fn held(&self) -> bool {
        self.owner.load(Ordering::Relaxed) == thread_token()
    }
}

#[repr(align(128))]
struct StaticMutex(UnixMutex);

static STATIC_MUTEXES: [StaticMutex;
    (SQLITE_MUTEX_STATIC_VFS3 - SQLITE_MUTEX_STATIC_MAIN + 1) as usize] =
    [const { StaticMutex(UnixMutex::new(false, None)) };
        (SQLITE_MUTEX_STATIC_VFS3 - SQLITE_MUTEX_STATIC_MAIN + 1) as usize];

struct UnixBackend;

impl MutexBackend for UnixBackend {
    fn init(&self) -> DbResult<()> {
        Ok(())
    }

    fn end(&self) -> DbResult<()> {
        Ok(())
    }

    fn alloc(&self, kind: i32) -> DbResult<MutexHandle> {
        match kind {
            SQLITE_MUTEX_FAST | SQLITE_MUTEX_RECURSIVE => {
                let charge = global_heap().allocate(std::mem::size_of::<UnixMutex>())?;
                Ok(MutexHandle::from_shared(Arc::new(UnixMutex::new(
                    kind == SQLITE_MUTEX_RECURSIVE,
                    Some(charge),
                ))))
            }
            _ => Ok(MutexHandle::from_static(
                &STATIC_MUTEXES[(kind - SQLITE_MUTEX_STATIC_MAIN) as usize].0,
            )),
        }
    }
}

static METHODS: MutexMethods = MutexMethods::Builtin(&UnixBackend);

pub const fn sqlite3_default_mutex() -> &'static MutexMethods {
    &METHODS
}

pub fn sqlite3_memory_barrier() {
    fence(Ordering::SeqCst);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mutex::{
        mutex_held, sqlite3_mutex_try, SQLITE_MUTEX_STATIC_APP1, SQLITE_MUTEX_STATIC_APP2,
    };
    use std::sync::mpsc;
    use std::thread;
    use std::time::Duration;

    #[test]
    fn try_acquires_unowned_mutex_while_wait_lock_is_held() {
        let mutex = UnixMutex::new(false, None);
        let waiting = mutex.wait_lock.lock().unwrap();
        let (send, receive) = mpsc::channel();
        thread::scope(|scope| {
            scope.spawn(|| {
                let result = mutex.try_enter();
                send.send(result).unwrap();
                if result == ResultCode::OK {
                    mutex.leave();
                }
            });
            let result = receive.recv_timeout(Duration::from_secs(5));
            drop(waiting);
            assert_eq!(result.unwrap(), ResultCode::OK);
        });
    }

    #[test]
    fn recursive_try_succeeds_while_waiter_holds_bookkeeping_lock() {
        let mutex = &UnixMutex::new(true, None);
        let (acquired, ready) = mpsc::channel();
        let (retry, requested) = mpsc::channel();
        let (send, receive) = mpsc::channel();
        thread::scope(|scope| {
            scope.spawn(move || {
                mutex.enter();
                acquired.send(()).unwrap();
                requested.recv().unwrap();
                let result = mutex.try_enter();
                if result == ResultCode::OK {
                    mutex.leave();
                    assert!(mutex.held());
                }
                send.send(result).unwrap();
                mutex.leave();
            });
            ready.recv().unwrap();
            // Reproduce a waiter paused between taking the wait lock and sleeping.
            let waiting = mutex.wait_lock.lock().unwrap();
            retry.send(()).unwrap();
            let result = receive.recv_timeout(Duration::from_secs(5));
            drop(waiting);
            assert_eq!(result.unwrap(), ResultCode::OK);
        });
        assert_eq!(mutex.try_enter(), ResultCode::OK);
        mutex.leave();
    }

    #[test]
    fn recursive_depth_blocks_other_threads_until_the_last_leave() {
        let handle = MutexHandle::from_shared(Arc::new(UnixMutex::new(true, None)));
        let outer = handle.lock();
        let inner = handle.try_lock().ok().unwrap();
        assert!(mutex_held(Some(&handle)));
        let (send, receive) = mpsc::channel();
        thread::scope(|scope| {
            scope.spawn(|| {
                send.send(sqlite3_mutex_try(Some(&handle))).unwrap();
                let _guard = handle.lock();
                send.send(ResultCode::OK).unwrap();
            });
            assert_eq!(receive.recv().unwrap(), ResultCode::BUSY);
            drop(inner);
            assert!(mutex_held(Some(&handle)));
            drop(outer);
            assert_eq!(receive.recv().unwrap(), ResultCode::OK);
        });
        assert!(!mutex_held(Some(&handle)));
    }

    #[test]
    fn static_ids_are_shared_but_different_ids_are_independent() {
        let methods = sqlite3_default_mutex();
        let first = methods.alloc(SQLITE_MUTEX_STATIC_APP1).unwrap();
        let alias = methods.alloc(SQLITE_MUTEX_STATIC_APP1).unwrap();
        let other = methods.alloc(SQLITE_MUTEX_STATIC_APP2).unwrap();
        let _held = first.lock();
        assert_eq!(sqlite3_mutex_try(Some(&alias)), ResultCode::BUSY);
        assert!(other.try_lock().is_ok());
        assert_eq!(methods.alloc(-1).err().unwrap().code, ResultCode::MISUSE);
    }
}
