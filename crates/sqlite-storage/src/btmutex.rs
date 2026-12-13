//! Ordered recursive admission to B-tree shared-cache state.

#![forbid(unsafe_code)]

use core::sqliteint::{DbError, DbResult, ResultCode};
use std::cell::RefCell;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

fn next_id() -> u64 {
    let mut id = NEXT_ID.load(Relaxed);
    loop {
        let next = id.checked_add(1).expect("B-tree identity space exhausted");
        match NEXT_ID.compare_exchange_weak(id, next, Relaxed, Relaxed) {
            Ok(_) => return id,
            Err(current) => id = current,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnectionId(u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BtreeId(u64);

#[derive(Default)]
struct Owner {
    current: Option<ConnectionId>,
    last: Option<ConnectionId>,
}

/// A non-recursive logical lock, separate from the short-lived B-tree data guard.
pub struct BtreeMutex {
    id: BtreeId,
    owner: Mutex<Owner>,
    changed: Condvar,
}

impl Default for BtreeMutex {
    fn default() -> Self {
        Self {
            id: BtreeId(next_id()),
            owner: Mutex::new(Owner::default()),
            changed: Condvar::new(),
        }
    }
}

impl BtreeMutex {
    pub fn id(&self) -> BtreeId {
        self.id
    }

    pub fn last_connection(&self) -> Option<ConnectionId> {
        self.owner.lock().expect("B-tree owner lock").last
    }

    pub(super) fn bind_private(&self, connection: ConnectionId) -> bool {
        let mut owner = self.owner.lock().expect("B-tree owner lock");
        if owner.last.is_some() {
            return false;
        }
        owner.last = Some(connection);
        true
    }

    fn try_enter(&self, connection: ConnectionId) -> bool {
        let mut owner = self.owner.lock().expect("B-tree owner lock");
        if owner.current.is_some() {
            return false;
        }
        owner.current = Some(connection);
        owner.last = Some(connection);
        true
    }

    fn enter(&self, connection: ConnectionId) {
        let mut owner = self.owner.lock().expect("B-tree owner lock");
        owner = self
            .changed
            .wait_while(owner, |owner| owner.current.is_some())
            .expect("B-tree owner lock");
        owner.current = Some(connection);
        owner.last = Some(connection);
    }

    fn leave(&self, connection: ConnectionId) {
        let mut owner = self.owner.lock().expect("B-tree owner lock");
        assert_eq!(owner.current.take(), Some(connection));
        self.changed.notify_one();
    }
}

struct Attachment {
    mutex: Arc<BtreeMutex>,
    wanted: usize,
    locked: bool,
}

impl Attachment {
    fn lock(&mut self, connection: ConnectionId) {
        debug_assert!(!self.locked && self.wanted != 0);
        self.mutex.enter(connection);
        self.locked = true;
    }

    fn unlock(&mut self, connection: ConnectionId) {
        debug_assert!(self.locked);
        self.mutex.leave(connection);
        self.locked = false;
    }
}

/// One per admitted connection. Attach/detach requires exclusive connection
/// access; nested entries on the same connection use shared borrows.
pub struct BtreeLocks {
    id: ConnectionId,
    attachments: RefCell<Vec<Attachment>>,
}

impl Default for BtreeLocks {
    fn default() -> Self {
        Self {
            id: ConnectionId(next_id()),
            attachments: RefCell::new(Vec::new()),
        }
    }
}

fn attachment_index(attachments: &[Attachment], id: BtreeId) -> Result<usize, usize> {
    attachments.binary_search_by_key(&id, |attachment| attachment.mutex.id())
}

impl BtreeLocks {
    pub fn connection_id(&self) -> ConnectionId {
        self.id
    }

    pub(super) fn attach(&mut self, mutex: Arc<BtreeMutex>) -> DbResult<()> {
        let attachments = self.attachments.get_mut();
        let at = match attachment_index(attachments, mutex.id()) {
            Ok(_) => {
                return Err(DbError::new(
                    ResultCode::CONSTRAINT,
                    "shared B-tree already attached to connection",
                ));
            }
            Err(at) => at,
        };
        attachments
            .try_reserve(1)
            .map_err(|_| DbError::new(ResultCode::NOMEM, "cannot allocate B-tree attachment"))?;
        attachments.insert(
            at,
            Attachment {
                mutex,
                wanted: 0,
                locked: false,
            },
        );
        Ok(())
    }

    pub(super) fn detach(&mut self, id: BtreeId) -> DbResult<()> {
        let attachments = self.attachments.get_mut();
        let at = attachment_index(attachments, id)
            .map_err(|_| DbError::new(ResultCode::MISUSE, "B-tree is not attached"))?;
        if attachments[at].wanted != 0 {
            return Err(DbError::new(ResultCode::MISUSE, "B-tree lock is held"));
        }
        attachments.remove(at);
        Ok(())
    }

    pub(super) fn enter_handle(
        &self,
        connection: ConnectionId,
        shared: Option<BtreeId>,
    ) -> DbResult<BtreeGuard<'_>> {
        if connection != self.id {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "B-tree belongs to another connection",
            ));
        }
        if let Some(id) = shared {
            let mut all = self.attachments.borrow_mut();
            let at = attachment_index(&all, id)
                .map_err(|_| DbError::new(ResultCode::MISUSE, "B-tree is not attached"))?;
            self.enter_at(&mut all, at);
        }
        Ok(BtreeGuard {
            locks: self,
            scope: Scope::One(shared),
        })
    }

    fn enter_at(&self, all: &mut [Attachment], at: usize) {
        let (target, later) = all[at..].split_first_mut().expect("attached B-tree");
        target.wanted = target
            .wanted
            .checked_add(1)
            .expect("B-tree lock depth overflow");
        if target.locked {
            return;
        }
        if target.mutex.try_enter(self.id) {
            target.locked = true;
            return;
        }
        // Never block with a later lock held. Preserve recursive demand while
        // temporarily releasing the physical locks, then reacquire in order.
        for attachment in later.iter_mut().filter(|entry| entry.locked) {
            attachment.unlock(self.id);
        }
        target.lock(self.id);
        for attachment in later.iter_mut().filter(|entry| entry.wanted != 0) {
            attachment.lock(self.id);
        }
    }

    pub fn enter_all(&self) -> BtreeGuard<'_> {
        let mut all = self.attachments.borrow_mut();
        for at in 0..all.len() {
            self.enter_at(&mut all, at);
        }
        BtreeGuard {
            locks: self,
            scope: Scope::All,
        }
    }

    fn leave(&self, attachment: &mut Attachment) {
        attachment.wanted -= 1;
        if attachment.wanted == 0 {
            attachment.unlock(self.id);
        }
    }
}

enum Scope {
    One(Option<BtreeId>),
    All,
}

/// Releases exactly the recursive admissions it acquired, including on unwind.
pub struct BtreeGuard<'a> {
    locks: &'a BtreeLocks,
    scope: Scope,
}

impl BtreeGuard<'_> {
    pub(super) fn check(&self, connection: ConnectionId, shared: Option<BtreeId>) -> DbResult<()> {
        let attachments = self.locks.attachments.borrow();
        if connection != self.locks.id
            || matches!(self.scope, Scope::One(id) if id != shared)
            || shared.is_some_and(|id| {
                attachment_index(&attachments, id).map_or(true, |at| !attachments[at].locked)
            })
        {
            return Err(DbError::new(ResultCode::MISUSE, "B-tree mutex is not held"));
        }
        Ok(())
    }
}

impl Drop for BtreeGuard<'_> {
    fn drop(&mut self) {
        if matches!(self.scope, Scope::One(None)) {
            return;
        }
        let mut all = self.locks.attachments.borrow_mut();
        match self.scope {
            Scope::One(Some(id)) => {
                let at = attachment_index(&all, id).expect("guarded attachment");
                self.locks.leave(&mut all[at]);
            }
            Scope::All => {
                for attachment in all.iter_mut() {
                    self.locks.leave(attachment);
                }
            }
            Scope::One(None) => unreachable!(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::thread;
    use std::time::Duration;

    fn connect(gates: &[&Arc<BtreeMutex>]) -> BtreeLocks {
        let mut locks = BtreeLocks::default();
        for gate in gates {
            locks.attach(Arc::clone(gate)).unwrap();
        }
        locks
    }

    #[test]
    fn recursive_entry_and_all_guard_balance() {
        let gate = Arc::new(BtreeMutex::default());
        let mut locks = connect(&[&gate]);
        let id = locks.id;
        assert_eq!(
            locks.attach(Arc::clone(&gate)).unwrap_err().code,
            ResultCode::CONSTRAINT
        );
        let outer = locks.enter_handle(id, Some(gate.id())).unwrap();
        drop(locks.enter_all());
        assert_eq!(gate.owner.lock().unwrap().current, Some(id));
        drop(outer);
        assert_eq!(gate.owner.lock().unwrap().current, None);
        assert_eq!(gate.last_connection(), Some(id));
        locks.detach(gate.id()).unwrap();
        assert!(matches!(locks.enter_handle(id, Some(gate.id())), Err(error)
            if error.code == ResultCode::MISUSE));
    }

    #[test]
    fn admission_check_does_not_hold_attachment_borrow_into_nested_work() {
        let first = Arc::new(BtreeMutex::default());
        let second = Arc::new(BtreeMutex::default());
        let locks = connect(&[&first, &second]);
        let outer = locks.enter_handle(locks.id, Some(first.id())).unwrap();
        let other = locks.enter_handle(locks.id, Some(second.id())).unwrap();

        let work = || {
            drop(other);
            assert_eq!(second.owner.lock().unwrap().current, None);
            let nested = locks.enter_handle(locks.id, Some(second.id())).unwrap();
            nested.check(locks.id, Some(second.id())).unwrap();
            assert_eq!(
                outer.check(locks.id, Some(second.id())).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(first.owner.lock().unwrap().current, Some(locks.id));
        };
        outer.check(locks.id, Some(first.id())).unwrap();
        work();
        assert_eq!(second.owner.lock().unwrap().current, None);
    }

    #[test]
    fn contention_releases_later_lock_then_restores_recursive_depth() {
        let early = Arc::new(BtreeMutex::default());
        let late = Arc::new(BtreeMutex::default());
        let first = connect(&[&late, &early]);
        let second = connect(&[&early, &late]);
        let (has_early, owns_early) = mpsc::channel();
        let (has_late, owns_late) = mpsc::channel();
        let (finished, done) = mpsc::channel();
        let (early_id, late_id) = (early.id(), late.id());
        let worker = thread::spawn(move || {
            let _early = second.enter_handle(second.id, Some(early_id)).unwrap();
            has_early.send(()).unwrap();
            owns_late.recv().unwrap();
            let _late = second.enter_handle(second.id, Some(late_id)).unwrap();
        });
        let contender = thread::spawn(move || {
            let outer = first.enter_handle(first.id, Some(late_id)).unwrap();
            let inner = first.enter_handle(first.id, Some(late_id)).unwrap();
            has_late.send(()).unwrap();
            owns_early.recv().unwrap();
            drop(first.enter_handle(first.id, Some(early_id)).unwrap());
            drop(inner);
            assert_eq!(first.attachments.borrow()[1].wanted, 1);
            assert_eq!(late.owner.lock().unwrap().current, Some(first.id));
            drop(outer);
            finished.send(()).unwrap();
        });
        done.recv_timeout(Duration::from_secs(5))
            .expect("ordered entry must not deadlock");
        worker.join().unwrap();
        contender.join().unwrap();
    }
}
