//! Ordered recursive admission to B-tree shared-cache state.

#![forbid(unsafe_code)]

use crate::btree::Btree;
use core::sqliteint::{DbError, DbResult, ResultCode};
use std::cell::Cell;
use std::marker::PhantomData;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, TryLockError};
use std::thread::{self, ThreadId};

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

    fn bind_private(&self, connection: ConnectionId) -> bool {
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
    attached_at: u64,
    sharable: bool,
    wanted: usize,
    snapshot_wanted: usize,
    locked: bool,
}

impl Attachment {
    fn id(&self) -> BtreeId {
        self.mutex.id()
    }

    fn lock(&mut self, connection: ConnectionId) {
        debug_assert!(self.sharable && !self.locked && self.wanted != 0);
        self.mutex.enter(connection);
        self.locked = true;
    }

    fn unlock(&mut self, connection: ConnectionId) {
        debug_assert!(self.sharable && self.locked);
        self.mutex.leave(connection);
        self.locked = false;
    }
}

#[derive(Default)]
struct Registry {
    attachments: Vec<Attachment>,
    last_attachment: u64,
    owner: Option<(ThreadId, usize)>,
}

/// One per connection. Only this handle can change the attachment registry.
pub struct BtreeLocks {
    admission: BtreeAdmission,
}

/// Admission for a connection whose connection-level gate is already held.
/// Guards can coexist with attachment changes made through `BtreeLocks`.
pub struct BtreeAdmission {
    id: ConnectionId,
    registry: Arc<Mutex<Registry>>,
    // Keep guards thread-bound, as with a borrow of the original BtreeLocks.
    not_sync: PhantomData<Cell<()>>,
}

impl Default for BtreeLocks {
    fn default() -> Self {
        Self {
            admission: BtreeAdmission {
                id: ConnectionId(next_id()),
                registry: Arc::default(),
                not_sync: PhantomData,
            },
        }
    }
}

fn attachment_index(attachments: &[Attachment], id: BtreeId) -> Result<usize, usize> {
    attachments.binary_search_by_key(&id, Attachment::id)
}

fn attached_at(attachments: &[Attachment], id: BtreeId) -> DbResult<usize> {
    attachment_index(attachments, id)
        .map_err(|_| DbError::new(ResultCode::MISUSE, "B-tree is not attached"))
}

impl BtreeLocks {
    pub fn connection_id(&self) -> ConnectionId {
        self.admission.id
    }

    /// Obtain a handle that does not borrow the attachment registry owner.
    pub fn admission_handle(&self) -> BtreeAdmission {
        BtreeAdmission {
            id: self.admission.id,
            registry: Arc::clone(&self.admission.registry),
            not_sync: PhantomData,
        }
    }

    /// Check whether an enclosing operation still holds admission for a tree.
    pub fn is_admitted(&self, id: BtreeId) -> DbResult<bool> {
        let registry = self.admission.registry()?;
        let at = attached_at(&registry.attachments, id)?;
        Ok(registry.attachments[at].wanted != 0)
    }

    pub(super) fn attach(&mut self, mutex: Arc<BtreeMutex>, sharable: bool) -> DbResult<()> {
        let mut registry = self.admission.registry()?;
        let at = match attachment_index(&registry.attachments, mutex.id()) {
            Ok(_) => {
                return Err(DbError::new(
                    ResultCode::CONSTRAINT,
                    if sharable {
                        "shared B-tree already attached to connection"
                    } else {
                        "private B-tree is already attached"
                    },
                ));
            }
            Err(at) => at,
        };
        registry
            .attachments
            .try_reserve(1)
            .map_err(|_| DbError::new(ResultCode::NOMEM, "cannot allocate B-tree attachment"))?;
        if !sharable && !mutex.bind_private(self.connection_id()) {
            return Err(DbError::new(
                ResultCode::CONSTRAINT,
                "private B-tree is already attached",
            ));
        }
        let attached_at = registry
            .last_attachment
            .checked_add(1)
            .expect("B-tree attachment sequence overflow");
        registry.last_attachment = attached_at;
        registry.attachments.insert(
            at,
            Attachment {
                mutex,
                attached_at,
                sharable,
                wanted: 0,
                snapshot_wanted: 0,
                locked: false,
            },
        );
        Ok(())
    }

    pub(super) fn detach(&mut self, id: BtreeId, closing: bool) -> DbResult<()> {
        let mut registry = self.admission.registry()?;
        let at = attached_at(&registry.attachments, id)?;
        let entry = &registry.attachments[at];
        // All-tree guards release only surviving entries. Explicit guards must
        // still be released before closing, as must any shared-cache lock.
        if entry.wanted != 0
            && !(closing && !entry.sharable && entry.wanted == entry.snapshot_wanted)
        {
            return Err(DbError::new(ResultCode::MISUSE, "B-tree lock is held"));
        }
        registry.attachments.remove(at);
        Ok(())
    }

    pub(super) fn enter_handle(
        &self,
        connection: ConnectionId,
        tree: BtreeId,
    ) -> DbResult<BtreeGuard<'_>> {
        self.admission.enter_handle(connection, tree)
    }

    pub fn enter_all(&self) -> BtreeGuard<'_> {
        self.admission
            .enter_all()
            .expect("B-tree connection must be admitted on this thread")
    }
}

impl BtreeAdmission {
    fn registry(&self) -> DbResult<MutexGuard<'_, Registry>> {
        let concurrent = || {
            DbError::new(
                ResultCode::MISUSE,
                "B-tree connection is admitted on another thread",
            )
        };
        // Do not wait on a competing entry: it can be waiting for a B-tree
        // held by this thread. Valid reentry never retains this data guard.
        let registry = match self.registry.try_lock() {
            Ok(registry) => registry,
            Err(TryLockError::WouldBlock) => return Err(concurrent()),
            Err(TryLockError::Poisoned(error)) => panic!("B-tree attachment registry: {error}"),
        };
        if registry
            .owner
            .is_some_and(|(owner, _)| owner != thread::current().id())
        {
            return Err(concurrent());
        }
        Ok(registry)
    }

    fn check_connection(&self, connection: ConnectionId) -> DbResult<()> {
        if connection != self.id {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "B-tree belongs to another connection",
            ));
        }
        Ok(())
    }

    fn enter_handle(&self, connection: ConnectionId, tree: BtreeId) -> DbResult<BtreeGuard<'_>> {
        self.check_connection(connection)?;
        let mut registry = self.registry()?;
        let at = attached_at(&registry.attachments, tree)?;
        self.enter_at(&mut registry.attachments, at);
        Ok(self.guard(&mut registry, Scope::One(tree)))
    }

    /// Enter the distinct trees in shared-cache lock order. The guard borrows
    /// this handle, not the trees or the caller's slice.
    pub fn enter(&self, trees: &[&Btree]) -> DbResult<BtreeGuard<'_>> {
        if let [tree] = trees {
            return self.enter_handle(tree.connection_id(), tree.id());
        }
        let mut ids = Vec::new();
        ids.try_reserve_exact(trees.len())?;
        for tree in trees {
            self.check_connection(tree.connection_id())?;
            ids.push(tree.id());
        }
        ids.sort_unstable();
        ids.dedup();

        let mut registry = self.registry()?;
        for &id in &ids {
            attached_at(&registry.attachments, id)?;
        }
        for &id in &ids {
            let at = attachment_index(&registry.attachments, id).expect("validated attachment");
            self.enter_at(&mut registry.attachments, at);
        }
        Ok(self.guard(&mut registry, Scope::Selected(ids)))
    }

    /// Enter all currently attached trees, excluding later additions.
    pub fn enter_all(&self) -> DbResult<BtreeGuard<'_>> {
        let mut registry = self.registry()?;
        let through = registry.last_attachment;
        for at in 0..registry.attachments.len() {
            self.enter_at(&mut registry.attachments, at);
            registry.attachments[at].snapshot_wanted += 1;
        }
        Ok(self.guard(&mut registry, Scope::AllThrough(through)))
    }

    fn guard(&self, registry: &mut Registry, scope: Scope) -> BtreeGuard<'_> {
        let (_, depth) = registry
            .owner
            .get_or_insert_with(|| (thread::current().id(), 0));
        *depth = depth
            .checked_add(1)
            .expect("B-tree admission depth overflow");
        BtreeGuard {
            admission: self,
            scope,
        }
    }

    fn enter_at(&self, all: &mut [Attachment], at: usize) {
        let (target, later) = all[at..].split_first_mut().expect("attached B-tree");
        target.wanted = target
            .wanted
            .checked_add(1)
            .expect("B-tree lock depth overflow");
        if !target.sharable || target.locked {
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
        for attachment in later
            .iter_mut()
            .filter(|entry| entry.sharable && entry.wanted != 0)
        {
            attachment.lock(self.id);
        }
    }

    fn leave(&self, attachment: &mut Attachment) {
        attachment.wanted -= 1;
        if attachment.sharable && attachment.wanted == 0 {
            attachment.unlock(self.id);
        }
    }
}

enum Scope {
    One(BtreeId),
    Selected(Vec<BtreeId>),
    // The sequence captures surviving entries from the original snapshot.
    AllThrough(u64),
}

impl Scope {
    fn includes(&self, attachment: &Attachment) -> bool {
        match self {
            Self::One(id) => *id == attachment.id(),
            Self::Selected(ids) => ids.binary_search(&attachment.id()).is_ok(),
            Self::AllThrough(through) => attachment.attached_at <= *through,
        }
    }
}

/// Releases exactly the recursive admissions it acquired, including on unwind.
pub struct BtreeGuard<'a> {
    admission: &'a BtreeAdmission,
    scope: Scope,
}

impl BtreeGuard<'_> {
    pub(super) fn check(&self, connection: ConnectionId, tree: BtreeId) -> DbResult<()> {
        let registry = self
            .admission
            .registry
            .lock()
            .expect("B-tree attachment registry");
        let attachments = &registry.attachments;
        let held = connection == self.admission.id
            && attachment_index(attachments, tree).is_ok_and(|at| {
                let attachment = &attachments[at];
                self.scope.includes(attachment)
                    && attachment.wanted != 0
                    && (!attachment.sharable || attachment.locked)
            });
        if !held {
            return Err(DbError::new(ResultCode::MISUSE, "B-tree mutex is not held"));
        }
        Ok(())
    }
}

impl Drop for BtreeGuard<'_> {
    fn drop(&mut self) {
        let mut registry = self
            .admission
            .registry
            .lock()
            .expect("B-tree attachment registry");
        let all = &mut registry.attachments;
        match &self.scope {
            Scope::One(id) => {
                let at = attachment_index(all, *id).expect("guarded attachment");
                self.admission.leave(&mut all[at]);
            }
            Scope::Selected(ids) => {
                for &id in ids {
                    let at = attachment_index(all, id).expect("guarded attachment");
                    self.admission.leave(&mut all[at]);
                }
            }
            Scope::AllThrough(_) => {
                for attachment in all {
                    if self.scope.includes(attachment) {
                        attachment.snapshot_wanted -= 1;
                        self.admission.leave(attachment);
                    }
                }
            }
        }
        let (_, depth) = registry.owner.as_mut().expect("registered B-tree guard");
        *depth -= 1;
        if *depth == 0 {
            registry.owner = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::Duration;

    fn connect(gates: &[&Arc<BtreeMutex>]) -> BtreeLocks {
        let mut locks = BtreeLocks::default();
        for gate in gates {
            locks.attach(Arc::clone(gate), true).unwrap();
        }
        locks
    }

    #[test]
    fn recursive_entry_and_all_guard_balance() {
        let gate = Arc::new(BtreeMutex::default());
        let mut locks = connect(&[&gate]);
        let id = locks.connection_id();
        assert_eq!(
            locks.attach(Arc::clone(&gate), true).unwrap_err().code,
            ResultCode::CONSTRAINT
        );
        let outer = locks.enter_handle(id, gate.id()).unwrap();
        drop(locks.enter_all());
        assert_eq!(gate.owner.lock().unwrap().current, Some(id));
        drop(outer);
        assert_eq!(gate.owner.lock().unwrap().current, None);
        assert_eq!(gate.last_connection(), Some(id));
        locks.detach(gate.id(), false).unwrap();
        assert!(matches!(locks.enter_handle(id, gate.id()), Err(error)
            if error.code == ResultCode::MISUSE));
    }

    #[test]
    fn private_close_can_remove_a_snapshot_entry_but_not_an_explicit_admission() {
        let private = Arc::new(BtreeMutex::default());
        let shared = Arc::new(BtreeMutex::default());
        let mut locks = connect(&[&shared]);
        locks.attach(Arc::clone(&private), false).unwrap();
        let admission = locks.admission_handle();
        let all = admission.enter_all().unwrap();
        let nested_all = admission.enter_all().unwrap();
        let selected = admission
            .enter_handle(locks.connection_id(), private.id())
            .unwrap();
        assert_eq!(
            locks.detach(private.id(), true).unwrap_err().code,
            ResultCode::MISUSE
        );
        drop(selected);
        assert_eq!(
            locks.detach(shared.id(), true).unwrap_err().code,
            ResultCode::MISUSE
        );
        locks.detach(private.id(), true).unwrap();
        drop(nested_all);
        all.check(locks.connection_id(), shared.id()).unwrap();
        drop(all);
        assert_eq!(shared.owner.lock().unwrap().current, None);
    }

    #[test]
    fn admission_check_does_not_hold_attachment_borrow_into_nested_work() {
        let first = Arc::new(BtreeMutex::default());
        let second = Arc::new(BtreeMutex::default());
        let locks = connect(&[&first, &second]);
        let id = locks.connection_id();
        let outer = locks.enter_handle(id, first.id()).unwrap();
        let other = locks.enter_handle(id, second.id()).unwrap();

        let work = || {
            drop(other);
            assert_eq!(second.owner.lock().unwrap().current, None);
            let nested = locks.enter_handle(id, second.id()).unwrap();
            nested.check(id, second.id()).unwrap();
            assert_eq!(
                outer.check(id, second.id()).unwrap_err().code,
                ResultCode::MISUSE
            );
            assert_eq!(first.owner.lock().unwrap().current, Some(id));
        };
        outer.check(id, first.id()).unwrap();
        work();
        assert_eq!(second.owner.lock().unwrap().current, None);
    }

    #[test]
    fn separate_handle_cannot_reenter_from_another_thread() {
        let gate = Arc::new(BtreeMutex::default());
        let locks = connect(&[&gate]);
        let other = locks.admission_handle();
        let guard = locks.enter_all();
        let other = thread::spawn(move || {
            assert!(matches!(other.enter_all(), Err(error) if error.code == ResultCode::MISUSE));
            other
        })
        .join()
        .unwrap();
        drop(guard);
        thread::spawn(move || drop(other.enter_all().unwrap()))
            .join()
            .unwrap();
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
            let id = second.connection_id();
            let _early = second.enter_handle(id, early_id).unwrap();
            has_early.send(()).unwrap();
            owns_late.recv().unwrap();
            let _late = second.enter_handle(id, late_id).unwrap();
        });
        let contender = thread::spawn(move || {
            let id = first.connection_id();
            let admission = first.admission_handle();
            let outer = admission.enter_handle(id, late_id).unwrap();
            let inner = first.enter_handle(id, late_id).unwrap();
            has_late.send(()).unwrap();
            owns_early.recv().unwrap();
            drop(admission.enter_all().unwrap());
            drop(inner);
            assert_eq!(late.owner.lock().unwrap().current, Some(id));
            outer.check(id, late_id).unwrap();
            drop(outer);
            assert_eq!(late.owner.lock().unwrap().current, None);
            finished.send(()).unwrap();
        });
        done.recv_timeout(Duration::from_secs(5))
            .expect("ordered entry must not deadlock");
        worker.join().unwrap();
        contender.join().unwrap();
    }
}
