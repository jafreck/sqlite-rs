//! Global and per-connection status accounting.

use crate::malloc::{global_heap, malloc_mutex, AllocationMeasure};
use crate::mutex::MutexHandle;
use crate::sqliteint::{DbError, DbResult, Lookaside, ResultCode, StatusOperations};
use std::sync::Mutex;

pub const SQLITE_STATUS_MEMORY_USED: i32 = 0;
pub const SQLITE_STATUS_PAGECACHE_USED: i32 = 1;
pub const SQLITE_STATUS_PAGECACHE_OVERFLOW: i32 = 2;
pub const SQLITE_STATUS_SCRATCH_USED: i32 = 3;
pub const SQLITE_STATUS_SCRATCH_OVERFLOW: i32 = 4;
pub const SQLITE_STATUS_MALLOC_SIZE: i32 = 5;
pub const SQLITE_STATUS_PARSER_STACK: i32 = 6;
pub const SQLITE_STATUS_PAGECACHE_SIZE: i32 = 7;
pub const SQLITE_STATUS_SCRATCH_SIZE: i32 = 8;
pub const SQLITE_STATUS_MALLOC_COUNT: i32 = 9;

pub const SQLITE_DBSTATUS_LOOKASIDE_USED: i32 = 0;
pub const SQLITE_DBSTATUS_CACHE_USED: i32 = 1;
pub const SQLITE_DBSTATUS_SCHEMA_USED: i32 = 2;
pub const SQLITE_DBSTATUS_STMT_USED: i32 = 3;
pub const SQLITE_DBSTATUS_LOOKASIDE_HIT: i32 = 4;
pub const SQLITE_DBSTATUS_LOOKASIDE_MISS_SIZE: i32 = 5;
pub const SQLITE_DBSTATUS_LOOKASIDE_MISS_FULL: i32 = 6;
pub const SQLITE_DBSTATUS_CACHE_HIT: i32 = 7;
pub const SQLITE_DBSTATUS_CACHE_MISS: i32 = 8;
pub const SQLITE_DBSTATUS_CACHE_WRITE: i32 = 9;
pub const SQLITE_DBSTATUS_DEFERRED_FKS: i32 = 10;
pub const SQLITE_DBSTATUS_CACHE_USED_SHARED: i32 = 11;
pub const SQLITE_DBSTATUS_CACHE_SPILL: i32 = 12;
pub const SQLITE_DBSTATUS_TEMPBUF_SPILL: i32 = 13;
pub const SQLITE_DBSTATUS_MAX: i32 = SQLITE_DBSTATUS_TEMPBUF_SPILL;

const N_STATUS: usize = SQLITE_STATUS_MALLOC_COUNT as usize + 1;

#[cfg(target_pointer_width = "64")]
type StatValue = i64;
#[cfg(not(target_pointer_width = "64"))]
type StatValue = u32;

fn widen_stat(value: impl Into<i64>) -> i64 {
    value.into()
}

fn page_cache_op(op: i32) -> bool {
    matches!(
        op,
        SQLITE_STATUS_PAGECACHE_USED
            | SQLITE_STATUS_PAGECACHE_OVERFLOW
            | SQLITE_STATUS_PAGECACHE_SIZE
    )
}

#[derive(Default)]
pub(crate) struct StatValues {
    current: [StatValue; N_STATUS],
    highwater: [StatValue; N_STATUS],
}

impl StatValues {
    pub(crate) fn value(&self, op: i32) -> i64 {
        widen_stat(self.current[op as usize])
    }

    pub(crate) fn up(&mut self, op: i32, delta: i64) {
        let i = op as usize;
        self.current[i] = self.current[i].wrapping_add(delta as StatValue);
        self.highwater[i] = self.highwater[i].max(self.current[i]);
    }

    pub(crate) fn down(&mut self, op: i32, delta: i64) {
        assert!(delta >= 0);
        let current = &mut self.current[op as usize];
        *current = current.wrapping_sub(delta as StatValue);
    }

    pub(crate) fn highwater(&mut self, op: i32, value: i64) {
        debug_assert!(value >= 0);
        debug_assert!(matches!(
            op,
            SQLITE_STATUS_MALLOC_SIZE | SQLITE_STATUS_PAGECACHE_SIZE | SQLITE_STATUS_PARSER_STACK
        ));
        let highwater = &mut self.highwater[op as usize];
        *highwater = (*highwater).max(value as StatValue);
    }

    fn sample(&mut self, op: i32, reset: bool) -> (i64, i64) {
        let i = op as usize;
        let result = (widen_stat(self.current[i]), widen_stat(self.highwater[i]));
        if reset {
            self.highwater[i] = self.current[i];
        }
        result
    }
}

#[derive(Default)]
pub struct StatusCounters {
    allocator: Mutex<StatValues>,
    page_cache: Mutex<StatValues>,
}

impl StatusCounters {
    pub(crate) fn with_allocator<T>(&self, with: impl FnOnce(&mut StatValues) -> T) -> T {
        with(&mut self.allocator.lock().expect("allocator status lock"))
    }

    fn with_op<T>(&self, op: i32, with: impl FnOnce(&mut StatValues) -> T) -> T {
        if page_cache_op(op) {
            with(&mut self.page_cache.lock().expect("page cache status lock"))
        } else {
            self.with_allocator(with)
        }
    }

    pub fn value(&self, op: i32) -> i64 {
        self.with_op(op, |status| status.value(op))
    }

    pub fn up(&self, op: i32, delta: i64) {
        self.with_op(op, |status| status.up(op, delta));
    }

    pub fn down(&self, op: i32, delta: i64) {
        self.with_op(op, |status| status.down(op, delta));
    }

    pub fn highwater(&self, op: i32, value: i64) {
        self.with_op(op, |status| status.highwater(op, value));
    }

    pub fn status64(&self, op: i32, reset: bool) -> DbResult<(i64, i64)> {
        if !(0..N_STATUS as i32).contains(&op) {
            return Err(DbError::new(ResultCode::MISUSE, "invalid global status ID"));
        }
        Ok(self.with_op(op, |status| status.sample(op, reset)))
    }
}

/// State accessed by the internal sqlite3Status* operations.
pub fn global_status() -> &'static StatusCounters {
    global_heap().status()
}

static PAGE_CACHE_MUTEX: Mutex<Option<MutexHandle>> = Mutex::new(None);

/// Publish the page-cache owner's status mutex (STATIC_PMEM for the default
/// cache). Clear it on shutdown; a cache without a status mutex leaves it absent.
pub fn set_page_cache_mutex(mutex: Option<MutexHandle>) {
    let old = std::mem::replace(
        &mut *PAGE_CACHE_MUTEX
            .lock()
            .expect("page cache mutex registration"),
        mutex,
    );
    drop(old);
}

pub fn sqlite3_status64(op: i32, reset: bool) -> DbResult<(i64, i64)> {
    let mutex = if page_cache_op(op) {
        PAGE_CACHE_MUTEX
            .lock()
            .expect("page cache mutex registration")
            .clone()
    } else if (0..N_STATUS as i32).contains(&op) {
        malloc_mutex()
    } else {
        None
    };
    let _guard = mutex.as_ref().map(MutexHandle::lock);
    global_status().status64(op, reset)
}

pub fn sqlite3_status(op: i32, reset: bool) -> DbResult<(i32, i32)> {
    sqlite3_status64(op, reset).map(|(current, highwater)| (current as i32, highwater as i32))
}

fn count_lookaside_slots(lookaside: &Lookaside, mut head: Option<usize>) -> u32 {
    let mut count = 0;
    while let Some(slot) = head {
        count += 1;
        head = lookaside.slots[slot].next;
    }
    count
}

fn return_freed_to_unused(lookaside: &mut Lookaside, free: Option<usize>, unused: Option<usize>) {
    if let Some(mut last) = free {
        while let Some(next) = lookaside.slots[last].next {
            last = next;
        }
        lookaside.slots[last].next = unused;
    }
}

pub fn lookaside_used(lookaside: &Lookaside) -> (u32, u32) {
    let unallocated = count_lookaside_slots(lookaside, lookaside.unused)
        + count_lookaside_slots(lookaside, lookaside.small_unused);
    let freed = count_lookaside_slots(lookaside, lookaside.free)
        + count_lookaside_slots(lookaside, lookaside.small_free);
    let highwater = lookaside.slots.len() as u32 - unallocated;
    (highwater - freed, highwater)
}

pub fn lookaside_status(lookaside: &mut Lookaside, reset: bool) -> (u32, u32) {
    let result = lookaside_used(lookaside);
    if reset {
        return_freed_to_unused(lookaside, lookaside.free, lookaside.unused);
        return_freed_to_unused(lookaside, lookaside.small_free, lookaside.small_unused);
        lookaside.unused = lookaside.free.take().or(lookaside.unused);
        lookaside.small_unused = lookaside.small_free.take().or(lookaside.small_unused);
    }
    result
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PagerEvent {
    Hit,
    Miss,
    Write,
    Spill,
}

pub trait PagerStatus {
    fn memory_used(&self) -> i32;
    fn connection_count(&self) -> std::num::NonZeroI32;
    fn page_size(&self) -> u32;
    fn cache_stat(&mut self, event: PagerEvent, reset: bool) -> u32;
}

/// The host lends its live state under connection admission. No schema, pager
/// or statement is destroyed just to measure it.
pub trait ConnectionStatus {
    type Pager: PagerStatus;

    fn lookaside_status(&mut self, reset: bool) -> (u32, u32);
    fn lookaside_event(&mut self, event: LookasideEvent, reset: bool) -> u32;
    fn with_btrees_locked<T>(&mut self, with: impl FnOnce(&mut Self) -> T) -> T;
    fn pagers(&mut self) -> impl Iterator<Item = &mut Self::Pager>;
    fn temp_pager(&mut self) -> Option<&mut Self::Pager>;
    fn schema_allocations(&self, measure: &mut AllocationMeasure<'_>);
    fn statement_allocations(&self, measure: &mut AllocationMeasure<'_>);
    fn deferred_fk_counts(&self) -> (i64, i64);
    fn temp_spill_bytes(&mut self, reset: bool) -> u64;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub enum LookasideEvent {
    Hit,
    MissSize,
    MissFull,
}

pub fn lookaside_event(lookaside: &mut Lookaside, event: LookasideEvent, reset: bool) -> u32 {
    let value = &mut lookaside.stats[event as usize];
    if reset {
        std::mem::take(value)
    } else {
        *value
    }
}

pub fn sqlite3_db_status64(
    db: &mut impl ConnectionStatus,
    op: i32,
    reset: bool,
) -> DbResult<(i64, i64)> {
    let current = match op {
        SQLITE_DBSTATUS_LOOKASIDE_USED => {
            let (current, highwater) = db.lookaside_status(reset);
            return Ok((current.into(), highwater.into()));
        }
        SQLITE_DBSTATUS_LOOKASIDE_HIT..=SQLITE_DBSTATUS_LOOKASIDE_MISS_FULL => {
            let event = match op {
                SQLITE_DBSTATUS_LOOKASIDE_HIT => LookasideEvent::Hit,
                SQLITE_DBSTATUS_LOOKASIDE_MISS_SIZE => LookasideEvent::MissSize,
                _ => LookasideEvent::MissFull,
            };
            return Ok((0, db.lookaside_event(event, reset).into()));
        }
        SQLITE_DBSTATUS_CACHE_USED | SQLITE_DBSTATUS_CACHE_USED_SHARED => {
            db.with_btrees_locked(|db| {
                db.pagers()
                    .map(|pager| {
                        let bytes = pager.memory_used();
                        i64::from(if op == SQLITE_DBSTATUS_CACHE_USED_SHARED {
                            bytes / pager.connection_count().get()
                        } else {
                            bytes
                        })
                    })
                    .sum()
            })
        }
        SQLITE_DBSTATUS_SCHEMA_USED => db.with_btrees_locked(|db| {
            let mut measure = AllocationMeasure::new(global_heap());
            db.schema_allocations(&mut measure);
            i64::from(measure.bytes())
        }),
        SQLITE_DBSTATUS_STMT_USED => {
            let mut measure = AllocationMeasure::new(global_heap());
            db.statement_allocations(&mut measure);
            i64::from(measure.bytes())
        }
        SQLITE_DBSTATUS_CACHE_HIT..=SQLITE_DBSTATUS_CACHE_WRITE | SQLITE_DBSTATUS_CACHE_SPILL => {
            let event = match op {
                SQLITE_DBSTATUS_CACHE_HIT => PagerEvent::Hit,
                SQLITE_DBSTATUS_CACHE_MISS => PagerEvent::Miss,
                SQLITE_DBSTATUS_CACHE_WRITE => PagerEvent::Write,
                _ => PagerEvent::Spill,
            };
            db.pagers().fold(0u64, |total, pager| {
                total.wrapping_add(u64::from(pager.cache_stat(event, reset)))
            }) as i64
        }
        SQLITE_DBSTATUS_TEMPBUF_SPILL => {
            let temp = db.temp_pager().map_or(0, |pager| {
                u64::from(pager.cache_stat(PagerEvent::Write, reset)) * u64::from(pager.page_size())
            });
            temp.wrapping_add(db.temp_spill_bytes(reset)) as i64
        }
        SQLITE_DBSTATUS_DEFERRED_FKS => {
            let (deferred, immediate) = db.deferred_fk_counts();
            i64::from(deferred > 0 || immediate > 0)
        }
        _ => {
            return Err(DbError::new(
                ResultCode::ERROR,
                "invalid connection status ID",
            ))
        }
    };
    Ok((current, 0))
}

pub fn sqlite3_db_status(
    db: &mut impl ConnectionStatus,
    op: i32,
    reset: bool,
) -> DbResult<(i32, i32)> {
    sqlite3_db_status64(db, op, reset).map(|(current, highwater)| {
        (
            (current & 0x7fff_ffff) as i32,
            (highwater & 0x7fff_ffff) as i32,
        )
    })
}

impl StatusOperations for crate::malloc::DbAllocator<'_, '_, '_> {
    fn status_value(&self, category: i32) -> i64 {
        self.heap().status().value(category)
    }

    fn status_up(&mut self, category: i32, amount: i64) {
        self.heap().status().up(category, amount);
    }

    fn status_down(&mut self, category: i32, amount: i64) {
        self.heap().status().down(category, amount);
    }

    fn status_highwater(&mut self, category: i32, value: i64) {
        self.heap().status().highwater(category, value);
    }

    fn lookaside_used(&self) -> (u32, u32) {
        self.lookaside_used()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mutex::{
        mutex_held, sqlite3_default_mutex, sqlite3_mutex_enter, sqlite3_mutex_leave,
        sqlite3_mutex_try, MutexLock, SQLITE_MUTEX_STATIC_PMEM,
    };
    use std::num::NonZeroI32;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    #[test]
    fn page_cache_samples_and_resets_under_the_registered_mutex() {
        struct RecordingMutex {
            lock: MutexHandle,
            entries: AtomicUsize,
        }

        impl MutexLock for RecordingMutex {
            fn enter(&self) {
                sqlite3_mutex_enter(Some(&self.lock));
                self.entries.fetch_add(1, Ordering::Relaxed);
            }

            fn try_enter(&self) -> ResultCode {
                sqlite3_mutex_try(Some(&self.lock))
            }

            fn leave(&self) {
                sqlite3_mutex_leave(Some(&self.lock));
            }

            fn held(&self) -> bool {
                mutex_held(Some(&self.lock))
            }
        }

        let mutex = Arc::new(RecordingMutex {
            lock: sqlite3_default_mutex()
                .alloc(SQLITE_MUTEX_STATIC_PMEM)
                .unwrap(),
            entries: AtomicUsize::new(0),
        });
        let ops = [
            SQLITE_STATUS_PAGECACHE_USED,
            SQLITE_STATUS_PAGECACHE_OVERFLOW,
            SQLITE_STATUS_PAGECACHE_SIZE,
        ];
        for op in ops {
            assert_eq!(sqlite3_status64(op, false).unwrap(), (0, 0));
        }

        set_page_cache_mutex(Some(MutexHandle::from_shared(mutex.clone())));
        {
            let _guard = mutex.lock.lock();
            for op in [
                SQLITE_STATUS_PAGECACHE_USED,
                SQLITE_STATUS_PAGECACHE_OVERFLOW,
            ] {
                global_status().up(op, 12);
                global_status().down(op, 12);
            }
            global_status().highwater(SQLITE_STATUS_PAGECACHE_SIZE, 12);
        }
        for op in ops {
            assert_eq!(sqlite3_status64(op, true).unwrap(), (0, 12));
            assert_eq!(sqlite3_status64(op, false).unwrap(), (0, 0));
        }
        assert_eq!(mutex.entries.load(Ordering::Relaxed), 6);
        assert!(!mutex.held());
        set_page_cache_mutex(None);
        assert_eq!(
            sqlite3_status64(SQLITE_STATUS_PAGECACHE_USED, true).unwrap(),
            (0, 0)
        );
        assert_eq!(mutex.entries.load(Ordering::Relaxed), 6);
    }

    #[test]
    fn highwater_reset_returns_the_old_peak_and_starts_at_current() {
        let stats = StatusCounters::default();
        stats.up(SQLITE_STATUS_PAGECACHE_USED, 6);
        stats.down(SQLITE_STATUS_PAGECACHE_USED, 2);
        stats.highwater(SQLITE_STATUS_PARSER_STACK, 192);
        assert_eq!(
            stats.status64(SQLITE_STATUS_PAGECACHE_USED, true).unwrap(),
            (4, 6)
        );
        assert_eq!(
            stats.status64(SQLITE_STATUS_PAGECACHE_USED, false).unwrap(),
            (4, 4)
        );
        assert_eq!(
            stats.status64(SQLITE_STATUS_PARSER_STACK, true).unwrap(),
            (0, 192)
        );
        assert_eq!(
            stats.status64(SQLITE_STATUS_PARSER_STACK, false).unwrap(),
            (0, 0)
        );
        assert_eq!(
            stats.status64(-1, true).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            stats.status64(10, false).unwrap_err().code,
            ResultCode::MISUSE
        );
    }

    struct Pager {
        memory: i32,
        connections: NonZeroI32,
        writes: u32,
        spills: u32,
    }

    impl PagerStatus for Pager {
        fn memory_used(&self) -> i32 {
            self.memory
        }
        fn connection_count(&self) -> NonZeroI32 {
            self.connections
        }
        fn page_size(&self) -> u32 {
            4096
        }
        fn cache_stat(&mut self, event: PagerEvent, reset: bool) -> u32 {
            let value = match event {
                PagerEvent::Write => &mut self.writes,
                PagerEvent::Spill => &mut self.spills,
                _ => panic!("unexpected test pager event"),
            };
            if reset {
                std::mem::take(value)
            } else {
                *value
            }
        }
    }

    struct Db {
        pagers: [Pager; 2],
        lookaside: Lookaside,
        spill: u64,
        lock_entries: u32,
    }

    impl ConnectionStatus for Db {
        type Pager = Pager;

        fn lookaside_status(&mut self, reset: bool) -> (u32, u32) {
            lookaside_status(&mut self.lookaside, reset)
        }
        fn lookaside_event(&mut self, event: LookasideEvent, reset: bool) -> u32 {
            lookaside_event(&mut self.lookaside, event, reset)
        }
        fn with_btrees_locked<T>(&mut self, with: impl FnOnce(&mut Self) -> T) -> T {
            self.lock_entries += 1;
            with(self)
        }
        fn pagers(&mut self) -> impl Iterator<Item = &mut Pager> {
            self.pagers.iter_mut()
        }
        fn temp_pager(&mut self) -> Option<&mut Pager> {
            self.pagers.get_mut(1)
        }
        fn schema_allocations(&self, measure: &mut AllocationMeasure<'_>) {
            measure.add_hash_entries(2, 9);
            measure.add_bytes(16);
        }
        fn statement_allocations(&self, measure: &mut AllocationMeasure<'_>) {
            measure.add_bytes(24);
        }
        fn deferred_fk_counts(&self) -> (i64, i64) {
            (0, 3)
        }
        fn temp_spill_bytes(&mut self, reset: bool) -> u64 {
            if reset {
                std::mem::take(&mut self.spill)
            } else {
                self.spill
            }
        }
    }

    #[test]
    fn db_status_shares_page_usage_and_resets_only_the_selected_counters() {
        let mut db = Db {
            pagers: [
                Pager {
                    memory: 11,
                    connections: NonZeroI32::new(3).unwrap(),
                    writes: 4,
                    spills: 5,
                },
                Pager {
                    memory: 15,
                    connections: NonZeroI32::new(2).unwrap(),
                    writes: 2,
                    spills: 1,
                },
            ],
            lookaside: Lookaside::default(),
            spill: 0x8000_0000 + 7,
            lock_entries: 0,
        };
        assert_eq!(
            sqlite3_db_status64(&mut db, SQLITE_DBSTATUS_CACHE_USED_SHARED, true).unwrap(),
            (10, 0)
        );
        assert_eq!(
            sqlite3_db_status64(&mut db, SQLITE_DBSTATUS_CACHE_USED, false).unwrap(),
            (26, 0)
        );
        assert_eq!(
            sqlite3_db_status64(&mut db, SQLITE_DBSTATUS_SCHEMA_USED, true).unwrap(),
            (48, 0)
        );
        assert_eq!(
            sqlite3_db_status64(&mut db, SQLITE_DBSTATUS_STMT_USED, false).unwrap(),
            (24, 0)
        );
        assert_eq!(db.lock_entries, 3);
        assert_eq!(
            sqlite3_db_status(&mut db, SQLITE_DBSTATUS_TEMPBUF_SPILL, true).unwrap(),
            (8199, 0)
        );
        assert_eq!(
            sqlite3_db_status(&mut db, SQLITE_DBSTATUS_TEMPBUF_SPILL, false).unwrap(),
            (0, 0)
        );
        assert_eq!(
            sqlite3_db_status(&mut db, SQLITE_DBSTATUS_CACHE_WRITE, true).unwrap(),
            (4, 0)
        );
        assert_eq!(
            sqlite3_db_status(&mut db, SQLITE_DBSTATUS_CACHE_SPILL, true).unwrap(),
            (6, 0)
        );
        assert_eq!(
            sqlite3_db_status(&mut db, SQLITE_DBSTATUS_CACHE_SPILL, false).unwrap(),
            (0, 0)
        );
        assert_eq!(
            sqlite3_db_status(&mut db, SQLITE_DBSTATUS_DEFERRED_FKS, true).unwrap(),
            (1, 0)
        );
        assert_eq!(
            sqlite3_db_status64(&mut db, SQLITE_DBSTATUS_MAX + 1, false)
                .unwrap_err()
                .code,
            ResultCode::ERROR
        );
    }
}
