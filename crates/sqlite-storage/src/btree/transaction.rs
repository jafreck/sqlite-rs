//! B-tree attachment, transaction lifetime and auto-vacuum.

use super::balance::allocate_btree_page;
use super::page::{
    btree_clear_has_content, btree_get_page, btree_init_page, btree_invoke_busy_handler,
    btree_release_all_cursor_pages, clear_all_shared_cache_table_locks, corrupt_page,
    downgrade_all_shared_cache_table_locks, find_cell, invalidate_all_overflow_cache, page_reinit,
    ptrmap_get, ptrmap_put, query_shared_cache_table_lock, release_page_not_null, release_page_one,
    save_all_cursors, save_cursor_position, set_shared_cache_table_lock,
    sqlite3_btree_clear_cursor, with_page_diagnostics, zero_page, SharedCacheBlocked, BTALLOC_ANY,
    BTALLOC_EXACT, BTALLOC_LE, MAGIC_HEADER,
};
use super::{
    Binding, BtShared, Btree, TransactionRequest, TransactionState, BTREE_AUTOVACUUM_FULL,
    BTREE_AUTOVACUUM_INCR, BTREE_AUTOVACUUM_NONE, BTREE_MEMORY, BTREE_SINGLE, BTREE_UNORDERED,
    SQLITE_DEFAULT_AUTOVACUUM,
};
use crate::btmutex::{BtreeGuard, BtreeLocks, ConnectionId};
use crate::btreeint::{
    get_4byte, put_4byte, BtSharedState, BtreeState, CursorState, MemPage, PageGeometry,
    PointerMapKind, TableLockKind, BTCF_AT_LAST, BTCF_VALID_NKEY, BTCF_VALID_OVFL, BTCF_WRITE_FLAG,
    BTS_EXCLUSIVE, BTS_FAST_SECURE, BTS_INITIALLY_EMPTY, BTS_NO_WAL, BTS_OVERWRITE,
    BTS_PAGESIZE_FIXED, BTS_PENDING, BTS_READ_ONLY, BTS_SECURE_DELETE, PTF_INTKEY, PTF_LEAF,
    PTF_LEAFDATA,
};
use crate::pager::journal::JournalPager;
use crate::pager::{ClosePolicy, DbPage, JournalMode, LockingMode, Pager, Pgno};
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    BusyHandler, DbError, DbResult, FileName, InterruptFlag, ResultCode, SavepointOp, Schema,
    SQLITE_DEFAULT_MMAP_SIZE, SQLITE_DEFAULT_SYNCHRONOUS, SQLITE_DEFAULT_WAL_SYNCHRONOUS,
};
use core::sqlitelimit::{SQLITE_DEFAULT_CACHE_SIZE, SQLITE_MAX_PAGE_SIZE};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::{Arc, Condvar, Mutex, Weak};
use std::thread::{self, ThreadId};
use vfs::os::{os_full_pathname, FileControl, OpenFlags, Vfs};

pub(crate) const FCNTL_PDB: i32 = 30;
const OPEN_MEMORY: OpenFlags = OpenFlags::from_bits(0x80);
const OPEN_SHARED_CACHE: OpenFlags = OpenFlags::from_bits(0x0002_0000);
const OPEN_PRIVATE_CACHE: OpenFlags = OpenFlags::from_bits(0x0004_0000);
const PAGE_COUNT: usize = 28;
const FIRST_FREE: usize = 32;
const FREE_COUNT: usize = 36;
const SCHEMA_COOKIE: usize = 40;
const LARGEST_ROOT: usize = 52;
const INCR_VACUUM: usize = 64;
const BUSY_SNAPSHOT: ResultCode = ResultCode(5 | (2 << 8));
const ABORT_ROLLBACK: ResultCode = ResultCode(4 | (2 << 8));

// This profile compiles out setDefaultSyncFlag: the two default levels agree.
const _: () = assert!(SQLITE_DEFAULT_SYNCHRONOUS == SQLITE_DEFAULT_WAL_SYNCHRONOUS);

#[derive(Default)]
pub struct BeginOptions<'a> {
    pub savepoints: usize,
    pub journal_in_memory: bool,
    pub reset_database: bool,
    pub writable_schema: bool,
    pub busy: Option<&'a mut BusyHandler>,
    pub connection_blocked: Option<&'a mut dyn FnMut(ConnectionId)>,
}

/// Receives the original size, free-page count and page size. The engine
/// supplies the connection's database-name argument to its callback.
pub type VacuumBudget<'a> = dyn FnMut(Pgno, Pgno, u32) -> Pgno + 'a;

#[derive(Default)]
pub struct CommitOptions<'a> {
    pub busy: Option<&'a mut BusyHandler>,
    pub vacuum_budget: Option<&'a mut VacuumBudget<'a>>,
    /// Another active statement still needs this handle's read transaction.
    pub keep_read: bool,
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn readonly() -> DbError {
    DbError::new(ResultCode::READONLY, "B-tree is read-only")
}

fn not_a_database() -> DbError {
    DbError::new(ResultCode::NOTADB, "file is not a database")
}

fn log_error(error: &DbError) {
    let _ = sqlite3_log(
        error.code,
        b"%s",
        &[PrintfArg::Text(Some(error.message_bytes()))],
        &mut PrintfContext::default(),
    );
}

fn valid_page_size(size: u32) -> bool {
    (512..=SQLITE_MAX_PAGE_SIZE).contains(&size) && size.is_power_of_two()
}

fn header_page_size(header: &[u8]) -> u32 {
    (u32::from(header[16]) << 8) | (u32::from(header[17]) << 16)
}

fn configure_geometry(shared: &mut BtSharedState, geometry: PageGeometry) {
    shared.geometry = geometry;
    let usable = geometry.usable_size();
    shared.max_local = ((usable - 12) * 64 / 255 - 23) as u16;
    shared.min_local = ((usable - 12) * 32 / 255 - 23) as u16;
    shared.max_leaf = (usable - 35) as u16;
    shared.min_leaf = shared.min_local;
    shared.max_one_byte_payload = shared.max_local.min(127) as u8;
}

fn reinitialize_page(pin: &DbPage) -> DbResult<()> {
    let page_one = pin.try_header()?.pgno == 1;
    let geometry = pin.try_with_bytes(|bytes, _| {
        // Playback saves all cursor paths first. Page one is the retained
        // B-tree pin and carries the reserve in its restored image.
        let size = bytes.len() as u32;
        let reserve = if page_one { bytes[20] } else { 0 };
        PageGeometry::new(size, reserve).or_else(|_| PageGeometry::new(size, 0))
    })??;
    page_reinit(pin, geometry, false)
}

struct CacheKey {
    vfs: Weak<dyn Vfs>,
    path: Vec<u8>,
}

enum CacheState {
    Opening(ThreadId),
    Open(Weak<BtShared>),
}

struct CacheEntry {
    key: Arc<CacheKey>,
    state: CacheState,
}

static SHARED_CACHES: Mutex<Vec<CacheEntry>> = Mutex::new(Vec::new());
static CACHE_OPENED: Condvar = Condvar::new();

enum SharedOpen {
    Attached(Btree),
    Reserved(OpeningCache),
}

/// Serialize creation for one key without holding the registry during VFS I/O.
struct OpeningCache(Arc<CacheKey>);

impl OpeningCache {
    fn publish(self, cache: &Arc<BtShared>) {
        let mut registry = SHARED_CACHES.lock().expect("B-tree shared-cache registry");
        let entry = registry
            .iter_mut()
            .find(|entry| Arc::ptr_eq(&entry.key, &self.0))
            .expect("reserved shared-cache key");
        entry.state = CacheState::Open(Arc::downgrade(cache));
    }
}

impl Drop for OpeningCache {
    fn drop(&mut self) {
        let mut registry = SHARED_CACHES.lock().expect("B-tree shared-cache registry");
        registry.retain(|entry| {
            !Arc::ptr_eq(&entry.key, &self.0) || matches!(entry.state, CacheState::Open(_))
        });
        CACHE_OPENED.notify_all();
    }
}

fn find_or_reserve_cache(
    locks: &mut BtreeLocks,
    vfs: &Arc<dyn Vfs>,
    path: &[u8],
) -> DbResult<SharedOpen> {
    let vfs = Arc::downgrade(vfs);
    let mut registry = SHARED_CACHES.lock().expect("B-tree shared-cache registry");
    loop {
        registry.retain(|entry| match &entry.state {
            CacheState::Opening(_) => true,
            CacheState::Open(cache) => cache.strong_count() != 0,
        });
        let entry = registry
            .iter()
            .find(|entry| entry.key.vfs.ptr_eq(&vfs) && entry.key.path == path);
        match entry.map(|entry| &entry.state) {
            Some(CacheState::Open(cache)) => {
                if let Some(cache) = cache.upgrade() {
                    // Attaching touches only the connection's attachment list.
                    return Btree::attach(locks, cache).map(SharedOpen::Attached);
                }
            }
            Some(CacheState::Opening(owner)) => {
                if *owner == thread::current().id() {
                    return Err(DbError::new(
                        ResultCode::LOCKED,
                        "shared cache is already being opened on this thread",
                    ));
                }
                registry = CACHE_OPENED
                    .wait(registry)
                    .expect("B-tree shared-cache registry");
            }
            None => {
                registry.try_reserve(1)?;
                let mut owned_path = Vec::new();
                owned_path.try_reserve_exact(path.len())?;
                owned_path.extend_from_slice(path);
                let key = Arc::new(CacheKey {
                    vfs,
                    path: owned_path,
                });
                registry.push(CacheEntry {
                    key: Arc::clone(&key),
                    state: CacheState::Opening(thread::current().id()),
                });
                return Ok(SharedOpen::Reserved(OpeningCache(key)));
            }
        }
    }
}

pub fn open(
    locks: &mut BtreeLocks,
    vfs: Arc<dyn Vfs>,
    filename: Option<&FileName>,
    flags: u8,
    vfs_flags: OpenFlags,
) -> DbResult<Btree> {
    open_with_options(
        locks,
        vfs,
        filename,
        flags,
        vfs_flags,
        false,
        SQLITE_DEFAULT_MMAP_SIZE,
    )
}

/// The connection resolves its temp-store and initial mmap settings before
/// opening. The VFS flags already include its shared/private-cache selection.
pub fn open_with_options(
    locks: &mut BtreeLocks,
    vfs: Arc<dyn Vfs>,
    filename: Option<&FileName>,
    mut flags: u8,
    mut vfs_flags: OpenFlags,
    temp_in_memory: bool,
    mmap_limit: i64,
) -> DbResult<Btree> {
    let filename = filename.filter(|name| !name.path.is_empty());
    let temporary = filename.is_none();
    if (flags & BTREE_UNORDERED != 0 && flags & BTREE_SINGLE == 0)
        || (flags & BTREE_SINGLE != 0 && !temporary)
    {
        return Err(misuse("invalid flags for temporary B-tree"));
    }
    let memory = flags & BTREE_MEMORY != 0
        || (temporary && temp_in_memory)
        || vfs_flags.contains(OPEN_MEMORY)
        || filename.is_some_and(|name| name.path.as_ref() == b":memory:");
    if memory {
        flags |= BTREE_MEMORY;
    }
    if (memory || temporary) && vfs_flags.contains(OpenFlags::MAIN_DB) {
        vfs_flags = OpenFlags::from_bits(
            (vfs_flags.bits() & !OpenFlags::MAIN_DB.bits()) | OpenFlags::TEMP_DB.bits(),
        );
    }
    let sharable = !temporary
        && (!memory || vfs_flags.contains(OpenFlags::URI))
        && vfs_flags.contains(OPEN_SHARED_CACHE)
        && !vfs_flags.contains(OPEN_PRIVATE_CACHE);
    if !sharable {
        let shared = open_shared(vfs, filename, flags, vfs_flags, mmap_limit, false)?;
        let tree = Btree::attach(locks, Arc::new(shared))?;
        notify_database_open(&tree, &tree.enter(locks)?);
        return Ok(tree);
    }

    let name = filename.expect("shared cache has a filename");
    let full = if memory {
        None
    } else {
        Some(os_full_pathname(
            vfs.as_ref(),
            Path::new(OsStr::from_bytes(&name.path)),
            vfs.max_pathname().saturating_add(1),
        )?)
    };
    let path = full
        .as_ref()
        .map_or(name.path.as_ref(), |full| full.path.as_os_str().as_bytes());
    let (tree, reused) = match find_or_reserve_cache(locks, &vfs, path)? {
        SharedOpen::Attached(tree) => (tree, true),
        SharedOpen::Reserved(opening) => {
            let cache = Arc::new(open_shared(
                Arc::clone(&vfs),
                filename,
                flags,
                vfs_flags,
                mmap_limit,
                true,
            )?);
            let reservation = {
                let shared = cache.state.lock()?;
                let opened = shared.pager.filename(false).expect("named shared pager");
                if opened.path.as_ref() == path {
                    SharedOpen::Reserved(opening)
                } else {
                    // xFullPathname may have resolved a different target at pager open.
                    drop(opening);
                    find_or_reserve_cache(locks, &vfs, &opened.path)?
                }
            };
            match reservation {
                SharedOpen::Attached(tree) => (tree, true),
                SharedOpen::Reserved(opening) => {
                    let tree = Btree::attach(locks, Arc::clone(&cache))?;
                    opening.publish(&cache);
                    (tree, false)
                }
            }
        }
    };
    let guard = tree.enter(locks)?;
    if reused {
        with_shared(&tree, &guard, |shared| {
            if shared.schema.is_none() {
                shared.pager.set_cache_size(SQLITE_DEFAULT_CACHE_SIZE);
            }
            Ok(())
        })?;
    }
    notify_database_open(&tree, &guard);
    Ok(tree)
}

fn notify_database_open(tree: &Btree, guard: &BtreeGuard<'_>) {
    let mut connection = tree.connection_id();
    // This is an advisory open notification, not part of the open result.
    let _ = tree.file_control(
        guard,
        FileControl::Custom {
            opcode: FCNTL_PDB,
            argument: &mut connection,
        },
    );
}

fn open_shared(
    vfs: Arc<dyn Vfs>,
    filename: Option<&FileName>,
    flags: u8,
    vfs_flags: OpenFlags,
    mmap_limit: i64,
    sharable: bool,
) -> DbResult<BtShared> {
    let mut pager = Box::new(JournalPager::open(
        vfs,
        filename,
        8,
        flags,
        vfs_flags,
        Box::new(|pin| {
            if let Err(error) = reinitialize_page(pin) {
                log_error(&error);
            }
        }),
    )?);
    let result = (|| {
        let mut header = [0; 100];
        pager.set_mmap_limit(mmap_limit);
        pager.read_file_header(&mut header)?;
        let requested = header_page_size(&header);
        let fixed = valid_page_size(requested);
        // Initial header reads are advisory. lock_btree validates the locked
        // image, which may instead come from hot-journal recovery or WAL.
        let reserve = if fixed && requested - u32::from(header[20]) >= 480 {
            header[20]
        } else {
            0
        };
        let size = pager.set_page_size(requested, Some(reserve))?;
        let geometry = PageGeometry::new(size, reserve)?;
        let (auto_vacuum, incremental_vacuum) = if fixed {
            (
                get_4byte(&header[LARGEST_ROOT..])? != 0,
                get_4byte(&header[INCR_VACUUM..])? != 0,
            )
        } else {
            let mode = if filename.is_some() && !pager.is_memdb() {
                SQLITE_DEFAULT_AUTOVACUUM
            } else {
                BTREE_AUTOVACUUM_NONE
            };
            (mode != BTREE_AUTOVACUUM_NONE, mode == BTREE_AUTOVACUUM_INCR)
        };
        Ok((geometry, fixed, auto_vacuum, incremental_vacuum))
    })();
    let (geometry, fixed, auto_vacuum, incremental_vacuum) = match result {
        Ok(header) => header,
        Err(error) => {
            if let Err(cleanup) = pager.close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
            {
                log_error(&cleanup);
            }
            return Err(error);
        }
    };
    let bts_flags = (if fixed { BTS_PAGESIZE_FIXED } else { 0 })
        | (if pager.is_readonly() {
            BTS_READ_ONLY
        } else {
            0
        });
    pager.set_cache_size(SQLITE_DEFAULT_CACHE_SIZE);
    let mut shared = BtSharedState {
        pager,
        cursors: Vec::new(),
        page_one: None,
        open_flags: flags,
        auto_vacuum,
        incremental_vacuum,
        truncate_on_commit: false,
        transaction: TransactionState::None,
        max_one_byte_payload: 0,
        reserve_wanted: 0,
        flags: bts_flags,
        read_only_status: None,
        max_local: 0,
        min_local: 0,
        max_leaf: 0,
        min_leaf: 0,
        geometry,
        transactions: 0,
        page_count: 0,
        schema: None,
        has_content: None,
        locks: Vec::new(),
        writer: None,
        temp_space: Vec::new(),
        preformat_size: None,
    };
    configure_geometry(&mut shared, geometry);
    Ok(BtShared::new(shared, sharable))
}

fn remove_from_sharing_list(cache: Arc<BtShared>) -> Option<BtShared> {
    let mut registry = SHARED_CACHES.lock().expect("B-tree shared-cache registry");
    let entry = Arc::downgrade(&cache);
    let last = Arc::into_inner(cache);
    if last.is_some() {
        registry.retain(
            |existing| !matches!(&existing.state, CacheState::Open(cache) if cache.ptr_eq(&entry)),
        );
    }
    last
}

/// Connection teardown closes its own cursors before closing a shared handle;
/// other connections' cursors remain registered on the shared cache.
pub fn close(
    locks: &mut BtreeLocks,
    tree: Btree,
    policy: ClosePolicy,
    interrupt: &InterruptFlag,
) -> DbResult<()> {
    close_with_schema(locks, tree, policy, interrupt, drop)
}

/// Like [`close`], but transfers an existing schema only on the final close
/// of its cache. Cleanup runs after detaching, outside B-tree data and
/// registry guards, before any error can be returned from pager teardown.
pub fn close_with_schema(
    locks: &mut BtreeLocks,
    mut tree: Btree,
    policy: ClosePolicy,
    interrupt: &InterruptFlag,
    cleanup_schema: impl FnOnce(Schema),
) -> DbResult<()> {
    let rollback = {
        let guard = tree.enter(locks)?;
        rollback(&mut tree, &guard, ResultCode::OK, false, false)
    };
    tree.binding.detach(locks, true)?;
    let cache = if tree.binding.sharable {
        remove_from_sharing_list(tree.shared)
    } else {
        Arc::into_inner(tree.shared)
    };
    if let Err(error) = rollback {
        log_error(&error);
    }
    if let Some(cache) = cache {
        let mut shared = cache.state.into_inner();
        if let Some(schema) = shared.schema.take() {
            cleanup_schema(schema);
        }
        trip_all_cursors_locked(&mut shared, ABORT_ROLLBACK, false)?;
        unlock_btree_if_unused(&mut shared);
        free_temp_space(&mut shared);
        shared.pager.close(policy, interrupt)
    } else {
        Ok(())
    }
}

/// Scratch begins with four bytes for an interior cell's child pointer.
pub fn allocate_temp_space(shared: &mut BtSharedState) -> DbResult<()> {
    if shared.temp_space.is_empty() {
        let size = shared.geometry.page_size().get() as usize;
        shared.temp_space.try_reserve_exact(size)?;
        shared.temp_space.resize(size, 0);
    }
    Ok(())
}

fn free_temp_space(shared: &mut BtSharedState) {
    shared.temp_space = Vec::new();
    shared.preformat_size = None;
}

fn with_shared<T>(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    operation: impl FnOnce(&mut BtSharedState) -> DbResult<T>,
) -> DbResult<T> {
    tree.binding.check(guard)?;
    with_page_diagnostics(|| {
        let mut shared = tree.shared.state.lock()?;
        operation(&mut shared)
    })
}

pub fn set_cache_size(tree: &Btree, guard: &BtreeGuard<'_>, pages: i32) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        shared.pager.set_cache_size(pages);
        Ok(())
    })
}

pub fn set_spill_size(tree: &Btree, guard: &BtreeGuard<'_>, pages: i32) -> DbResult<usize> {
    with_shared(tree, guard, |shared| Ok(shared.pager.set_spill_size(pages)))
}

/// Release cache pages that the pager no longer needs, without invalidating pins.
pub fn shrink_cache(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        shared.pager.shrink();
        Ok(())
    })
}

/// Spill unpinned dirty pages from this handle's write transaction without
/// committing it. The connection owns the busy handler's retry count.
pub fn flush_cache(tree: &Btree, guard: &BtreeGuard<'_>, busy: &mut BusyHandler) -> DbResult<()> {
    if tree.state.transaction != TransactionState::Write {
        return tree.binding.check(guard);
    }
    with_pager_busy(tree, guard, Some(busy), |shared| shared.pager.flush())
}

pub fn set_mmap_limit(tree: &Btree, guard: &BtreeGuard<'_>, bytes: i64) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        shared.pager.set_mmap_limit(bytes);
        Ok(())
    })
}

pub fn set_pager_flags(tree: &Btree, guard: &BtreeGuard<'_>, flags: u8) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        shared.pager.set_flags(flags);
        Ok(())
    })
}

/// Return the effective pager locking mode, optionally requesting a new mode.
pub fn locking_mode(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    mode: Option<LockingMode>,
) -> DbResult<LockingMode> {
    with_shared(tree, guard, |shared| Ok(shared.pager.locking_mode(mode)))
}

pub fn journal_mode(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<JournalMode> {
    with_shared(tree, guard, |shared| Ok(shared.pager.journal_mode()))
}

pub fn journal_size_limit(tree: &Btree, guard: &BtreeGuard<'_>, limit: Option<i64>) -> DbResult<i64> {
    with_shared(tree, guard, |shared| Ok(shared.pager.journal_size_limit(limit)))
}

/// Check the pager before starting a journal-mode transition.
pub fn can_change_journal_mode(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<bool> {
    with_shared(tree, guard, |shared| {
        Ok(shared.pager.can_change_journal_mode())
    })
}

fn wal_eligible(pager: &dyn Pager) -> bool {
    pager
        .filename(true)
        .is_some_and(|name| !name.path.is_empty())
        && pager.wal_supported()
}

/// Report whether this database has a persistent filename and VFS support for WAL.
pub fn wal_supported(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<bool> {
    with_shared(tree, guard, |shared| {
        Ok(wal_eligible(shared.pager.as_ref()))
    })
}

/// Consume the pending WAL hook frame count, or return zero if none is pending.
pub fn take_wal_hook_frames(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<u32> {
    with_shared(tree, guard, |shared| Ok(shared.pager.wal_callback()))
}

/// Set the pager's mode and return the effective mode. The caller checks
/// eligibility before the transition and coordinates WAL close and file-header
/// version updates; this operation alone does not change the file format.
pub fn set_journal_mode(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    mode: JournalMode,
    busy: Option<&mut BusyHandler>,
) -> DbResult<JournalMode> {
    with_pager_busy(tree, guard, busy, |shared| {
        let pager = &mut shared.pager;
        if mode.is_wal() && !wal_eligible(pager.as_ref()) {
            return Ok(pager.journal_mode());
        }
        Ok(pager.set_journal_mode(mode))
    })
}

/// Checkpoint and close WAL without changing journal mode. The exclusive lock
/// attempt does not retry: on contention return BUSY without consuming the WAL.
pub fn close_wal(tree: &Btree, guard: &BtreeGuard<'_>, interrupt: &InterruptFlag) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        if shared.transaction != TransactionState::None {
            return Err(DbError::new(
                ResultCode::LOCKED,
                "B-tree transaction blocks WAL close",
            ));
        }
        shared.pager.close_wal(interrupt)
    })
}

fn reserve_bytes(geometry: PageGeometry) -> u8 {
    (geometry.page_size().get() - geometry.usable_size()) as u8
}

pub fn set_page_size(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    size: u32,
    reserve: Option<u8>,
    fixed: bool,
) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        let old_size = shared.geometry.page_size().get();
        let old_reserve = reserve_bytes(shared.geometry);
        let requested_reserve = reserve.unwrap_or(old_reserve);
        if let Some(reserve) = reserve {
            shared.reserve_wanted = reserve;
        }
        if requested_reserve == old_reserve && (size == 0 || size == old_size) {
            return Ok(());
        }
        if shared.flags & BTS_PAGESIZE_FIXED != 0 {
            return Err(readonly());
        }
        let reserve = requested_reserve.max(old_reserve);
        let requested = if valid_page_size(size) {
            if size == 512 && reserve > 32 {
                1024
            } else {
                size
            }
        } else {
            old_size
        };
        PageGeometry::new(requested, reserve)?;
        let actual = shared.pager.set_page_size(requested, Some(reserve))?;
        let geometry = PageGeometry::new(actual, reserve)?;
        if actual != old_size {
            free_temp_space(shared);
        }
        configure_geometry(shared, geometry);
        if fixed {
            shared.flags |= BTS_PAGESIZE_FIXED;
        }
        Ok(())
    })
}

pub fn page_size(tree: &Btree) -> u32 {
    tree.shared
        .state
        .lock()
        .expect("B-tree data lock")
        .geometry
        .page_size()
        .get()
}

pub fn reserve_no_mutex(tree: &Btree) -> u8 {
    reserve_bytes(tree.shared.state.lock().expect("B-tree data lock").geometry)
}

pub fn requested_reserve(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<u8> {
    with_shared(tree, guard, |shared| {
        Ok(shared.reserve_wanted.max(reserve_bytes(shared.geometry)))
    })
}

pub fn max_page_count(tree: &Btree, guard: &BtreeGuard<'_>, limit: Option<Pgno>) -> DbResult<Pgno> {
    with_shared(tree, guard, |shared| Ok(shared.pager.max_page_count(limit)))
}

pub fn secure_delete(tree: &Btree, guard: &BtreeGuard<'_>, mode: Option<u8>) -> DbResult<u8> {
    with_shared(tree, guard, |shared| {
        if let Some(mode) = mode {
            let flags = match mode {
                0 => 0,
                1 => BTS_SECURE_DELETE,
                2 => BTS_OVERWRITE,
                3 => BTS_FAST_SECURE,
                _ => return Err(misuse("invalid secure-delete mode")),
            };
            shared.flags = (shared.flags & !BTS_FAST_SECURE) | flags;
        }
        Ok(((shared.flags & BTS_FAST_SECURE) / BTS_SECURE_DELETE) as u8)
    })
}

pub fn set_auto_vacuum(tree: &Btree, guard: &BtreeGuard<'_>, mode: u8) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        let enabled = mode != BTREE_AUTOVACUUM_NONE;
        if shared.flags & BTS_PAGESIZE_FIXED != 0 && shared.auto_vacuum != enabled {
            return Err(readonly());
        }
        shared.auto_vacuum = enabled;
        shared.incremental_vacuum = mode == BTREE_AUTOVACUUM_INCR;
        Ok(())
    })
}

pub fn auto_vacuum(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<u8> {
    with_shared(tree, guard, |shared| {
        Ok(if !shared.auto_vacuum {
            BTREE_AUTOVACUUM_NONE
        } else if shared.incremental_vacuum {
            BTREE_AUTOVACUUM_INCR
        } else {
            BTREE_AUTOVACUUM_FULL
        })
    })
}

fn read_page<T>(
    shared: &BtSharedState,
    page: &MemPage,
    read: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    let mut read = Some(read);
    let mut result = None;
    shared.pager.with_page_data(&page.page, &mut |bytes| {
        result = Some(read.take().expect("single pager byte view")(bytes));
    })?;
    result.expect("successful pager byte view")
}

fn header_pin(shared: &BtSharedState) -> DbResult<&MemPage> {
    shared
        .page_one
        .as_ref()
        .ok_or_else(|| misuse("database header is not pinned"))
}

fn header_word(shared: &BtSharedState, offset: usize) -> DbResult<u32> {
    read_page(shared, header_pin(shared)?, |bytes| {
        get_4byte(&bytes[offset..])
    })
}

fn write_header(
    shared: &mut BtSharedState,
    edit: impl FnOnce(&mut [u8]) -> DbResult<()>,
) -> DbResult<()> {
    let pin = &shared
        .page_one
        .as_ref()
        .ok_or_else(|| misuse("database header is not pinned"))?
        .page;
    shared.pager.write(pin)?;
    pin.with_bytes_mut(|bytes, _| edit(bytes))
}

enum LockedImage {
    Ready(Pgno),
    WalOpened,
    Resize(PageGeometry),
}

fn lock_btree(shared: &mut BtSharedState, options: &BeginOptions<'_>) -> DbResult<()> {
    shared.pager.shared_lock()?;
    let page = btree_get_page(shared, 1, 0)?;
    match lock_image(shared, &page, options) {
        Ok(LockedImage::Ready(count)) => {
            shared.page_one = Some(page);
            shared.page_count = count;
            Ok(())
        }
        Ok(LockedImage::WalOpened) => {
            release_page_one(shared, page);
            Ok(())
        }
        Ok(LockedImage::Resize(geometry)) => {
            release_page_one(shared, page);
            let expected = geometry.page_size().get();
            let actual = shared
                .pager
                .set_page_size(expected, Some(reserve_bytes(geometry)))?;
            if actual != expected {
                return Err(not_a_database());
            }
            free_temp_space(shared);
            configure_geometry(shared, geometry);
            shared.flags |= BTS_PAGESIZE_FIXED;
            Ok(())
        }
        Err(error) => {
            release_page_one(shared, page);
            Err(error)
        }
    }
}

fn lock_image(
    shared: &mut BtSharedState,
    page: &MemPage,
    options: &BeginOptions<'_>,
) -> DbResult<LockedImage> {
    let mut header = [0; 100];
    read_page(shared, page, |bytes| {
        header.copy_from_slice(&bytes[..100]);
        Ok(())
    })?;
    let count_on_disk = shared.pager.page_count();
    let mut count = get_4byte(&header[PAGE_COUNT..])?;
    if count == 0 || header[24..28] != header[92..96] {
        count = count_on_disk;
    }
    if options.reset_database {
        count = 0;
    }
    if count == 0 {
        return Ok(LockedImage::Ready(0));
    }
    if &header[..16] != MAGIC_HEADER {
        return Err(not_a_database());
    }
    if header[18] > 2 {
        shared.set_read_only(true);
    }
    if header[19] > 2 {
        return Err(not_a_database());
    }
    if header[19] == 2 && shared.flags & BTS_NO_WAL == 0 && !shared.pager.open_wal()? {
        return Ok(LockedImage::WalOpened);
    }
    if header[21..24] != [64, 32, 32] {
        return Err(not_a_database());
    }
    let size = header_page_size(&header);
    if !valid_page_size(size) {
        return Err(not_a_database());
    }
    if size != shared.geometry.page_size().get() {
        return Ok(LockedImage::Resize(PageGeometry::new(size, header[20])?));
    }
    if count > count_on_disk {
        if !options.writable_schema {
            return Err(corrupt_page(
                1,
                "database header page count exceeds the file size",
            ));
        }
        count = count_on_disk;
    }
    let geometry = PageGeometry::new(size, header[20])?;
    if geometry != shared.geometry {
        shared.pager.set_page_size(size, Some(header[20]))?;
        configure_geometry(shared, geometry);
    }
    shared.flags |= BTS_PAGESIZE_FIXED;
    shared.auto_vacuum = get_4byte(&header[LARGEST_ROOT..])? != 0;
    shared.incremental_vacuum = get_4byte(&header[INCR_VACUUM..])? != 0;
    Ok(LockedImage::Ready(count))
}

fn unlock_btree_if_unused(shared: &mut BtSharedState) {
    if shared.transaction == TransactionState::None {
        if let Some(page) = shared.page_one.take() {
            release_page_one(shared, page);
        }
    }
}

fn initialize_database(shared: &mut BtSharedState) -> DbResult<()> {
    if shared.page_count != 0 {
        return Ok(());
    }
    let mut page = shared
        .page_one
        .take()
        .ok_or_else(|| misuse("database header is not pinned"))?;
    let result = (|| {
        shared.pager.write(&page.page)?;
        page.page.with_bytes_mut(|bytes, _| {
            bytes[..16].copy_from_slice(MAGIC_HEADER);
            let size = shared.geometry.page_size().get();
            bytes[16] = (size >> 8) as u8;
            bytes[17] = (size >> 16) as u8;
            bytes[18..24].copy_from_slice(&[1, 1, reserve_bytes(shared.geometry), 64, 32, 32]);
            bytes[24..100].fill(0);
        });
        zero_page(shared, &mut page, PTF_INTKEY | PTF_LEAF | PTF_LEAFDATA)?;
        page.page.with_bytes_mut(|bytes, _| {
            put_4byte(&mut bytes[LARGEST_ROOT..], u32::from(shared.auto_vacuum))?;
            put_4byte(
                &mut bytes[INCR_VACUUM..],
                u32::from(shared.incremental_vacuum),
            )?;
            put_4byte(&mut bytes[PAGE_COUNT..], 1)
        })?;
        shared.flags |= BTS_PAGESIZE_FIXED;
        shared.page_count = 1;
        Ok(())
    })();
    shared.page_one = Some(page);
    result
}

pub fn new_database(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        require_write(tree, shared)?;
        shared.page_count = 0;
        initialize_database(shared)
    })
}

fn require_write(tree: &Btree, shared: &BtSharedState) -> DbResult<()> {
    if shared.flags & BTS_READ_ONLY != 0 {
        Err(readonly())
    } else if tree.state.transaction != TransactionState::Write {
        Err(misuse("operation requires a B-tree write transaction"))
    } else {
        Ok(())
    }
}

fn busy_retry(busy: &mut Option<&mut BusyHandler>) -> bool {
    busy.as_deref_mut().is_some_and(btree_invoke_busy_handler)
}

struct PagerBusy<'a> {
    caller: &'a mut BusyHandler,
    handler: &'a Mutex<BusyHandler>,
}

impl Drop for PagerBusy<'_> {
    fn drop(&mut self) {
        let mut handler = self
            .handler
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        std::mem::swap(self.caller, &mut handler);
    }
}

pub(super) fn with_pager_busy<T>(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    busy: Option<&mut BusyHandler>,
    operation: impl FnOnce(&mut BtSharedState) -> DbResult<T>,
) -> DbResult<T> {
    let Some(caller) = busy else {
        return with_shared(tree, guard, operation);
    };
    tree.binding.check(guard)?;
    with_page_diagnostics(|| {
        tree.shared.state.with_checked_out(|shared| {
            let handler = &tree.shared.busy;
            std::mem::swap(
                caller,
                &mut handler.lock().expect("connection busy handler"),
            );
            let _scope = PagerBusy { caller, handler };
            shared.pager.reset_busy_handler();
            operation(shared)
        })
    })
}

fn begin_blocker(
    shared: &mut BtSharedState,
    binding: Binding,
    mode: TransactionRequest,
) -> Result<(), SharedCacheBlocked> {
    if !binding.sharable {
        return Ok(());
    }
    if (mode != TransactionRequest::Read && shared.transaction == TransactionState::Write)
        || shared.flags & BTS_PENDING != 0
    {
        return Err(SharedCacheBlocked {
            blocker: shared.writer.expect("pending shared-cache writer"),
        });
    }
    if mode == TransactionRequest::Exclusive {
        if let Some(lock) = shared
            .locks
            .iter()
            .rev()
            .find(|lock| lock.connection != binding.connection)
        {
            return Err(SharedCacheBlocked {
                blocker: lock.connection,
            });
        }
    }
    query_shared_cache_table_lock(shared, true, binding.connection, 1, TableLockKind::Read)
}

fn start_pager_transaction(
    shared: &mut BtSharedState,
    mode: TransactionRequest,
    options: &BeginOptions<'_>,
) -> DbResult<()> {
    while shared.page_one.is_none() {
        lock_btree(shared, options)?;
    }
    if mode == TransactionRequest::Read {
        return Ok(());
    }
    if shared.flags & BTS_READ_ONLY != 0 {
        return Err(readonly());
    }
    match shared.pager.begin(
        mode == TransactionRequest::Exclusive,
        options.journal_in_memory,
    ) {
        Err(mut error)
            if error.code == BUSY_SNAPSHOT && shared.transaction == TransactionState::None =>
        {
            error.code = ResultCode::BUSY;
            return Err(error);
        }
        result => result?,
    }
    shared.flags &= !BTS_INITIALLY_EMPTY;
    if shared.page_count == 0 {
        shared.flags |= BTS_INITIALLY_EMPTY;
    }
    initialize_database(shared)
}

pub fn begin_transaction(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    mode: TransactionRequest,
    schema_version: Option<&mut u32>,
    options: BeginOptions<'_>,
) -> DbResult<()> {
    tree.binding.check(guard)?;
    with_page_diagnostics(|| btree_begin_trans(tree, guard, mode, schema_version, options))
}

fn btree_begin_trans(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    mode: TransactionRequest,
    schema_version: Option<&mut u32>,
    mut options: BeginOptions<'_>,
) -> DbResult<()> {
    let write = mode != TransactionRequest::Read;
    let starting = tree.state.transaction == TransactionState::None;
    let open = tree.state.transaction == TransactionState::Write || (!starting && !write);
    let mut busy = options.busy.take();
    let mut shared = tree.shared.state.lock()?;
    shared.check_transaction(tree.state.transaction);
    if !open {
        if options.reset_database && !shared.pager.is_readonly() {
            shared.set_read_only(false);
        }
        if write && shared.flags & BTS_READ_ONLY != 0 {
            return Err(readonly());
        }
        if let Err(blocked) = begin_blocker(&mut shared, tree.binding, mode) {
            drop(shared);
            if let Some(notify) = options.connection_blocked {
                notify(blocked.blocker);
            }
            return Err(blocked.into());
        }
        if starting && tree.binding.sharable {
            // Allocate the schema lock before acquiring pager locks.
            shared.locks.try_reserve(1)?;
        }
        loop {
            let result = if let Some(handler) = busy.as_deref_mut() {
                drop(shared);
                let result = with_pager_busy(tree, guard, Some(handler), |shared| {
                    start_pager_transaction(shared, mode, &options)
                });
                shared = tree.shared.state.lock()?;
                result
            } else {
                start_pager_transaction(&mut shared, mode, &options)
            };
            match result {
                Ok(()) => break,
                Err(error) => {
                    unlock_btree_if_unused(&mut shared);
                    if error.code.primary() == ResultCode::BUSY
                        && shared.transaction == TransactionState::None
                    {
                        drop(shared);
                        if busy_retry(&mut busy) {
                            shared = tree.shared.state.lock()?;
                            continue;
                        }
                    }
                    return Err(error);
                }
            }
        }
        if starting {
            if tree.binding.sharable {
                set_shared_cache_table_lock(
                    &mut shared,
                    tree.binding.connection,
                    1,
                    TableLockKind::Read,
                )?;
            }
            shared.transactions += 1;
        }
        tree.state.transaction = if write {
            TransactionState::Write
        } else {
            TransactionState::Read
        };
        shared.transaction = shared.transaction.max(tree.state.transaction);
        if write {
            if tree.binding.sharable {
                shared.writer = Some(tree.binding.connection);
                shared.flags &= !BTS_EXCLUSIVE;
                if mode == TransactionRequest::Exclusive {
                    shared.flags |= BTS_EXCLUSIVE;
                }
            }
            let count = shared.page_count;
            if header_word(&shared, PAGE_COUNT)? != count {
                write_header(&mut shared, |bytes| {
                    put_4byte(&mut bytes[PAGE_COUNT..], count)
                })?;
            }
        }
    }
    if let Some(version) = schema_version {
        *version = header_word(&shared, SCHEMA_COOKIE)?;
    }
    if write {
        shared.pager.open_savepoints(options.savepoints)?;
    }
    Ok(())
}

fn end_transaction(
    shared: &mut BtSharedState,
    state: &mut BtreeState,
    binding: Binding,
    keep_read: bool,
) {
    shared.truncate_on_commit = false;
    if state.transaction != TransactionState::None {
        if keep_read {
            downgrade_all_shared_cache_table_locks(shared, binding.connection);
            state.transaction = TransactionState::Read;
            return;
        }
        clear_all_shared_cache_table_locks(shared, binding.connection);
        shared.transactions -= 1;
        if shared.transactions == 0 {
            shared.transaction = TransactionState::None;
        }
    }
    state.transaction = TransactionState::None;
    unlock_btree_if_unused(shared);
}

/// Acquire the pager's exclusive database lock before the commit hook, without
/// starting commit. Requires this handle's write transaction; a no-op in WAL mode.
pub fn exclusive_lock(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    busy: Option<&mut BusyHandler>,
) -> DbResult<()> {
    with_pager_busy(tree, guard, busy, |shared| {
        require_write(tree, shared)?;
        shared.pager.exclusive_lock()
    })
}

pub fn commit_phase_one(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    super_journal: Option<&FileName>,
    options: &mut CommitOptions<'_>,
) -> DbResult<()> {
    tree.binding.check(guard)?;
    if tree.state.transaction != TransactionState::Write {
        return Ok(());
    }
    auto_vacuum_commit(tree, guard, options)?;
    with_pager_busy(tree, guard, options.busy.as_deref_mut(), |shared| {
        if shared.truncate_on_commit {
            shared.pager.truncate_image(shared.page_count);
        }
        shared.pager.commit_phase_one(super_journal, false)
    })
}

pub fn commit_phase_two(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    cleanup: bool,
    keep_read: bool,
) -> DbResult<()> {
    tree.binding.check(guard)?;
    if tree.state.transaction == TransactionState::None {
        return Ok(());
    }
    let mut shared = tree.shared.state.lock().expect("B-tree data lock");
    let result = if tree.state.transaction == TransactionState::Write {
        let result = shared.pager.commit_phase_two();
        if result.is_err() && !cleanup {
            return result;
        }
        tree.state.data_version_offset = tree.state.data_version_offset.wrapping_sub(1);
        shared.transaction = TransactionState::Read;
        btree_clear_has_content(&mut shared);
        result
    } else {
        Ok(())
    };
    end_transaction(&mut shared, &mut tree.state, tree.binding, keep_read);
    drop(shared);
    if let Err(error) = result {
        // A deleted super-journal already committed this transaction.
        log_error(&error);
    }
    Ok(())
}

pub fn commit(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    mut options: CommitOptions<'_>,
) -> DbResult<()> {
    commit_phase_one(tree, guard, None, &mut options)?;
    commit_phase_two(tree, guard, false, options.keep_read)
}

fn trip_all_cursors_locked(
    shared: &mut BtSharedState,
    code: ResultCode,
    write_only: bool,
) -> DbResult<()> {
    for index in (0..shared.cursors.len()).rev() {
        let Some(cursor) = shared.cursors[index].upgrade() else {
            continue;
        };
        let mut cursor = cursor.lock().expect("B-tree cursor lock");
        if write_only && cursor.flags & BTCF_WRITE_FLAG == 0 {
            if matches!(cursor.state, CursorState::Valid | CursorState::SkipNext(_)) {
                if let Err(error) = save_cursor_position(shared, &mut cursor) {
                    drop(cursor);
                    // The full-trip pass cannot fail: it only clears and unpins.
                    trip_all_cursors_locked(shared, error.code, false)?;
                    return Err(error);
                }
            }
        } else {
            sqlite3_btree_clear_cursor(&mut cursor);
            cursor.cell = None;
            cursor.flags &= !(BTCF_VALID_NKEY | BTCF_VALID_OVFL | BTCF_AT_LAST);
            let message = if code == ABORT_ROLLBACK {
                "abort due to ROLLBACK"
            } else {
                "B-tree cursor invalidated"
            };
            cursor.state = CursorState::Fault(DbError::new(code, message));
        }
        btree_release_all_cursor_pages(shared, &mut cursor);
    }
    Ok(())
}

pub fn trip_all_cursors(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    code: ResultCode,
    write_only: bool,
) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        trip_all_cursors_locked(shared, code, write_only)
    })
}

fn btree_set_n_page(shared: &mut BtSharedState) -> DbResult<()> {
    let page = btree_get_page(shared, 1, 0)?;
    let count = read_page(shared, &page, |bytes| get_4byte(&bytes[PAGE_COUNT..]));
    if let Some(previous) = shared.page_one.replace(page) {
        release_page_one(shared, previous);
    }
    shared.page_count = match count? {
        0 => shared.pager.page_count(),
        count => count,
    };
    Ok(())
}

pub fn rollback(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    trip_code: ResultCode,
    write_only: bool,
    keep_read: bool,
) -> DbResult<()> {
    tree.binding.check(guard)?;
    let (result, refresh_error) = with_page_diagnostics(|| {
        let mut shared = tree.shared.state.lock().expect("B-tree data lock");
        let mut result = if trip_code != ResultCode::OK {
            trip_all_cursors_locked(&mut shared, trip_code, write_only)
        } else {
            save_all_cursors(&mut shared, 0, None).inspect_err(|error| {
                // A full trip never saves positions or allocates page state.
                trip_all_cursors_locked(&mut shared, error.code, false)
                    .expect("unconditional cursor trip");
            })
        };
        let refresh_error = if tree.state.transaction == TransactionState::Write {
            if let Err(error) = shared.pager.rollback() {
                result = Err(error);
            }
            let refreshed = btree_set_n_page(&mut shared);
            shared.transaction = TransactionState::Read;
            btree_clear_has_content(&mut shared);
            refreshed.err()
        } else {
            None
        };
        end_transaction(&mut shared, &mut tree.state, tree.binding, keep_read);
        (result, refresh_error)
    });
    if let Some(error) = refresh_error {
        if result.as_ref().err() != Some(&error) {
            log_error(&error);
        }
    }
    result
}

pub fn begin_statement(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    statement: usize,
    named_savepoints: usize,
) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        require_write(tree, shared)?;
        if statement <= named_savepoints {
            return Err(misuse(
                "statement savepoint must follow all named savepoints",
            ));
        }
        shared.pager.open_savepoints(statement)
    })
}

pub fn savepoint(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    op: SavepointOp,
    index: i32,
) -> DbResult<()> {
    with_shared(tree, guard, |shared| {
        if tree.state.transaction != TransactionState::Write {
            return Ok(());
        }
        match (op, index) {
            (SavepointOp::Rollback, -1..) | (SavepointOp::Release, 0..) => {}
            _ => return Err(misuse("invalid B-tree savepoint operation")),
        }
        if op == SavepointOp::Rollback {
            save_all_cursors(shared, 0, None)?;
        }
        shared.pager.savepoint(op, index)?;
        if index < 0 && shared.flags & BTS_INITIALLY_EMPTY != 0 {
            shared.page_count = 0;
        }
        let result = initialize_database(shared);
        let refreshed = btree_set_n_page(shared);
        result.and(refreshed)
    })
}

fn reserved_page(geometry: PageGeometry, number: Pgno) -> bool {
    number == geometry.pending_byte_page() || geometry.is_pointer_map_page(number)
}

fn ordinary_page(shared: &BtSharedState, page: Pgno) -> bool {
    page > 0 && page <= shared.page_count && !reserved_page(shared.geometry, page)
}

fn first_overflow_offset(page: &MemPage, cell: &[u8]) -> DbResult<Option<usize>> {
    let info = (page.parse_cell)(page, cell)?;
    if u32::from(info.local_size) == info.payload_size {
        return Ok(None);
    }
    let size = usize::from(info.cell_size);
    if size < 4 || size > cell.len() {
        return Err(corrupt_page(
            page.page_number(),
            "truncated cell overflow pointer",
        ));
    }
    Ok(Some(size - 4))
}

fn put_ptrmap(
    shared: &mut BtSharedState,
    page: Pgno,
    kind: PointerMapKind,
    parent: Pgno,
) -> DbResult<()> {
    if page <= 1 || !ordinary_page(shared, page) {
        return Err(corrupt_page(page, "invalid pointer-map child page"));
    }
    let mut result = Ok(());
    ptrmap_put(shared, page, kind, parent, &mut result);
    result
}

fn set_child_ptrmaps(shared: &mut BtSharedState, page: &mut MemPage) -> DbResult<()> {
    btree_init_page(shared, page, false)?;
    let parent = page.page_number();
    let usable = shared.geometry.usable_size() as usize;
    for index in 0..page.cell_count {
        let (overflow, child) = read_page(shared, page, |bytes| {
            let cell = find_cell(page, &bytes[..usable], index)?;
            let overflow = first_overflow_offset(page, cell)?
                .map(|offset| get_4byte(&cell[offset..]))
                .transpose()?;
            let child = (!page.leaf).then(|| get_4byte(cell)).transpose()?;
            Ok((overflow, child))
        })?;
        if let Some(overflow) = overflow {
            put_ptrmap(shared, overflow, PointerMapKind::FirstOverflow, parent)?;
        }
        if let Some(child) = child {
            put_ptrmap(shared, child, PointerMapKind::Btree, parent)?;
        }
    }
    if !page.leaf {
        let right = read_page(shared, page, |bytes| {
            get_4byte(&bytes[usize::from(page.header_offset) + 8..])
        })?;
        put_ptrmap(shared, right, PointerMapKind::Btree, parent)?;
    }
    Ok(())
}

fn modify_page_pointer(
    shared: &BtSharedState,
    page: &mut MemPage,
    from: Pgno,
    to: Pgno,
    kind: PointerMapKind,
) -> DbResult<()> {
    if kind != PointerMapKind::NextOverflow {
        btree_init_page(shared, page, false)?;
    }
    let offset = read_page(shared, page, |bytes| {
        let bytes = &bytes[..shared.geometry.usable_size() as usize];
        if kind == PointerMapKind::NextOverflow {
            return Ok((get_4byte(bytes)? == from).then_some(0));
        }
        if kind == PointerMapKind::Btree && page.leaf {
            return Ok(None);
        }
        for index in 0..page.cell_count {
            let cell = find_cell(page, bytes, index)?;
            let field = if kind == PointerMapKind::FirstOverflow {
                let Some(offset) = first_overflow_offset(page, cell)? else {
                    continue;
                };
                offset
            } else {
                0
            };
            if get_4byte(&cell[field..])? == from {
                return Ok(Some(bytes.len() - cell.len() + field));
            }
        }
        if kind == PointerMapKind::Btree {
            let right = usize::from(page.header_offset) + 8;
            if get_4byte(&bytes[right..])? == from {
                return Ok(Some(right));
            }
        }
        Ok(None)
    })?
    .ok_or_else(|| corrupt_page(page.page_number(), "missing link to relocated page"))?;
    page.page
        .with_bytes_mut(|bytes, _| put_4byte(&mut bytes[offset..], to))
}

pub(super) fn relocate_page(
    shared: &mut BtSharedState,
    page: &mut MemPage,
    kind: PointerMapKind,
    parent: Pgno,
    destination: Pgno,
    is_commit: bool,
) -> DbResult<()> {
    let source = page.page_number();
    if source < 3
        || !ordinary_page(shared, source)
        || destination < 3
        || !ordinary_page(shared, destination)
        || source == destination
        || kind == PointerMapKind::Free
    {
        return Err(corrupt_page(source, "invalid page relocation"));
    }
    if kind != PointerMapKind::Root
        && (!ordinary_page(shared, parent) || parent == source || parent == destination)
    {
        return Err(corrupt_page(source, "invalid parent of relocated page"));
    }
    shared.pager.move_page(&page.page, destination, is_commit)?;
    match kind {
        PointerMapKind::Btree | PointerMapKind::Root => set_child_ptrmaps(shared, page)?,
        PointerMapKind::FirstOverflow | PointerMapKind::NextOverflow => {
            let next = read_page(shared, page, get_4byte)?;
            if next != 0 {
                put_ptrmap(shared, next, PointerMapKind::NextOverflow, destination)?;
            }
        }
        PointerMapKind::Free => unreachable!("free page rejected above"),
    }
    if kind != PointerMapKind::Root {
        let mut page = btree_get_page(shared, parent, 0)?;
        let result = shared
            .pager
            .write(&page.page)
            .and_then(|()| modify_page_pointer(shared, &mut page, source, destination, kind));
        release_page_not_null(shared, page);
        result?;
        put_ptrmap(shared, destination, kind, parent)?;
    }
    Ok(())
}

/// True means a step was performed, false corresponds to SQLITE_DONE.
fn incremental_vacuum_step(
    shared: &mut BtSharedState,
    final_size: Pgno,
    mut last: Pgno,
    commit: bool,
) -> DbResult<bool> {
    if !reserved_page(shared.geometry, last) {
        if header_word(shared, FREE_COUNT)? == 0 {
            return Ok(false);
        }
        let (kind, parent) = ptrmap_get(shared, last)?;
        match kind {
            PointerMapKind::Root => return Err(corrupt_page(last, "cannot vacuum a root page")),
            PointerMapKind::Free => {
                if !commit {
                    let page = allocate_btree_page(shared, last, BTALLOC_EXACT)?;
                    let number = page.page_number();
                    release_page_not_null(shared, page);
                    if number != last {
                        return Err(corrupt_page(
                            last,
                            "vacuum did not remove the last free page",
                        ));
                    }
                }
            }
            _ => {
                let mut page = btree_get_page(shared, last, 0)?;
                let result = (|| {
                    let (nearby, mode) = if commit {
                        (0, BTALLOC_ANY)
                    } else {
                        (final_size, BTALLOC_LE)
                    };
                    let destination = loop {
                        let size = shared.page_count;
                        let free = allocate_btree_page(shared, nearby, mode)?;
                        let number = free.page_number();
                        release_page_not_null(shared, free);
                        if number > size {
                            return Err(corrupt_page(number, "vacuum exhausted the freelist"));
                        }
                        if !commit || number <= final_size {
                            break number;
                        }
                    };
                    if destination >= last || destination > final_size {
                        return Err(corrupt_page(destination, "invalid vacuum destination"));
                    }
                    relocate_page(shared, &mut page, kind, parent, destination, commit)
                })();
                release_page_not_null(shared, page);
                result?;
            }
        }
    }
    if !commit {
        loop {
            last -= 1;
            if !reserved_page(shared.geometry, last) {
                break;
            }
        }
        shared.truncate_on_commit = true;
        shared.page_count = last;
    }
    Ok(true)
}

fn final_db_size(geometry: PageGeometry, original: Pgno, free: Pgno) -> DbResult<Pgno> {
    let error = || corrupt_page(1, "invalid auto-vacuum page counts");
    if free >= original {
        return Err(error());
    }
    let entries = geometry.usable_size() / 5;
    let map = geometry.pointer_map_page(original);
    let removed_maps = (u64::from(free) + u64::from(map) + u64::from(entries))
        .checked_sub(u64::from(original))
        .ok_or_else(error)?
        / u64::from(entries);
    let mut final_size = (original - free)
        .checked_sub(removed_maps as Pgno)
        .ok_or_else(error)?;
    let pending = geometry.pending_byte_page();
    if original > pending && final_size < pending {
        final_size = final_size.checked_sub(1).ok_or_else(error)?;
    }
    while final_size != 0 && reserved_page(geometry, final_size) {
        final_size -= 1;
    }
    if final_size == 0 {
        return Err(error());
    }
    Ok(final_size)
}

pub fn incremental_vacuum(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<bool> {
    incremental_vacuum_with_busy(tree, guard, None)
}

pub fn incremental_vacuum_with_busy(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    busy: Option<&mut BusyHandler>,
) -> DbResult<bool> {
    with_pager_busy(tree, guard, busy, |shared| {
        require_write(tree, shared)?;
        if !shared.auto_vacuum {
            return Ok(false);
        }
        let original = shared.page_count;
        let free = header_word(shared, FREE_COUNT)?;
        let final_size = final_db_size(shared.geometry, original, free)?;
        if free == 0 {
            return Ok(false);
        }
        save_all_cursors(shared, 0, None)?;
        invalidate_all_overflow_cache(shared);
        if !incremental_vacuum_step(shared, final_size, original, false)? {
            return Ok(false);
        }
        let count = shared.page_count;
        write_header(shared, |bytes| put_4byte(&mut bytes[PAGE_COUNT..], count))?;
        Ok(true)
    })
}

fn auto_vacuum_commit(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    options: &mut CommitOptions<'_>,
) -> DbResult<()> {
    let plan = with_shared(tree, guard, |shared| {
        if !shared.auto_vacuum {
            return Ok(None);
        }
        invalidate_all_overflow_cache(shared);
        if shared.incremental_vacuum {
            return Ok(None);
        }
        let original = shared.page_count;
        if reserved_page(shared.geometry, original) {
            return Err(corrupt_page(original, "database ends on a reserved page"));
        }
        Ok(Some((
            original,
            header_word(shared, FREE_COUNT)?,
            shared.geometry,
        )))
    })?;
    let Some((original, free, geometry)) = plan else {
        return Ok(());
    };
    let vacuum = if let Some(budget) = options.vacuum_budget.as_deref_mut() {
        let count = budget(original, free, geometry.page_size().get()).min(free);
        if count == 0 {
            return Ok(());
        }
        count
    } else {
        free
    };
    let final_size = with_page_diagnostics(|| final_db_size(geometry, original, vacuum))?;
    let (result, cleanup) = with_pager_busy(tree, guard, options.busy.as_deref_mut(), |shared| {
        let result = (|| {
            if final_size < original {
                save_all_cursors(shared, 0, None)?;
            }
            for previous in (final_size..original).rev() {
                if !incremental_vacuum_step(shared, final_size, previous + 1, vacuum == free)? {
                    break;
                }
            }
            if free != 0 {
                write_header(shared, |bytes| {
                    if vacuum == free {
                        put_4byte(&mut bytes[FIRST_FREE..], 0)?;
                        put_4byte(&mut bytes[FREE_COUNT..], 0)?;
                    }
                    put_4byte(&mut bytes[PAGE_COUNT..], final_size)
                })?;
                shared.truncate_on_commit = true;
                shared.page_count = final_size;
            }
            Ok(())
        })();
        let cleanup = if result.is_err() {
            shared.pager.rollback()
        } else {
            Ok(())
        };
        Ok((result, cleanup))
    })?;
    if let Err(error) = cleanup {
        log_error(&error);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btree::{
        checkpoint_with_busy, cursor, mutation, page, BtreePayload, BTREE_INTKEY, BTREE_WRCSR,
    };
    use crate::pager::{PAGER_CACHESPILL, PAGER_SYNCHRONOUS_NORMAL};
    use core::sqliteint::{CheckpointMode, CheckpointOutcome};
    use std::cmp::Ordering;
    use std::fs::{self, DirBuilder, File};
    use std::os::unix::fs::DirBuilderExt;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicBool, AtomicU32, Ordering as AtomicOrdering};
    use std::sync::mpsc;
    use std::time::Duration;
    use vfs::os::{os_open, FileControl, IoMethods, LockLevel, ShmLock, ShmMapping, IOERR_LOCK};
    use vfs::os_unix::part_02::{LockingStyle, UnixLocking, UnixPlatform, UnixVfs};

    const SCHEMA_VERSION_SLOT: usize = 1;
    const WRITE_FLAGS: OpenFlags = OpenFlags::from_bits(
        OpenFlags::MAIN_DB.bits() | OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits(),
    );

    // Opening a pager initializes the process-wide backend that pcache1 tests configure.
    fn isolated(case: &str) -> bool {
        const WORKER: &str = "SQLITE_BTREE_TRANSACTION_TEST";
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
        if std::env::var_os(WORKER).as_deref() == Some(test.as_ref()) {
            return true;
        }
        let output = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(WORKER, &test)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        false
    }

    struct TestDb(PathBuf);

    impl TestDb {
        fn new() -> Self {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let path = std::env::temp_dir().join(format!(
                "sqlite-btree-transaction-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, AtomicOrdering::Relaxed)
            ));
            DirBuilder::new().mode(0o700).create(&path).unwrap();
            Self(path)
        }

        fn name(&self) -> FileName {
            filename(self.0.join("test.db").as_os_str().as_bytes())
        }

        fn super_journal_name(&self) -> FileName {
            filename(self.0.join("test.db-mj1234569ab").as_os_str().as_bytes())
        }
    }

    impl Drop for TestDb {
        fn drop(&mut self) {
            // The VFS can leave persistent lock gates in the test directory.
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn filename(name: &[u8]) -> FileName {
        FileName {
            path: name.into(),
            parameters: Vec::new(),
        }
    }

    fn vfs() -> Arc<dyn Vfs> {
        Arc::new(UnixVfs::new(b"btree-transaction-test", LockingStyle::None))
    }

    fn begin(tree: &mut Btree, guard: &BtreeGuard<'_>, mode: TransactionRequest) {
        begin_transaction(tree, guard, mode, None, BeginOptions::default()).unwrap();
    }

    fn commit_all(tree: &mut Btree, guard: &BtreeGuard<'_>) {
        commit(tree, guard, CommitOptions::default()).unwrap();
    }

    fn close_tree(locks: &mut BtreeLocks, tree: Btree) {
        close(
            locks,
            tree,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    fn admission_tree(locks: &mut BtreeLocks, vfs: &Arc<dyn Vfs>, name: Option<&[u8]>) -> Btree {
        let flags = WRITE_FLAGS | OPEN_MEMORY | OPEN_SHARED_CACHE | OpenFlags::URI;
        open(
            locks,
            Arc::clone(vfs),
            name.map(filename).as_ref(),
            0,
            flags,
        )
        .unwrap()
    }

    #[test]
    fn close_rolls_back_an_active_shared_writer_before_releasing_its_handle() {
        if !isolated("close_rolls_back_an_active_shared_writer_before_releasing_its_handle") {
            return;
        }
        let vfs = vfs();
        let mut locks = BtreeLocks::default();
        let mut peer_locks = BtreeLocks::default();
        let name = Some(b"detach-writer".as_slice());
        let mut writer = admission_tree(&mut locks, &vfs, name);
        let mut peer = admission_tree(&mut peer_locks, &vfs, name);
        assert_eq!(writer.id(), peer.id());
        {
            let guard = writer.enter(&locks).unwrap();
            begin(&mut writer, &guard, TransactionRequest::Write);
            mutation::update_meta(&writer, &guard, SCHEMA_VERSION_SLOT, 24).unwrap();
        }

        let guard = writer.enter(&locks).unwrap();
        assert_eq!(
            writer.read_view(&guard).unwrap().transaction,
            TransactionState::Write
        );
        drop(guard);
        close_tree(&mut locks, writer);

        let guard = peer.enter(&peer_locks).unwrap();
        begin(&mut peer, &guard, TransactionRequest::Write);
        assert_eq!(mutation::get_meta(&peer, &guard, SCHEMA_VERSION_SLOT).unwrap(), 0);
        drop(guard);
        close_tree(&mut peer_locks, peer);
    }

    #[test]
    fn all_admission_keeps_its_snapshot_across_attach_and_nested_admission() {
        if !isolated("all_admission_keeps_its_snapshot_across_attach_and_nested_admission") {
            return;
        }
        let vfs = vfs();
        let mut locks = BtreeLocks::default();
        let mut peer_locks = BtreeLocks::default();
        let peer = admission_tree(&mut peer_locks, &vfs, Some(b"attached-later"));
        let main = admission_tree(&mut locks, &vfs, Some(b"main"));
        let admission = locks.admission_handle();
        let outer = admission.enter_all().unwrap();
        main.read_view(&outer).unwrap();

        let temp = admission_tree(&mut locks, &vfs, None);
        let late = admission_tree(&mut locks, &vfs, Some(b"attached-later"));
        assert_eq!(late.id(), peer.id());
        assert!(late.id() < main.id());
        let nested = admission.enter_all().unwrap();
        for tree in [&temp, &late] {
            tree.read_view(&nested).unwrap();
            assert_eq!(tree.read_view(&outer).unwrap_err().code, ResultCode::MISUSE);
        }
        let error = main.binding.detach(&mut locks, false).unwrap_err();
        assert_eq!(error.code, ResultCode::MISUSE);
        main.read_view(&outer).unwrap();

        drop(outer);
        let error = temp.binding.detach(&mut locks, false).unwrap_err();
        assert_eq!(error.code, ResultCode::MISUSE);
        drop(nested);
        for tree in [temp, late, main] {
            close_tree(&mut locks, tree);
        }
        close_tree(&mut peer_locks, peer);
    }

    #[test]
    fn selected_admission_rejects_foreign_trees_and_leaves_others_detachable() {
        if !isolated("selected_admission_rejects_foreign_trees_and_leaves_others_detachable") {
            return;
        }
        let vfs = vfs();
        let mut locks = BtreeLocks::default();
        let mut foreign_locks = BtreeLocks::default();
        let main = admission_tree(&mut locks, &vfs, Some(b"main"));
        let foreign = admission_tree(&mut foreign_locks, &vfs, Some(b"main"));
        let temp = admission_tree(&mut locks, &vfs, None);
        let unrelated = admission_tree(&mut locks, &vfs, Some(b"unrelated"));
        let admission = locks.admission_handle();

        assert!(matches!(admission.enter(&[&main, &foreign]), Err(error)
            if error.code == ResultCode::MISUSE));
        let guard = admission.enter(&[&temp, &main, &temp]).unwrap();
        main.read_view(&guard).unwrap();
        temp.read_view(&guard).unwrap();
        assert_eq!(
            unrelated.read_view(&guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        close_tree(&mut locks, unrelated);
        drop(guard);
        for tree in [temp, main] {
            close_tree(&mut locks, tree);
        }
        close_tree(&mut foreign_locks, foreign);
    }

    fn trailer_count(directory: &TestDb) -> usize {
        let name = directory.super_journal_name();
        fs::read(directory.0.join("test.db-journal"))
            .unwrap()
            .windows(name.path.len())
            .filter(|bytes| *bytes == name.path.as_ref())
            .count()
    }

    #[test]
    fn vacuum_size_drops_trailing_pointer_map_and_skips_pending_byte_page() {
        let geometry = PageGeometry::new(512, 0).unwrap();
        assert_eq!(final_db_size(geometry, 106, 1).unwrap(), 104);
        let pending = geometry.pending_byte_page();
        assert_eq!(
            final_db_size(geometry, pending + 1, 2).unwrap(),
            pending - 2
        );
        assert_eq!(
            final_db_size(geometry, 3, 3).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn reserve_growth_and_anonymous_savepoint_restore_the_header_and_size() {
        if !isolated("reserve_growth_and_anonymous_savepoint_restore_the_header_and_size") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            vfs(),
            Some(&filename(b":memory:")),
            0,
            WRITE_FLAGS,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        set_page_size(&tree, &guard, 512, Some(33), false).unwrap();
        assert_eq!(page_size(&tree), 1024);
        set_page_size(&tree, &guard, 768, Some(0), false).unwrap();
        assert_eq!(page_size(&tree), 1024);
        assert_eq!(reserve_no_mutex(&tree), 33);
        set_cache_size(&tree, &guard, 8).unwrap();
        assert_eq!(set_spill_size(&tree, &guard, 64).unwrap(), 64);
        assert_eq!(set_spill_size(&tree, &guard, 0).unwrap(), 64);
        assert_eq!(secure_delete(&tree, &guard, Some(2)).unwrap(), 2);

        let mut cookie = 999;
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            Some(&mut cookie),
            BeginOptions {
                savepoints: 1,
                ..BeginOptions::default()
            },
        )
        .unwrap();
        assert_eq!(cookie, 0);
        assert_eq!(tree.read_view(&guard).unwrap().page_count, 1);
        assert_eq!(
            set_page_size(&tree, &guard, 0, Some(35), false)
                .unwrap_err()
                .code,
            ResultCode::READONLY
        );
        assert_eq!(requested_reserve(&tree, &guard).unwrap(), 35);
        assert_eq!(reserve_no_mutex(&tree), 33);
        assert_eq!(
            begin_statement(&tree, &guard, 1, 1).unwrap_err().code,
            ResultCode::MISUSE
        );
        begin_statement(&tree, &guard, 2, 1).unwrap();
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 42).unwrap();
        assert_eq!(
            mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap(),
            2
        );
        savepoint(&tree, &guard, SavepointOp::Rollback, 1).unwrap();
        assert_eq!(tree.read_view(&guard).unwrap().page_count, 1);
        assert_eq!(
            mutation::get_meta(&tree, &guard, SCHEMA_VERSION_SLOT).unwrap(),
            0
        );
        savepoint(&tree, &guard, SavepointOp::Release, 1).unwrap();
        savepoint(&tree, &guard, SavepointOp::Rollback, -1).unwrap();
        assert_eq!(
            tree.read_view(&guard).unwrap().transaction,
            TransactionState::Write
        );
        assert_eq!(tree.read_view(&guard).unwrap().page_count, 1);
        commit_all(&mut tree, &guard);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn first_write_to_existing_file_uses_original_header_on_transaction_savepoint() {
        if !isolated("first_write_to_existing_file_uses_original_header_on_transaction_savepoint") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let mut locks = BtreeLocks::default();
        let vfs = vfs();
        let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        set_page_size(&tree, &guard, 65_536, None, false).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 41).unwrap();
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        commit_all(&mut tree, &guard);
        drop(guard);
        close_tree(&mut locks, tree);

        let buffer = fs::read(Path::new(OsStr::from_bytes(&name.path))).unwrap();
        assert_eq!(&buffer[16..18], &[0, 1]);
        let mut tree = open(&mut locks, vfs, Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        assert_eq!(page_size(&tree), 65_536);
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 99).unwrap();
        savepoint(&tree, &guard, SavepointOp::Rollback, -1).unwrap();
        assert_eq!(
            mutation::get_meta(&tree, &guard, SCHEMA_VERSION_SLOT).unwrap(),
            41
        );
        assert_eq!(tree.read_view(&guard).unwrap().page_count, root);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn first_read_of_wal_header_restarts_with_the_wal_snapshot() {
        if !isolated("first_read_of_wal_header_restarts_with_the_wal_snapshot") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let vfs = vfs();
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        mutation::set_version(&mut tree, &guard, 2, |tree, mode| {
            begin_transaction(tree, &guard, mode, None, BeginOptions::default())
        })
        .unwrap();
        commit_all(&mut tree, &guard);
        drop(guard);
        close_tree(&mut locks, tree);

        let mut tree = open(&mut locks, vfs, Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        assert_eq!(
            locking_mode(&tree, &guard, Some(LockingMode::Exclusive)).unwrap(),
            LockingMode::Exclusive
        );
        assert_eq!(journal_mode(&tree, &guard).unwrap(), JournalMode::Delete);
        begin(&mut tree, &guard, TransactionRequest::Read);
        assert_eq!(
            mutation::pager_diagnostics(&tree, &guard)
                .unwrap()
                .journal_mode,
            JournalMode::Wal
        );
        assert_eq!(
            locking_mode(&tree, &guard, Some(LockingMode::Normal)).unwrap(),
            LockingMode::Exclusive
        );
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 24).unwrap();
        commit_all(&mut tree, &guard);
        begin(&mut tree, &guard, TransactionRequest::Read);
        assert_eq!(
            mutation::get_meta(&tree, &guard, SCHEMA_VERSION_SLOT).unwrap(),
            24
        );
        let main = fs::read(Path::new(OsStr::from_bytes(&name.path))).unwrap();
        assert_eq!(get_4byte(&main[SCHEMA_COOKIE..]).unwrap(), 0);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn locking_mode_checks_admission_before_changing_the_pager() {
        if !isolated("locking_mode_checks_admission_before_changing_the_pager") {
            return;
        }
        let directory = TestDb::new();
        let mut locks = BtreeLocks::default();
        let tree = open(&mut locks, vfs(), Some(&directory.name()), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let foreign = BtreeLocks::default();
        let wrong_guard = foreign.enter_all();
        assert_eq!(
            locking_mode(&tree, &wrong_guard, Some(LockingMode::Exclusive))
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(
            locking_mode(&tree, &guard, None).unwrap(),
            LockingMode::Normal
        );
        assert_eq!(
            locking_mode(&tree, &guard, Some(LockingMode::Exclusive)).unwrap(),
            LockingMode::Exclusive
        );
        assert_eq!(
            locking_mode(&tree, &guard, None).unwrap(),
            LockingMode::Exclusive
        );
        assert_eq!(
            locking_mode(&tree, &guard, Some(LockingMode::Normal)).unwrap(),
            LockingMode::Normal
        );
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn journal_mode_checks_admission_and_keeps_wal_disabled_for_unnamed_databases() {
        if !isolated("journal_mode_checks_admission_and_keeps_wal_disabled_for_unnamed_databases") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let tree = open(&mut locks, vfs(), None, BTREE_MEMORY, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let foreign = BtreeLocks::default();
        let wrong_guard = foreign.enter_all();
        let interrupt = InterruptFlag::default();
        assert_eq!(
            journal_mode(&tree, &wrong_guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            can_change_journal_mode(&tree, &wrong_guard)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(
            wal_supported(&tree, &wrong_guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            set_journal_mode(&tree, &wrong_guard, JournalMode::Off, None)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(
            close_wal(&tree, &wrong_guard, &interrupt).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert!(!wal_supported(&tree, &guard).unwrap());
        assert_eq!(journal_mode(&tree, &guard).unwrap(), JournalMode::Memory);
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Wal, None).unwrap(),
            JournalMode::Memory
        );
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Off, None).unwrap(),
            JournalMode::Off
        );
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn journal_mode_can_leave_wal_after_a_contending_reader_releases_its_lock() {
        if !isolated("journal_mode_can_leave_wal_after_a_contending_reader_releases_its_lock") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let path = Path::new(OsStr::from_bytes(&name.path));
        let wal_path = directory.0.join("test.db-wal");
        let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"btree-wal-close", LockingStyle::Exclusive));
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let interrupt = InterruptFlag::default();
        assert!(can_change_journal_mode(&tree, &guard).unwrap());
        assert!(wal_supported(&tree, &guard).unwrap());
        assert_eq!(journal_mode(&tree, &guard).unwrap(), JournalMode::Delete);
        mutation::set_version(&mut tree, &guard, 2, |tree, mode| {
            begin_transaction(tree, &guard, mode, None, BeginOptions::default())
        })
        .unwrap();
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Wal, None).unwrap(),
            JournalMode::Wal
        );
        commit_all(&mut tree, &guard);

        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 24).unwrap();
        assert!(!can_change_journal_mode(&tree, &guard).unwrap());
        assert_eq!(
            close_wal(&tree, &guard, &interrupt).unwrap_err().code,
            ResultCode::LOCKED
        );
        commit_all(&mut tree, &guard);

        let before = fs::read(path).unwrap();
        let mut reader_locks = BtreeLocks::default();
        let mut reader = open(&mut reader_locks, vfs, Some(&name), 0, WRITE_FLAGS).unwrap();
        let reader_guard = reader.enter(&reader_locks).unwrap();
        begin(&mut reader, &reader_guard, TransactionRequest::Read);
        assert_eq!(
            mutation::get_meta(&reader, &reader_guard, SCHEMA_VERSION_SLOT).unwrap(),
            24
        );
        assert_eq!(
            close_wal(&tree, &guard, &interrupt).unwrap_err().code,
            ResultCode::BUSY
        );
        assert_eq!(journal_mode(&tree, &guard).unwrap(), JournalMode::Wal);
        assert_eq!(fs::read(path).unwrap(), before);
        drop(reader_guard);
        close_tree(&mut reader_locks, reader);

        close_wal(&tree, &guard, &interrupt).unwrap();
        assert!(!wal_path.exists());
        assert_eq!(journal_mode(&tree, &guard).unwrap(), JournalMode::Wal);
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Delete, None).unwrap(),
            JournalMode::Delete
        );
        mutation::set_version(&mut tree, &guard, 1, |tree, mode| {
            begin_transaction(tree, &guard, mode, None, BeginOptions::default())
        })
        .unwrap();
        commit_all(&mut tree, &guard);
        let after = fs::read(path).unwrap();
        assert_eq!(&after[18..20], &[1, 1]);
        assert_eq!(get_4byte(&after[SCHEMA_COOKIE..]).unwrap(), 24);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn wal_commit_hook_lock_is_a_noop_and_frames_are_consumed_once() {
        if !isolated("wal_commit_hook_lock_is_a_noop_and_frames_are_consumed_once") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"btree-wal-hook", LockingStyle::Exclusive));
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        mutation::set_version(&mut tree, &guard, 2, |tree, mode| {
            begin_transaction(tree, &guard, mode, None, BeginOptions::default())
        })
        .unwrap();
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Wal, None).unwrap(),
            JournalMode::Wal
        );
        commit_all(&mut tree, &guard);

        let (mut reader, _) = os_open(vfs.as_ref(), Some(&name), WRITE_FLAGS).unwrap();
        reader.lock(LockLevel::Shared).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 24).unwrap();
        let mut busy =
            BusyHandler::new(Some(Box::new(|_| panic!("WAL must not upgrade the lock"))));
        exclusive_lock(&tree, &guard, Some(&mut busy)).unwrap();
        assert_eq!(take_wal_hook_frames(&tree, &guard).unwrap(), 0);
        commit_all(&mut tree, &guard);

        let outcome = mutation::checkpoint(
            &tree,
            &guard,
            CheckpointMode::Noop,
            &InterruptFlag::default(),
        )
        .unwrap();
        let frames = u32::try_from(outcome.frames().unwrap().log).unwrap();
        assert!(frames > 0);
        let foreign = BtreeLocks::default();
        assert_eq!(
            take_wal_hook_frames(&tree, &foreign.enter_all())
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(take_wal_hook_frames(&tree, &guard).unwrap(), frames);
        assert_eq!(take_wal_hook_frames(&tree, &guard).unwrap(), 0);

        drop(reader);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn closing_last_inactive_handle_checkpoints_and_deletes_wal() {
        if !isolated("closing_last_inactive_handle_checkpoints_and_deletes_wal") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"btree-close-wal", LockingStyle::Exclusive));
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        mutation::set_version(&mut tree, &guard, 2, |tree, mode| {
            begin_transaction(tree, &guard, mode, None, BeginOptions::default())
        }).unwrap();
        set_journal_mode(&tree, &guard, JournalMode::Wal, None).unwrap();
        commit_all(&mut tree, &guard);
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 24).unwrap();
        commit_all(&mut tree, &guard);
        assert_eq!(tree.read_view(&guard).unwrap().transaction, TransactionState::None);
        let wal = directory.0.join("test.db-wal");
        assert!(wal.exists());
        let path = Path::new(OsStr::from_bytes(&name.path));
        assert_ne!(get_4byte(&fs::read(path).unwrap()[SCHEMA_COOKIE..]).unwrap(), 24);
        drop(guard);
        close(&mut locks, tree, ClosePolicy::Checkpoint, &InterruptFlag::default()).unwrap();
        assert!(!wal.exists());
        assert!(!directory.0.join("test.db-shm").exists());
        assert_eq!(get_4byte(&fs::read(path).unwrap()[SCHEMA_COOKIE..]).unwrap(), 24);
    }

    #[test]
    fn checkpoint_retries_wal_writer_but_not_checkpoint_lock() {
        if !isolated("checkpoint_retries_wal_writer_but_not_checkpoint_lock") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"btree-wal-busy", LockingStyle::Exclusive));
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let interrupt = InterruptFlag::default();
        let mode = CheckpointMode::Full;
        let mut unexpected = BusyHandler::new(Some(Box::new(|_| panic!("unexpected busy retry"))));

        mutation::set_version(&mut tree, &guard, 2, |tree, mode| {
            begin_transaction(tree, &guard, mode, None, BeginOptions::default())
        })
        .unwrap();
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Wal, None).unwrap(),
            JournalMode::Wal
        );
        commit_all(&mut tree, &guard);
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 24).unwrap();
        assert_eq!(
            checkpoint_with_busy(&tree, &guard, mode, &interrupt, &mut unexpected)
                .unwrap_err()
                .code,
            ResultCode::LOCKED
        );
        commit_all(&mut tree, &guard);

        const WRITER: usize = 0;
        const CHECKPOINT: usize = 1;
        let (mut peer, _) = os_open(vfs.as_ref(), Some(&name), WRITE_FLAGS).unwrap();
        peer.lock(LockLevel::Shared).unwrap();
        assert!(matches!(
            peer.shm_map(0, 32_768, false).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        peer.shm_lock(CHECKPOINT, 1, ShmLock::LockExclusive)
            .unwrap();
        let mut checkpoint =
            |mode| checkpoint_with_busy(&tree, &guard, mode, &interrupt, &mut unexpected).unwrap();
        assert_eq!(
            checkpoint(CheckpointMode::Full),
            CheckpointOutcome::Busy(None)
        );
        peer.shm_lock(CHECKPOINT, 1, ShmLock::UnlockExclusive)
            .unwrap();
        peer.shm_lock(WRITER, 1, ShmLock::LockExclusive).unwrap();
        let before = checkpoint(CheckpointMode::Noop).frames().unwrap();
        assert!(before.log > before.backfilled);
        let passive = checkpoint(CheckpointMode::Passive).frames().unwrap();
        assert_eq!(passive.log, passive.backfilled);
        assert_eq!(
            mutation::checkpoint(&tree, &guard, CheckpointMode::Full, &interrupt).unwrap(),
            CheckpointOutcome::Busy(Some(passive))
        );

        let cache = Arc::clone(&tree.shared);
        let mut busy = BusyHandler::new(Some(Box::new(move |count| {
            assert!(cache.state.checked_out_here());
            assert_eq!(
                peer.shm_lock(CHECKPOINT, 1, ShmLock::LockExclusive)
                    .unwrap_err()
                    .code,
                ResultCode::BUSY
            );
            if count == 1 {
                peer.shm_lock(WRITER, 1, ShmLock::UnlockExclusive).unwrap();
            }
            assert!(count <= 1);
            true
        })));
        assert_eq!(
            checkpoint_with_busy(&tree, &guard, CheckpointMode::Full, &interrupt, &mut busy)
                .unwrap(),
            CheckpointOutcome::Complete(Some(passive))
        );
        assert_eq!(busy.count, 2);
        drop(busy);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn rejects_corrupt_count_and_unknown_read_format_without_retaining_the_read_lock() {
        if !isolated(
            "rejects_corrupt_count_and_unknown_read_format_without_retaining_the_read_lock",
        ) {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let path = Path::new(OsStr::from_bytes(&name.path));
        let vfs = vfs();
        let mut image = [0; 512];
        image[..16].copy_from_slice(MAGIC_HEADER);
        image[16..24].copy_from_slice(&[2, 0, 1, 1, 33, 64, 32, 32]);
        put_4byte(&mut image[PAGE_COUNT..], 2).unwrap();
        fs::write(path, image).unwrap();
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, vfs, Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let read = |tree: &mut Btree| {
            begin_transaction(
                tree,
                &guard,
                TransactionRequest::Read,
                None,
                BeginOptions::default(),
            )
        };
        assert_eq!(read(&mut tree).unwrap_err().code, ResultCode::CORRUPT);
        assert!(tree.shared.state.lock().unwrap().page_one.is_none());
        image[27] = 1;
        fs::write(path, image).unwrap();
        assert_eq!(read(&mut tree).unwrap_err().code, ResultCode::NOTADB);
        assert!(tree.shared.state.lock().unwrap().page_one.is_none());
        image[19] = 3;
        image[20] = 0;
        image[27] = 2;
        fs::write(path, image).unwrap();
        assert_eq!(read(&mut tree).unwrap_err().code, ResultCode::NOTADB);
        assert_eq!(
            tree.read_view(&guard).unwrap().transaction,
            TransactionState::None
        );
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn shared_cache_conflicts_notify_without_holding_data_and_writer_downgrades() {
        if !isolated("shared_cache_conflicts_notify_without_holding_data_and_writer_downgrades") {
            return;
        }
        let vfs = vfs();
        let name = filename(b"shared-transaction-test");
        let flags = WRITE_FLAGS | OPEN_MEMORY | OPEN_SHARED_CACHE | OpenFlags::URI;
        let mut writer_locks = BtreeLocks::default();
        let mut reader_locks = BtreeLocks::default();
        let mut writer = open(&mut writer_locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        let mut reader = open(&mut reader_locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        assert_eq!(writer.id(), reader.id());
        let error = open(&mut reader_locks, vfs, Some(&name), 0, flags)
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::CONSTRAINT);

        let reader_guard = reader.enter(&reader_locks).unwrap();
        begin(&mut reader, &reader_guard, TransactionRequest::Read);
        drop(reader_guard);
        let guard = writer.enter(&writer_locks).unwrap();
        let cache = Arc::clone(&writer.shared);
        let mut blocker = None;
        let error = begin_transaction(
            &mut writer,
            &guard,
            TransactionRequest::Exclusive,
            None,
            BeginOptions {
                connection_blocked: Some(&mut |connection| {
                    assert!(cache.state.try_lock().is_ok());
                    blocker = Some(connection);
                }),
                ..BeginOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode(262));
        assert_eq!(blocker, Some(reader_locks.connection_id()));
        drop(cache);
        begin(&mut writer, &guard, TransactionRequest::Write);
        begin(&mut writer, &guard, TransactionRequest::Exclusive);
        assert_eq!(writer.shared.state.lock().unwrap().flags & BTS_EXCLUSIVE, 0);
        commit(
            &mut writer,
            &guard,
            CommitOptions {
                keep_read: true,
                ..CommitOptions::default()
            },
        )
        .unwrap();
        assert_eq!(
            writer.read_view(&guard).unwrap().transaction,
            TransactionState::Read
        );
        drop(guard);
        close_tree(&mut writer_locks, writer);

        let guard = reader.enter(&reader_locks).unwrap();
        begin(&mut reader, &guard, TransactionRequest::Exclusive);
        assert_eq!(
            reader.read_view(&guard).unwrap().transaction,
            TransactionState::Write
        );
        drop(guard);
        close_tree(&mut reader_locks, reader);
    }

    #[test]
    fn close_with_schema_transfers_only_the_last_shared_schema() {
        if !isolated("close_with_schema_transfers_only_the_last_shared_schema") {
            return;
        }
        let vfs = vfs();
        let name = filename(b"shared-schema");
        let flags = WRITE_FLAGS | OPEN_MEMORY | OPEN_SHARED_CACHE | OpenFlags::URI;
        let mut locks = BtreeLocks::default();
        let mut peer_locks = BtreeLocks::default();
        let tree = open(&mut locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        let peer = open(&mut peer_locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        let cache_id = tree.id();
        assert_eq!(peer.id(), cache_id);

        let guard = tree.enter(&locks).unwrap();
        mutation::with_schema(&tree, &guard, |schema| schema.cookie = 42).unwrap();
        drop(guard);
        let policy = ClosePolicy::NoCheckpoint;
        let interrupt = InterruptFlag::default();
        close_with_schema(&mut locks, tree, policy, &interrupt, |_| {
            panic!("a peer still owns the schema");
        })
        .unwrap();

        let guard = peer.enter(&peer_locks).unwrap();
        let cookie = mutation::with_existing_schema(&peer, &guard, |schema| {
            schema.map(|schema| schema.cookie)
        })
        .unwrap();
        assert_eq!(cookie, Some(42));
        drop(guard);

        let mut transferred = None;
        close_with_schema(&mut peer_locks, peer, policy, &interrupt, |schema| {
            assert!(SHARED_CACHES.try_lock().is_ok());
            let reopened = open(&mut locks, vfs, Some(&name), 0, flags).unwrap();
            assert_ne!(reopened.id(), cache_id);
            close_with_schema(&mut locks, reopened, policy, &interrupt, |_| {
                panic!("reopened cache has no schema");
            })
            .unwrap();
            transferred = Some(schema);
        })
        .unwrap();
        assert_eq!(transferred.unwrap().cookie, 42);
    }

    #[test]
    fn close_with_schema_transfers_a_private_schema() {
        if !isolated("close_with_schema_transfers_a_private_schema") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let tree = open(&mut locks, vfs(), None, BTREE_MEMORY, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        mutation::with_schema(&tree, &guard, |schema| schema.generation = 7).unwrap();
        drop(guard);

        let mut generation = None;
        close_with_schema(
            &mut locks,
            tree,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
            |schema| generation = Some(schema.generation),
        )
        .unwrap();
        assert_eq!(generation, Some(7));
    }

    #[test]
    fn shared_cache_lookup_does_not_lock_an_unrelated_cache() {
        if !isolated("shared_cache_lookup_does_not_lock_an_unrelated_cache") {
            return;
        }
        let vfs = vfs();
        let flags = WRITE_FLAGS | OPEN_MEMORY | OPEN_SHARED_CACHE | OpenFlags::URI;
        let mut locks = BtreeLocks::default();
        let tree = open(
            &mut locks,
            Arc::clone(&vfs),
            Some(&filename(b"first")),
            0,
            flags,
        )
        .unwrap();
        let admission = tree.enter(&locks).unwrap();
        let data = tree.shared.state.lock().unwrap();
        let (sender, receiver) = mpsc::channel();
        let join = thread::spawn(move || {
            let mut locks = BtreeLocks::default();
            let unrelated = open(&mut locks, vfs, Some(&filename(b"second")), 0, flags).unwrap();
            let _ = sender.send(unrelated.id());
            close_tree(&mut locks, unrelated);
        });
        let opened_while_locked = receiver.recv_timeout(Duration::from_secs(3));
        drop(data);
        drop(admission);
        join.join().unwrap();
        assert_ne!(opened_while_locked.unwrap(), tree.id());
        close_tree(&mut locks, tree);
    }

    #[test]
    fn matching_attachment_resets_cache_size_only_without_a_schema() {
        if !isolated("matching_attachment_resets_cache_size_only_without_a_schema") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let alias = filename(directory.0.join("./test.db").as_os_str().as_bytes());
        let registered_vfs = vfs();
        let flags = WRITE_FLAGS | OPEN_SHARED_CACHE;
        let mut locks = BtreeLocks::default();
        let tree = open(
            &mut locks,
            Arc::clone(&registered_vfs),
            Some(&name),
            0,
            flags,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        let default = set_spill_size(&tree, &guard, 0).unwrap();
        assert_ne!(default, 4096);
        set_cache_size(&tree, &guard, 4096).unwrap();
        drop(guard);

        let mut peer_locks = BtreeLocks::default();
        let independent = open(&mut peer_locks, vfs(), Some(&alias), 0, flags).unwrap();
        assert_ne!(tree.id(), independent.id());
        close_tree(&mut peer_locks, independent);

        let peer = open(
            &mut peer_locks,
            Arc::clone(&registered_vfs),
            Some(&alias),
            0,
            flags,
        )
        .unwrap();
        assert_eq!(tree.id(), peer.id());
        let guard = peer.enter(&peer_locks).unwrap();
        assert_eq!(set_spill_size(&peer, &guard, 0).unwrap(), default);
        mutation::with_schema(&peer, &guard, |_| ()).unwrap();
        set_cache_size(&peer, &guard, 4096).unwrap();
        drop(guard);
        close_tree(&mut peer_locks, peer);

        let peer = open(&mut peer_locks, registered_vfs, Some(&name), 0, flags).unwrap();
        let guard = peer.enter(&peer_locks).unwrap();
        assert_eq!(set_spill_size(&peer, &guard, 0).unwrap(), 4096);
        drop(guard);
        close_tree(&mut peer_locks, peer);
        close_tree(&mut locks, tree);
    }

    #[derive(Clone)]
    struct Contention {
        target: LockLevel,
        error: ResultCode,
        blocked: Arc<AtomicBool>,
        pending: Arc<AtomicBool>,
    }

    impl Contention {
        fn new(target: LockLevel, blocked: bool) -> Self {
            Self {
                target,
                error: ResultCode::BUSY,
                blocked: Arc::new(AtomicBool::new(blocked)),
                pending: Arc::new(AtomicBool::new(false)),
            }
        }

        fn vfs(&self) -> Arc<dyn Vfs> {
            Arc::new(
                UnixVfs::new(b"transaction-lock-contention", LockingStyle::Posix)
                    .with_platform(Arc::new(self.clone())),
            )
        }
    }

    struct TestLock {
        contention: Contention,
        level: LockLevel,
    }

    impl UnixPlatform for Contention {
        fn supports_powersafe_overwrite(&self, _: &File) -> bool {
            true
        }

        fn database_locking(
            &self,
            _: &Path,
            _: &File,
            _: LockingStyle,
            _: bool,
        ) -> DbResult<Box<dyn UnixLocking>> {
            Ok(Box::new(TestLock {
                contention: self.clone(),
                level: LockLevel::None,
            }))
        }
    }

    impl UnixLocking for TestLock {
        fn close(self: Box<Self>, _: File) -> DbResult<()> {
            Ok(())
        }
        fn io_methods(&self) -> IoMethods {
            IoMethods::V1
        }
        fn lock(&mut self, _: &File, level: LockLevel) -> DbResult<()> {
            if level == self.contention.target
                && self.contention.blocked.load(AtomicOrdering::Relaxed)
            {
                if level == LockLevel::Exclusive && self.contention.error == ResultCode::BUSY {
                    self.level = LockLevel::Pending;
                    self.contention.pending.store(true, AtomicOrdering::Relaxed);
                }
                return Err(DbError::new(
                    self.contention.error,
                    "injected lock attempt failure",
                ));
            }
            self.level = self.level.max(level);
            Ok(())
        }
        fn unlock(&mut self, _: &File, level: LockLevel) -> DbResult<()> {
            self.level = level;
            Ok(())
        }
        fn check_reserved_lock(&mut self, _: &File) -> DbResult<bool> {
            Ok(self.level >= LockLevel::Reserved
                || (self.contention.target == LockLevel::Reserved
                    && self.contention.blocked.load(AtomicOrdering::Relaxed)))
        }
        fn level(&self) -> LockLevel {
            self.level
        }
        fn shm_map(&mut self, _: u32, _: usize, _: bool) -> DbResult<ShmMapping<'_>> {
            unreachable!("rollback-journal test")
        }
        fn shm_lock(&mut self, _: usize, _: usize, _: ShmLock) -> DbResult<()> {
            unreachable!("rollback-journal test")
        }
        fn shm_unmap(&mut self, _: bool) -> DbResult<()> {
            Ok(())
        }
    }

    #[test]
    fn exclusive_lock_retries_without_starting_commit() {
        if !isolated("exclusive_lock_retries_without_starting_commit") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let contention = Contention::new(LockLevel::Exclusive, true);
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, contention.vfs(), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Read);
        assert_eq!(
            exclusive_lock(&tree, &guard, None).unwrap_err().code,
            ResultCode::MISUSE
        );
        begin(&mut tree, &guard, TransactionRequest::Write);
        mutation::update_meta(&tree, &guard, SCHEMA_VERSION_SLOT, 42).unwrap();
        assert_eq!(
            exclusive_lock(&tree, &guard, None).unwrap_err().code,
            ResultCode::BUSY
        );

        let cache = Arc::clone(&tree.shared);
        let mut busy = BusyHandler::new(Some(Box::new(move |count| {
            assert_eq!(count, 0);
            assert!(cache.state.checked_out_here());
            assert!(contention.pending.load(AtomicOrdering::Relaxed));
            contention.blocked.store(false, AtomicOrdering::Relaxed);
            true
        })));
        exclusive_lock(&tree, &guard, Some(&mut busy)).unwrap();
        assert_eq!(busy.count, 1);
        let mut level = LockLevel::None;
        tree.file_control(&guard, FileControl::LockState(&mut level))
            .unwrap();
        assert_eq!(level, LockLevel::Exclusive);
        assert_eq!(tree.database_file_size(&guard).unwrap(), Some(0));
        assert_eq!(take_wal_hook_frames(&tree, &guard).unwrap(), 0);
        rollback(&mut tree, &guard, ResultCode::OK, false, false).unwrap();
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn exclusive_lock_preserves_extended_io_errors_without_retrying() {
        if !isolated("exclusive_lock_preserves_extended_io_errors_without_retrying") {
            return;
        }
        let directory = TestDb::new();
        let contention = Contention {
            error: IOERR_LOCK,
            ..Contention::new(LockLevel::Exclusive, true)
        };
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            contention.vfs(),
            Some(&directory.name()),
            0,
            WRITE_FLAGS,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);

        let mut busy = BusyHandler::new(Some(Box::new(|_| panic!("I/O error is not contention"))));
        assert_eq!(
            exclusive_lock(&tree, &guard, Some(&mut busy))
                .unwrap_err()
                .code,
            IOERR_LOCK
        );
        contention.blocked.store(false, AtomicOrdering::Relaxed);
        rollback(&mut tree, &guard, ResultCode::OK, false, false).unwrap();
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn cache_flush_skips_pins_and_retries_only_the_spill_lock() {
        if !isolated("cache_flush_skips_pins_and_retries_only_the_spill_lock") {
            return;
        }
        let directory = TestDb::new();
        let path = directory.0.join("test.db");
        let contention = Contention::new(LockLevel::Exclusive, true);
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            contention.vfs(),
            Some(&directory.name()),
            0,
            WRITE_FLAGS,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        set_pager_flags(&tree, &guard, PAGER_CACHESPILL | PAGER_SYNCHRONOUS_NORMAL).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let pin = with_shared(&tree, &guard, |shared| shared.pager.get(root, 0)).unwrap();
        let mut busy = BusyHandler::new(Some(Box::new(|_| panic!("dirty pages are pinned"))));
        flush_cache(&tree, &guard, &mut busy).unwrap();
        assert_eq!(fs::metadata(&path).unwrap().len(), 0);
        with_shared(&tree, &guard, |shared| {
            shared.pager.unref_not_null(pin);
            Ok(())
        })
        .unwrap();

        for retry in [false, true] {
            let cache = Arc::clone(&tree.shared);
            let contention = contention.clone();
            let mut busy = BusyHandler::new(Some(Box::new(move |count| {
                assert_eq!(count, 0);
                assert!(cache.state.checked_out_here());
                assert!(contention.pending.load(AtomicOrdering::Relaxed));
                if retry {
                    contention.blocked.store(false, AtomicOrdering::Relaxed);
                }
                retry
            })));
            let result = flush_cache(&tree, &guard, &mut busy);
            if retry {
                result.unwrap();
                assert_eq!(busy.count, 1);
            } else {
                assert_eq!(result.unwrap_err().code, ResultCode::BUSY);
                assert_eq!(busy.count, -1);
                assert_eq!(fs::metadata(&path).unwrap().len(), 0);
            }
        }

        let bytes = fs::read(&path).unwrap();
        let size = page_size(&tree) as usize;
        assert_eq!(bytes.len(), root as usize * size);
        assert_eq!(&bytes[..16], &[0; 16]);
        assert_eq!(
            tree.read_view(&guard).unwrap().transaction,
            TransactionState::Write
        );
        rollback(&mut tree, &guard, ResultCode::OK, false, false).unwrap();
        assert_eq!(fs::metadata(&path).unwrap().len(), 0);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn cache_shrink_evicts_unused_clean_pages_without_invalidating_pins() {
        if !isolated("cache_shrink_evicts_unused_clean_pages_without_invalidating_pins") {
            return;
        }
        let directory = TestDb::new();
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, vfs(), Some(&directory.name()), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        commit_all(&mut tree, &guard);
        begin(&mut tree, &guard, TransactionRequest::Read);
        with_shared(&tree, &guard, |shared| {
            let pin = shared.pager.get(root, 0)?;
            shared.pager.unref_not_null(pin);
            Ok(())
        })
        .unwrap();
        let diagnostics = || mutation::pager_diagnostics(&tree, &guard).unwrap();
        let before = diagnostics().memory_used;
        shrink_cache(&tree, &guard).unwrap();
        assert!(diagnostics().memory_used < before);
        assert_eq!(
            tree.read_view(&guard).unwrap().transaction,
            TransactionState::Read
        );
        assert_eq!(
            mutation::get_meta(&tree, &guard, SCHEMA_VERSION_SLOT).unwrap(),
            0
        );
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn journal_mode_retries_contended_shared_lock_during_cleanup() {
        if !isolated("journal_mode_retries_contended_shared_lock_during_cleanup") {
            return;
        }
        let directory = TestDb::new();
        let contention = Contention::new(LockLevel::Shared, true);
        let mut locks = BtreeLocks::default();
        let tree = open(
            &mut locks,
            contention.vfs(),
            Some(&directory.name()),
            0,
            WRITE_FLAGS,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        assert!(!wal_supported(&tree, &guard).unwrap());
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Wal, None).unwrap(),
            JournalMode::Delete
        );
        set_journal_mode(&tree, &guard, JournalMode::Persist, None).unwrap();

        let cache = Arc::clone(&tree.shared);
        let mut busy = BusyHandler::new(Some(Box::new(move |count| {
            assert_eq!(count, 0);
            assert!(cache.state.checked_out_here());
            contention.blocked.store(false, AtomicOrdering::Relaxed);
            true
        })));
        assert_eq!(
            set_journal_mode(&tree, &guard, JournalMode::Delete, Some(&mut busy)).unwrap(),
            JournalMode::Delete
        );
        assert_eq!(busy.count, 1);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn reserved_lock_contention_omits_busy_callback_on_read_upgrade() {
        if !isolated("reserved_lock_contention_omits_busy_callback_on_read_upgrade") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let vfs = Contention::new(LockLevel::Reserved, true).vfs();
        let mut locks = BtreeLocks::default();
        let mut peer = open(&mut locks, vfs, Some(&name), 0, WRITE_FLAGS).unwrap();
        let peer_guard = peer.enter(&locks).unwrap();
        let calls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&calls);
        let mut busy = BusyHandler::new(Some(Box::new(move |number| {
            assert_eq!(number, 0);
            seen.fetch_add(1, AtomicOrdering::Relaxed);
            false
        })));
        assert_eq!(
            begin_transaction(
                &mut peer,
                &peer_guard,
                TransactionRequest::Write,
                None,
                BeginOptions {
                    busy: Some(&mut busy),
                    ..BeginOptions::default()
                },
            )
            .unwrap_err()
            .code,
            ResultCode::BUSY
        );
        assert_eq!(calls.load(AtomicOrdering::Relaxed), 1);
        busy.reset();
        begin(&mut peer, &peer_guard, TransactionRequest::Read);
        assert_eq!(
            begin_transaction(
                &mut peer,
                &peer_guard,
                TransactionRequest::Write,
                None,
                BeginOptions {
                    busy: Some(&mut busy),
                    ..BeginOptions::default()
                },
            )
            .unwrap_err()
            .code,
            ResultCode::BUSY
        );
        assert_eq!(calls.load(AtomicOrdering::Relaxed), 1);
        drop(peer_guard);
        close_tree(&mut locks, peer);
    }

    #[test]
    fn phase_one_retries_pending_lock_without_rewriting_super_journal_trailer() {
        if !isolated("phase_one_retries_pending_lock_without_rewriting_super_journal_trailer") {
            return;
        }
        let directory = Arc::new(TestDb::new());
        let name = directory.name();
        let super_journal = directory.super_journal_name();
        let contention = Contention::new(LockLevel::Exclusive, true);
        let mut locks = BtreeLocks::default();
        let mut writer = open(&mut locks, contention.vfs(), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = writer.enter(&locks).unwrap();
        begin(&mut writer, &guard, TransactionRequest::Write);
        mutation::update_meta(&writer, &guard, SCHEMA_VERSION_SLOT, 42).unwrap();
        let cache = Arc::clone(&writer.shared);
        let directory_at_busy = Arc::clone(&directory);
        let mut busy = BusyHandler::new(Some(Box::new(move |count| {
            assert_eq!(count, 0);
            assert!(cache.state.checked_out_here());
            assert!(contention.pending.load(AtomicOrdering::Relaxed));
            assert_eq!(trailer_count(&directory_at_busy), 1);
            contention.blocked.store(false, AtomicOrdering::Relaxed);
            true
        })));
        commit_phase_one(
            &writer,
            &guard,
            Some(&super_journal),
            &mut CommitOptions {
                busy: Some(&mut busy),
                ..CommitOptions::default()
            },
        )
        .unwrap();
        assert_eq!(busy.count, 1);
        assert_eq!(trailer_count(&directory), 1);
        drop(busy);
        commit_phase_two(&mut writer, &guard, false, false).unwrap();
        begin(&mut writer, &guard, TransactionRequest::Read);
        assert_eq!(
            mutation::get_meta(&writer, &guard, SCHEMA_VERSION_SLOT).unwrap(),
            42
        );
        drop(guard);
        close_tree(&mut locks, writer);
    }

    fn seek_row(tree: &Btree, cursor: &crate::btree::BtCursor, rowid: i64) {
        let mut shared = tree.shared.state.lock().unwrap();
        let mut data = cursor.data.lock().unwrap();
        assert_eq!(
            cursor::seek_table(
                &mut shared,
                &mut data,
                rowid,
                false,
                page::get_and_init_page
            )
            .unwrap(),
            Ordering::Equal
        );
    }

    fn insert_row(
        tree: &mut Btree,
        guard: &BtreeGuard<'_>,
        cursor: &mut crate::btree::BtCursor,
        rowid: i64,
        data: &[u8],
    ) {
        mutation::insert(
            tree,
            guard,
            cursor,
            &BtreePayload::Table {
                rowid,
                data,
                zero_tail: 0,
            },
            mutation::InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            },
            None,
        )
        .unwrap();
    }

    #[test]
    fn saved_insert_cursor_retries_the_root_fetch_spill() {
        if !isolated("saved_insert_cursor_retries_the_root_fetch_spill") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let contention = Contention::new(LockLevel::Exclusive, false);
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, contention.vfs(), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        set_page_size(&tree, &guard, 512, None, false).unwrap();
        set_pager_flags(&tree, &guard, PAGER_CACHESPILL | PAGER_SYNCHRONOUS_NORMAL).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let dirty_root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        for pgno in [root, dirty_root] {
            let mut cursor =
                cursor::open_cursor_locked(&tree, &guard, pgno, BTREE_WRCSR, None).unwrap();
            insert_row(&mut tree, &guard, &mut cursor, 1, b"old");
            cursor::close_cursor(&tree, &guard, cursor).unwrap();
        }
        commit_all(&mut tree, &guard);

        let read_spill_page = || {
            let file = fs::read(Path::new(OsStr::from_bytes(&name.path))).unwrap();
            let offset = (dirty_root as usize - 1) * 512;
            file[offset..offset + 512].to_vec()
        };
        let original = read_spill_page();
        begin(&mut tree, &guard, TransactionRequest::Write);
        let mut writer =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        seek_row(&tree, &writer, 1);
        with_shared(&tree, &guard, |shared| {
            let mut data = writer.data.lock().unwrap();
            page::save_cursor_position(shared, &mut data)?;
            assert!(matches!(data.state, CursorState::RequireSeek { .. }));
            assert!(data.path.pages().is_empty());
            Ok(())
        })
        .unwrap();
        shrink_cache(&tree, &guard).unwrap();

        let mut other =
            cursor::open_cursor_locked(&tree, &guard, dirty_root, BTREE_WRCSR, None).unwrap();
        insert_row(&mut tree, &guard, &mut other, 1, b"new");
        cursor::close_cursor(&tree, &guard, other).unwrap();
        set_cache_size(&tree, &guard, 1).unwrap();
        set_spill_size(&tree, &guard, 1).unwrap();
        with_shared(&tree, &guard, |shared| {
            assert!(shared.pager.lookup(root).is_none());
            Ok(())
        })
        .unwrap();
        assert_eq!(read_spill_page(), original);

        contention.blocked.store(true, AtomicOrdering::Relaxed);
        let mut busy = BusyHandler::new(Some(Box::new(move |count| {
            assert_eq!(count, 0);
            assert!(contention.pending.load(AtomicOrdering::Relaxed));
            contention.blocked.store(false, AtomicOrdering::Relaxed);
            true
        })));
        // An in-place overwrite needs no further cache miss after loading the saved root.
        mutation::insert_with_busy(
            &mut tree,
            &guard,
            &mut writer,
            &BtreePayload::Table {
                rowid: 1,
                data: b"new",
                zero_tail: 0,
            },
            mutation::InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            },
            None,
            Some(&mut busy),
        )
        .unwrap();
        assert_eq!(busy.count, 1);
        assert_ne!(read_spill_page(), original);
        cursor::close_cursor(&tree, &guard, writer).unwrap();
        commit_all(&mut tree, &guard);
        drop(guard);
        close_tree(&mut locks, tree);
    }

    #[test]
    fn write_only_rollback_faults_writers_and_saves_the_reader_position() {
        if !isolated("write_only_rollback_faults_writers_and_saves_the_reader_position") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, vfs(), None, BTREE_MEMORY, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin(&mut tree, &guard, TransactionRequest::Write);
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut writer =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        insert_row(&mut tree, &guard, &mut writer, 7, b"old");
        cursor::close_cursor(&tree, &guard, writer).unwrap();
        commit_all(&mut tree, &guard);

        begin(&mut tree, &guard, TransactionRequest::Write);
        let mut writer =
            cursor::open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        let mut reader = cursor::open_cursor_locked(&tree, &guard, root, 0, None).unwrap();
        seek_row(&tree, &writer, 7);
        insert_row(&mut tree, &guard, &mut writer, 7, b"new");
        seek_row(&tree, &reader, 7);
        rollback(&mut tree, &guard, ABORT_ROLLBACK, true, true).unwrap();
        assert!(
            matches!(&writer.data.lock().unwrap().state, CursorState::Fault(error) if error.code == ABORT_ROLLBACK)
        );
        assert!(matches!(
            &reader.data.lock().unwrap().state,
            CursorState::RequireSeek { .. }
        ));
        assert_eq!(
            tree.read_view(&guard).unwrap().transaction,
            TransactionState::Read
        );
        page::restore_cursor_position(
            &tree,
            &guard,
            &mut reader,
            page::get_and_init_page,
            None,
            None,
        )
        .unwrap();
        let mut output = [0; 3];
        cursor::read_payload(
            &mut tree.shared.state.lock().unwrap(),
            &mut reader.data.lock().unwrap(),
            0,
            &mut output,
        )
        .unwrap();
        assert_eq!(&output, b"old");
        cursor::close_cursor(&tree, &guard, writer).unwrap();
        cursor::close_cursor(&tree, &guard, reader).unwrap();
        drop(guard);
        close_tree(&mut locks, tree);
    }

    const VACUUM_PAYLOAD: [u8; 1300] = [0x73; 1300];

    fn seed_vacuum_overflow(tree: &mut Btree, guard: &BtreeGuard<'_>) -> (Pgno, Pgno) {
        set_page_size(tree, guard, 512, None, false).unwrap();
        set_auto_vacuum(tree, guard, BTREE_AUTOVACUUM_INCR).unwrap();
        begin(tree, guard, TransactionRequest::Write);
        let root = mutation::create_table(tree, guard, BTREE_INTKEY).unwrap();
        let holes = {
            let mut shared = tree.shared.state.lock().unwrap();
            std::array::from_fn::<_, 2, _>(|_| {
                let free = allocate_btree_page(&mut shared, 0, BTALLOC_ANY).unwrap();
                let number = free.page_number();
                release_page_not_null(&mut shared, free);
                number
            })
        };
        let mut writer = cursor::open_cursor_locked(tree, guard, root, BTREE_WRCSR, None).unwrap();
        insert_row(tree, guard, &mut writer, 10, &VACUUM_PAYLOAD);
        cursor::close_cursor(tree, guard, writer).unwrap();
        {
            let mut shared = tree.shared.state.lock().unwrap();
            for hole in holes {
                super::super::balance::free_page2(&mut shared, None, hole).unwrap();
            }
        }
        let original = tree.read_view(guard).unwrap().page_count;
        commit_all(tree, guard);
        (root, original)
    }

    fn prepare_vacuum_spill(tree: &mut Btree, guard: &BtreeGuard<'_>, root: Pgno, tail: Pgno) {
        set_pager_flags(tree, guard, PAGER_CACHESPILL | PAGER_SYNCHRONOUS_NORMAL).unwrap();
        begin(tree, guard, TransactionRequest::Write);
        with_shared(tree, guard, |shared| {
            let dirty = btree_get_page(shared, root, 0)?;
            shared.pager.write(&dirty.page)?;
            release_page_not_null(shared, dirty);
            Ok(())
        })
        .unwrap();
        set_cache_size(tree, guard, 1).unwrap();
        set_spill_size(tree, guard, 1).unwrap();
        with_shared(tree, guard, |shared| {
            assert!(shared.pager.lookup(tail).is_none(), "vacuum tail is cached");
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn incremental_vacuum_uses_the_connection_handler_for_spill_contention() {
        if !isolated("incremental_vacuum_uses_the_connection_handler_for_spill_contention") {
            return;
        }
        let directory = TestDb::new();
        let contention = Contention::new(LockLevel::Exclusive, false);
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            contention.vfs(),
            Some(&directory.name()),
            0,
            WRITE_FLAGS | OPEN_SHARED_CACHE,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        let (root, original) = seed_vacuum_overflow(&mut tree, &guard);
        prepare_vacuum_spill(&mut tree, &guard, root, original);
        contention.blocked.store(true, AtomicOrdering::Relaxed);

        let mut peer_locks = BtreeLocks::default();
        let peer = Arc::new(Btree::attach(&mut peer_locks, Arc::clone(&tree.shared)).unwrap());
        let metadata = Arc::clone(&peer);
        let filename = mutation::filename(&tree).unwrap().path;
        let journal = mutation::journal_name(&tree).unwrap().path;
        let mut busy = BusyHandler::new(Some(Box::new(move |count| {
            assert_eq!(count, 0);
            assert!(contention.pending.load(AtomicOrdering::Relaxed));
            assert_eq!(mutation::filename(&metadata).unwrap().path, filename);
            assert_eq!(mutation::journal_name(&metadata).unwrap().path, journal);
            assert!(!mutation::is_readonly(&metadata));
            contention.blocked.store(false, AtomicOrdering::Relaxed);
            true
        })));
        assert!(incremental_vacuum_with_busy(&tree, &guard, Some(&mut busy)).unwrap());
        assert_eq!(busy.count, 1);
        assert_eq!(tree.read_view(&guard).unwrap().page_count, original - 1);
        commit_all(&mut tree, &guard);
        drop(busy);
        drop(guard);
        close_tree(&mut peer_locks, Arc::into_inner(peer).unwrap());
        close_tree(&mut locks, tree);
    }

    #[test]
    fn auto_vacuum_handles_busy_at_the_advisory_spill() {
        if !isolated("auto_vacuum_handles_busy_at_the_advisory_spill") {
            return;
        }
        for retry in [true, false] {
            let directory = Arc::new(TestDb::new());
            let name = directory.name();
            let super_journal = directory.super_journal_name();
            let contention = Contention::new(LockLevel::Exclusive, false);
            let mut locks = BtreeLocks::default();
            let mut tree = open(&mut locks, contention.vfs(), Some(&name), 0, WRITE_FLAGS).unwrap();
            let guard = tree.enter(&locks).unwrap();
            let (root, original) = seed_vacuum_overflow(&mut tree, &guard);
            prepare_vacuum_spill(&mut tree, &guard, root, original);
            set_auto_vacuum(&tree, &guard, BTREE_AUTOVACUUM_FULL).unwrap();
            contention.blocked.store(true, AtomicOrdering::Relaxed);

            let cache = Arc::clone(&tree.shared);
            let directory_at_busy = Arc::clone(&directory);
            let mut busy = BusyHandler::new(Some(Box::new(move |count| {
                assert_eq!(count, 0);
                assert!(cache.state.checked_out_here());
                assert!(contention.pending.load(AtomicOrdering::Relaxed));
                // Phase one writes this trailer before its lock attempt.
                assert_eq!(trailer_count(&directory_at_busy), 0);
                contention.blocked.store(false, AtomicOrdering::Relaxed);
                retry
            })));
            commit_phase_one(
                &tree,
                &guard,
                Some(&super_journal),
                &mut CommitOptions {
                    busy: Some(&mut busy),
                    ..CommitOptions::default()
                },
            )
            .unwrap();
            assert_eq!(busy.count, if retry { 1 } else { -1 });
            assert_eq!(trailer_count(&directory), 1);
            drop(busy);
            commit_phase_two(&mut tree, &guard, false, false).unwrap();
            let path = Path::new(OsStr::from_bytes(&name.path));
            assert_eq!(
                fs::metadata(path).unwrap().len(),
                u64::from(original - 2) * 512
            );
            drop(guard);
            close_tree(&mut locks, tree);
        }
    }

    #[test]
    fn vacuum_relinks_overflow_and_truncates_the_file_at_commit() {
        if !isolated("vacuum_relinks_overflow_and_truncates_the_file_at_commit") {
            return;
        }
        let directory = TestDb::new();
        let name = directory.name();
        let mut locks = BtreeLocks::default();
        let mut tree = open(&mut locks, vfs(), Some(&name), 0, WRITE_FLAGS).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let (root, original) = seed_vacuum_overflow(&mut tree, &guard);
        let path = Path::new(OsStr::from_bytes(&name.path));
        assert_eq!(fs::metadata(path).unwrap().len(), u64::from(original) * 512);
        begin(&mut tree, &guard, TransactionRequest::Write);
        assert!(incremental_vacuum(&tree, &guard).unwrap());
        assert_eq!(tree.read_view(&guard).unwrap().page_count, original - 1);
        set_auto_vacuum(&tree, &guard, BTREE_AUTOVACUUM_FULL).unwrap();
        let mut budget = |count, free, size| {
            assert_eq!((count, free, size), (original - 1, 1, 512));
            assert!(tree.shared.state.try_lock().is_ok());
            u32::MAX
        };
        let mut options = CommitOptions {
            vacuum_budget: Some(&mut budget),
            ..CommitOptions::default()
        };
        commit_phase_one(&tree, &guard, None, &mut options).unwrap();
        assert_eq!(tree.read_view(&guard).unwrap().page_count, original - 2);
        assert_eq!(
            tree.read_view(&guard).unwrap().transaction,
            TransactionState::Write
        );
        commit_phase_two(&mut tree, &guard, false, false).unwrap();
        assert_eq!(
            fs::metadata(path).unwrap().len(),
            u64::from(original - 2) * 512
        );
        begin(&mut tree, &guard, TransactionRequest::Write);
        assert!(!incremental_vacuum(&tree, &guard).unwrap());
        let reader = cursor::open_cursor_locked(&tree, &guard, root, 0, None).unwrap();
        seek_row(&tree, &reader, 10);
        let mut output = [0; 1300];
        cursor::read_payload(
            &mut tree.shared.state.lock().unwrap(),
            &mut reader.data.lock().unwrap(),
            0,
            &mut output,
        )
        .unwrap();
        assert_eq!(output, VACUUM_PAYLOAD);
        cursor::close_cursor(&tree, &guard, reader).unwrap();
        drop(guard);
        close_tree(&mut locks, tree);
    }
}
