//! Incremental B-tree backup and pager change notifications.

use crate::btmutex::{BtreeGuard, BtreeId, BtreeLocks, ConnectionId};
use crate::btree::mutation::{clear_cache, set_version, update_meta};
use crate::btree::page::with_page_diagnostics;
use crate::btree::transaction::{
    begin_transaction, commit_phase_two, new_database, rollback, set_page_size, BeginOptions,
};
use crate::btree::{
    Btree, BtreeBackup, TransactionRequest, TransactionState, BTREE_SCHEMA_VERSION,
};
use crate::btreeint::{BtSharedState, BTS_PAGESIZE_FIXED, BTS_READ_ONLY};
use crate::pager::{lock_database_file, JournalMode, Pager, Pgno, PAGER_GET_READONLY};
use core::global::SQLITE3_PENDING_BYTE;
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{BackupObserver, DbError, DbResult, ResultCode};
use core::sqlitelimit::{SQLITE_MAX_PAGE_COUNT, SQLITE_MAX_PAGE_SIZE};
use std::collections::HashMap;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, Mutex, Weak};
use vfs::os::{FileControl, OsFile};

const FCNTL_OVERWRITE: i32 = 11;
const LOCKED_SHAREDCACHE: ResultCode = ResultCode(ResultCode::LOCKED.0 | (1 << 8));

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BackupStep {
    More,
    Done,
}

pub struct BackupEndpoint<'a> {
    pub tree: &'a mut Btree,
    pub locks: &'a BtreeLocks,
}

type ResetSchema<'a> = dyn FnMut(&Btree, &BtreeGuard<'_>) + 'a;

#[derive(Default)]
pub struct BackupOptions<'a> {
    pub source: BeginOptions<'a>,
    pub destination: BeginOptions<'a>,
    /// Connection-owned decisions based on the number of active readers.
    pub keep_source_read: bool,
    pub keep_destination_read: bool,
    /// Connection-owned schema and statement state is invalidated before commit.
    pub reset_destination_schema: Option<&'a mut ResetSchema<'a>>,
}

fn enter_endpoints<'a>(
    source: &BackupEndpoint<'a>,
    destination: &BackupEndpoint<'a>,
) -> DbResult<(BtreeGuard<'a>, Option<BtreeGuard<'a>>)> {
    match source.tree.id().cmp(&destination.tree.id()) {
        std::cmp::Ordering::Less => {
            let source = source.tree.enter(source.locks)?;
            Ok((source, Some(destination.tree.enter(destination.locks)?)))
        }
        std::cmp::Ordering::Greater => {
            let destination = destination.tree.enter(destination.locks)?;
            Ok((source.tree.enter(source.locks)?, Some(destination)))
        }
        std::cmp::Ordering::Equal => Ok((source.tree.enter(source.locks)?, None)),
    }
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn log_error(error: &DbError) {
    let _ = sqlite3_log(
        error.code,
        b"%s",
        &[PrintfArg::Text(Some(error.message_bytes()))],
        &mut PrintfContext::default(),
    );
}

fn finish_with<T>(result: DbResult<T>, cleanup: DbResult<()>) -> DbResult<T> {
    match (result, cleanup) {
        (Ok(_), Err(error)) => Err(error),
        (Err(primary), Err(cleanup)) => {
            log_error(&cleanup);
            Err(primary)
        }
        (result, Ok(())) => result,
    }
}

fn retryable(error: &DbError) -> bool {
    matches!(error.code.primary(), ResultCode::BUSY | ResultCode::LOCKED)
}

struct Destination {
    id: BtreeId,
    schema_cookie: u32,
    updates: PendingUpdates,
}

#[derive(Default)]
struct PendingUpdates {
    // Keep distinct pages in notification order for destination writes.
    pages: Vec<PageUpdate>,
    positions: HashMap<Pgno, usize>,
}

struct PageUpdate {
    pgno: Pgno,
    bytes: Vec<u8>,
}

impl PendingUpdates {
    fn enqueue(&mut self, pgno: Pgno, data: &[u8]) -> DbResult<()> {
        if !(512..=SQLITE_MAX_PAGE_SIZE as usize).contains(&data.len())
            || !data.len().is_power_of_two()
            || pgno == 0
        {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "invalid backup update page",
            ));
        }
        if let Some(&index) = self.positions.get(&pgno) {
            let bytes = &mut self.pages[index].bytes;
            bytes.try_reserve_exact(data.len().saturating_sub(bytes.len()))?;
            bytes.clear();
            bytes.extend_from_slice(data);
            return Ok(());
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(data.len())?;
        self.pages.try_reserve(1)?;
        self.positions.try_reserve(1)?;
        bytes.extend_from_slice(data);
        self.positions.insert(pgno, self.pages.len());
        self.pages.push(PageUpdate { pgno, bytes });
        Ok(())
    }
}

struct Progress {
    next: Pgno,
    remaining: Pgno,
    pagecount: Pgno,
    destination: Option<Destination>,
    last: DbResult<BackupStep>,
}

impl Default for Progress {
    fn default() -> Self {
        Self {
            next: 1,
            remaining: 0,
            pagecount: 0,
            destination: None,
            last: Ok(BackupStep::More),
        }
    }
}

impl Progress {
    fn terminal(&self) -> Option<DbResult<BackupStep>> {
        match &self.last {
            Ok(BackupStep::Done) => Some(Ok(BackupStep::Done)),
            Err(error) if !retryable(error) => Some(Err(error.clone())),
            _ => None,
        }
    }
}

fn normalize_step_error(error: &mut DbError) {
    if error.code == ResultCode::IOERR_NOMEM {
        error.code = ResultCode::NOMEM;
    }
}

type Subscriptions = Mutex<Vec<Weak<Mutex<Progress>>>>;

struct PagerBackups {
    source: BtreeId,
    subscriptions: Arc<Subscriptions>,
}

// Pager::backups stores erased observers. Keep a weak, typed index to the
// single observer per pager so multiple backups can attach and detach.
static BACKUP_LISTS: Mutex<Vec<(BtreeId, Weak<Subscriptions>)>> = Mutex::new(Vec::new());

impl Drop for PagerBackups {
    fn drop(&mut self) {
        BACKUP_LISTS
            .lock()
            .expect("backup index")
            .retain(|entry| entry.0 != self.source);
    }
}

impl BackupObserver for PagerBackups {
    fn restart(&mut self) {
        let mut subscriptions = self.subscriptions.lock().expect("backup subscriptions");
        subscriptions.retain(|entry| {
            let Some(progress) = entry.upgrade() else {
                return false;
            };
            let mut progress = progress.lock().expect("backup progress");
            progress.next = 1;
            if let Some(destination) = &mut progress.destination {
                destination.updates = PendingUpdates::default();
            }
            true
        });
    }

    fn update(&mut self, pgno: Pgno, data: &[u8]) -> DbResult<()> {
        let mut first_error = Ok(());
        let mut subscriptions = self.subscriptions.lock().expect("backup subscriptions");
        subscriptions.retain(|entry| entry.strong_count() != 0);
        for progress in subscriptions.iter().rev().filter_map(Weak::upgrade) {
            let mut progress = progress.lock().expect("backup progress");
            if pgno < progress.next && progress.terminal().is_none() {
                // The source pager is already locked, so capture the bytes
                // here and apply them only under paired endpoint admission.
                let result = progress
                    .destination
                    .as_mut()
                    .ok_or_else(|| misuse("backup update without destination transaction"))
                    .and_then(|destination| destination.updates.enqueue(pgno, data));
                if let Err(error) = result {
                    if first_error.is_ok() {
                        first_error = Err(error.clone());
                    }
                    progress.last = Err(error);
                }
            }
        }
        first_error
    }
}

fn attach(source: &Btree, progress: &Arc<Mutex<Progress>>) -> DbResult<Arc<Subscriptions>> {
    let mut shared = source.shared.state.lock()?;
    let mut index = BACKUP_LISTS.lock().expect("backup index");
    let subscriptions = if let Some(list) = index.iter().find(|entry| entry.0 == source.id()) {
        list.1.upgrade().expect("registered backup observer")
    } else {
        index.try_reserve(1)?;
        shared.pager.backups().try_reserve(1)?;
        let mut entries = Vec::new();
        entries.try_reserve(1)?;
        let subscriptions = Arc::new(Mutex::new(entries));
        shared.pager.backups().push(Box::new(PagerBackups {
            source: source.id(),
            subscriptions: Arc::clone(&subscriptions),
        }));
        index.push((source.id(), Arc::downgrade(&subscriptions)));
        subscriptions
    };
    drop(index);
    let mut list = subscriptions.lock().expect("backup subscriptions");
    list.try_reserve(1)?;
    list.push(Arc::downgrade(progress));
    drop(list);
    Ok(subscriptions)
}

/// The connection owns paired admission and must call `finish` before
/// releasing either participant. Until the first successful destination lock
/// it resolves the destination schema again on each step.
#[must_use = "finish the backup to release the source reservation and any destination transaction"]
pub struct Backup {
    source: BtreeId,
    source_connection: ConnectionId,
    destination_connection: ConnectionId,
    progress: Arc<Mutex<Progress>>,
    subscriptions: Option<Arc<Subscriptions>>,
}

impl Backup {
    pub fn init(source: BackupEndpoint<'_>, destination: BackupEndpoint<'_>) -> DbResult<Self> {
        let source_connection = source.locks.connection_id();
        let destination_connection = destination.locks.connection_id();
        if source_connection == destination_connection {
            return Err(DbError::new(
                ResultCode::ERROR,
                "source and destination must be distinct",
            ));
        }
        if destination.tree.state.transaction != TransactionState::None {
            return Err(DbError::new(
                ResultCode::ERROR,
                "destination database is in use",
            ));
        }
        drop(destination.tree.enter(destination.locks)?);
        let _source_guard = source.tree.enter(source.locks)?;
        source.tree.state.backups = source
            .tree
            .state
            .backups
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "too many active backups"))?;
        Ok(Self {
            source: source.tree.id(),
            source_connection,
            destination_connection,
            progress: Arc::new(Mutex::new(Progress::default())),
            subscriptions: None,
        })
    }

    pub fn remaining(&self) -> Pgno {
        self.progress.lock().expect("backup progress").remaining
    }

    pub fn pagecount(&self) -> Pgno {
        self.progress.lock().expect("backup progress").pagecount
    }

    fn check_source(&self, source: &BackupEndpoint<'_>) -> DbResult<()> {
        if source.tree.id() != self.source || source.locks.connection_id() != self.source_connection
        {
            return Err(misuse("wrong backup source"));
        }
        Ok(())
    }

    fn check_destination(&self, destination: &BackupEndpoint<'_>) -> DbResult<()> {
        let progress = self.progress.lock().expect("backup progress");
        if destination.locks.connection_id() != self.destination_connection
            || progress
                .destination
                .as_ref()
                .is_some_and(|dest| dest.id != destination.tree.id())
        {
            return Err(misuse("wrong backup destination"));
        }
        Ok(())
    }

    pub fn step(
        &mut self,
        source: BackupEndpoint<'_>,
        destination: DbResult<BackupEndpoint<'_>>,
        pages: i32,
        options: BackupOptions<'_>,
    ) -> DbResult<BackupStep> {
        self.check_source(&source)?;
        if let Some(result) = self.terminal_step() {
            return result;
        }
        match destination {
            Ok(destination) => {
                self.check_destination(&destination)?;
                with_page_diagnostics(|| self.step_admitted(source, destination, pages, options))
            }
            Err(error) => {
                let _guard = source.tree.enter(source.locks)?;
                if let Some(result) = self.terminal_step() {
                    return result;
                }
                self.record_step(Err(error))
            }
        }
    }

    fn terminal_step(&self) -> Option<DbResult<BackupStep>> {
        let mut progress = self.progress.lock().expect("backup progress");
        if let Err(error) = &mut progress.last {
            normalize_step_error(error);
        }
        progress.terminal()
    }

    fn record_step(&self, result: DbResult<BackupStep>) -> DbResult<BackupStep> {
        let result = result.map_err(|mut error| {
            normalize_step_error(&mut error);
            error
        });
        self.progress.lock().expect("backup progress").last = result.clone();
        result
    }

    fn apply_updates(
        &self,
        destination: &BackupEndpoint<'_>,
        guard: &BtreeGuard<'_>,
    ) -> DbResult<()> {
        let updates = {
            let mut progress = self.progress.lock().expect("backup progress");
            if progress.terminal().is_some() {
                return Ok(());
            }
            match progress.destination.as_mut() {
                Some(dest) => std::mem::take(&mut dest.updates).pages,
                None => return Ok(()),
            }
        };
        if updates.is_empty() {
            return Ok(());
        }
        let result = (|| {
            if destination.tree.read_view(guard)?.transaction != TransactionState::Write {
                return Err(misuse("backup update without destination transaction"));
            }
            let mut shared = destination.tree.shared.state.lock()?;
            for update in updates {
                copy_page(
                    &mut shared,
                    update.pgno,
                    &update.bytes,
                    update.bytes.len() as u32,
                    None,
                )?;
            }
            Ok(())
        })();
        result.inspect_err(|error| {
            let mut progress = self.progress.lock().expect("backup progress");
            progress.last = Err(error.clone());
            if retryable(error) {
                progress.next = 1;
            }
        })
    }

    fn step_admitted(
        &mut self,
        source: BackupEndpoint<'_>,
        destination: BackupEndpoint<'_>,
        pages: i32,
        options: BackupOptions<'_>,
    ) -> DbResult<BackupStep> {
        let BackupOptions {
            source: source_options,
            destination: dest_options,
            keep_source_read,
            keep_destination_read,
            reset_destination_schema,
        } = options;
        let (source_guard, dest_guard) = enter_endpoints(&source, &destination)?;
        if let Some(guard) = &dest_guard {
            if let Err(error) = self.apply_updates(&destination, guard) {
                log_error(&error);
                return self.record_step(Err(error));
            }
        }
        if let Some(result) = self.terminal_step() {
            return result;
        }
        if source.tree.shared.state.lock()?.transaction == TransactionState::Write {
            return self.record_step(Err(DbError::new(
                ResultCode::BUSY,
                "backup source is being written",
            )));
        }
        let own_read = source.tree.state.transaction == TransactionState::None;
        let result = (|| {
            if own_read {
                begin_transaction(
                    source.tree,
                    &source_guard,
                    TransactionRequest::Read,
                    None,
                    source_options,
                )?;
            }
            let Some(dest_guard) = &dest_guard else {
                return same_cache_conflict(source.tree, self.destination_connection, dest_options);
            };
            let (src_count, src_size, src_lock) = source_geometry(source.tree)?;
            let mut schema_cookie = 0;
            if self
                .progress
                .lock()
                .expect("backup progress")
                .destination
                .is_none()
            {
                adapt_page_size(destination.tree, dest_guard, src_size)?;
                let result = begin_transaction(
                    destination.tree,
                    dest_guard,
                    TransactionRequest::Exclusive,
                    Some(&mut schema_cookie),
                    dest_options,
                );
                if destination.tree.state.transaction == TransactionState::Write {
                    self.progress.lock().expect("backup progress").destination =
                        Some(Destination {
                            id: destination.tree.id(),
                            schema_cookie,
                            updates: PendingUpdates::default(),
                        });
                }
                result?;
            } else {
                schema_cookie = self
                    .progress
                    .lock()
                    .expect("backup progress")
                    .destination
                    .as_ref()
                    .expect("locked destination")
                    .schema_cookie;
            }
            check_page_sizes(destination.tree, src_size)?;
            let mut next = self.progress.lock().expect("backup progress").next;
            let result = copy_pages(
                source.tree,
                destination.tree,
                src_count,
                src_size,
                src_lock,
                &mut next,
                pages,
            );
            {
                let mut progress = self.progress.lock().expect("backup progress");
                progress.next = next;
                result?;
                progress.pagecount = src_count;
                progress.remaining = (src_count + 1).wrapping_sub(next);
            }
            if next <= src_count {
                if self.subscriptions.is_none() {
                    self.subscriptions = Some(attach(source.tree, &self.progress)?);
                }
                return Ok(BackupStep::More);
            }
            complete(
                source.tree,
                destination.tree,
                dest_guard,
                src_count,
                src_size,
                Completion {
                    schema_cookie,
                    reset_schema: reset_destination_schema,
                    keep_read: keep_destination_read,
                },
            )?;
            Ok(BackupStep::Done)
        })();
        let result = if own_read {
            finish_with(
                result,
                commit_phase_two(source.tree, &source_guard, false, keep_source_read),
            )
        } else {
            result
        };
        self.record_step(result)
    }

    pub fn finish(
        self,
        source: BackupEndpoint<'_>,
        destination: Option<BackupEndpoint<'_>>,
    ) -> DbResult<()> {
        self.finish_with_read_retention(source, destination, false)
    }

    /// Finish under paired connection admission, using the destination's
    /// current active-reader decision (which may have changed since step).
    pub fn finish_with_read_retention(
        mut self,
        source: BackupEndpoint<'_>,
        destination: Option<BackupEndpoint<'_>>,
        keep_destination_read: bool,
    ) -> DbResult<()> {
        self.check_source(&source)?;
        let destination_locked = self
            .progress
            .lock()
            .expect("backup progress")
            .destination
            .is_some();
        let destination = if destination_locked {
            let dest = destination.ok_or_else(|| misuse("missing locked backup destination"))?;
            self.check_destination(&dest)?;
            Some(dest)
        } else {
            None
        };
        let (_source_guard, dest_guard) = if let Some(dest) = &destination {
            enter_endpoints(&source, dest)?
        } else {
            (source.tree.enter(source.locks)?, None)
        };
        if let Some((dest, guard)) = destination.as_ref().zip(dest_guard.as_ref()) {
            if let Err(error) = with_page_diagnostics(|| self.apply_updates(dest, guard)) {
                log_error(&error);
            }
        }
        source.tree.state.backups -= 1;
        if let Some(subscriptions) = self.subscriptions.take() {
            let entry = Arc::downgrade(&self.progress);
            subscriptions
                .lock()
                .expect("backup subscriptions")
                .retain(|item| !item.ptr_eq(&entry));
        }

        let result = self
            .progress
            .lock()
            .expect("backup progress")
            .last
            .clone()
            .map(|_| ());
        if let Some((dest, guard)) = destination.zip(dest_guard.as_ref()) {
            if let Err(error) = rollback(
                dest.tree,
                guard,
                ResultCode::OK,
                false,
                keep_destination_read,
            ) {
                log_error(&error);
            }
        }
        result
    }
}

fn same_cache_conflict(
    source: &Btree,
    destination: ConnectionId,
    options: BeginOptions<'_>,
) -> DbResult<BackupStep> {
    let blocker = {
        let mut shared = source.shared.state.lock()?;
        if options.reset_database && !shared.pager.is_readonly() {
            shared.flags &= !BTS_READ_ONLY;
        }
        if shared.flags & BTS_READ_ONLY != 0 {
            return Err(DbError::new(ResultCode::READONLY, "B-tree is read-only"));
        }
        // The source has a read transaction. Use the same newest-first lock
        // order as an exclusive transaction, without entering as destination.
        shared
            .locks
            .iter()
            .rev()
            .find(|lock| lock.connection != destination)
            .map(|lock| lock.connection)
            .ok_or_else(|| misuse("backup source is missing its shared-cache lock"))?
    };
    if let Some(notify) = options.connection_blocked {
        notify(blocker);
    }
    Err(DbError::new(
        LOCKED_SHAREDCACHE,
        "backup endpoints use the same shared cache",
    ))
}

fn source_geometry(source: &Btree) -> DbResult<(Pgno, u32, Pgno)> {
    let shared = source.shared.state.lock()?;
    if shared.page_count > SQLITE_MAX_PAGE_COUNT {
        return Err(DbError::new(
            ResultCode::CORRUPT,
            "invalid source database page count",
        ));
    }
    Ok((
        shared.page_count,
        shared.geometry.page_size().get(),
        shared.pager.lock_page(),
    ))
}

fn adapt_page_size(destination: &Btree, guard: &BtreeGuard<'_>, src_size: u32) -> DbResult<()> {
    match set_page_size(destination, guard, src_size, Some(0), false) {
        Err(error) if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) => {
            Err(error)
        }
        _ => Ok(()), // A fixed existing page size is handled by the copy.
    }
}

fn check_page_sizes(destination: &Btree, src_size: u32) -> DbResult<()> {
    let shared = destination.shared.state.lock()?;
    if shared.geometry.page_size().get() != src_size
        && (shared.pager.is_memdb() || shared.pager.journal_mode().is_wal())
    {
        return Err(DbError::new(
            ResultCode::READONLY,
            "backup page sizes differ for a WAL or memory destination",
        ));
    }
    Ok(())
}

fn read_page(source: &Btree, pgno: Pgno, out: &mut [u8]) -> DbResult<()> {
    let mut shared = source.shared.state.lock()?;
    let pager = &mut *shared.pager;
    let page = pager.get(pgno, PAGER_GET_READONLY)?;
    let result = pager.with_page_data(&page, &mut |data| out.copy_from_slice(data));
    pager.unref(Some(page));
    result
}

fn edit_page(
    pager: &mut dyn Pager,
    pgno: Pgno,
    edit: impl FnOnce(&mut [u8], &mut [u8]),
) -> DbResult<()> {
    let pin = pager.get(pgno, 0)?;
    let result = pager.write(&pin).map(|()| pin.with_bytes_mut(edit));
    pager.unref(Some(pin));
    result
}

fn copy_page(
    destination: &mut BtSharedState,
    pgno: Pgno,
    bytes: &[u8],
    src_size: u32,
    source_page_count: Option<Pgno>,
) -> DbResult<()> {
    if bytes.len() != src_size as usize || pgno == 0 {
        return Err(DbError::new(
            ResultCode::CORRUPT,
            "invalid source backup page",
        ));
    }
    let dest_size = destination.geometry.page_size().get();
    let pager = &mut *destination.pager;
    let end = u64::from(pgno) * u64::from(src_size);
    let width = src_size.min(dest_size) as usize;
    let lock_page = pager.lock_page();
    for offset in (end - u64::from(src_size)..end).step_by(dest_size as usize) {
        let dest_pg = Pgno::try_from(offset / u64::from(dest_size) + 1)
            .map_err(|_| DbError::new(ResultCode::FULL, "backup exceeds destination page limit"))?;
        if dest_pg == lock_page {
            continue;
        }
        let start = (offset % u64::from(dest_size)) as usize;
        let from = (offset % u64::from(src_size)) as usize;
        edit_page(pager, dest_pg, |data, extra| {
            data[start..start + width].copy_from_slice(&bytes[from..from + width]);
            extra[0] = 0;
            if offset == 0 {
                if let Some(count) = source_page_count {
                    data[28..32].copy_from_slice(&count.to_be_bytes());
                }
            }
        })?;
        if dest_pg == 1 {
            if let Some(page) = &mut destination.page_one {
                page.initialized = false;
            }
        }
    }
    Ok(())
}

fn page_buffer(size: u32) -> DbResult<Vec<u8>> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size as usize)?;
    bytes.resize(size as usize, 0);
    Ok(bytes)
}

fn copy_pages(
    source: &Btree,
    destination: &Btree,
    count: Pgno,
    src_size: u32,
    src_lock: Pgno,
    next: &mut Pgno,
    pages: i32,
) -> DbResult<()> {
    if pages == 0 || *next > count {
        return Ok(());
    }
    let mut buffer = page_buffer(src_size)?;
    let limit = if pages < 0 {
        count
    } else {
        count.min(next.saturating_add(pages as u32 - 1))
    };
    while *next <= limit {
        let pgno = *next;
        *next += 1;
        if pgno != src_lock {
            read_page(source, pgno, &mut buffer)?;
            let mut shared = destination.shared.state.lock()?;
            copy_page(&mut shared, pgno, &buffer, src_size, Some(count))?;
        }
    }
    Ok(())
}

fn db_file(pager: &dyn Pager) -> DbResult<std::sync::MutexGuard<'_, OsFile>> {
    let file = pager
        .file()
        .ok_or_else(|| misuse("backup destination has no database file"))?;
    lock_database_file(file)
}

struct Completion<'a> {
    schema_cookie: u32,
    reset_schema: Option<&'a mut ResetSchema<'a>>,
    keep_read: bool,
}

fn complete(
    source: &Btree,
    destination: &mut Btree,
    guard: &BtreeGuard<'_>,
    mut pages: Pgno,
    src_size: u32,
    completion: Completion<'_>,
) -> DbResult<()> {
    let (dest_size, wal) = {
        let shared = destination.shared.state.lock()?;
        (
            shared.geometry.page_size().get(),
            shared.pager.journal_mode() == JournalMode::Wal,
        )
    };
    if pages == 0 {
        new_database(destination, guard)?;
        pages = 1;
    }
    update_meta(
        destination,
        guard,
        BTREE_SCHEMA_VERSION,
        completion.schema_cookie.wrapping_add(1),
    )?;
    if let Some(reset) = completion.reset_schema {
        reset(destination, guard);
    }
    if wal {
        set_version(destination, guard, 2, |tree, request| {
            begin_transaction(tree, guard, request, None, BeginOptions::default())
        })?;
    }

    let final_size = u64::from(src_size) * u64::from(pages);
    let dest_pages = Pgno::try_from(final_size.div_ceil(u64::from(dest_size)))
        .map_err(|_| DbError::new(ResultCode::FULL, "backup image exceeds page limit"))?;
    if src_size >= dest_size {
        destination.shared.state.with_checked_out(|shared| {
            shared.pager.truncate_image(dest_pages);
            shared.pager.commit_phase_one(None, false)
        })?;
    } else {
        let mut shared = destination.shared.state.lock()?;
        let lock_page = shared.pager.lock_page();
        let first = dest_pages - Pgno::from(dest_pages == lock_page);
        for pgno in first..=shared.pager.page_count() {
            if pgno != lock_page {
                // Journal the entire tail before the byte-granular truncation.
                edit_page(&mut *shared.pager, pgno, |_, _| {})?;
            }
        }
        drop(shared);
        destination
            .shared
            .state
            .with_checked_out(|shared| shared.pager.commit_phase_one(None, true))?;
        let pending = u64::from(SQLITE3_PENDING_BYTE.load(Relaxed));
        let end = final_size.min(pending + u64::from(dest_size));
        let start = pending + u64::from(src_size);
        if start < end {
            let mut buffer = page_buffer(src_size)?;
            for offset in (start..end).step_by(src_size as usize) {
                let pgno = (offset / u64::from(src_size) + 1) as Pgno;
                read_page(source, pgno, &mut buffer)?;
                let shared = destination.shared.state.lock()?;
                db_file(shared.pager.as_ref())?.write(offset, &buffer)?;
            }
        }
        let mut shared = destination.shared.state.lock()?;
        {
            let mut file = db_file(shared.pager.as_ref())?;
            if file.file_size()? > final_size {
                file.truncate(final_size)?;
            }
        }
        shared.pager.sync(None)?;
    }
    commit_phase_two(destination, guard, false, completion.keep_read)?;
    if destination.state.transaction == TransactionState::Read {
        let mut shared = destination.shared.state.lock()?;
        shared.page_count = shared.pager.page_count();
    }
    Ok(())
}

/// Replace the destination inside an existing write transaction (VACUUM).
/// The source transaction is borrowed and is not closed by the copy.
pub fn copy_file(
    destination: &mut Btree,
    dest_guard: &BtreeGuard<'_>,
    source: &Btree,
    source_guard: &BtreeGuard<'_>,
) -> DbResult<()> {
    if destination.id() == source.id()
        || source.read_view(source_guard)?.transaction == TransactionState::None
        || destination.read_view(dest_guard)?.transaction != TransactionState::Write
    {
        return Err(misuse(
            "file copy requires distinct, active B-tree transactions",
        ));
    }
    with_page_diagnostics(|| {
        let (count, size, lock_page) = source_geometry(source)?;
        {
            let shared = destination.shared.state.lock()?;
            if shared.pager.file().is_some() {
                let mut length = i64::from(count) * i64::from(size);
                match db_file(shared.pager.as_ref())?.file_control(FileControl::Custom {
                    opcode: FCNTL_OVERWRITE,
                    argument: &mut length,
                }) {
                    Err(error) if error.code == ResultCode::NOTFOUND => {}
                    result => result?,
                }
            }
        }
        let result = (|| {
            adapt_page_size(destination, dest_guard, size)?;
            let mut cookie = 0;
            begin_transaction(
                destination,
                dest_guard,
                TransactionRequest::Exclusive,
                Some(&mut cookie),
                BeginOptions::default(),
            )?;
            check_page_sizes(destination, size)?;
            let mut next = 1;
            copy_pages(source, destination, count, size, lock_page, &mut next, -1)?;
            complete(
                source,
                destination,
                dest_guard,
                count,
                size,
                Completion {
                    schema_cookie: cookie,
                    reset_schema: None,
                    keep_read: false,
                },
            )
        })();
        let result = result.map_err(|mut error| {
            if error.code == ResultCode::IOERR_NOMEM {
                error.code = ResultCode::NOMEM;
            }
            error
        });
        if result.is_ok() {
            destination.shared.state.lock()?.flags &= !BTS_PAGESIZE_FIXED;
            result
        } else {
            let result = finish_with(
                result,
                rollback(destination, dest_guard, ResultCode::OK, false, false),
            );
            finish_with(result, clear_cache(destination, dest_guard))
        }
    })
}

impl BtreeBackup for BtreeLocks {
    fn copy_file(&mut self, destination: &mut Btree, source: &mut Btree) -> DbResult<()> {
        let guard = self.enter_all();
        copy_file(destination, &guard, source, &guard)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btree::mutation::create_table;
    use crate::btree::transaction::{commit, open, CommitOptions};
    use crate::btree::{BTREE_INTKEY, BTREE_USER_VERSION};
    use crate::memdb::{serialize, MemVfs, SerializeMode};
    use core::global::SQLITE3_CONFIG;
    use core::sqliteint::FileName;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use std::process::Command;
    use std::sync::atomic::AtomicBool;
    use std::time::Duration;
    use vfs::os::{Access, FullPath, LockLevel, OpenFlags, SyncFlags, Vfs, VfsFile, IOERR_DELETE};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    const SHARED_CACHE: OpenFlags = OpenFlags::from_bits(0x0002_0000);

    fn isolated(case: &str) -> bool {
        const WORKER: &str = "SQLITE_BACKUP_TEST";
        let test = format!("backup::tests::{case}");
        if std::env::var_os(WORKER).as_deref() == Some(test.as_ref()) {
            return true;
        }
        let child = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(WORKER, &test)
            .output()
            .unwrap();
        let out = String::from_utf8_lossy(&child.stdout);
        assert!(child.status.success() && out.contains("1 passed"), "{out}");
        false
    }

    fn flags() -> OpenFlags {
        OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB
    }

    fn name(bytes: &[u8]) -> FileName {
        FileName {
            path: bytes.into(),
            parameters: Vec::new(),
        }
    }

    fn database() -> (BtreeLocks, Btree) {
        let mut locks = BtreeLocks::default();
        let vfs = Arc::new(MemVfs::new(Arc::new(UnixVfs::default())));
        let tree = open(&mut locks, vfs, Some(&name(b"private")), 0, flags()).unwrap();
        (locks, tree)
    }

    fn seed(tree: &mut Btree, locks: &BtreeLocks, tables: usize, user_version: u32) {
        let guard = tree.enter(locks).unwrap();
        begin_transaction(
            tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        for _ in 0..tables {
            create_table(tree, &guard, BTREE_INTKEY).unwrap();
        }
        update_meta(tree, &guard, BTREE_USER_VERSION, user_version).unwrap();
        commit(tree, &guard, CommitOptions::default()).unwrap();
    }

    fn endpoint<'a>(tree: &'a mut Btree, locks: &'a BtreeLocks) -> BackupEndpoint<'a> {
        BackupEndpoint { tree, locks }
    }

    fn image(tree: &mut Btree, locks: &BtreeLocks) -> Vec<u8> {
        let guard = tree.enter(locks).unwrap();
        serialize(tree, &guard, SerializeMode::Copy, &mut 0, None)
            .unwrap()
            .unwrap()
            .as_ref()
            .to_vec()
    }

    fn disk_vfs() -> UnixVfs {
        UnixVfs::new(b"backup-disk", LockingStyle::None)
    }

    fn disk_path(case: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("storage-backup-{case}-{}.db", std::process::id()))
    }

    #[test]
    fn zero_step_busy_retry_and_source_updates_preserve_progress() {
        if !isolated("zero_step_busy_retry_and_source_updates_preserve_progress") {
            return;
        }
        let (sl, mut source) = database();
        let (dl, mut dest) = database();
        seed(&mut source, &sl, 2, 17);
        seed(&mut dest, &dl, 0, 4);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        let guard = source.enter(&sl).unwrap();
        begin_transaction(
            &mut source,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        let error = backup
            .step(
                endpoint(&mut source, &sl),
                Ok(endpoint(&mut dest, &dl)),
                0,
                BackupOptions::default(),
            )
            .unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        assert_eq!((backup.pagecount(), backup.remaining()), (0, 0));
        rollback(&mut source, &guard, ResultCode::OK, false, false).unwrap();
        drop(guard);
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    0,
                    BackupOptions::default()
                )
                .unwrap(),
            BackupStep::More
        );
        assert_eq!((backup.pagecount(), backup.remaining()), (3, 3));
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    1,
                    BackupOptions::default()
                )
                .unwrap(),
            BackupStep::More
        );
        assert_eq!(backup.remaining(), 2);
        seed(&mut source, &sl, 0, 27);
        assert_eq!(backup.remaining(), 2);

        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    -1,
                    BackupOptions::default()
                )
                .unwrap(),
            BackupStep::Done
        );
        assert_eq!((backup.pagecount(), backup.remaining()), (3, 0));
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    1,
                    BackupOptions::default()
                )
                .unwrap(),
            BackupStep::Done
        );
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        assert!(!crate::btree::mutation::is_in_backup(&source));
        let bytes = image(&mut dest, &dl);
        assert_eq!(bytes[40..44], 1_u32.to_be_bytes());
        assert_eq!(bytes[60..64], 27_u32.to_be_bytes());
    }

    #[test]
    fn restart_rewinds_but_finish_rolls_back_an_incomplete_destination() {
        if !isolated("restart_rewinds_but_finish_rolls_back_an_incomplete_destination") {
            return;
        }
        let (sl, mut source) = database();
        let (dl, mut dest) = database();
        seed(&mut source, &sl, 3, 31);
        seed(&mut dest, &dl, 1, 81);
        let previous = image(&mut dest, &dl);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    2,
                    BackupOptions::default()
                )
                .unwrap(),
            BackupStep::More
        );
        assert_eq!(backup.remaining(), 2);
        seed(&mut source, &sl, 0, 32);
        {
            let progress = backup.progress.lock().unwrap();
            let pending = &progress.destination.as_ref().unwrap().updates;
            assert_eq!(pending.pages.len(), 1);
        }
        {
            let _guard = source.enter(&sl).unwrap();
            let mut shared = source.shared.state.lock().unwrap();
            for observer in shared.pager.backups() {
                observer.restart();
            }
        }
        {
            let progress = backup.progress.lock().unwrap();
            let pending = &progress.destination.as_ref().unwrap().updates;
            assert!(pending.pages.is_empty() && pending.positions.is_empty());
        }
        assert_eq!(backup.remaining(), 2);
        backup
            .step(
                endpoint(&mut source, &sl),
                Ok(endpoint(&mut dest, &dl)),
                1,
                BackupOptions::default(),
            )
            .unwrap();
        assert_eq!(backup.remaining(), 3);
        assert_eq!(
            crate::btree::mutation::get_meta(&dest, &dest.enter(&dl).unwrap(), BTREE_USER_VERSION)
                .unwrap(),
            32
        );
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        assert_eq!(dest.state.transaction, TransactionState::None);
        assert_eq!(image(&mut dest, &dl), previous);
    }

    #[test]
    fn fixed_memory_page_size_mismatch_is_sticky_and_rolls_back() {
        if !isolated("fixed_memory_page_size_mismatch_is_sticky_and_rolls_back") {
            return;
        }
        let (sl, mut source) = database();
        let (dl, mut dest) = database();
        set_page_size(&source, &source.enter(&sl).unwrap(), 512, None, false).unwrap();
        seed(&mut source, &sl, 1, 0);
        seed(&mut dest, &dl, 0, 92);
        let before = image(&mut dest, &dl);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        for _ in 0..2 {
            assert_eq!(
                backup
                    .step(
                        endpoint(&mut source, &sl),
                        Ok(endpoint(&mut dest, &dl)),
                        -1,
                        BackupOptions::default()
                    )
                    .unwrap_err()
                    .code,
                ResultCode::READONLY
            );
        }
        assert_eq!(
            backup
                .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
                .unwrap_err()
                .code,
            ResultCode::READONLY
        );
        assert_eq!(image(&mut dest, &dl), before);
    }

    #[test]
    fn empty_source_replaces_destination_and_resets_its_schema() {
        if !isolated("empty_source_replaces_destination_and_resets_its_schema") {
            return;
        }
        let (sl, mut source) = database();
        let (dl, mut dest) = database();
        seed(&mut dest, &dl, 2, 45);
        let guard = dest.enter(&dl).unwrap();
        begin_transaction(
            &mut dest,
            &guard,
            TransactionRequest::Read,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        assert!(matches!(
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)),
            Err(error) if error.code == ResultCode::ERROR
        ));
        commit(&mut dest, &guard, CommitOptions::default()).unwrap();
        let mut reset = false;
        let mut reset_schema = |tree: &Btree, guard: &BtreeGuard<'_>| {
            assert_eq!(
                crate::btree::mutation::get_meta(tree, guard, BTREE_SCHEMA_VERSION).unwrap(),
                1
            );
            reset = true;
        };
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    0,
                    BackupOptions {
                        reset_destination_schema: Some(&mut reset_schema),
                        ..Default::default()
                    },
                )
                .unwrap(),
            BackupStep::Done
        );
        assert!(reset);
        assert_eq!((backup.pagecount(), backup.remaining()), (0, 0));
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        let bytes = image(&mut dest, &dl);
        assert_eq!(bytes.len(), 4096);
        assert_eq!(bytes[28..32], 1_u32.to_be_bytes());
        assert_eq!(bytes[60..64], 0_u32.to_be_bytes());
    }

    #[test]
    fn copy_file_rechunks_and_truncates_disk_image() {
        if !isolated("copy_file_rechunks_and_truncates_disk_image") {
            return;
        }
        SQLITE3_PENDING_BYTE.store(4096, Relaxed);
        let path = std::env::temp_dir().join(format!("storage-backup-{}.db", std::process::id()));
        let filename = name(path.as_os_str().as_bytes());
        let mut locks = BtreeLocks::default();
        let unix: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"backup-disk", LockingStyle::None));
        let mem: Arc<dyn Vfs> = Arc::new(MemVfs::new(Arc::clone(&unix)));
        let mut source = open(&mut locks, mem, Some(&name(b"source")), 0, flags()).unwrap();
        let mut dest = open(&mut locks, unix, Some(&filename), 0, flags()).unwrap();
        set_page_size(&source, &source.enter(&locks).unwrap(), 512, None, false).unwrap();
        set_page_size(&dest, &dest.enter(&locks).unwrap(), 4096, None, false).unwrap();
        seed(&mut source, &locks, 10, 52);
        seed(&mut dest, &locks, 2, 91);
        let guard = locks.enter_all();
        begin_transaction(
            &mut source,
            &guard,
            TransactionRequest::Read,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        begin_transaction(
            &mut dest,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        copy_file(&mut dest, &guard, &source, &guard).unwrap();
        assert_eq!(source.state.transaction, TransactionState::Read);
        assert_eq!(dest.state.transaction, TransactionState::None);
        let bytes = fs::read(&path).unwrap();
        fs::remove_file(path).unwrap();
        assert_eq!(bytes.len(), 12 * 512);
        assert_eq!(bytes[16..18], [2, 0]);
        assert_eq!(bytes[28..32], 12_u32.to_be_bytes());
        assert_eq!(bytes[60..64], 52_u32.to_be_bytes());
        assert_eq!(bytes[9 * 512], 0x0d);
    }

    #[test]
    fn shared_cache_backup_checks_readonly_before_notifying_the_blocker() {
        if !isolated("shared_cache_backup_checks_readonly_before_notifying_the_blocker") {
            return;
        }
        let path = disk_path("same-cache");
        let file = name(path.as_os_str().as_bytes());
        let vfs: Arc<dyn Vfs> = Arc::new(disk_vfs());
        {
            let mut locks = BtreeLocks::default();
            let mut tree = open(&mut locks, Arc::clone(&vfs), Some(&file), 0, flags()).unwrap();
            seed(&mut tree, &locks, 1, 17);
        }
        for read_only in [true, false] {
            let mode = if read_only {
                OpenFlags::READ_ONLY | OpenFlags::MAIN_DB
            } else {
                flags()
            } | SHARED_CACHE;
            let connect = || {
                let mut locks = BtreeLocks::default();
                let tree = open(&mut locks, Arc::clone(&vfs), Some(&file), 0, mode).unwrap();
                (locks, tree)
            };
            let (sl, mut source) = connect();
            let (dl, mut dest) = connect();
            let (rl, mut reader) = connect();
            assert_eq!(source.id(), dest.id());
            assert_eq!(source.id(), reader.id());
            for (tree, locks) in [(&mut source, &sl), (&mut reader, &rl)] {
                let guard = tree.enter(locks).unwrap();
                begin_transaction(
                    tree,
                    &guard,
                    TransactionRequest::Read,
                    None,
                    Default::default(),
                )
                .unwrap();
            }
            let mut backup =
                Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
            let cache = Arc::clone(&source.shared);
            let mut blocked_by = Vec::new();
            let error = backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    1,
                    BackupOptions {
                        destination: BeginOptions {
                            connection_blocked: Some(&mut |id| {
                                assert!(cache.state.try_lock().is_ok());
                                blocked_by.push(id);
                            }),
                            ..Default::default()
                        },
                        ..Default::default()
                    },
                )
                .unwrap_err();
            if read_only {
                assert_eq!(error.code, ResultCode::READONLY);
                assert!(blocked_by.is_empty());
            } else {
                assert_eq!(error.code, LOCKED_SHAREDCACHE);
                assert_eq!(blocked_by, [rl.connection_id()]);
            }
            assert_eq!(
                backup
                    .finish(endpoint(&mut source, &sl), None)
                    .unwrap_err()
                    .code,
                error.code
            );
            for (tree, locks) in [(&mut source, &sl), (&mut reader, &rl)] {
                let guard = tree.enter(locks).unwrap();
                commit_phase_two(tree, &guard, false, false).unwrap();
            }
        }
        fs::remove_file(path).unwrap();
    }

    #[test]
    fn empty_small_page_source_truncates_disk_to_its_own_page_size() {
        if !isolated("empty_small_page_source_truncates_disk_to_its_own_page_size") {
            return;
        }
        let path = disk_path("empty-small-source");
        let (sl, mut source) = database();
        let mut dl = BtreeLocks::default();
        let mut dest = open(
            &mut dl,
            Arc::new(disk_vfs()),
            Some(&name(path.as_os_str().as_bytes())),
            0,
            flags(),
        )
        .unwrap();
        set_page_size(&source, &source.enter(&sl).unwrap(), 512, None, false).unwrap();
        set_page_size(&dest, &dest.enter(&dl).unwrap(), 4096, None, false).unwrap();
        seed(&mut dest, &dl, 2, 45);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    -1,
                    Default::default()
                )
                .unwrap(),
            BackupStep::Done
        );
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        let bytes = fs::read(&path).unwrap();
        fs::remove_file(path).unwrap();
        assert_eq!(bytes.len(), 512);
        assert_eq!(&bytes[..16], b"SQLite format 3\0");
        assert_eq!(&bytes[16..18], &[0x10, 0]);
        assert_eq!(bytes[28..32], 1_u32.to_be_bytes());
        assert_eq!(bytes[40..44], 1_u32.to_be_bytes());
    }

    #[test]
    fn backup_commit_and_finish_observe_connection_read_retention() {
        if !isolated("backup_commit_and_finish_observe_connection_read_retention") {
            return;
        }
        let (sl, mut source) = database();
        let (dl, mut dest) = database();
        seed(&mut source, &sl, 1, 17);
        seed(&mut dest, &dl, 3, 91);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    -1,
                    BackupOptions {
                        keep_source_read: true,
                        keep_destination_read: true,
                        ..Default::default()
                    },
                )
                .unwrap(),
            BackupStep::Done
        );
        assert_eq!(source.state.transaction, TransactionState::Read);
        assert_eq!(
            dest.read_view(&dest.enter(&dl).unwrap()).unwrap(),
            crate::btree::BtreeReadView {
                transaction: TransactionState::Read,
                page_count: 2
            },
        );
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        assert_eq!(dest.state.transaction, TransactionState::None);

        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    1,
                    Default::default()
                )
                .unwrap(),
            BackupStep::More
        );
        backup
            .finish_with_read_retention(
                endpoint(&mut source, &sl),
                Some(endpoint(&mut dest, &dl)),
                true,
            )
            .unwrap();
        assert_eq!(dest.state.transaction, TransactionState::Read);
        for (tree, locks) in [(&mut source, &sl), (&mut dest, &dl)] {
            let guard = tree.enter(locks).unwrap();
            commit_phase_two(tree, &guard, false, false).unwrap();
        }
    }

    #[test]
    fn shared_cache_writer_updates_only_under_paired_backup_admission() {
        if !isolated("shared_cache_writer_updates_only_under_paired_backup_admission") {
            return;
        }
        let (dl, mut dest) = database();
        let path = disk_path("shared-source");
        let file = name(path.as_os_str().as_bytes());
        let vfs: Arc<dyn Vfs> = Arc::new(disk_vfs());
        let mut sl = BtreeLocks::default();
        let mut wl = BtreeLocks::default();
        let mut source = open(
            &mut sl,
            Arc::clone(&vfs),
            Some(&file),
            0,
            flags() | SHARED_CACHE,
        )
        .unwrap();
        let mut writer = open(&mut wl, vfs, Some(&file), 0, flags() | SHARED_CACHE).unwrap();
        assert_eq!(writer.id(), source.id());
        assert!(dest.id() < source.id());
        seed(&mut source, &sl, 2, 17);
        seed(&mut dest, &dl, 0, 4);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        let step = |backup: &mut Backup, source: &mut Btree, dest: &mut Btree, count| {
            backup
                .step(
                    endpoint(source, &sl),
                    Ok(endpoint(dest, &dl)),
                    count,
                    Default::default(),
                )
                .unwrap()
        };
        assert_eq!(
            step(&mut backup, &mut source, &mut dest, 1),
            BackupStep::More
        );
        let version = |tree: &Btree| {
            crate::btree::mutation::get_meta(tree, &tree.enter(&dl).unwrap(), BTREE_USER_VERSION)
                .unwrap()
        };
        assert_eq!(version(&dest), 17);
        let latest_version = 154_u32;
        for version in 27..=latest_version {
            seed(&mut writer, &wl, 0, version);
            let progress = backup.progress.lock().unwrap();
            let pending = &progress.destination.as_ref().unwrap().updates;
            assert_eq!(pending.pages.len(), 1);
        }
        assert_eq!(version(&dest), 17);
        assert_eq!(
            step(&mut backup, &mut source, &mut dest, 0),
            BackupStep::More
        );
        assert_eq!(backup.remaining(), 2);
        assert_eq!(version(&dest), latest_version);
        assert_eq!(
            step(&mut backup, &mut source, &mut dest, -1),
            BackupStep::Done
        );
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        assert_eq!(image(&mut dest, &dl)[60..64], latest_version.to_be_bytes());
        fs::remove_file(path).unwrap();
    }

    #[test]
    fn step_normalizes_oom_from_reloading_a_previously_copied_page() {
        if !isolated("step_normalizes_oom_from_reloading_a_previously_copied_page") {
            return;
        }
        let path = disk_path("update-oom");
        let (sl, mut source) = database();
        let mut dl = BtreeLocks::default();
        let fault = Arc::new(AtomicBool::new(false));
        let mut vfs = FaultVfs::new(false);
        vfs.fail_page_read = Some(fault.clone());
        let mut dest = open(
            &mut dl,
            Arc::new(vfs),
            Some(&name(path.as_os_str().as_bytes())),
            0,
            flags(),
        )
        .unwrap();
        seed(&mut source, &sl, 2, 17);
        let bytes = image(&mut source, &sl);
        let mut backup = Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    2,
                    Default::default(),
                )
                .unwrap(),
            BackupStep::More
        );
        {
            let _guard = dest.enter(&dl).unwrap();
            let mut shared = dest.shared.state.lock().unwrap();
            shared.pager.flush().unwrap();
            shared.pager.shrink();
            assert!(shared.pager.lookup(2).is_none());
        }
        {
            let _guard = source.enter(&sl).unwrap();
            let mut shared = source.shared.state.lock().unwrap();
            let size = shared.geometry.page_size().get() as usize;
            shared.pager.backups()[0]
                .update(2, &bytes[size..2 * size])
                .unwrap();
        }
        fault.store(true, Relaxed);
        for _ in 0..2 {
            let error = backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    0,
                    Default::default(),
                )
                .unwrap_err();
            assert_eq!(error.code, ResultCode::NOMEM);
            assert_eq!(error.message_bytes(), b"injected backup page read failure");
        }
        assert!(!fault.load(Relaxed));
        assert_eq!(
            backup
                .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        fs::remove_file(path).unwrap();
    }

    struct FaultVfs {
        unix: UnixVfs,
        fail_overwrite: bool,
        fail_journal_delete: AtomicBool,
        fail_page_read: Option<Arc<AtomicBool>>,
    }

    impl FaultVfs {
        fn new(fail_overwrite: bool) -> Self {
            Self {
                unix: disk_vfs(),
                fail_overwrite,
                fail_journal_delete: AtomicBool::new(false),
                fail_page_read: None,
            }
        }
    }

    impl Vfs for FaultVfs {
        fn name(&self) -> &[u8] {
            self.unix.name()
        }

        fn max_pathname(&self) -> usize {
            self.unix.max_pathname()
        }

        fn open(
            &self,
            path: Option<&FileName>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            let (file, actual) = self.unix.open(path, flags)?;
            if flags.contains(OpenFlags::MAIN_DB)
                && (self.fail_overwrite || self.fail_page_read.is_some())
            {
                Ok((
                    Box::new(FaultFile {
                        inner: file,
                        fail_overwrite: self.fail_overwrite,
                        fail_page_read: self.fail_page_read.clone(),
                    }),
                    actual,
                ))
            } else {
                Ok((file, actual))
            }
        }

        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            self.unix.access(path, mode)
        }

        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            self.unix.full_pathname(path, capacity)
        }

        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.unix.randomness(output)
        }

        fn sleep(&self, duration: Duration) -> Duration {
            self.unix.sleep(duration)
        }

        fn current_time(&self) -> DbResult<f64> {
            self.unix.current_time()
        }

        fn delete(&self, path: &Path, sync_directory: bool) -> DbResult<()> {
            if path.as_os_str().as_bytes().ends_with(b"-journal")
                && self.fail_journal_delete.load(Relaxed)
            {
                return Err(DbError::new(
                    IOERR_DELETE,
                    "injected backup journal delete error",
                ));
            }
            self.unix.delete(path, sync_directory)
        }
    }

    struct FaultFile {
        inner: Box<dyn VfsFile>,
        fail_overwrite: bool,
        fail_page_read: Option<Arc<AtomicBool>>,
    }

    impl VfsFile for FaultFile {
        fn close(self: Box<Self>) -> DbResult<()> {
            self.inner.close()
        }

        fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
            if offset != 0
                && self
                    .fail_page_read
                    .as_ref()
                    .is_some_and(|fault| fault.swap(false, Relaxed))
            {
                return Err(DbError::new(
                    ResultCode::IOERR_NOMEM,
                    "injected backup page read failure",
                ));
            }
            self.inner.read(offset, output)
        }

        fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
            self.inner.write(offset, input)
        }

        fn truncate(&mut self, size: u64) -> DbResult<()> {
            self.inner.truncate(size)
        }

        fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
            self.inner.sync(flags)
        }

        fn file_size(&mut self) -> DbResult<u64> {
            self.inner.file_size()
        }

        fn lock(&mut self, level: LockLevel) -> DbResult<()> {
            self.inner.lock(level)
        }

        fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
            self.inner.unlock(level)
        }

        fn check_reserved_lock(&mut self) -> DbResult<bool> {
            self.inner.check_reserved_lock()
        }

        fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
            if self.fail_overwrite {
                if let FileControl::Custom {
                    opcode: FCNTL_OVERWRITE,
                    argument,
                } = control
                {
                    assert_eq!(argument.downcast_ref::<i64>(), Some(&8192));
                    return Err(DbError::new(
                        ResultCode::IOERR_NOMEM,
                        "injected overwrite error",
                    ));
                }
            }
            self.inner.file_control(control)
        }
    }

    #[test]
    fn overwrite_preflight_preserves_extended_error_and_caller_write() {
        if !isolated("overwrite_preflight_preserves_extended_error_and_caller_write") {
            return;
        }
        let path = disk_path("overwrite");
        let (sl, mut source) = database();
        let mut dl = BtreeLocks::default();
        let mut dest = open(
            &mut dl,
            Arc::new(FaultVfs::new(true)),
            Some(&name(path.as_os_str().as_bytes())),
            0,
            flags(),
        )
        .unwrap();
        seed(&mut source, &sl, 1, 17);
        seed(&mut dest, &dl, 0, 4);
        let sg = source.enter(&sl).unwrap();
        begin_transaction(
            &mut source,
            &sg,
            TransactionRequest::Read,
            None,
            Default::default(),
        )
        .unwrap();
        let dg = dest.enter(&dl).unwrap();
        begin_transaction(
            &mut dest,
            &dg,
            TransactionRequest::Write,
            None,
            Default::default(),
        )
        .unwrap();
        update_meta(&dest, &dg, BTREE_USER_VERSION, 92).unwrap();
        let error = copy_file(&mut dest, &dg, &source, &sg).unwrap_err();
        assert_eq!(error.code, ResultCode::IOERR_NOMEM);
        assert_eq!(dest.state.transaction, TransactionState::Write);
        assert_eq!(source.state.transaction, TransactionState::Read);
        commit(&mut dest, &dg, Default::default()).unwrap();
        commit_phase_two(&mut source, &sg, false, false).unwrap();
        let bytes = fs::read(&path).unwrap();
        assert_eq!(bytes[60..64], 92_u32.to_be_bytes());
        fs::remove_file(path).unwrap();
    }

    #[test]
    fn finish_logs_rollback_io_error_without_replacing_a_successful_step() {
        if !isolated("finish_logs_rollback_io_error_without_replacing_a_successful_step") {
            return;
        }
        let path = disk_path("rollback-failure");
        let (sl, mut source) = database();
        let mut dl = BtreeLocks::default();
        let vfs = Arc::new(FaultVfs::new(false));
        let mut dest = open(
            &mut dl,
            vfs.clone(),
            Some(&name(path.as_os_str().as_bytes())),
            0,
            flags(),
        )
        .unwrap();
        seed(&mut source, &sl, 1, 17);
        seed(&mut dest, &dl, 0, 4);
        let mut backup =
            Backup::init(endpoint(&mut source, &sl), endpoint(&mut dest, &dl)).unwrap();
        assert_eq!(
            backup
                .step(
                    endpoint(&mut source, &sl),
                    Ok(endpoint(&mut dest, &dl)),
                    1,
                    Default::default()
                )
                .unwrap(),
            BackupStep::More
        );
        let reported = Arc::new(AtomicBool::new(false));
        let seen = Arc::clone(&reported);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, message| {
            if code == IOERR_DELETE && message == b"injected backup journal delete error" {
                seen.store(true, Relaxed);
            }
        }));
        vfs.fail_journal_delete.store(true, Relaxed);
        backup
            .finish(endpoint(&mut source, &sl), Some(endpoint(&mut dest, &dl)))
            .unwrap();
        assert!(reported.load(Relaxed));
        assert_eq!(dest.state.transaction, TransactionState::None);
        SQLITE3_CONFIG.write().unwrap().log = None;
        fs::remove_file(path.with_extension("db-journal")).unwrap();
        fs::remove_file(path).unwrap();
    }
}
