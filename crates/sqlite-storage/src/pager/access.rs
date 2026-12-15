//! Pager opening, read admission, cache access and write preparation.
use super::state::{path, MAX_SECTOR_SIZE, ROLLBACK_JOURNAL_BUFFER};
pub(super) use super::state::{PagerAccess, PagerSavepoint, PagerState};
use super::state::SPILL_NO_SYNC;
use super::{
    super_journal_page, DbPage, JournalMode, LockingMode, PageReinitializer, PagerFileIdentity,
    PagerFilenames, Pgno, PAGER_GET_NOCONTENT, PAGER_GET_READONLY, PAGER_MEMORY, PAGER_OMIT_JOURNAL,
    SQLITE_DEFAULT_JOURNAL_SIZE_LIMIT,
};
use crate::bitvec::Bitvec;
use crate::memjournal::{journal_open, mem_journal_open, pager_journal_open, JournalFile};
use crate::pcache::{
    PCache, PGHDR_DIRTY, PGHDR_DONT_WRITE, PGHDR_MMAP, PGHDR_NEED_SYNC, PGHDR_WRITEABLE,
};
use crate::pcache1::PCacheGlobal;
use crate::wal::{part_01::WriteAheadLog, ExclusiveMode};
use core::fault::{begin_benign_malloc, end_benign_malloc};
use core::global::SQLITE3_CONFIG;
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    Bitvec as Bitmap, BusyHandler, DbError, DbResult, FileName, ResultCode,
    SQLITE_DEFAULT_SYNCHRONOUS,
};
use core::sqlitelimit::{
    SQLITE_DEFAULT_PAGE_SIZE, SQLITE_MAX_DEFAULT_PAGE_SIZE, SQLITE_MAX_PAGE_COUNT,
};
use std::cell::Cell;
use std::num::NonZeroU32;
use std::os::unix::ffi::OsStrExt;
use std::sync::{Arc, Mutex, MutexGuard, TryLockError};
use vfs::os::{
    os_access, os_delete, os_full_pathname, os_open_with_pager_names, Access, FileControl, LockLevel,
    OpenFlags, OsFile, PagerFileKind, SyncFlags, Vfs, IOERR_LOCK, IOERR_MMAP, IOERR_SHORT_READ, IOERR_WRITE,
};

const IOCAP_POWERSAFE_OVERWRITE: u32 = 0x1000;
const IOCAP_IMMUTABLE: u32 = 0x2000;
const FCNTL_HAS_MOVED: i32 = 20;
const FCNTL_SYNC: i32 = 21;
const OPEN_MEMORY: OpenFlags = OpenFlags::from_bits(0x80);
const READONLY_ROLLBACK: ResultCode = ResultCode(ResultCode::READONLY.0 | (3 << 8));
const READONLY_DBMOVED: ResultCode = ResultCode(ResultCode::READONLY.0 | (4 << 8));
const CANTOPEN_SYMLINK: ResultCode = ResultCode(ResultCode::CANTOPEN.0 | (6 << 8));
const VERSION_NUMBER: u32 = 3_055_000;

/// Lifecycle operations owned by the other pager ranges. These run without a
/// cache data guard, with the pager still holding the required file locks.
pub(super) trait PagerAccessOps {
    fn playback_hot_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()>;
    fn unlock(&mut self, pager: &mut PagerAccess);
    fn unlock_and_rollback(&mut self, pager: &mut PagerAccess);
    fn stress(&mut self, pager: &mut PagerAccess, page: Pgno) -> DbResult<()>;
    fn refresh_mmap_limit(&mut self, pager: &mut PagerAccess);
}

/// A hot journal is opened without CREATE and its actual access mode must
/// be checked before playback. Newly created journals may instead spill.
pub enum MainJournal {
    New(JournalFile),
    Recovered(OsFile),
}

impl MainJournal {
    pub fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
        match self {
            Self::New(file) => file.read(offset, output),
            Self::Recovered(file) => file.read(offset, output),
        }
    }

    pub fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
        match self {
            Self::New(file) => file.write(offset, input),
            Self::Recovered(file) => file.write(offset, input),
        }
    }

    pub fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
        match self {
            Self::New(file) => file.sync(flags),
            Self::Recovered(file) => file.sync(flags),
        }
    }

    pub fn file_size(&mut self) -> DbResult<u64> {
        match self {
            Self::New(file) => file.file_size(),
            Self::Recovered(file) => file.file_size(),
        }
    }

    pub fn truncate(&mut self, size: u64) -> DbResult<()> {
        match self {
            Self::New(file) => file.truncate(size),
            Self::Recovered(file) => file.truncate(size),
        }
    }
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

fn copy_name(path: &[u8], suffix: &[u8], source: &FileName) -> DbResult<FileName> {
    let len = path
        .len()
        .checked_add(suffix.len())
        .ok_or_else(|| DbError::new(ResultCode::CANTOPEN, "database filename length overflow"))?;
    let mut name = Vec::new();
    name.try_reserve_exact(len)?;
    name.extend_from_slice(path);
    name.extend_from_slice(suffix);
    let mut parameters = Vec::new();
    parameters.try_reserve_exact(source.parameters.len())?;
    for (key, value) in &source.parameters {
        parameters.push((copy_bytes(key)?, copy_bytes(value)?));
    }
    Ok(FileName {
        path: name.into_boxed_slice(),
        parameters,
    })
}

fn uri_boolean(name: &FileName, key: &[u8]) -> bool {
    let Some((_, value)) = name.parameters.iter().find(|(k, _)| k.as_ref() == key) else {
        return false;
    };
    if [b"yes".as_slice(), b"true", b"on"]
        .iter()
        .any(|word| value.eq_ignore_ascii_case(word))
    {
        return true;
    }
    value.first().is_some_and(u8::is_ascii_digit)
        && core::util::get_int32(value).is_some_and(|number| number != 0)
}

fn device_sector_size(file: &OsFile) -> u32 {
    let size = file.sector_size();
    if size < 32 || file.device_characteristics() & IOCAP_POWERSAFE_OVERWRITE != 0 {
        512
    } else {
        size.min(MAX_SECTOR_SIZE)
    }
}

fn pages_in_file(file: &mut OsFile, page_size: NonZeroU32) -> DbResult<Pgno> {
    Pgno::try_from(file.file_size()?.div_ceil(u64::from(page_size.get())))
        .map_err(|_| DbError::new(ResultCode::CORRUPT, "database page count overflows"))
}

fn short_read_ok(result: DbResult<()>) -> DbResult<()> {
    match result {
        Err(error) if error.code == IOERR_SHORT_READ => Ok(()),
        result => result,
    }
}

thread_local! {
    static IN_FILE_CONTROL: Cell<bool> = const { Cell::new(false) };
}

pub(crate) fn lock_database_file(file: &Mutex<OsFile>) -> DbResult<MutexGuard<'_, OsFile>> {
    let poisoned = || DbError::new(IOERR_LOCK, "pager file guard is poisoned");
    if IN_FILE_CONTROL.get() {
        // A VFS callback owns a mutable file borrow. Reentrant storage
        // operations can read metadata but cannot wait on a borrowed file.
        return file.try_lock().map_err(|error| match error {
            TryLockError::WouldBlock => DbError::new(ResultCode::LOCKED, "database file is in use"),
            TryLockError::Poisoned(_) => poisoned(),
        });
    }
    file.lock().map_err(|_| poisoned())
}

pub(crate) fn dispatch_file_control(
    file: &Mutex<OsFile>,
    control: FileControl<'_>,
) -> DbResult<()> {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            IN_FILE_CONTROL.set(self.0);
        }
    }

    let mut file = lock_database_file(file)?;
    let _restore = Restore(IN_FILE_CONTROL.replace(true));
    file.file_control(control)
}

fn statement_spill() -> i32 {
    SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .statement_spill
}

impl PagerAccess {
    pub(super) fn open(
        vfs: Arc<dyn Vfs>,
        filename: Option<&FileName>,
        extra_size: usize,
        flags: u8,
        vfs_flags: OpenFlags,
        reinitialize: PageReinitializer,
    ) -> DbResult<Self> {
        Self::open_with_cache(
            vfs,
            filename,
            extra_size,
            flags,
            vfs_flags,
            reinitialize,
            PCache::new,
        )
    }

    pub(super) fn open_with_cache(
        vfs: Arc<dyn Vfs>,
        filename: Option<&FileName>,
        extra_size: usize,
        flags: u8,
        vfs_flags: OpenFlags,
        reinitialize: PageReinitializer,
        make_cache: impl FnOnce(usize, usize, bool) -> DbResult<PCache>,
    ) -> DbResult<Self> {
        let filename = filename.filter(|name| !name.path.is_empty());
        let memory =
            flags & PAGER_MEMORY != 0 || filename.is_some_and(|n| n.path.as_ref() == b":memory:");
        let use_journal = flags & PAGER_OMIT_JOURNAL == 0;
        let mut temporary = memory || filename.is_none();
        let mut read_only = vfs_flags.contains(OpenFlags::READ_ONLY);
        let mut no_lock = temporary;
        let mut page_size = SQLITE_DEFAULT_PAGE_SIZE;
        let mut memory_vfs = false;
        let filename = match filename {
            Some(name) if memory => Some(copy_name(&name.path, b"", name)?),
            Some(name) => {
                let max = vfs.max_pathname();
                let full = os_full_pathname(vfs.as_ref(), path(&name.path), max.saturating_add(1))?;
                if full.resolved_symlink && vfs_flags.contains(OpenFlags::NO_FOLLOW) {
                    return Err(DbError::new(
                        CANTOPEN_SYMLINK,
                        "database path is a symbolic link",
                    ));
                }

                let bytes = full.path.as_os_str().as_bytes();
                if bytes.len().saturating_add(b"-journal".len()) > max {
                    return Err(DbError::new(
                        ResultCode::CANTOPEN,
                        "database journal path is too long",
                    ));
                }
                Some(copy_name(bytes, b"", name)?)
            }
            None => None,
        };
        let journal = filename
            .as_ref()
            .map(|n| copy_name(&n.path, b"-journal", n))
            .transpose()?;
        let wal = filename
            .as_ref()
            .map(|n| copy_name(&n.path, b"-wal", n))
            .transpose()?;
        let filenames = Arc::new(PagerFilenames {
            database: filename,
            journal,
            wal,
            hide_database: memory || super::commit::is_builtin_memdb_vfs(&vfs),
        });
        let mut file = if memory {
            None
        } else if let Some(names) = filenames.for_open(PagerFileKind::Database) {
            let name = names.database;
            let immutable = uri_boolean(name, b"immutable");
            let open_flags = if immutable {
                OpenFlags::from_bits(
                    (vfs_flags.bits() & !(OpenFlags::READ_WRITE | OpenFlags::CREATE).bits())
                        | OpenFlags::READ_ONLY.bits(),
                )
            } else {
                vfs_flags
            };
            let (opened, actual) = os_open_with_pager_names(vfs.as_ref(), names, open_flags)?;
            memory_vfs = !immutable && actual.contains(OPEN_MEMORY);
            read_only = immutable || actual.contains(OpenFlags::READ_ONLY);
            if !read_only {
                page_size =
                    page_size.max(device_sector_size(&opened).min(SQLITE_MAX_DEFAULT_PAGE_SIZE));
            }
            temporary = immutable || opened.device_characteristics() & IOCAP_IMMUTABLE != 0;
            read_only |= temporary;
            no_lock = temporary || uri_boolean(name, b"nolock");
            Some(opened)
        } else {
            None
        };
        let sector_size = if temporary {
            512
        } else {
            device_sector_size(file.as_ref().expect("named database"))
        };
        let page_size = NonZeroU32::new(page_size).expect("positive SQLite page size");
        let size = if temporary {
            file.as_mut()
                .map(|f| pages_in_file(f, page_size))
                .transpose()?
                .unwrap_or(0)
        } else {
            0
        };
        let extra_size = extra_size
            .checked_add(7)
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "page cache extra size overflows"))?
            & !7;
        let mut scratch = Vec::new();
        scratch.try_reserve_exact(page_size.get() as usize + 8)?;
        scratch.resize(page_size.get() as usize + 8, 0);
        let cache = make_cache(page_size.get() as usize, extra_size, !memory)?;
        let full_sync = !temporary && SQLITE_DEFAULT_SYNCHRONOUS >= 2;
        Ok(Self {
            vfs,
            vfs_flags,
            file: file.map(|f| Arc::new(Mutex::new(f))),
            filenames,
            database_id: PagerFileIdentity::new(),
            rollback_id: PagerFileIdentity::new(),
            wal_id: None,
            state: if temporary {
                PagerState::Reader
            } else {
                PagerState::Open
            },
            lock: Some(if temporary {
                LockLevel::Exclusive
            } else {
                LockLevel::None
            }),
            locking_mode: if temporary {
                LockingMode::Exclusive
            } else {
                LockingMode::Normal
            },
            journal_mode: if !use_journal {
                JournalMode::Off
            } else if memory || memory_vfs {
                JournalMode::Memory
            } else {
                JournalMode::Delete
            },
            temporary,
            memory,
            memory_vfs,
            read_only,
            no_lock,
            use_journal,
            no_sync: temporary,
            full_sync,
            extra_sync: !temporary && SQLITE_DEFAULT_SYNCHRONOUS >= 3,
            sync_flags: if temporary {
                SyncFlags::from_bits(0)
            } else {
                SyncFlags::NORMAL
            },
            wal_sync_flags: if temporary {
                0
            } else if full_sync {
                0x0a
            } else {
                0x08
            },
            mmap_enabled: false,
            spill_flags: 0,
            busy: BusyHandler::new(None),
            error: None,
            cache,
            page_size,
            sector_size,
            extra_size,
            scratch,
            size,
            original_size: 0,
            file_size: 0,
            hint_size: 0,
            max_page: SQLITE_MAX_PAGE_COUNT,
            journal: None,
            in_journal: None,
            journal_offset: 0,
            journal_header: 0,
            journal_records: 0,
            checksum_seed: 0,
            super_journal_written: false,
            journal_size_limit: SQLITE_DEFAULT_JOURNAL_SIZE_LIMIT,
            subjournal: None,
            subrecords: 0,
            subjournal_in_memory: false,
            savepoints: Vec::new(),
            change_count_done: temporary,
            file_version: [0; 16],
            data_version: 1,
            hits: 0,
            misses: 0,
            writes: 0,
            spills: 0,
            wal: None,
            reinitialize,
            backups: Vec::new(),
            has_held_shared_lock: false,
        })
    }

    /// The C filename-pointer provenance is resolved by the ABI layer. Here
    /// the companion name is scoped to the pager that supplied it.
    #[cfg(test)]
    pub(super) fn database_file_object(&self, companion: &FileName) -> Option<&Mutex<OsFile>> {
        [self.filenames.journal(), self.filenames.wal()]
            .into_iter()
            .flatten()
            .any(|name| name.path == companion.path)
            .then_some(self.file.as_deref())
            .flatten()
    }

    pub(super) fn db(&self) -> DbResult<MutexGuard<'_, OsFile>> {
        lock_database_file(
            self.file.as_deref().ok_or_else(|| {
                DbError::new(ResultCode::MISUSE, "pager database file is not open")
            })?,
        )
    }

    pub fn wait_on_lock(&mut self, level: LockLevel) -> DbResult<()> {
        loop {
            match self.lock_db(level) {
                Err(error) if error.code == ResultCode::BUSY && self.busy.invoke() => {}
                result => return result,
            }
        }
    }

    fn count_pages(&mut self) -> DbResult<Pgno> {
        let wal_size = self.wal.as_ref().map_or(0, |wal| wal.database_size());
        let count = if wal_size == 0 {
            pages_in_file(&mut *self.db()?, self.page_size)?
        } else {
            wal_size
        };
        self.max_page = self.max_page.max(count);
        Ok(count)
    }

    fn has_hot_journal(&mut self) -> DbResult<bool> {
        let Some(name) = self.filenames.journal() else {
            return Ok(false);
        };
        if !self.use_journal
            || (self.journal.is_none()
                && !os_access(self.vfs.as_ref(), path(&name.path), Access::Exists)?)
            || self.db()?.check_reserved_lock()?
        {
            return Ok(false);
        }
        if self.count_pages()? == 0 && self.journal.is_none() {
            // Stale journal deletion for an empty database is best effort.
            begin_benign_malloc();
            if self.lock_db(LockLevel::Reserved).is_ok() {
                let name = self.filenames.journal().expect("named rollback journal");
                let _ = os_delete(self.vfs.as_ref(), path(&name.path), false);
                if self.locking_mode != LockingMode::Exclusive {
                    let _ = self.unlock_db(LockLevel::Shared);
                }
            }
            end_benign_malloc();
            return Ok(false);
        }
        let mut first = [0];
        let result = match &mut self.journal {
            Some(journal) => journal.read(0, &mut first),
            None => match os_open_with_pager_names(
                self.vfs.as_ref(),
                self.filenames.for_open(PagerFileKind::Journal).expect("named rollback journal"),
                OpenFlags::READ_ONLY | OpenFlags::MAIN_JOURNAL,
            ) {
                Ok((mut file, _)) => file.read(0, &mut first),
                // The journal may have disappeared between access and open.
                Err(error) if error.code == ResultCode::CANTOPEN => return Ok(true),
                Err(error) => return Err(error),
            },
        };
        short_read_ok(result)?;
        Ok(first[0] != 0)
    }

    fn reopen_hot_journal(&mut self) -> DbResult<()> {
        let Some(name) = self.filenames.journal() else {
            return Ok(());
        };
        if self.journal.is_some()
            || self.journal_mode == JournalMode::Off
            || !os_access(self.vfs.as_ref(), path(&name.path), Access::Exists)?
        {
            return Ok(());
        }
        let (file, out) = os_open_with_pager_names(
            self.vfs.as_ref(),
            self.filenames.for_open(PagerFileKind::Journal).expect("named rollback journal"),
            OpenFlags::READ_WRITE | OpenFlags::MAIN_JOURNAL,
        )?;
        if out.contains(OpenFlags::READ_ONLY) {
            return Err(DbError::new(
                ResultCode::CANTOPEN,
                "hot journal opened read-only",
            ));
        }
        self.journal = Some(MainJournal::Recovered(file));
        Ok(())
    }

    fn recover_hot_journal(&mut self, ops: &mut impl PagerAccessOps) -> DbResult<()> {
        if self.read_only {
            return Err(DbError::new(
                READONLY_ROLLBACK,
                "read-only database needs rollback recovery",
            ));
        }
        // Do not take RESERVED on the way to EXCLUSIVE. Other readers must
        // not mistake this recovery for an ordinary active writer.
        self.lock_db(LockLevel::Exclusive)?;
        let reopen = self.reopen_hot_journal();
        if self.journal.is_none() && self.locking_mode != LockingMode::Exclusive {
            let _ = self.unlock_db(LockLevel::Shared);
        }
        let result = reopen.and_then(|()| {
            if let Some(journal) = &mut self.journal {
                if !self.no_sync {
                    journal.sync(SyncFlags::NORMAL)?;
                }
                self.journal_header = journal.file_size()?;
                let result = ops.playback_hot_journal(self);
                self.state = PagerState::Open;
                return result;
            }
            Ok(())
        });
        self.pager_error(result)
    }

    fn invalidate_cache(&mut self) -> DbResult<()> {
        self.reset_cache()?;
        if self.mmap_enabled {
            // The mapping is just an optimization. SQLite treats this as a hint.
            let _ = self.db()?.unfetch();
        }
        Ok(())
    }

    pub(super) fn open_wal_if_present(&mut self, ops: &mut impl PagerAccessOps) -> DbResult<()> {
        let Some(name) = self.filenames.wal() else {
            return Ok(());
        };
        if os_access(self.vfs.as_ref(), path(&name.path), Access::Exists)? {
            if self.count_pages()? == 0 {
                let name = self.filenames.wal().expect("named WAL");
                os_delete(self.vfs.as_ref(), path(&name.path), false)?;
            } else {
                self.open_wal_with_mapping(ops)?;
            }
        } else if self.journal_mode == JournalMode::Wal {
            self.journal_mode = JournalMode::Delete;
        }
        Ok(())
    }

    pub fn open_wal(&mut self) -> DbResult<bool> {
        if self.temporary || self.wal.is_some() {
            return Ok(true);
        }
        let exclusive = self.locking_mode == LockingMode::Exclusive;
        if self.no_lock
            || (!exclusive
                && !self
                    .db()?
                    .io_methods()
                    .is_some_and(|methods| methods.version >= 2 && methods.shared_memory))
        {
            return Err(DbError::new(
                ResultCode::CANTOPEN,
                "database file locking or shared memory does not support WAL",
            ));
        }
        self.journal = None;
        if exclusive {
            let Some(original @ (LockLevel::Shared | LockLevel::Exclusive)) = self.lock else {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "opening exclusive WAL requires a database read lock",
                ));
            };
            if let Err(error) = self.lock_db(LockLevel::Exclusive) {
                // A failed upgrade can leave the VFS holding PENDING.
                let _ = self.unlock_db(original);
                return Err(error);
            }
        }
        self.open_wal_file(exclusive)?;
        self.journal_mode = JournalMode::Wal;
        self.state = PagerState::Open;
        Ok(false)
    }

    pub(super) fn open_wal_file(&mut self, exclusive: bool) -> DbResult<()> {
        let db = self
            .file
            .as_ref()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "WAL has no database file"))?;
        let names = self
            .filenames
            .for_open(PagerFileKind::Wal)
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "WAL has no filename"))?;
        self.wal = Some(Box::new(WriteAheadLog::open_pager(
            Arc::clone(&self.vfs),
            Arc::clone(db),
            names,
            exclusive,
            self.journal_size_limit,
        )?));
        self.wal_id = Some(PagerFileIdentity::new());
        Ok(())
    }

    pub(super) fn shared_lock(&mut self, ops: &mut impl PagerAccessOps) -> DbResult<()> {
        self.shared_lock_with_wal(ops, |pager, ops| {
            if pager.state == PagerState::Open {
                pager.open_wal_if_present(ops)?;
            }
            Ok(())
        })
    }

    pub(super) fn shared_lock_with_wal<O: PagerAccessOps>(
        &mut self,
        ops: &mut O,
        prepare_wal: impl FnOnce(&mut Self, &mut O) -> DbResult<()>,
    ) -> DbResult<()> {
        self.check_error()?;
        if !matches!(self.state, PagerState::Open | PagerState::Reader)
            || self.cache.reference_count() != 0
        {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "shared lock requires an idle pager",
            ));
        }
        let result = (|| {
            if self.wal.is_none() && self.state == PagerState::Open {
                self.wait_on_lock(LockLevel::Shared)?;
                if self.lock != Some(LockLevel::Shared) || self.has_hot_journal()? {
                    self.recover_hot_journal(ops)?;
                }
                if !self.temporary && self.has_held_shared_lock {
                    let mut version = [0; 16];
                    match self.db()?.read(24, &mut version) {
                        Err(error) if error.code == IOERR_SHORT_READ => version.fill(0),
                        result => result?,
                    }
                    if self.file_version != version {
                        self.invalidate_cache()?;
                    }
                }
            }
            if self.wal.is_none() {
                prepare_wal(self, ops)?;
            }
            if let Some(wal) = &mut self.wal {
                wal.end_read();
                let snapshot = wal.begin_read();
                if !matches!(snapshot, Ok(false)) {
                    let invalidation = self.invalidate_cache();
                    snapshot?;
                    invalidation?;
                }
            }
            if !self.temporary && self.state == PagerState::Open {
                self.size = self.count_pages()?;
            }
            Ok(())
        })();
        if result.is_err() {
            ops.unlock(self);
        } else {
            self.state = PagerState::Reader;
            self.has_held_shared_lock = true;
        }
        result
    }

    fn unlock_if_unused(&mut self, ops: &mut impl PagerAccessOps) {
        if self.cache.reference_count() == 0 {
            ops.unlock_and_rollback(self);
        }
    }

    pub fn unref(&mut self, page: Option<DbPage>) {
        if let Some(page) = page {
            self.unref_not_null(page);
        }
    }

    pub fn unref_not_null(&mut self, page: DbPage) {
        #[cfg(debug_assertions)]
        let was_live = page.try_header().is_ok();
        drop(page);
        #[cfg(debug_assertions)]
        if was_live {
            debug_assert_ne!(
                self.cache.reference_count(),
                0,
                "last page-one pin must use unref_page_one"
            );
        }
    }

    pub fn unref_page_one(
        &mut self,
        page: &mut Option<DbPage>,
        ops: &mut impl PagerAccessOps,
    ) -> DbResult<()> {
        let pin = page
            .as_ref()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "missing page-one pin"))?;
        if !self.cache.is_pin_owner(pin) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page pin belongs to another pager",
            ));
        }
        if pin.try_header().is_ok_and(|header| header.pgno != 1) {
            return Err(DbError::new(ResultCode::MISUSE, "expected a page-one pin"));
        }
        drop(page.take());
        self.unlock_if_unused(ops);
        Ok(())
    }

    pub fn lookup(&self, pgno: Pgno) -> Option<DbPage> {
        match self.lookup_page(pgno) {
            Ok(page) => page,
            Err(error) => {
                let _ = sqlite3_log(
                    error.code,
                    b"cannot pin cached page: %s",
                    &[PrintfArg::Text(Some(error.message_bytes()))],
                    &mut PrintfContext::default(),
                );
                None
            }
        }
    }

    fn lookup_page(&self, pgno: Pgno) -> DbResult<Option<DbPage>> {
        if pgno == 0 {
            return Ok(None);
        }
        Ok(self.cache.fetch(pgno, false)?.map(|page| page.pin))
    }

    pub fn get(
        &mut self,
        pgno: Pgno,
        flags: u8,
        ops: &mut impl PagerAccessOps,
    ) -> DbResult<DbPage> {
        // The error getter must return the original extended error, even for
        // page numbers that the normal getter would reject.
        self.check_error()?;
        if self.state == PagerState::Open || !self.has_held_shared_lock {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page acquisition requires a read transaction",
            ));
        }
        if pgno == 0 {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "invalid database page zero",
            ));
        }
        if self.mmap_enabled
            && self.file.is_some()
            && pgno > 1
            && pgno != super_journal_page(self.page_size)
            && (self.state == PagerState::Reader || flags & PAGER_GET_READONLY != 0)
        {
            if let Some(page) = self.get_page_mmap(pgno)? {
                return Ok(page);
            }
        }
        self.get_page_normal(pgno, flags, ops)
    }

    fn get_page_mmap(&mut self, pgno: Pgno) -> DbResult<Option<DbPage>> {
        if let Some(wal) = &mut self.wal {
            if wal.find_frame(pgno)?.is_some() {
                return Ok(None);
            }
        }
        let len = self.page_size.get() as usize;
        let file = self
            .file
            .as_deref()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "fetch requires a database file"))?;
        let mut file = lock_database_file(file)?;
        let Some(bytes) = file.fetch(u64::from(pgno - 1) * len as u64, len)? else {
            return Ok(None);
        };
        if bytes.len() != len {
            return Err(DbError::new(IOERR_MMAP, "VFS fetched an incomplete page"));
        }
        self.scratch[..len].copy_from_slice(bytes);
        drop(file);
        if self.state != PagerState::Reader || self.temporary {
            if let Some(page) = self.lookup_page(pgno)? {
                return Ok(Some(page));
            }
        }
        // Mapped pages bypass the configured page-cache backend. A detached
        // pin owns the snapshot because the VFS only lends the fetched bytes.
        let cache = PCache::with_config(
            len,
            self.extra_size,
            false,
            Arc::new(PCacheGlobal::local_bulk(0)),
        )?;
        let mut page = cache.fetch_after_stress(pgno)?.pin;
        page.with_bytes_mut(|data, _| data.copy_from_slice(&self.scratch[..len]));
        page.update_flags(PGHDR_MMAP, 0)?;
        self.cache.bind_snapshot(&mut page);
        Ok(Some(page))
    }

    fn get_page_normal(
        &mut self,
        pgno: Pgno,
        flags: u8,
        ops: &mut impl PagerAccessOps,
    ) -> DbResult<DbPage> {
        let fetched = (|| {
            if let Some(page) = self.cache.fetch(pgno, true)? {
                return Ok(page);
            }
            if let Some(candidate) = self.cache.spill_candidate() {
                match ops.stress(self, candidate) {
                    Err(error) if error.code != ResultCode::BUSY => return Err(error),
                    _ => {}
                }
            }
            self.cache.fetch_after_stress(pgno)
        })();
        let fetched = match fetched {
            Ok(page) => page,
            Err(error) => {
                self.unlock_if_unused(ops);
                return Err(error);
            }
        };
        let page = fetched.pin;
        let no_content = flags & PAGER_GET_NOCONTENT != 0;
        if !fetched.is_new && !no_content {
            self.hits = self.hits.wrapping_add(1);
            return Ok(page);
        }
        let result = if pgno == super_journal_page(self.page_size) {
            Err(DbError::new(
                ResultCode::CORRUPT,
                "database locking page is not readable",
            ))
        } else if self.file.is_none() || pgno > self.size || no_content {
            if pgno > self.max_page {
                if pgno <= self.size {
                    drop(page);
                    self.unlock_if_unused(ops);
                    return Err(DbError::new(ResultCode::FULL, "pager page limit exceeded"));
                }
                Err(DbError::new(ResultCode::FULL, "pager page limit exceeded"))
            } else {
                if no_content {
                    // These bit sets are hints; allocation failure only
                    // causes the ignored contents to be journaled later.
                    begin_benign_malloc();
                    if let Some(bits) = self
                        .in_journal
                        .as_mut()
                        .filter(|_| pgno <= self.original_size)
                    {
                        let _ = bits.set(pgno);
                    }
                    let _ = self.add_to_savepoints(pgno);
                    end_benign_malloc();
                }
                page.with_bytes_mut(|data, _| data.fill(0));
                Ok(())
            }
        } else {
            self.misses = self.misses.wrapping_add(1);
            self.read_db_page(&page)
        };
        if let Err(error) = result {
            if page.header().references == 1 {
                page.discard()?;
            } else {
                drop(page);
            }
            self.unlock_if_unused(ops);
            return Err(error);
        }
        Ok(page)
    }

    fn read_db_page(&mut self, page: &DbPage) -> DbResult<()> {
        let pgno = page.page_number();
        let len = self.page_size.get() as usize;
        let frame = match &mut self.wal {
            Some(wal) => wal.find_frame(pgno)?,
            None => None,
        };
        let bytes = &mut self.scratch[..len];
        let result = if let Some(frame) = frame {
            self.wal
                .as_mut()
                .expect("WAL supplied the frame")
                .read_frame(frame, bytes)
        } else {
            let file = self.file.as_deref().expect("database read requires a file");
            short_read_ok(lock_database_file(file)?.read(u64::from(pgno - 1) * len as u64, bytes))
        };
        if pgno == 1 {
            if result.is_ok() {
                self.file_version.copy_from_slice(&bytes[24..40]);
            } else {
                self.file_version.fill(0xff);
            }
        }
        result?;
        page.with_bytes_mut(|data, _| data.copy_from_slice(bytes));
        Ok(())
    }

    pub fn begin(&mut self, exclusive: bool, journal_in_memory: bool) -> DbResult<()> {
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        self.subjournal_in_memory = journal_in_memory;
        if self.state.can_write() || self.state == PagerState::WriterFinished {
            return Ok(());
        }
        if self.state != PagerState::Reader {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "write transaction requires a shared read lock",
            ));
        }
        if self.read_only {
            return Err(DbError::new(
                ResultCode::READONLY,
                "write transaction on read-only database",
            ));
        }
        if let Some(wal) = self.wal.as_mut() {
            if self.locking_mode == LockingMode::Exclusive
                && wal.exclusive_mode(ExclusiveMode::CanEnter)
            {
                self.lock_db(LockLevel::Exclusive)?;
                self.wal
                    .as_mut()
                    .expect("open WAL")
                    .exclusive_mode(ExclusiveMode::Enter);
            }
            self.wal.as_mut().expect("open WAL").begin_write()?;
        } else {
            self.lock_db(LockLevel::Reserved)?;
            if exclusive {
                self.wait_on_lock(LockLevel::Exclusive)?;
            }
        }
        self.state = PagerState::WriterLocked;
        self.original_size = self.size;
        self.file_size = self.size;
        self.hint_size = self.size;
        self.journal_offset = 0;
        Ok(())
    }

    pub fn exclusive_lock(&mut self) -> DbResult<()> {
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        if !self.state.can_write() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "exclusive lock requires a write transaction",
            ));
        }
        if self.wal.is_none() {
            self.wait_on_lock(LockLevel::Exclusive)?;
        }
        Ok(())
    }

    fn open_journal(&mut self) -> DbResult<()> {
        debug_assert_eq!(self.state, PagerState::WriterLocked);
        debug_assert!(self.in_journal.is_none());
        if self.wal.is_none() && self.journal_mode != JournalMode::Off {
            self.in_journal = Some(Bitvec::new(self.size)?);
            let result = (|| {
                if self.journal.is_none() {
                    let journal = if self.journal_mode == JournalMode::Memory {
                        mem_journal_open()
                    } else {
                        self.verify_database_unmoved()?;
                        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE;
                        if self.temporary {
                            journal_open(
                                Arc::clone(&self.vfs),
                                None,
                                flags
                                    | OpenFlags::DELETE_ON_CLOSE
                                    | OpenFlags::TEMP_JOURNAL
                                    | OpenFlags::EXCLUSIVE,
                                statement_spill(),
                            )?
                        } else {
                            pager_journal_open(
                                Arc::clone(&self.vfs),
                                Arc::clone(&self.filenames),
                                flags | OpenFlags::MAIN_JOURNAL,
                                ROLLBACK_JOURNAL_BUFFER,
                            )?
                        }
                    };
                    self.journal = Some(MainJournal::New(journal));
                }
                self.journal_records = 0;
                self.journal_offset = 0;
                self.journal_header = 0;
                self.super_journal_written = false;
                self.write_journal_header()
            })();
            if let Err(error) = result {
                self.in_journal = None;
                self.journal_offset = 0;
                return Err(error);
            }
        }
        self.state = PagerState::WriterCacheModified;
        Ok(())
    }

    pub fn verify_database_unmoved(&self) -> DbResult<()> {
        if self.temporary || self.size == 0 {
            return Ok(());
        }
        let mut moved = 0_i32;
        let result = self.db()?.file_control(FileControl::Custom {
            opcode: FCNTL_HAS_MOVED,
            argument: &mut moved,
        });
        match result {
            Err(error) if error.code == ResultCode::NOTFOUND => Ok(()),
            Ok(()) if moved != 0 => Err(DbError::new(
                READONLY_DBMOVED,
                "attempt to write a readonly database",
            )),
            result => result,
        }
    }

    pub fn rollback_checksum(&self, bytes: &[u8]) -> u32 {
        let mut checksum = self.checksum_seed;
        let mut offset = bytes.len();
        while offset > 200 {
            offset -= 200;
            checksum = checksum.wrapping_add(u32::from(bytes[offset]));
        }
        checksum
    }

    fn add_page_to_rollback_journal(&mut self, page: &DbPage) -> DbResult<()> {
        let pgno = page.page_number();
        let len = self.page_size.get() as usize;
        debug_assert_ne!(pgno, super_journal_page(self.page_size));
        debug_assert!(self.journal_header <= self.journal_offset);
        // Mark before doing any journal I/O, including I/O that fails.
        page.update_flags(PGHDR_NEED_SYNC, 0)?;
        page.with_bytes(|data, _| self.scratch[..len].copy_from_slice(data));
        let checksum = self.rollback_checksum(&self.scratch[..len]);
        let offset = self.journal_offset;
        let end = offset
            .checked_add(len as u64 + 8)
            .ok_or_else(|| DbError::new(IOERR_WRITE, "rollback journal offset overflows"))?;
        let journal = self.journal.as_mut().expect("main journal is open");
        journal.write(offset, &pgno.to_be_bytes())?;
        journal.write(offset + 4, &self.scratch[..len])?;
        journal.write(end - 4, &checksum.to_be_bytes())?;
        self.journal_offset = end;
        self.journal_records = self.journal_records.wrapping_add(1);
        let main = self
            .in_journal
            .as_mut()
            .expect("rollback journal bitmap")
            .set(pgno);
        let savepoints = self.add_to_savepoints(pgno);
        main.and(savepoints)
    }

    pub fn subjournal_page_if_required(&mut self, page: &DbPage) -> DbResult<()> {
        let pgno = page.page_number();
        if !self.subjournal_requires_page(pgno) {
            return Ok(());
        }
        if self.journal_mode != JournalMode::Off {
            let subjournal = match &mut self.subjournal {
                Some(journal) => journal,
                slot @ None => slot.insert(journal_open(
                    Arc::clone(&self.vfs),
                    None,
                    OpenFlags::SUBJOURNAL
                        | OpenFlags::READ_WRITE
                        | OpenFlags::CREATE
                        | OpenFlags::EXCLUSIVE
                        | OpenFlags::DELETE_ON_CLOSE,
                    if self.journal_mode == JournalMode::Memory || self.subjournal_in_memory {
                        -1
                    } else {
                        statement_spill()
                    },
                )?),
            };
            let len = self.page_size.get() as usize;
            page.with_bytes(|data, _| self.scratch[..len].copy_from_slice(data));
            let offset = u64::from(self.subrecords) * (len as u64 + 4);
            subjournal.write(offset, &pgno.to_be_bytes())?;
            subjournal.write(offset + 4, &self.scratch[..len])?;
        }
        self.subrecords = self
            .subrecords
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "subjournal record limit exceeded"))?;
        self.add_to_savepoints(pgno)
    }

    fn pager_write(&mut self, page: &DbPage) -> DbResult<()> {
        let pgno = page.page_number();
        if self.state == PagerState::WriterLocked {
            self.open_journal()?;
        }
        page.make_dirty();
        if self
            .in_journal
            .as_ref()
            .is_some_and(|bits| !bits.test(pgno))
        {
            if pgno <= self.original_size {
                self.add_page_to_rollback_journal(page)?;
            } else if self.state != PagerState::WriterDbModified {
                page.update_flags(PGHDR_NEED_SYNC, 0)?;
            }
        }
        page.update_flags(PGHDR_WRITEABLE, 0)?;
        let result = self.subjournal_page_if_required(page);
        self.size = self.size.max(pgno);
        result
    }

    fn write_large_sector(&mut self, page: &DbPage, ops: &mut impl PagerAccessOps) -> DbResult<()> {
        let pgno = page.page_number();
        let per_sector = self.sector_size / self.page_size;
        let first = ((pgno - 1) / per_sector) * per_sector + 1;
        let last = first
            .saturating_add(per_sector - 1)
            .min(self.size.max(pgno));
        let lock_page = super_journal_page(self.page_size);
        debug_assert_ne!(self.spill_flags & SPILL_NO_SYNC, SPILL_NO_SYNC);
        self.spill_flags |= SPILL_NO_SYNC;
        let result = (|| {
            let mut need_sync = false;
            for number in first..=last {
                if number == lock_page {
                    continue;
                }
                if number == pgno
                    || !self
                        .in_journal
                        .as_ref()
                        .is_some_and(|bits| bits.test(number))
                {
                    let neighbor = self.get(number, 0, ops)?;
                    self.pager_write(&neighbor)?;
                    need_sync |= neighbor.header().flags & PGHDR_NEED_SYNC != 0;
                } else if let Some(neighbor) = self.lookup_page(number)? {
                    need_sync |= neighbor.header().flags & PGHDR_NEED_SYNC != 0;
                }
            }
            if need_sync {
                for number in first..=last {
                    if let Some(neighbor) = self.lookup_page(number)? {
                        neighbor.update_flags(PGHDR_NEED_SYNC, 0)?;
                    }
                }
            }
            Ok(())
        })();
        self.spill_flags &= !SPILL_NO_SYNC;
        result
    }

    pub fn write(&mut self, page: &DbPage, ops: &mut impl PagerAccessOps) -> DbResult<()> {
        let flags = page.try_header()?.flags;
        if flags & PGHDR_MMAP != 0 {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "fetched page is read-only",
            ));
        }
        if !self.cache.owns_pin(page) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page is not pinned in this pager's cache",
            ));
        }
        if flags & PGHDR_WRITEABLE != 0 && self.size >= page.page_number() {
            return self.subjournal_page_if_required(page);
        }
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        if !self.state.can_write() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "preparing a page for write requires a write transaction",
            ));
        }
        if self.sector_size > self.page_size.get() {
            self.write_large_sector(page, ops)
        } else {
            self.pager_write(page)
        }
    }

    pub fn dont_write(&mut self, page: &DbPage) -> DbResult<()> {
        if !self.cache.owns_snapshot(page) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "page pin belongs to another pager",
            ));
        }
        if !self.temporary
            && page.try_header()?.flags & PGHDR_DIRTY != 0
            && self.savepoints.is_empty()
        {
            page.update_flags(PGHDR_DONT_WRITE, PGHDR_WRITEABLE)?;
        }
        Ok(())
    }

    pub fn incr_change_counter(&mut self, ops: &mut impl PagerAccessOps) -> DbResult<()> {
        if self.change_count_done || self.size == 0 {
            return Ok(());
        }
        let page = self.get(1, 0, ops)?;
        self.write(&page, ops)?;
        self.write_change_counter(&page);
        self.change_count_done = true;
        Ok(())
    }

    pub fn write_change_counter(&self, page: &DbPage) {
        let counter = u32::from_be_bytes(self.file_version[..4].try_into().expect("file version"))
            .wrapping_add(1)
            .to_be_bytes();
        page.with_bytes_mut(|bytes, _| {
            bytes[24..28].copy_from_slice(&counter);
            bytes[92..96].copy_from_slice(&counter);
            bytes[96..100].copy_from_slice(&VERSION_NUMBER.to_be_bytes());
        });
    }

    pub fn sync(&self, super_journal: Option<&FileName>) -> DbResult<()> {
        let Some(file) = &self.file else {
            return Ok(());
        };
        let mut name = super_journal
            .map(|name| copy_bytes(&name.path))
            .transpose()?;
        let mut file = lock_database_file(file)?;
        match file.file_control(FileControl::Custom {
            opcode: FCNTL_SYNC,
            argument: &mut name,
        }) {
            Err(error) if error.code == ResultCode::NOTFOUND => {}
            result => result?,
        }
        if !self.no_sync {
            file.sync(self.sync_flags)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btmutex::{BtreeLocks, ConnectionId};
    use crate::btree::transaction::FCNTL_PDB;
    use crate::btree::{mutation, transaction, TransactionRequest};
    use crate::pager::journal::{JournalOps, JournalPager, FCNTL_BUSYHANDLER};
    use crate::pager::state::read_super_journal;
    use crate::pager::{ClosePolicy, JournalFileIdentity, Pager, VfsBusyHandler};
    use crate::wal::WalFrame;
    use core::random::{sqlite3_randomness, Prng};
    use core::sqliteint::InterruptFlag;
    use std::collections::{BTreeMap, VecDeque};
    use std::ffi::OsStr;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::rc::Rc;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;
    use vfs::os::{
        os_open, vfs_register, FullPath, IoMethods, ShmLock, ShmMapping, ShmRegion, VfsEntropy,
        IOERR_ACCESS, IOERR_FSTAT, IOERR_FSYNC, IOERR_SHMMAP, IOERR_UNLOCK,
    };

    const DB: &[u8] = b"/pager-test";
    const RETARGETED: &[u8] = b"/retargeted";
    const JOURNAL: &[u8] = b"/pager-test-journal";
    const WAL: &[u8] = b"/pager-test-wal";
    const PAGE: usize = SQLITE_DEFAULT_PAGE_SIZE as usize;
    const SUBPAGE_READ: u32 = 0x8000;
    const TEST_FCNTL_PRAGMA: i32 = 14;
    const TEST_FCNTL_CALLBACK: i32 = 1001;
    type TestFileControl = Box<dyn FnMut() -> DbResult<()>>;

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Open(Vec<u8>, OpenFlags),
        Lock(LockLevel),
        Unlock(LockLevel),
        Read(Vec<u8>, u64),
        Fetch(u64),
        Sync(Vec<u8>),
        SyncControl(Option<Box<[u8]>>),
        Playback(u64),
        MmapLimit,
        BusyHandler,
        DatabaseOpen(ConnectionId),
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ReopenFault {
        Access,
        Open,
        ReadOnly,
    }

    #[derive(Default)]
    struct Model {
        files: BTreeMap<Vec<u8>, Vec<u8>>,
        alias_targets: VecDeque<&'static [u8]>,
        events: Vec<Event>,
        blocked: VecDeque<LockLevel>,
        actual_db_lock: Option<LockLevel>,
        fail_full_unlock: bool,
        reserved_elsewhere: bool,
        fail_db_size: bool,
        journal_reopen: Option<ReopenFault>,
        fail_journal_write: Option<u64>,
        fail_journal_sync: bool,
        fetch: bool,
        io_methods: Option<IoMethods>,
        device_characteristics: u32,
        memory_db: bool,
        fail_wal_open: bool,
        fail_shm_map: bool,
        entropy_calls: usize,
    }

    struct TestVfs {
        model: Arc<Mutex<Model>>,
        name: &'static [u8],
        sector: u32,
        max_path: usize,
        symlink: bool,
        entropy: u8,
    }

    struct TestFile {
        model: Arc<Mutex<Model>>,
        name: Vec<u8>,
        sector: u32,
        fetched: Vec<u8>,
        index: TestShm,
        busy: Option<VfsBusyHandler>,
    }

    #[derive(Default)]
    struct TestShm(Vec<u8>);

    impl ShmRegion for TestShm {
        fn len(&self) -> usize {
            self.0.len()
        }

        fn read(&self, offset: usize, output: &mut [u8]) -> DbResult<()> {
            output.copy_from_slice(&self.0[offset..offset + output.len()]);
            Ok(())
        }

        fn write(&mut self, offset: usize, input: &[u8]) -> DbResult<()> {
            self.0[offset..offset + input.len()].copy_from_slice(input);
            Ok(())
        }
    }

    impl Vfs for TestVfs {
        fn name(&self) -> &[u8] {
            self.name
        }
        fn max_pathname(&self) -> usize {
            self.max_path
        }
        fn open(
            &self,
            name: Option<&FileName>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn vfs::os::VfsFile>, OpenFlags)> {
            let name = name
                .map_or(b"temporary".as_slice(), |name| &name.path)
                .to_vec();
            let mut model = self.model.lock().unwrap();
            model.events.push(Event::Open(name.clone(), flags));
            if name == WAL && model.fail_wal_open {
                return Err(DbError::new(ResultCode::CANTOPEN, "test WAL open failure"));
            }
            let actual = if name == JOURNAL && flags.contains(OpenFlags::READ_WRITE) {
                match model.journal_reopen {
                    Some(ReopenFault::Open) => {
                        return Err(DbError::new(
                            CANTOPEN_SYMLINK,
                            "test journal reopen failure",
                        ));
                    }
                    Some(ReopenFault::ReadOnly) => OpenFlags::READ_ONLY | OpenFlags::MAIN_JOURNAL,
                    _ => flags,
                }
            } else if name == DB && model.memory_db {
                flags | OPEN_MEMORY
            } else {
                flags
            };
            if flags.contains(OpenFlags::CREATE) {
                model.files.entry(name.clone()).or_default();
            } else if !model.files.contains_key(&name) {
                return Err(DbError::new(
                    ResultCode::CANTOPEN,
                    "test file does not exist",
                ));
            }
            Ok((
                Box::new(TestFile {
                    model: Arc::clone(&self.model),
                    name,
                    sector: self.sector,
                    fetched: Vec::new(),
                    index: TestShm::default(),
                    busy: None,
                }),
                actual,
            ))
        }
        fn access(&self, name: &Path, _: Access) -> DbResult<bool> {
            let model = self.model.lock().unwrap();
            let name = name.as_os_str().as_bytes();
            if name == JOURNAL
                && model.actual_db_lock == Some(LockLevel::Exclusive)
                && model.journal_reopen == Some(ReopenFault::Access)
            {
                return Err(DbError::new(IOERR_ACCESS, "test journal access failure"));
            }
            Ok(model.files.contains_key(name))
        }
        fn full_pathname(&self, name: &Path, _: usize) -> DbResult<FullPath> {
            let name = name.as_os_str().as_bytes();
            let (path, resolved_symlink) = match name {
                b"/alias" => (
                    self.model.lock().unwrap().alias_targets.pop_front().unwrap(),
                    true,
                ),
                RETARGETED => (name, false),
                _ => (DB, self.symlink),
            };
            Ok(FullPath {
                path: PathBuf::from(OsStr::from_bytes(path)),
                resolved_symlink,
            })
        }
        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.model.lock().unwrap().entropy_calls += 1;
            output.fill(self.entropy);
            Ok(output.len())
        }
        fn sleep(&self, duration: Duration) -> Duration {
            duration
        }
        fn current_time(&self) -> DbResult<f64> {
            Ok(0.0)
        }
        fn delete(&self, name: &Path, _: bool) -> DbResult<()> {
            self.model
                .lock()
                .unwrap()
                .files
                .remove(name.as_os_str().as_bytes());
            Ok(())
        }
    }

    impl vfs::os::VfsFile for TestFile {
        fn close(self: Box<Self>) -> DbResult<()> {
            Ok(())
        }
        fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
            let mut model = self.model.lock().unwrap();
            model.events.push(Event::Read(self.name.clone(), offset));
            let file = &model.files[&self.name];
            let data = &file[(offset as usize).min(file.len())..];
            let count = data.len().min(output.len());
            output[..count].copy_from_slice(&data[..count]);
            output[count..].fill(0);
            if count == output.len() {
                Ok(())
            } else {
                Err(DbError::new(IOERR_SHORT_READ, "test short read"))
            }
        }
        fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
            let mut model = self.model.lock().unwrap();
            if self.name == JOURNAL && model.fail_journal_write == Some(offset) {
                return Err(DbError::new(IOERR_WRITE, "test journal write failure"));
            }
            let file = model.files.get_mut(&self.name).unwrap();
            let offset = offset as usize;
            file.resize(file.len().max(offset + input.len()), 0);
            file[offset..offset + input.len()].copy_from_slice(input);
            Ok(())
        }
        fn truncate(&mut self, size: u64) -> DbResult<()> {
            self.model
                .lock()
                .unwrap()
                .files
                .get_mut(&self.name)
                .unwrap()
                .resize(size as usize, 0);
            Ok(())
        }
        fn sync(&mut self, _: SyncFlags) -> DbResult<()> {
            let mut model = self.model.lock().unwrap();
            model.events.push(Event::Sync(self.name.clone()));
            if self.name == JOURNAL && model.fail_journal_sync {
                return Err(DbError::new(IOERR_FSYNC, "test journal sync failure"));
            }
            Ok(())
        }
        fn file_size(&mut self) -> DbResult<u64> {
            let model = self.model.lock().unwrap();
            if self.name == DB && model.fail_db_size {
                return Err(DbError::new(IOERR_FSTAT, "test database size failure"));
            }
            Ok(model.files[&self.name].len() as u64)
        }
        fn lock(&mut self, level: LockLevel) -> DbResult<()> {
            let mut model = self.model.lock().unwrap();
            model.events.push(Event::Lock(level));
            if model.blocked.front() == Some(&level) {
                model.blocked.pop_front();
                if level == LockLevel::Exclusive {
                    model.actual_db_lock = Some(LockLevel::Pending);
                }
                return Err(DbError::new(ResultCode::BUSY, "test blocked lock"));
            }
            model.actual_db_lock = Some(level);
            Ok(())
        }
        fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
            let mut model = self.model.lock().unwrap();
            model.events.push(Event::Unlock(level));
            if level == LockLevel::None && model.fail_full_unlock {
                return Err(DbError::new(IOERR_UNLOCK, "test full unlock failure"));
            }
            model.actual_db_lock = Some(level);
            Ok(())
        }
        fn check_reserved_lock(&mut self) -> DbResult<bool> {
            Ok(self.model.lock().unwrap().reserved_elsewhere)
        }
        fn io_methods(&self) -> IoMethods {
            self.model
                .lock()
                .unwrap()
                .io_methods
                .unwrap_or(IoMethods::V1)
        }
        fn sector_size(&self) -> u32 {
            self.sector
        }
        fn device_characteristics(&self) -> u32 {
            self.model.lock().unwrap().device_characteristics
        }
        fn shm_map(
            &mut self,
            page: u32,
            page_size: usize,
            extend: bool,
        ) -> DbResult<ShmMapping<'_>> {
            assert_eq!(page, 0, "the test WAL index uses a single region");
            if self.model.lock().unwrap().fail_shm_map {
                return Err(DbError::new(IOERR_SHMMAP, "test WAL-index lookup failure"));
            }
            if self.index.0.is_empty() {
                if !extend {
                    return Ok(ShmMapping::Unmapped);
                }
                self.index.0.resize(page_size, 0);
            }
            Ok(ShmMapping::ReadWrite(&mut self.index))
        }
        fn shm_lock(&mut self, _: usize, _: usize, _: ShmLock) -> DbResult<()> {
            // Only one WAL connection uses this fixture.
            Ok(())
        }
        fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
            match control {
                FileControl::MmapSize(_) => {
                    self.model.lock().unwrap().events.push(Event::MmapLimit);
                    Ok(())
                }
                FileControl::Custom {
                    opcode: FCNTL_BUSYHANDLER,
                    argument,
                } => {
                    self.busy = Some(argument.downcast_ref::<VfsBusyHandler>().unwrap().clone());
                    self.model.lock().unwrap().events.push(Event::BusyHandler);
                    Ok(())
                }
                FileControl::Custom {
                    opcode: TEST_FCNTL_PRAGMA,
                    ..
                } => {
                    let busy = self.busy.as_ref().expect("busy callback from open");
                    if busy.invoke() && busy.invoke() {
                        Ok(())
                    } else {
                        Err(DbError::new(ResultCode::BUSY, "test VFS retry declined"))
                    }
                }
                FileControl::Custom {
                    opcode: FCNTL_PDB,
                    argument,
                } => {
                    assert!(self.name == DB || self.name == RETARGETED);
                    let connection = *argument.downcast_ref::<ConnectionId>().unwrap();
                    self.model
                        .lock()
                        .unwrap()
                        .events
                        .push(Event::DatabaseOpen(connection));
                    Err(DbError::new(
                        ResultCode::IOERR,
                        "test advisory file-control failure",
                    ))
                }
                FileControl::Custom {
                    opcode: FCNTL_SYNC,
                    argument,
                } => {
                    let name = argument.downcast_ref::<Option<Box<[u8]>>>().unwrap();
                    self.model
                        .lock()
                        .unwrap()
                        .events
                        .push(Event::SyncControl(name.clone()));
                    Ok(())
                }
                FileControl::Custom {
                    opcode: TEST_FCNTL_CALLBACK,
                    argument,
                } => argument.downcast_mut::<TestFileControl>().unwrap()(),
                FileControl::Custom {
                    opcode: i32::MIN, // Former private memdb transfer opcode.
                    ..
                } => Err(DbError::new(
                    ResultCode::IOERR,
                    "unexpected private memdb file control",
                )),
                _ => Err(DbError::new(
                    ResultCode::NOTFOUND,
                    "test unhandled file control",
                )),
            }
        }
        fn fetch(&mut self, offset: u64, len: usize) -> DbResult<Option<&[u8]>> {
            let mut model = self.model.lock().unwrap();
            model.events.push(Event::Fetch(offset));
            if model.fetch {
                if let Some(data) =
                    model.files[&self.name].get(offset as usize..offset as usize + len)
                {
                    self.fetched.clear();
                    self.fetched.extend_from_slice(data);
                    return Ok(Some(&self.fetched));
                }
            }
            Ok(None)
        }
    }

    struct Ops(Arc<Mutex<Model>>);

    impl PagerAccessOps for Ops {
        fn playback_hot_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
            assert_eq!(pager.lock, Some(LockLevel::Exclusive));
            self.0
                .lock()
                .unwrap()
                .events
                .push(Event::Playback(pager.journal_header));
            pager.journal = None;
            pager.unlock_db(LockLevel::Shared)
        }

        fn unlock(&mut self, pager: &mut PagerAccess) {
            if let Some(wal) = &mut pager.wal {
                wal.end_read();
            }
            if pager.locking_mode != LockingMode::Exclusive {
                if pager.unlock_db(LockLevel::None).is_err() && pager.state == PagerState::Error {
                    pager.lock = None;
                }
                pager.journal = None;
                pager.state = PagerState::Open;
            }
            pager.error = None;
        }

        fn unlock_and_rollback(&mut self, pager: &mut PagerAccess) {
            assert!(
                !pager.state.can_write(),
                "this test does not exercise transaction rollback"
            );
            self.unlock(pager);
        }

        fn stress(&mut self, _: &mut PagerAccess, _: Pgno) -> DbResult<()> {
            panic!("test cache unexpectedly needed to spill")
        }

        fn refresh_mmap_limit(&mut self, pager: &mut PagerAccess) {
            JournalOps::default().refresh_mmap_limit(pager);
        }
    }

    fn filename(path: &[u8]) -> FileName {
        FileName {
            path: path.into(),
            parameters: Vec::new(),
        }
    }

    fn fixture(bytes: Vec<u8>, sector: u32) -> (Arc<TestVfs>, Ops) {
        let model = Arc::new(Mutex::new(Model::default()));
        model.lock().unwrap().files.insert(DB.to_vec(), bytes);
        (
            Arc::new(TestVfs {
                model: Arc::clone(&model),
                name: b"pager-test",
                sector,
                max_path: 512,
                symlink: false,
                entropy: 0x5a,
            }),
            Ops(model),
        )
    }

    fn open(
        vfs: Arc<dyn Vfs>,
        name: Option<&FileName>,
        flags: u8,
        open: OpenFlags,
    ) -> DbResult<PagerAccess> {
        PagerAccess::open_with_cache(
            vfs,
            name,
            12,
            flags,
            open | OpenFlags::MAIN_DB,
            Box::new(|_| {}),
            |page_size, extra_size, purgeable| {
                PCache::with_config(
                    page_size,
                    extra_size,
                    purgeable,
                    Arc::new(PCacheGlobal::local_bulk(0)),
                )
            },
        )
    }

    fn disk(vfs: Arc<dyn Vfs>) -> PagerAccess {
        open(vfs, Some(&filename(DB)), 0, OpenFlags::READ_WRITE).unwrap()
    }

    #[test]
    fn shared_cache_uses_the_opened_path_when_a_symlink_is_retargeted() {
        if !isolated("shared_cache_uses_the_opened_path_when_a_symlink_is_retargeted") {
            return;
        }
        let (vfs, ops) = fixture(Vec::new(), 512);
        ops.0.lock().unwrap().alias_targets.extend([DB, RETARGETED]);
        let open = |locks: &mut BtreeLocks, path: &[u8]| {
            transaction::open(
                locks,
                vfs.clone(),
                Some(&filename(path)),
                0,
                OpenFlags::READ_WRITE
                    | OpenFlags::MAIN_DB
                    | OpenFlags::CREATE
                    | OpenFlags::from_bits(0x0002_0000),
            )
            .unwrap()
        };
        let mut alias_locks = BtreeLocks::default();
        let mut old_locks = BtreeLocks::default();
        let mut new_locks = BtreeLocks::default();
        let alias = open(&mut alias_locks, b"/alias");
        let old = open(&mut old_locks, DB);
        let new = open(&mut new_locks, RETARGETED);
        assert_eq!(mutation::filename(&alias).unwrap().path.as_ref(), RETARGETED);
        assert_ne!(alias.id(), old.id());
        assert_eq!(alias.id(), new.id());
        for (tree, mut locks) in [(alias, alias_locks), (old, old_locks), (new, new_locks)] {
            transaction::close(
                &mut locks,
                tree,
                ClosePolicy::Checkpoint,
                &InterruptFlag::default(),
            )
            .unwrap();
        }
    }

    #[test]
    fn btree_open_notifies_the_vfs_of_each_file_backed_connection() {
        if !isolated("btree_open_notifies_the_vfs_of_each_file_backed_connection") {
            return;
        }
        let (vfs, ops) = fixture(Vec::new(), 512);
        let mut private = BtreeLocks::default();
        let mut first = BtreeLocks::default();
        let mut second = BtreeLocks::default();
        let name = filename(DB);
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let shared_flags = flags | OpenFlags::from_bits(0x0002_0000);
        let plain = transaction::open(&mut private, vfs.clone(), Some(&name), 0, flags).unwrap();
        let leader =
            transaction::open(&mut first, vfs.clone(), Some(&name), 0, shared_flags).unwrap();
        let follower =
            transaction::open(&mut second, vfs.clone(), Some(&name), 0, shared_flags).unwrap();
        assert_eq!(leader.id(), follower.id());
        let temporary = transaction::open(&mut second, vfs, None, 0, flags).unwrap();
        let notifications: Vec<_> = ops
            .0
            .lock()
            .unwrap()
            .events
            .iter()
            .filter_map(|event| match event {
                Event::DatabaseOpen(connection) => Some(*connection),
                _ => None,
            })
            .collect();
        assert_eq!(
            notifications,
            [private.connection_id(), first.connection_id(), second.connection_id()],
        );
        for (locks, tree) in [
            (&mut second, temporary),
            (&mut private, plain),
            (&mut first, leader),
        ] {
            transaction::close(locks, tree, ClosePolicy::NoCheckpoint, &InterruptFlag::default())
                .unwrap();
        }
        transaction::close(
            &mut second,
            follower,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    #[test]
    fn serialization_does_not_send_private_memdb_controls_to_application_vfs() {
        if !isolated("serialization_does_not_send_private_memdb_controls_to_application_vfs") {
            return;
        }
        use crate::btmutex::BtreeLocks;
        use crate::btree::transaction;
        use crate::memdb::{serialize, SerializeMode};

        let (vfs, _) = fixture(Vec::new(), 512);
        let mut locks = BtreeLocks::default();
        let mut tree = transaction::open(
            &mut locks, vfs, Some(&filename(DB)), 0,
            OpenFlags::READ_WRITE | OpenFlags::MAIN_DB,
        ).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let mut size = -1;
        assert!(serialize(&mut tree, &guard, SerializeMode::Copy, &mut size, None).unwrap().is_none());
        assert_eq!(size, 0);
    }

    fn open_main_journal(pager: &mut PagerAccess) {
        let (file, _) = os_open(
            pager.vfs.as_ref(),
            pager.filenames.journal(),
            OpenFlags::MAIN_JOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        pager.journal = Some(MainJournal::Recovered(file));
    }

    fn isolated(test: &str) -> bool {
        let (_, module) = module_path!().split_once("::").unwrap();
        let name = format!("{module}::{test}");
        let worker = "SQLITE_PAGER_STATE_TEST";
        if std::env::var_os(worker).as_deref() == Some(OsStr::new(&name)) {
            return true;
        }
        let result = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &name])
            .env(worker, &name)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr)
        );
        false
    }

    #[test]
    fn direct_read_eligibility_ignores_wal_frame_lookup_errors_only_for_the_probe() {
        for subpage_read in [false, true] {
            let (vfs, model) = fixture(vec![0; PAGE], PAGE as u32);
            {
                let mut model = model.0.lock().unwrap();
                model.io_methods = Some(IoMethods {
                    version: 2,
                    shared_memory: true,
                });
                model.device_characteristics = if subpage_read { SUBPAGE_READ } else { 0 };
            }
            let mut pager = disk(vfs);
            pager.lock_db(LockLevel::Shared).unwrap();
            assert!(!pager.open_wal().unwrap());
            let wal = pager.wal.as_mut().unwrap();
            wal.begin_read().unwrap();
            wal.begin_write().unwrap();
            let data = vec![0; pager.page_size.get() as usize];
            let mut frames = std::iter::once(WalFrame {
                page: 1,
                data: &data,
            });
            wal.write_frames(pager.page_size, &mut frames, 2, true, 0)
                .unwrap();
            wal.end_write().unwrap();
            let mut ops = JournalOps::default();
            pager.shared_lock(&mut ops).unwrap();

            assert!(!pager.direct_read_ok(1).unwrap(), "page 1 is in the WAL");
            assert_eq!(pager.direct_read_ok(2).unwrap(), subpage_read);

            model.0.lock().unwrap().fail_shm_map = true;
            assert_eq!(pager.direct_read_ok(1).unwrap(), subpage_read);
            assert_eq!(pager.get(1, 0, &mut ops).err().unwrap().code, IOERR_SHMMAP);
        }
    }

    #[test]
    fn pager_error_unlock_does_not_log_a_vfs_unlock_failure() {
        if !isolated("pager_error_unlock_does_not_log_a_vfs_unlock_failure") {
            return;
        }
        let calls = Arc::new(AtomicUsize::new(0));
        let log_calls = Arc::clone(&calls);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |_, _| {
            log_calls.fetch_add(1, Ordering::Relaxed);
        }));
        let (vfs, model) = fixture(vec![0; PAGE], PAGE as u32);
        let mut pager = disk(vfs);
        pager.lock_db(LockLevel::Shared).unwrap();
        pager.lock_db(LockLevel::Exclusive).unwrap();
        model.0.lock().unwrap().fail_full_unlock = true;
        pager
            .pager_error(Err(DbError::new(IOERR_WRITE, "test write failure")))
            .unwrap_err();
        pager.unlock();
        assert_eq!(calls.load(Ordering::Relaxed), 0);
        assert_eq!(pager.lock, None);
        assert_eq!(pager.state, PagerState::Open);
        assert!(pager.error.is_none());
        assert_eq!(
            model.0.lock().unwrap().actual_db_lock,
            Some(LockLevel::Exclusive)
        );
    }

    #[test]
    fn close_leaves_an_unsynced_journal_without_logging_the_vfs_failure() {
        if !isolated("close_leaves_an_unsynced_journal_without_logging_the_vfs_failure") {
            return;
        }
        let calls = Arc::new(AtomicUsize::new(0));
        let log_calls = Arc::clone(&calls);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |_, _| {
            log_calls.fetch_add(1, Ordering::Relaxed);
        }));
        let (vfs, model) = fixture(vec![0; PAGE], PAGE as u32);
        let mut pager = Box::new(
            JournalPager::open(
                vfs,
                Some(&filename(DB)),
                12,
                0,
                OpenFlags::MAIN_DB | OpenFlags::READ_WRITE,
                Box::new(|_| {}),
            )
            .unwrap(),
        );
        pager.shared_lock().unwrap();
        let page = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        pager.write(&page).unwrap();
        {
            let mut model = model.0.lock().unwrap();
            model.events.clear();
            model.fail_journal_sync = true;
        }

        pager.close(ClosePolicy::Checkpoint, &InterruptFlag::default()).unwrap();

        let model = model.0.lock().unwrap();
        assert!(model.events.contains(&Event::Sync(JOURNAL.to_vec())));
        assert!(model.files.contains_key(JOURNAL));
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn journal_header_seeds_the_process_prng_from_the_registered_default_vfs() {
        if !isolated("journal_header_seeds_the_process_prng_from_the_registered_default_vfs") {
            return;
        }
        let (mut child, child_model) = fixture(vec![0; PAGE], PAGE as u32);
        Arc::get_mut(&mut child).unwrap().entropy = 0xb4;
        vfs_register(child.clone(), false).unwrap();
        let mut pager = disk(child);
        open_main_journal(&mut pager);

        let (mut default, default_model) = fixture(Vec::new(), PAGE as u32);
        Arc::get_mut(&mut default).unwrap().name = b"pager-test-default";
        vfs_register(default, true).unwrap();
        sqlite3_randomness(None, None).unwrap();
        pager.write_journal_header().unwrap();

        let (reference_vfs, _) = fixture(Vec::new(), PAGE as u32);
        let mut reference = Prng::new();
        let mut expected = [0; 4];
        reference
            .randomness(
                Some(&VfsEntropy(reference_vfs.as_ref())),
                Some(&mut expected),
            )
            .unwrap();
        assert_eq!(
            &child_model.0.lock().unwrap().files[JOURNAL][12..16],
            &u32::from_ne_bytes(expected).to_be_bytes()
        );
        let mut next = [0; 8];
        let mut expected_next = [0; 8];
        sqlite3_randomness(None, Some(&mut next)).unwrap();
        reference
            .randomness(None, Some(&mut expected_next))
            .unwrap();
        assert_eq!(next, expected_next);
        assert_eq!(default_model.0.lock().unwrap().entropy_calls, 1);
        assert_eq!(child_model.0.lock().unwrap().entropy_calls, 0);
    }

    #[test]
    fn child_journal_writes_the_parent_super_journal_name_beyond_its_own_path_limit() {
        let (parent, _) = fixture(Vec::new(), PAGE as u32);
        let name = filename(b"/parent/long-parent-database-mj0123459ab");
        assert!(name.path.len() <= parent.max_pathname());
        let (_super_file, _) = os_open(
            parent.as_ref(),
            Some(&name),
            OpenFlags::SUPER_JOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();

        let (mut child, _) = fixture(vec![0; PAGE], PAGE as u32);
        let child_limit = JOURNAL.len();
        Arc::get_mut(&mut child).unwrap().max_path = child_limit;
        assert!(name.path.len() > child_limit);
        let mut pager = disk(child);
        open_main_journal(&mut pager);
        pager.write_super_journal(Some(&name)).unwrap();
        assert!(pager.super_journal_written);

        let journal = pager.journal.as_mut().unwrap();
        let size = journal.file_size().unwrap();
        assert_eq!(
            read_super_journal(size, parent.max_pathname(), |at, out| journal.read(at, out))
                .unwrap()
                .as_deref(),
            Some(name.path.as_ref())
        );
        assert_eq!(
            read_super_journal(size, child_limit, |at, out| journal.read(at, out)).unwrap(),
            None
        );
    }

    #[test]
    fn open_resolves_names_and_preserves_immutable_and_temporary_open_rules() {
        let (mut vfs, ops) = fixture(vec![0; PAGE], 8192);
        Arc::get_mut(&mut vfs).unwrap().symlink = true;
        assert_eq!(
            open(
                vfs.clone(),
                Some(&filename(DB)),
                0,
                OpenFlags::READ_WRITE | OpenFlags::NO_FOLLOW
            )
            .err()
            .unwrap()
            .code,
            CANTOPEN_SYMLINK
        );
        Arc::get_mut(&mut vfs).unwrap().symlink = false;
        Arc::get_mut(&mut vfs).unwrap().max_path = DB.len() + 7;
        assert_eq!(
            open(vfs.clone(), Some(&filename(DB)), 0, OpenFlags::READ_WRITE)
                .err()
                .unwrap()
                .code,
            ResultCode::CANTOPEN
        );
        assert!(ops.0.lock().unwrap().events.is_empty());
        Arc::get_mut(&mut vfs).unwrap().max_path = DB.len() + 8;
        let mut name = filename(b"db");
        name.parameters
            .push((b"immutable".as_slice().into(), b"0x1".as_slice().into()));
        let pager = open(
            vfs.clone(),
            Some(&name),
            0,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        assert!(pager.read_only && pager.temporary && pager.no_lock && pager.no_sync);
        assert_eq!(pager.size, 1);
        assert_eq!(pager.extra_size, 16);
        assert!(pager.database_file_object(&filename(JOURNAL)).is_some());
        assert!(pager.database_file_object(&filename(DB)).is_none());
        assert_eq!(
            &ops.0.lock().unwrap().events[..],
            &[Event::Open(
                DB.to_vec(),
                OpenFlags::READ_ONLY | OpenFlags::MAIN_DB
            )]
        );
        assert!(
            open(vfs.clone(), None, PAGER_OMIT_JOURNAL, OpenFlags::READ_WRITE)
                .unwrap()
                .file
                .is_none()
        );
        let memory = open(vfs, Some(&filename(b":memory:")), 0, OpenFlags::READ_WRITE).unwrap();
        assert!(memory.memory && memory.file.is_none());
        assert_eq!(memory.journal_mode, JournalMode::Memory);
    }

    #[test]
    fn immutable_device_keeps_memory_journal_but_immutable_uri_does_not() {
        let (vfs, ops) = fixture(vec![0; PAGE], 512);
        {
            let mut model = ops.0.lock().unwrap();
            model.memory_db = true;
            model.device_characteristics = IOCAP_IMMUTABLE;
        }

        let mut name = filename(DB);
        for uri_immutable in [false, true] {
            if uri_immutable {
                name.parameters
                    .push((b"immutable".as_slice().into(), b"1".as_slice().into()));
            }
            let pager = open(vfs.clone(), Some(&name), 0, OpenFlags::READ_WRITE).unwrap();
            assert!(pager.read_only && pager.temporary && pager.no_lock);
            assert_eq!(pager.memory_vfs, !uri_immutable);
            assert_eq!(
                pager.journal_mode,
                if uri_immutable {
                    JournalMode::Delete
                } else {
                    JournalMode::Memory
                }
            );
        }
    }

    #[test]
    fn existing_wal_open_refreshes_mapping_limit_on_success_and_failure() {
        for fail in [false, true] {
            let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
            {
                let mut model = ops.0.lock().unwrap();
                model.files.insert(WAL.to_vec(), Vec::new());
                model.io_methods = Some(IoMethods {
                    version: 3,
                    shared_memory: true,
                });
                model.fail_wal_open = fail;
            }
            let mut pager = disk(vfs);
            let result = pager.shared_lock(&mut ops);
            if fail {
                assert_eq!(result.unwrap_err().code, ResultCode::CANTOPEN);
            } else {
                result.unwrap();
            }
            let model = ops.0.lock().unwrap();
            assert!(model.events.windows(2).any(|events| {
                matches!(events, [Event::Open(name, _), Event::MmapLimit] if name == WAL)
            }));
        }
    }

    #[test]
    fn btree_file_control_reenters_metadata_and_preserves_extended_error() {
        if !isolated("btree_file_control_reenters_metadata_and_preserves_extended_error") {
            return;
        }
        let (vfs, _) = fixture(Vec::new(), 512);
        let mut locks = BtreeLocks::default();
        let tree = transaction::open(
            &mut locks,
            vfs,
            Some(&filename(DB)),
            0,
            OpenFlags::READ_WRITE | OpenFlags::MAIN_DB,
        )
        .unwrap();
        let (locks, tree) = (Rc::new(locks), Rc::new(tree));
        let guard = tree.enter(&locks).unwrap();
        let id = tree.database_file_identity(&guard).unwrap();
        let mut callback: TestFileControl = Box::new({
            let (locks, tree) = (Rc::clone(&locks), Rc::clone(&tree));
            move || {
                assert!(tree.shared.state.try_lock().is_ok(), "B-tree data is locked");
                let guard = tree.enter(&locks)?;
                assert_eq!(tree.database_file_identity(&guard)?, id);
                assert_eq!(mutation::pager_diagnostics(&tree, &guard)?.page_count, 0);
                let nested = tree.file_control(&guard, FileControl::LastErrno(&mut 0));
                assert_eq!(nested.unwrap_err().code, ResultCode::LOCKED);
                Err(DbError::new(IOERR_FSYNC, "test callback error"))
            }
        });
        let error = tree
            .file_control(
                &guard,
                FileControl::Custom {
                    opcode: TEST_FCNTL_CALLBACK,
                    argument: &mut callback,
                },
            )
            .unwrap_err();
        assert_eq!(error.code, IOERR_FSYNC);
        assert_eq!(
            tree.file_control(&guard, FileControl::LastErrno(&mut 0))
                .unwrap_err()
                .code,
            ResultCode::NOTFOUND
        );
    }

    #[test]
    fn btree_file_control_uses_saved_busy_callback_for_admitted_connection() {
        if !isolated("btree_file_control_uses_saved_busy_callback_for_admitted_connection") {
            return;
        }
        fn pragma(argument: &mut ()) -> FileControl<'_> {
            FileControl::Custom {
                opcode: TEST_FCNTL_PRAGMA,
                argument,
            }
        }

        let (vfs, _) = fixture(Vec::new(), 512);
        let mut first_locks = BtreeLocks::default();
        let mut peer_locks = BtreeLocks::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB | OpenFlags::from_bits(0x0002_0000);
        let first = transaction::open(&mut first_locks, vfs.clone(), Some(&filename(DB)), 0, flags)
            .unwrap();
        let peer = transaction::open(&mut peer_locks, vfs, Some(&filename(DB)), 0, flags).unwrap();
        assert_eq!(first.id(), peer.id());

        for (tree, locks, count, retry) in [
            (&first, &first_locks, 0, true),
            (&peer, &peer_locks, 3, false),
            (&first, &first_locks, 1, true),
        ] {
            let guard = tree.enter(locks).unwrap();
            let attempts = Arc::new(Mutex::new(Vec::new()));
            let calls = Arc::clone(&attempts);
            let mut busy = BusyHandler::new(Some(Box::new(move |attempt| {
                calls.lock().unwrap().push(attempt);
                retry
            })));
            busy.count = count;
            let result = tree.file_control_with_busy(&guard, pragma(&mut ()), &mut busy);
            assert_eq!(busy.count, count);
            assert_eq!(
                tree.file_control(&guard, pragma(&mut ())).unwrap_err().code,
                ResultCode::BUSY
            );
            let attempts = attempts.lock().unwrap();
            if retry {
                result.unwrap();
                assert_eq!(*attempts, [count, count + 1]);
            } else {
                assert_eq!(result.unwrap_err().code, ResultCode::BUSY);
                assert_eq!(*attempts, [count]);
            }
        }
        for (locks, tree) in [(&mut first_locks, first), (&mut peer_locks, peer)] {
            transaction::close(
                locks,
                tree,
                ClosePolicy::NoCheckpoint,
                &InterruptFlag::default(),
            )
            .unwrap();
        }
    }

    #[test]
    fn btree_database_file_size_uses_the_open_vfs_file() {
        if !isolated("btree_database_file_size_uses_the_open_vfs_file") {
            return;
        }
        let (vfs, ops) = fixture(Vec::new(), 512);
        let mut locks = BtreeLocks::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let tree =
            transaction::open(&mut locks, vfs.clone(), Some(&filename(DB)), 0, flags).unwrap();
        let memory =
            transaction::open(&mut locks, vfs, Some(&filename(b":memory:")), 0, flags).unwrap();
        let guard = tree.enter(&locks).unwrap();
        let memory_guard = memory.enter(&locks).unwrap();
        ops.0.lock().unwrap().events.clear();

        assert_eq!(
            tree.database_file_size(&BtreeLocks::default().enter_all())
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(memory.database_file_size(&memory_guard).unwrap(), None);
        assert_eq!(tree.database_file_size(&guard).unwrap(), Some(0));

        ops.0
            .lock()
            .unwrap()
            .files
            .get_mut(DB)
            .unwrap()
            .resize(37, 0);
        assert_eq!(tree.database_file_size(&guard).unwrap(), Some(37));

        ops.0.lock().unwrap().fail_db_size = true;
        assert_eq!(
            tree.database_file_size(&guard),
            Err(DbError::new(IOERR_FSTAT, "test database size failure"))
        );
        assert!(!ops
            .0
            .lock()
            .unwrap()
            .events
            .iter()
            .any(|event| matches!(event, Event::Open(..))));
    }

    #[test]
    fn btree_pager_filenames_and_file_identities_follow_the_live_pager() {
        if !isolated("btree_pager_filenames_and_file_identities_follow_the_live_pager") {
            return;
        }
        let (vfs, model) = fixture(Vec::new(), 512);
        model.0.lock().unwrap().io_methods = Some(IoMethods {
            version: 3,
            shared_memory: true,
        });
        let vfs: Arc<dyn Vfs> = vfs;
        let mut locks = BtreeLocks::default();
        let mut name = filename(b"db");
        name.parameters
            .push((b"test".as_slice().into(), [0xff].into()));
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB | OpenFlags::URI;
        let mut tree =
            transaction::open(&mut locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        let memory = transaction::open(
            &mut locks,
            Arc::clone(&vfs),
            Some(&filename(b":memory:")),
            0,
            flags,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        let memory_guard = memory.enter(&locks).unwrap();
        let other_locks = BtreeLocks::default();
        let wrong_guard = other_locks.enter_all();

        assert!(Arc::ptr_eq(&tree.pager_vfs(&guard).unwrap(), &vfs));
        assert_eq!(
            tree.database_file_identity(&wrong_guard).unwrap_err().code,
            ResultCode::MISUSE
        );
        let filenames = tree.pager_filenames().unwrap();
        assert!(Arc::ptr_eq(&filenames, &tree.pager_filenames().unwrap()));
        let database = filenames.database().unwrap();
        assert_eq!(database.path.as_ref(), DB);
        assert_eq!(database.parameters, name.parameters);
        assert_eq!(filenames.journal().unwrap().path.as_ref(), JOURNAL);
        assert_eq!(filenames.wal().unwrap().path.as_ref(), WAL);
        assert!(memory.pager_filenames().unwrap().database().is_none());
        assert_eq!(
            memory
                .file_control(&memory_guard, FileControl::LastErrno(&mut 0))
                .unwrap_err()
                .code,
            ResultCode::NOTFOUND
        );

        let database_id = tree.database_file_identity(&guard).unwrap();
        assert_ne!(
            database_id,
            memory.database_file_identity(&memory_guard).unwrap()
        );
        let closed = tree.journal_file_identity(&guard).unwrap();
        let JournalFileIdentity::Rollback { id, open: false } = closed else {
            panic!("expected an unopened rollback slot");
        };
        assert_ne!(id, database_id);
        transaction::begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            transaction::BeginOptions::default(),
        )
        .unwrap();
        assert_eq!(
            tree.journal_file_identity(&guard).unwrap(),
            JournalFileIdentity::Rollback { id, open: true }
        );
        transaction::commit(&mut tree, &guard, transaction::CommitOptions::default()).unwrap();
        assert_eq!(tree.journal_file_identity(&guard).unwrap(), closed);

        let open_wal = || {
            let mut state = tree.shared.state.lock().unwrap();
            state.pager.shared_lock().unwrap();
            assert!(!state.pager.open_wal().unwrap());
        };
        open_wal();
        let first = tree.journal_file_identity(&guard).unwrap();
        assert!(matches!(first, JournalFileIdentity::Wal(_)));
        transaction::close_wal(&tree, &guard, &InterruptFlag::default()).unwrap();
        assert_eq!(tree.journal_file_identity(&guard).unwrap(), closed);
        open_wal();
        let reopened = tree.journal_file_identity(&guard).unwrap();
        assert!(matches!(reopened, JournalFileIdentity::Wal(_)));
        assert_ne!(first, reopened);
        assert_eq!(tree.database_file_identity(&guard).unwrap(), database_id);
        assert!(Arc::ptr_eq(&filenames, &tree.pager_filenames().unwrap()));
    }

    #[test]
    fn hot_journal_recovery_uses_exclusive_lock_and_sync_before_playback() {
        let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
        ops.0
            .lock()
            .unwrap()
            .files
            .insert(JOURNAL.to_vec(), vec![0xd9; 97]);
        let mut reader = open(vfs.clone(), Some(&filename(DB)), 0, OpenFlags::READ_ONLY).unwrap();
        assert_eq!(
            reader.shared_lock(&mut ops).unwrap_err().code,
            READONLY_ROLLBACK
        );
        assert_eq!(reader.state, PagerState::Open);

        let mut pager = disk(vfs.clone());
        {
            let mut model = ops.0.lock().unwrap();
            model.events.clear();
            model.fail_journal_sync = true;
        }
        assert_eq!(pager.shared_lock(&mut ops).unwrap_err().code, IOERR_FSYNC);
        assert_eq!(pager.state, PagerState::Open);
        assert!(!ops
            .0
            .lock()
            .unwrap()
            .events
            .iter()
            .any(|e| matches!(e, Event::Playback(_))));

        ops.0.lock().unwrap().fail_journal_sync = false;
        ops.0.lock().unwrap().events.clear();
        pager.shared_lock(&mut ops).unwrap();
        assert_eq!(pager.lock, Some(LockLevel::Shared));
        let model = ops.0.lock().unwrap();
        assert_eq!(
            &model.events,
            &[
                Event::Lock(LockLevel::Shared),
                Event::Open(
                    JOURNAL.to_vec(),
                    OpenFlags::READ_ONLY | OpenFlags::MAIN_JOURNAL
                ),
                Event::Read(JOURNAL.to_vec(), 0),
                Event::Lock(LockLevel::Exclusive),
                Event::Open(
                    JOURNAL.to_vec(),
                    OpenFlags::READ_WRITE | OpenFlags::MAIN_JOURNAL
                ),
                Event::Sync(JOURNAL.to_vec()),
                Event::Playback(97),
                Event::Unlock(LockLevel::Shared),
            ]
        );
    }

    #[test]
    fn failed_hot_journal_reopen_downgrades_before_final_unlock() {
        for (fault, code, fail_full_unlock) in [
            (ReopenFault::Access, IOERR_ACCESS, true),
            (ReopenFault::Open, CANTOPEN_SYMLINK, false),
            (ReopenFault::ReadOnly, ResultCode::CANTOPEN, false),
        ] {
            let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
            let mut pager = disk(vfs);
            {
                let mut model = ops.0.lock().unwrap();
                model.files.insert(JOURNAL.to_vec(), vec![0xd9; 97]);
                model.events.clear();
                model.journal_reopen = Some(fault);
                model.fail_full_unlock = fail_full_unlock;
            }
            assert_eq!(pager.shared_lock(&mut ops).unwrap_err().code, code);
            assert_eq!(pager.state, PagerState::Open);
            assert!(pager.journal.is_none());
            let mut expected = vec![
                Event::Lock(LockLevel::Shared),
                Event::Open(
                    JOURNAL.to_vec(),
                    OpenFlags::READ_ONLY | OpenFlags::MAIN_JOURNAL,
                ),
                Event::Read(JOURNAL.to_vec(), 0),
                Event::Lock(LockLevel::Exclusive),
            ];
            if fault != ReopenFault::Access {
                expected.push(Event::Open(
                    JOURNAL.to_vec(),
                    OpenFlags::READ_WRITE | OpenFlags::MAIN_JOURNAL,
                ));
            }
            expected.extend([
                Event::Unlock(LockLevel::Shared),
                Event::Unlock(LockLevel::None),
            ]);
            let model = ops.0.lock().unwrap();
            assert_eq!(model.events, expected);
            assert_eq!(
                model.actual_db_lock,
                Some(if fail_full_unlock {
                    LockLevel::Shared
                } else {
                    LockLevel::None
                })
            );
        }
    }

    #[test]
    fn empty_database_removes_stale_journal_but_live_writer_journal_is_ignored() {
        let (vfs, mut ops) = fixture(Vec::new(), 512);
        {
            let mut model = ops.0.lock().unwrap();
            model.files.insert(JOURNAL.to_vec(), vec![0xd9; 97]);
            model.reserved_elsewhere = true;
        }
        let mut pager = disk(vfs.clone());
        pager.shared_lock(&mut ops).unwrap();
        {
            let mut model = ops.0.lock().unwrap();
            assert!(model.files.contains_key(JOURNAL));
            assert!(!model.events.iter().any(|e| matches!(e, Event::Read(..))));
            model.reserved_elsewhere = false;
        }
        ops.unlock(&mut pager);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        assert_eq!(pager.lock, Some(LockLevel::Shared));
        assert!(!ops.0.lock().unwrap().files.contains_key(JOURNAL));
    }

    #[test]
    fn page_get_revalidates_cache_and_faults_without_leaking_pins() {
        let (vfs, mut ops) = fixture(vec![0x31; PAGE + 3], 512);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        assert_eq!(pager.size, 2);
        let one = pager.get(1, 0, &mut ops).unwrap();
        assert!(pager.lookup(2).is_none());
        let tail = pager.get(2, 0, &mut ops).unwrap();
        tail.with_bytes(|data, _| {
            assert_eq!(&data[..4], b"111\0");
            assert!(data[3..].iter().all(|&b| b == 0));
        });
        pager.unref_not_null(tail);
        let tail = pager.get(2, 0, &mut ops).unwrap();
        assert_eq!(pager.hits, 1);
        pager.unref(Some(tail));
        let lock_page = super_journal_page(pager.page_size);
        assert_eq!(
            pager.get(lock_page, 0, &mut ops).err().unwrap().code,
            ResultCode::CORRUPT
        );
        assert_eq!(pager.cache.reference_count(), 1);
        pager.max_page = 2;
        assert_eq!(
            pager.get(3, 0, &mut ops).err().unwrap().code,
            ResultCode::FULL
        );
        assert!(pager.lookup(3).is_none());
        pager.unref_page_one(&mut Some(one), &mut ops).unwrap();
        ops.0.lock().unwrap().files.get_mut(DB).unwrap()[24] = 0x32;
        pager.shared_lock(&mut ops).unwrap();
        assert!(pager.lookup(2).is_none());
        let one = pager.get(1, 0, &mut ops).unwrap();
        one.with_bytes(|data, _| assert_eq!(data[24], 0x32));
        pager.error = Some(DbError::new(IOERR_FSYNC, "persistent test error"));
        ops.0.lock().unwrap().events.clear();
        assert_eq!(pager.get(1, 0, &mut ops).err().unwrap().code, IOERR_FSYNC);
        assert_eq!(pager.get(0, 0, &mut ops).err().unwrap().code, IOERR_FSYNC);
        let cached = pager.lookup(1).unwrap();
        cached.with_bytes(|data, _| assert_eq!(data[24], 0x32));
        assert_eq!(pager.cache.reference_count(), 2);
        assert!(pager.lookup(2).is_none());
        assert!(ops.0.lock().unwrap().events.is_empty());
        pager.unref_not_null(cached);
        pager.unref_page_one(&mut Some(one), &mut ops).unwrap();
    }

    #[test]
    fn foreign_pager_cannot_release_page_one_or_suppress_dirty_writes() {
        let (vfs, mut ops) = fixture(vec![0x31; PAGE * 2], 512);
        let mut owner = disk(vfs);
        let (other_vfs, mut other_ops) = fixture(vec![0x32; PAGE], 512);
        let mut other = disk(other_vfs);

        owner.shared_lock(&mut ops).unwrap();
        let mut one = Some(owner.get(1, 0, &mut ops).unwrap());
        assert_eq!(
            other
                .unref_page_one(&mut one, &mut other_ops)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(owner.cache.reference_count(), 1);
        assert_eq!(owner.lock, Some(LockLevel::Shared));
        owner.unref_page_one(&mut one, &mut ops).unwrap();
        assert!(one.is_none());
        assert_eq!(owner.lock, Some(LockLevel::None));

        owner.shared_lock(&mut ops).unwrap();
        let _one = owner.get(1, 0, &mut ops).unwrap();
        owner.begin(false, true).unwrap();
        owner.open_savepoints(1).unwrap();
        let two = owner.get(2, 0, &mut ops).unwrap();
        owner.write(&two, &mut ops).unwrap();
        assert_eq!(other.dont_write(&two).unwrap_err().code, ResultCode::MISUSE);
        owner.dont_write(&two).unwrap();
        assert_eq!(
            two.header().flags & (PGHDR_DONT_WRITE | PGHDR_WRITEABLE),
            PGHDR_WRITEABLE
        );
    }

    #[test]
    fn btree_retries_shared_lock_before_unlocking_and_registers_busy_handler_once() {
        if !isolated("btree_retries_shared_lock_before_unlocking_and_registers_busy_handler_once") {
            return;
        }
        use crate::btmutex::BtreeLocks;
        use crate::btree::transaction::{self, BeginOptions};
        use crate::btree::TransactionRequest;
        use crate::pager::ClosePolicy;

        let (vfs, ops) = fixture(Vec::new(), 512);
        let mut locks = BtreeLocks::default();
        let mut tree = transaction::open(
            &mut locks,
            vfs,
            Some(&filename(DB)),
            0,
            OpenFlags::READ_WRITE | OpenFlags::MAIN_DB,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        let open_events = ops.0.lock().unwrap().events.len();
        // A refusal must not disable forwarding for subsequent operations.
        for retry in [false, true] {
            let model = Arc::clone(&ops.0);
            let start = {
                let mut model = model.lock().unwrap();
                model.blocked.push_back(LockLevel::Shared);
                model.events.len()
            };
            let mut busy = BusyHandler::new(Some(Box::new(move |count| {
                assert_eq!(count, 0);
                assert_eq!(
                    model.lock().unwrap().events[start..],
                    [Event::Lock(LockLevel::Shared)]
                );
                retry
            })));
            let result = transaction::begin_transaction(
                &mut tree,
                &guard,
                TransactionRequest::Read,
                None,
                BeginOptions {
                    busy: Some(&mut busy),
                    ..BeginOptions::default()
                },
            );
            let model = ops.0.lock().unwrap();
            if retry {
                result.unwrap();
                assert_eq!(busy.count, 1);
                assert_eq!(
                    model.events[start..start + 2],
                    [
                        Event::Lock(LockLevel::Shared),
                        Event::Lock(LockLevel::Shared)
                    ]
                );
            } else {
                assert_eq!(result.unwrap_err().code, ResultCode::BUSY);
                assert_eq!(busy.count, -1);
                assert_eq!(
                    model.events[start..],
                    [
                        Event::Lock(LockLevel::Shared),
                        Event::Unlock(LockLevel::None)
                    ]
                );
            }
        }
        let model = ops.0.lock().unwrap();
        assert_eq!(
            model.events[..open_events]
                .iter()
                .filter(|event| **event == Event::BusyHandler)
                .count(),
            1
        );
        assert!(!model.events[open_events..].contains(&Event::BusyHandler));
        drop(model);
        drop(guard);
        transaction::close(
            &mut locks,
            tree,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    #[test]
    fn reserved_lock_is_not_retried_but_exclusive_upgrade_uses_busy_handler() {
        let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        let count = Arc::new(AtomicUsize::new(0));
        let called = Arc::clone(&count);
        pager.busy = BusyHandler::new(Some(Box::new(move |_| {
            called.fetch_add(1, Ordering::Relaxed);
            true
        })));
        ops.0
            .lock()
            .unwrap()
            .blocked
            .extend([LockLevel::Reserved, LockLevel::Exclusive]);
        assert_eq!(pager.begin(true, false).unwrap_err().code, ResultCode::BUSY);
        assert_eq!(pager.state, PagerState::Reader);
        assert_eq!(count.load(Ordering::Relaxed), 0);
        pager.begin(true, true).unwrap();
        pager.exclusive_lock().unwrap();
        assert_eq!(count.load(Ordering::Relaxed), 1);
        assert_eq!(pager.state, PagerState::WriterLocked);
        assert_eq!(pager.lock, Some(LockLevel::Exclusive));
        assert!(pager.journal.is_none() && pager.subjournal_in_memory);
    }

    #[test]
    fn exclusive_wal_open_does_not_retry_and_releases_pending_lock() {
        let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
        let mut pager = disk(vfs);
        pager.locking_mode = LockingMode::Exclusive;
        pager.shared_lock(&mut ops).unwrap();
        let count = Arc::new(AtomicUsize::new(0));
        let called = Arc::clone(&count);
        pager.busy = BusyHandler::new(Some(Box::new(move |_| {
            called.fetch_add(1, Ordering::Relaxed);
            true
        })));
        {
            let mut model = ops.0.lock().unwrap();
            model.events.clear();
            model.blocked.push_back(LockLevel::Exclusive);
        }
        assert_eq!(pager.open_wal().unwrap_err().code, ResultCode::BUSY);
        assert_eq!(count.load(Ordering::Relaxed), 0);
        assert_eq!(pager.lock, Some(LockLevel::Shared));
        assert!(pager.wal.is_none());
        let model = ops.0.lock().unwrap();
        assert_eq!(model.actual_db_lock, Some(LockLevel::Shared));
        assert_eq!(
            model.events,
            [
                Event::Lock(LockLevel::Exclusive),
                Event::Unlock(LockLevel::Shared)
            ]
        );
    }

    #[test]
    fn existing_wal_is_rejected_with_nolock_in_both_locking_modes() {
        let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
        {
            let mut model = ops.0.lock().unwrap();
            model.files.insert(WAL.to_vec(), Vec::new());
            model.io_methods = Some(IoMethods {
                version: 2,
                shared_memory: true,
            });
        }
        let mut name = filename(DB);
        name.parameters
            .push((b"nolock".as_slice().into(), b"1".as_slice().into()));
        for mode in [LockingMode::Normal, LockingMode::Exclusive] {
            let mut pager = open(vfs.clone(), Some(&name), 0, OpenFlags::READ_WRITE).unwrap();
            pager.locking_mode = mode;
            ops.0.lock().unwrap().events.clear();
            assert_eq!(
                pager.shared_lock(&mut ops).unwrap_err().code,
                ResultCode::CANTOPEN
            );
            assert_eq!(pager.journal_mode, JournalMode::Delete);
            assert!(pager.wal.is_none());
            assert!(ops.0.lock().unwrap().events.is_empty());
        }
    }

    #[test]
    fn normal_wal_requires_version_two_shared_memory_methods() {
        let (vfs, mut ops) = fixture(vec![0; PAGE], 512);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        pager.journal = Some(MainJournal::New(mem_journal_open()));
        {
            let mut model = ops.0.lock().unwrap();
            model.events.clear();
            model.io_methods = Some(IoMethods {
                version: 1,
                shared_memory: true,
            });
        }
        assert_eq!(pager.open_wal().unwrap_err().code, ResultCode::CANTOPEN);
        assert!(pager.journal.is_some() && pager.wal.is_none());
        assert!(ops.0.lock().unwrap().events.is_empty());
    }

    #[test]
    fn existing_wal_uses_snapshot_and_write_lock_without_rollback_journal() {
        let (vfs, mut ops) = fixture(vec![0x56; PAGE], 512);
        ops.0.lock().unwrap().files.insert(WAL.to_vec(), Vec::new());
        let mut pager = disk(vfs);
        pager.locking_mode = LockingMode::Exclusive;
        pager.shared_lock(&mut ops).unwrap();
        assert_eq!(pager.journal_mode, JournalMode::Wal);
        assert!(pager.wal.as_ref().unwrap().uses_heap_memory());
        let one = pager.get(1, 0, &mut ops).unwrap();
        one.with_bytes(|data, _| assert_eq!(data[0], 0x56));
        pager.begin(false, false).unwrap();
        pager.exclusive_lock().unwrap();
        pager.write(&one, &mut ops).unwrap();
        assert_eq!(pager.state, PagerState::WriterCacheModified);
        assert!(pager.journal.is_none() && pager.in_journal.is_none());
        let model = ops.0.lock().unwrap();
        assert!(model.events.contains(&Event::Open(
            WAL.to_vec(),
            OpenFlags::WAL | OpenFlags::CREATE | OpenFlags::READ_WRITE,
        )));
        assert!(!model.events.contains(&Event::Lock(LockLevel::Reserved)));
    }

    #[test]
    fn write_rejects_clean_and_already_writable_pins_from_another_pager() {
        let (first_vfs, mut first_ops) = fixture(vec![0x71; PAGE], 512);
        let (second_vfs, mut second_ops) = fixture(vec![0x42; PAGE], 512);
        let mut first = disk(first_vfs);
        let mut second = disk(second_vfs);
        first.shared_lock(&mut first_ops).unwrap();
        second.shared_lock(&mut second_ops).unwrap();
        let foreign = first.get(1, 0, &mut first_ops).unwrap();
        let local = second.get(1, 0, &mut second_ops).unwrap();
        second.begin(false, false).unwrap();
        let local_flags = local.header().flags;
        let clean_flags = foreign.header().flags;
        assert_eq!(
            second.write(&foreign, &mut second_ops).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(foreign.header().flags, clean_flags);
        assert!(first.journal.is_none());
        first.begin(false, false).unwrap();
        first.write(&foreign, &mut first_ops).unwrap();
        let writable_flags = foreign.header().flags;
        let original_journal = first_ops.0.lock().unwrap().files[JOURNAL].clone();
        assert_eq!(
            second.write(&foreign, &mut second_ops).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(foreign.header().flags, writable_flags);
        assert_eq!(local.header().flags, local_flags);
        assert_eq!(first_ops.0.lock().unwrap().files[JOURNAL], original_journal);
        assert_eq!(second.state, PagerState::WriterLocked);
        assert!(second.journal.is_none() && second.subjournal.is_none());
        assert!(!second_ops.0.lock().unwrap().files.contains_key(JOURNAL));
    }

    #[test]
    fn temporary_and_statement_journals_use_configured_spill_on_open() {
        struct RestoreSpill(i32);
        impl Drop for RestoreSpill {
            fn drop(&mut self) {
                SQLITE3_CONFIG.write().unwrap().statement_spill = self.0;
            }
        }

        let _restore = RestoreSpill(statement_spill());
        for (spill, force_memory) in [(-37, false), (0, false), (0, true)] {
            let (vfs, mut ops) = fixture(Vec::new(), 512);
            let mut pager = open(vfs, None, 0, OpenFlags::READ_WRITE).unwrap();
            pager.shared_lock(&mut ops).unwrap();
            let page = pager.get(1, 0, &mut ops).unwrap();
            pager.begin(false, force_memory).unwrap();
            SQLITE3_CONFIG.write().unwrap().statement_spill = spill;
            pager.write(&page, &mut ops).unwrap();
            let Some(MainJournal::New(journal)) = &pager.journal else {
                panic!("expected temporary rollback journal");
            };
            assert_eq!(journal.is_in_memory(), spill < 0);
            pager.savepoints.push(PagerSavepoint {
                original_size: 1,
                in_savepoint: Bitvec::new(1).unwrap(),
                journal_offset: pager.journal_offset,
                header_offset: 0,
                subrecord: 0,
                truncate_on_release: true,
                wal: None,
            });
            pager.write(&page, &mut ops).unwrap();
            assert_eq!(
                pager.subjournal.as_ref().unwrap().is_in_memory(),
                spill < 0 || force_memory
            );
            let model = ops.0.lock().unwrap();
            let opened = |kind| {
                model
                    .events
                    .iter()
                    .any(|event| matches!(event, Event::Open(_, flags) if flags.contains(kind)))
            };
            assert_eq!(opened(OpenFlags::TEMP_JOURNAL), spill == 0);
            assert_eq!(opened(OpenFlags::SUBJOURNAL), spill == 0 && !force_memory);
        }
    }

    #[test]
    fn large_sector_write_journals_neighbor_before_allowing_database_writes() {
        let sector = 16_384;
        let len = SQLITE_MAX_DEFAULT_PAGE_SIZE as usize;
        let mut image = vec![0x71; len * 2];
        image[len..].fill(0x42);
        let (vfs, mut ops) = fixture(image, sector);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        let one = pager.get(1, 0, &mut ops).unwrap();
        let two = pager.get(2, 0, &mut ops).unwrap();
        pager.begin(false, false).unwrap();
        ops.0.lock().unwrap().fail_journal_write = Some(u64::from(sector) + 4);
        assert_eq!(pager.write(&two, &mut ops).unwrap_err().code, IOERR_WRITE);
        assert_eq!(pager.spill_flags & SPILL_NO_SYNC, 0);
        assert_eq!(
            one.header().flags & (PGHDR_NEED_SYNC | PGHDR_WRITEABLE),
            PGHDR_NEED_SYNC
        );
        assert_eq!(two.header().flags & PGHDR_WRITEABLE, 0);

        ops.0.lock().unwrap().fail_journal_write = None;
        pager.write(&two, &mut ops).unwrap();
        assert_eq!(pager.journal_records, 2);
        assert_eq!(pager.spill_flags & SPILL_NO_SYNC, 0);
        assert_ne!(two.header().flags & PGHDR_NEED_SYNC, 0);
        let model = ops.0.lock().unwrap();
        let journal = &model.files[JOURNAL];
        let first = sector as usize;
        let second = first + len + 8;
        assert_eq!(
            &journal[16..28],
            &[0, 0, 0, 2, 0, 0, 0x40, 0, 0, 0, 0x20, 0]
        );
        for (offset, number, byte) in [(first, 1_u32, 0x71), (second, 2, 0x42)] {
            assert_eq!(&journal[offset..offset + 4], &number.to_be_bytes());
            assert!(journal[offset + 4..offset + 4 + len]
                .iter()
                .all(|&b| b == byte));
            let checksum = pager
                .checksum_seed
                .wrapping_add(((len - 1) / 200) as u32 * u32::from(byte));
            assert_eq!(
                &journal[offset + 4 + len..offset + 8 + len],
                &checksum.to_be_bytes()
            );
        }
        drop(model);
        pager.dont_write(&two).unwrap();
        assert_eq!(
            two.header().flags & (PGHDR_DONT_WRITE | PGHDR_WRITEABLE),
            PGHDR_DONT_WRITE
        );
        pager.write(&two, &mut ops).unwrap();
        assert_eq!(
            two.header().flags & (PGHDR_DONT_WRITE | PGHDR_WRITEABLE),
            PGHDR_WRITEABLE
        );
        assert_eq!(pager.journal_records, 2);
    }

    #[test]
    fn savepoint_captures_writable_page_once_and_no_content_skips_journaling() {
        let (vfs, mut ops) = fixture(vec![0x5c; PAGE * 2], 512);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        let one = pager.get(1, 0, &mut ops).unwrap();
        pager.begin(false, true).unwrap();
        pager.write(&one, &mut ops).unwrap();
        one.with_bytes_mut(|bytes, _| bytes[0] = 0xaa);
        pager.savepoints.push(PagerSavepoint {
            original_size: 2,
            in_savepoint: Bitvec::new(2).unwrap(),
            journal_offset: pager.journal_offset,
            header_offset: 0,
            subrecord: 0,
            truncate_on_release: true,
            wal: None,
        });
        pager.write(&one, &mut ops).unwrap();
        assert!(pager.subjournal.as_ref().unwrap().is_in_memory());
        let mut prefix = [0; 5];
        pager
            .subjournal
            .as_mut()
            .unwrap()
            .read(0, &mut prefix)
            .unwrap();
        assert_eq!(prefix, [0, 0, 0, 1, 0xaa]);
        pager.write(&one, &mut ops).unwrap();
        let two = pager.get(2, PAGER_GET_NOCONTENT, &mut ops).unwrap();
        two.with_bytes(|data, _| assert!(data.iter().all(|&b| b == 0)));
        pager.write(&two, &mut ops).unwrap();
        assert_eq!(pager.journal_records, 1);
        assert_eq!(pager.subrecords, 1);
        assert!(pager.savepoints[0].in_savepoint.test(2));
        pager.dont_write(&two).unwrap();
        assert_eq!(two.header().flags & PGHDR_DONT_WRITE, 0);
    }

    #[test]
    fn mapped_fetch_is_read_only_and_defers_to_dirty_cache_during_write() {
        let (vfs, mut ops) = fixture(vec![0x6a; PAGE * 2], 512);
        ops.0.lock().unwrap().fetch = true;
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        pager.mmap_enabled = true;
        let _one = pager.get(1, 0, &mut ops).unwrap();
        let mapped = pager.get(2, 0, &mut ops).unwrap();
        assert_ne!(mapped.header().flags & PGHDR_MMAP, 0);
        assert!(pager.lookup(2).is_none());
        pager.begin(false, false).unwrap();
        assert_eq!(
            pager.write(&mapped, &mut ops).unwrap_err().code,
            ResultCode::MISUSE
        );
        let page = pager.get(2, 0, &mut ops).unwrap();
        pager.write(&page, &mut ops).unwrap();
        page.with_bytes_mut(|data, _| data[0] = 0x2a);
        mapped.with_bytes(|data, _| assert_eq!(data[0], 0x6a));
        pager.unref(Some(mapped));
        let read = pager.get(2, PAGER_GET_READONLY, &mut ops).unwrap();
        assert_eq!(read.header().flags & PGHDR_MMAP, 0);
        read.with_bytes(|data, _| assert_eq!(data[0], 0x2a));
    }

    #[test]
    fn change_counter_wraps_once_and_database_sync_passes_super_journal_name() {
        let mut image = vec![0; PAGE];
        image[24..28].copy_from_slice(&u32::MAX.to_be_bytes());
        let (vfs, mut ops) = fixture(image, 512);
        let mut pager = disk(vfs);
        pager.shared_lock(&mut ops).unwrap();
        let one = pager.get(1, 0, &mut ops).unwrap();
        pager.begin(false, false).unwrap();
        pager.incr_change_counter(&mut ops).unwrap();
        one.with_bytes(|data, _| {
            assert_eq!(data[24..28], [0; 4]);
            assert_eq!(data[92..96], [0; 4]);
            assert_eq!(data[96..100], 3_055_000_u32.to_be_bytes());
        });
        pager.file_version[..4].copy_from_slice(&41_u32.to_be_bytes());
        pager.incr_change_counter(&mut ops).unwrap();
        one.with_bytes(|data, _| assert_eq!(data[24..28], [0; 4]));
        assert_eq!(pager.journal_records, 1);
        let super_journal = filename(b"/super-journal");
        pager.sync(Some(&super_journal)).unwrap();
        pager.no_sync = true;
        pager.sync(None).unwrap();
        let model = ops.0.lock().unwrap();
        assert_eq!(
            &model.events[model.events.len() - 3..],
            &[
                Event::SyncControl(Some(super_journal.path)),
                Event::Sync(DB.to_vec()),
                Event::SyncControl(None),
            ]
        );
    }
}
