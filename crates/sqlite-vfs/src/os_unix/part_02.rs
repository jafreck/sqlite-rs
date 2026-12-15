//! Unix VFS registration, pathname resolution, open and platform services.

#![forbid(unsafe_code)]

pub use super::part_01;

use part_01::{
    record_lock_errno, retry, retry_fstat, robust_fchown, robust_flock, robust_ftruncate,
    robust_open, sqlite_error_from_posix_error, sync_directory, system_access, system_current_dir,
    system_effective_uid, system_fchown, system_lstat, system_open, system_open_directory,
    system_pwrite, system_read, system_readlink, system_stat, system_unlink, FIRST_WAL_READER_SLOT,
};
pub use part_01::{
    unix_get_system_call, unix_next_system_call, unix_set_system_call, UnixSyscall, UNIX_SHM_DMS,
};

use crate::os::{
    vfs_find, Access, ExtensionLibrary, FileControl, FullPath, IoMethods, LockLevel, OpenFlags,
    ShmLock, ShmMapping, ShmRegion, Vfs, VfsEntropy, VfsFile, VfsRegistry, IOERR_ACCESS,
    IOERR_CHECKRESERVEDLOCK, IOERR_DELETE, IOERR_DELETE_NOENT, IOERR_DIR_FSYNC, IOERR_FSTAT,
    IOERR_GETTEMPPATH, IOERR_LOCK, IOERR_RDLOCK, IOERR_READ, IOERR_SHMLOCK, IOERR_SHMMAP,
    IOERR_SHMOPEN, IOERR_SHMSIZE, IOERR_UNLOCK, IOERR_WRITE, READONLY_DIRECTORY,
    SQLITE_MAX_PATHLEN, SQLITE_MAX_SYMLINK, SQLITE_TEMP_FILE_PREFIX, WAL_LOCK_COUNT,
};
#[cfg(test)]
use crate::os::{SyncFlags, IOERR_SHORT_READ};
use crate::os_common::Faults;
use core::global::SQLITE3_CONFIG;
use core::random::{sqlite3_randomness, EntropySource};
use core::sqliteint::{DbError, DbResult, FileName, ResultCode};
use core::util::atoi;
use std::collections::HashMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, DirBuilder, File, FileTimes, OpenOptions, TryLockError};
use std::io;
#[cfg(test)]
use std::io::Read;
use std::os::fd::OwnedFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
#[cfg(test)]
use std::os::unix::fs::fchown;
use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::UnixDatagram;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock, Weak};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const UNIX_MAX_PATHNAME: usize = 512;
pub const UNIX_SHM_BASE: u64 = 120;
pub const READONLY_CANTINIT: ResultCode = ResultCode(ResultCode::READONLY.0 | (5 << 8));
pub const PROXY_HOSTIDLEN: usize = 16;
pub const PROXY_CONCHVERSION: u8 = 2;
pub const PROXY_HEADERLEN: usize = 1;
pub const PROXY_PATHINDEX: usize = PROXY_HEADERLEN + PROXY_HOSTIDLEN;
pub const PROXY_MAXCONCHLEN: usize = PROXY_PATHINDEX + SQLITE_MAX_PATHLEN;

const JULIAN_UNIX_EPOCH_MS: i64 = 210_866_760_000_000;
const FETCH_PADDING: u64 = 256;
const EACCES: i32 = 13;
pub(super) const EIO: i32 = 5;
const EWOULDBLOCK: i32 = if cfg!(target_os = "macos") { 35 } else { 11 };

#[cfg(target_os = "macos")]
pub(super) const O_NOFOLLOW: i32 = 0x0100;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
pub(super) const O_NOFOLLOW: i32 = 0x8000;
#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "riscv64")
))]
pub(super) const O_NOFOLLOW: i32 = 0x20000;

#[cfg(target_os = "macos")]
const O_NONBLOCK: i32 = 0x0004;
#[cfg(target_os = "linux")]
const O_NONBLOCK: i32 = 0x0800;

static RANDOMNESS_PID: AtomicU32 = AtomicU32::new(0);
static BUILTIN_PLATFORM: OnceLock<Arc<dyn UnixPlatform>> = OnceLock::new();
static BUILTIN_LOADER: OnceLock<Arc<dyn ExtensionLoader>> = OnceLock::new();
static BUILTIN_TEMP_DIRECTORY: RwLock<Option<PathBuf>> = RwLock::new(None);
static STD_PLATFORM: LazyLock<Arc<dyn UnixPlatform>> = LazyLock::new(|| Arc::new(StdUnix));

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockingStyle {
    Auto,
    Posix,
    Exclusive,
    None,
    DotFile,
    Flock,
    Afp,
    Nfs,
    Proxy,
}

/// File-lock and WAL operations supplied by the Unix platform implementation.
/// The implementation must share inode and SHM bookkeeping across its clients.
pub trait UnixLocking: Send {
    fn io_methods(&self) -> IoMethods;
    fn lock(&mut self, file: &File, level: LockLevel) -> DbResult<()>;
    fn unlock(&mut self, file: &File, level: LockLevel) -> DbResult<()>;
    fn check_reserved_lock(&mut self, file: &File) -> DbResult<bool>;
    /// Consume the raw OS cause of the most recent hard database lock failure, if any.
    fn take_lock_errno(&mut self) -> Option<i32> {
        None
    }
    /// Open-time inode identity, if the platform cached it when attaching locks.
    fn opened_inode(&self) -> Option<u64> {
        None
    }
    fn level(&self) -> LockLevel;
    fn shm_map(&mut self, page: u32, page_size: usize, extend: bool) -> DbResult<ShmMapping<'_>>;

    /// Return the attachment established when mapping this handle's WAL index.
    fn shm_attachment(&mut self) -> Option<&mut UnixShmAttachment> {
        None
    }

    fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        self.shm_attachment()
            .ok_or_else(|| DbError::new(IOERR_SHMLOCK, "no open Unix WAL shared-memory node"))?
            .lock(slot, count, lock)
    }

    fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
        self.shm_attachment()
            .map_or(Ok(()), |shm| shm.detach(delete))
    }

    fn shm_barrier(&self) {
        std::sync::atomic::fence(Ordering::SeqCst);
    }

    /// Whether a different handle in this process holds a shared inode lock.
    fn has_other_shared_locks(&self) -> Option<bool> {
        None
    }

    // POSIX process locks can require retaining this fd after the handle closes.
    fn close(self: Box<Self>, file: File) -> DbResult<()>;

    /// Release bookkeeping when NULL_IO already closed the database descriptor.
    fn close_invalidated(self: Box<Self>) -> DbResult<()> {
        Ok(())
    }
}

/// System operations on the backing used by the WAL-index mapper.
pub trait UnixShmBacking: Send + Sync {
    /// Apply a non-blocking process byte-range operation to the SHM descriptor.
    fn system_lock(&self, offset: u64, count: usize, lock: ShmLock) -> DbResult<()>;

    /// Probe WAL reader slots, excluding the process's own shared and exclusive slots.
    /// The masks are stable for the duration of the call.
    fn has_external_reader(&self, _local_shared: u16, _local_exclusive: u16) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::NOTFOUND,
            "external WAL reader probe unavailable",
        ))
    }

    /// Remove the backing name if requested, unmap it, and close the descriptor.
    fn purge(&self, delete: bool) -> DbResult<()>;
}

/// The inode's shared WAL bookkeeping. The mapper must use the same node and
/// system descriptor for all handles attached to a WAL-index generation.
pub struct UnixShmNode {
    pub(super) backing: Box<dyn UnixShmBacking>,
    pub(super) state: Mutex<ShmNodeState>,
}

#[derive(Default)]
pub(super) struct ShmNodeState {
    users: usize,
    retired: bool,
    pub(super) holders: [i32; WAL_LOCK_COUNT],
    pub(super) orphaned: [Option<ShmLock>; WAL_LOCK_COUNT],
}

impl UnixShmNode {
    pub fn new(backing: Box<dyn UnixShmBacking>) -> Self {
        Self {
            backing,
            state: Mutex::default(),
        }
    }

    pub fn attach(self: &Arc<Self>) -> Option<UnixShmAttachment> {
        let mut state = self.state.lock().expect("Unix WAL shared-memory node");
        if state.retired {
            return None;
        }
        state.users += 1;
        Some(UnixShmAttachment {
            node: Arc::clone(self),
            shared: 0,
            exclusive: 0,
            attached: true,
        })
    }
}

pub struct UnixShmAttachment {
    pub(super) node: Arc<UnixShmNode>,
    shared: u16,
    exclusive: u16,
    attached: bool,
}

impl UnixShmAttachment {
    pub fn is_attached(&self) -> bool {
        self.attached
    }

    pub fn lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        lock.validate(slot, count)?;
        if !self.attached {
            return Err(DbError::new(
                IOERR_SHMLOCK,
                "Unix WAL shared-memory node detached",
            ));
        }
        let mask = ((1_u16 << count) - 1) << slot;
        let mut state = self.node.state.lock().expect("Unix WAL shared-memory node");
        if matches!(lock, ShmLock::LockShared | ShmLock::LockExclusive) {
            for (index, orphaned) in state.orphaned.iter_mut().enumerate().skip(slot).take(count) {
                if let Some(unlock) = *orphaned {
                    self.node
                        .backing
                        .system_lock(UNIX_SHM_BASE + index as u64, 1, unlock)?;
                    *orphaned = None;
                }
            }
        }
        let holders = &mut state.holders[slot..slot + count];
        let system_lock = || {
            self.node
                .backing
                .system_lock(UNIX_SHM_BASE + slot as u64, count, lock)
        };
        match lock {
            ShmLock::LockShared => {
                if self.shared & mask != 0 {
                    return Ok(());
                }
                let current = holders[0];
                if current < 0 {
                    return Err(busy());
                }
                if current == 0 {
                    system_lock()?;
                }
                holders[0] = current.checked_add(1).ok_or_else(|| {
                    DbError::new(IOERR_SHMLOCK, "too many Unix WAL shared lock holders")
                })?;
                self.shared |= mask;
            }
            ShmLock::LockExclusive => {
                if holders.iter().any(|&holders| holders != 0) {
                    return Err(busy());
                }
                system_lock()?;
                holders.fill(-1);
                self.exclusive |= mask;
            }
            ShmLock::UnlockShared => {
                if self.exclusive & mask != 0 {
                    return Err(DbError::new(IOERR_SHMLOCK, "WAL slot held exclusively"));
                }
                if self.shared & mask != 0 {
                    if holders[0] == 1 {
                        system_lock()?;
                    }
                    holders[0] -= 1;
                    self.shared &= !mask;
                }
            }
            ShmLock::UnlockExclusive => {
                if self.shared & mask != 0
                    || (self.exclusive & mask != 0 && self.exclusive & mask != mask)
                {
                    return Err(DbError::new(
                        IOERR_SHMLOCK,
                        "WAL slot group not held exclusively",
                    ));
                }
                if self.exclusive & mask != 0 {
                    system_lock()?;
                    holders.fill(0);
                    self.exclusive &= !mask;
                }
            }
        }
        Ok(())
    }

    pub fn detach(&mut self, delete: bool) -> DbResult<()> {
        if !self.attached {
            return Ok(());
        }
        let mut state = self.node.state.lock().expect("Unix WAL shared-memory node");
        let mut result = Ok(());
        for slot in 0..WAL_LOCK_COUNT {
            let mask = 1 << slot;
            let unlock = if self.shared & mask != 0 {
                state.holders[slot] -= 1;
                if state.holders[slot] > 0 {
                    continue;
                }
                ShmLock::UnlockShared
            } else if self.exclusive & mask != 0 {
                state.holders[slot] = 0;
                ShmLock::UnlockExclusive
            } else {
                continue;
            };
            let released = self
                .node
                .backing
                .system_lock(UNIX_SHM_BASE + slot as u64, 1, unlock);
            if released.is_err() {
                // A surviving attachment must retry before acquiring this slot.
                state.orphaned[slot] = Some(unlock);
            }
            result = result.and(released);
        }
        self.shared = 0;
        self.exclusive = 0;
        state.users -= 1;
        self.attached = false;
        if state.users == 0 {
            state.retired = true;
            result = result.and(self.node.backing.purge(delete));
        }
        result
    }
}

impl Drop for UnixShmAttachment {
    fn drop(&mut self) {
        let _ = self.detach(false);
    }
}

pub trait FileMapping: Send {
    fn bytes(&self) -> &[u8];
}

pub trait ExtensionLoader: Send + Sync {
    fn open(&self, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>>;
}

pub struct UnixFilesystem {
    pub name: Vec<u8>,
    pub local: bool,
    pub read_only: bool,
}

/// Override the safe std backend used by registered Unix VFSes.
pub fn install_builtin_unix_platform(platform: Arc<dyn UnixPlatform>) -> DbResult<()> {
    BUILTIN_PLATFORM.set(platform).map_err(|_| {
        DbError::new(
            ResultCode::MISUSE,
            "built-in Unix platform already installed",
        )
    })
}

/// Bind the ABI adapter's extension loader without replacing the registered VFS.
pub fn install_builtin_extension_loader(loader: Arc<dyn ExtensionLoader>) -> DbResult<()> {
    BUILTIN_LOADER.set(loader).map_err(|_| {
        DbError::new(
            ResultCode::MISUSE,
            "built-in extension loader already installed",
        )
    })
}

/// Configure the SQLite temporary-directory setting for all registered Unix VFSes.
/// `None` clears the setting and restores the normal directory search.
pub fn set_builtin_temp_directory(path: Option<PathBuf>) {
    *BUILTIN_TEMP_DIRECTORY
        .write()
        .expect("Unix temporary directory setting") = path;
}

/// Pluggable Unix services, including access to optional OS capabilities.
pub trait UnixPlatform: Send + Sync {
    /// For `Auto`, select the Unix locking method appropriate to the filesystem.
    fn database_locking(
        &self,
        path: &Path,
        file: &File,
        style: LockingStyle,
        read_only: bool,
    ) -> DbResult<Box<dyn UnixLocking>>;

    fn reusable_descriptor(&self, _path: &Path, _read_only: bool) -> Option<File> {
        None
    }

    /// Check access using the process's real credentials, as access(2) does.
    /// Return None to use the std-only check, which approximates access
    /// using effective credentials.
    fn access(
        &self,
        _path: &Path,
        _read: bool,
        _write: bool,
        _execute: bool,
    ) -> Option<io::Result<bool>> {
        None
    }

    /// The effective identity of the opener, not the owner of an open file.
    fn effective_uid(&self) -> Option<u32> {
        None
    }

    fn filesystem(&self, _file: &File) -> Option<io::Result<UnixFilesystem>> {
        None
    }

    /// Probe a one-byte POSIX read lock with F_GETLK, without acquiring it.
    fn supports_posix_locks(&self, _file: &File) -> Option<bool> {
        None
    }

    fn proxy_host_id(&self) -> io::Result<[u8; PROXY_HOSTIDLEN]> {
        Err(io::ErrorKind::Unsupported.into())
    }

    fn proxy_lock_directory(&self) -> io::Result<PathBuf> {
        Err(io::ErrorKind::Unsupported.into())
    }

    fn map_readonly(
        &self,
        _file: &File,
        _length: usize,
    ) -> io::Result<Option<Box<dyn FileMapping>>> {
        Ok(None)
    }

    /// Whether this backend permits the powersafe-overwrite assumption.
    fn supports_powersafe_overwrite(&self, _file: &File) -> bool {
        false
    }

    fn full_sync(&self, _file: &File) -> Option<io::Result<()>> {
        None
    }

    fn open_extension(&self, _path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
        Err(DbError::new(
            ResultCode::ERROR,
            "Unix dynamic loader is unavailable",
        ))
    }

    fn database_locking_with_uri(
        &self,
        path: &Path,
        file: &File,
        style: LockingStyle,
        read_only: bool,
        _read_only_shm: bool,
    ) -> DbResult<Box<dyn UnixLocking>> {
        self.database_locking(path, file, style, read_only)
    }
}

/// Native Unix VFS.
///
/// The built-in file locks use `/tmp` for inode-keyed rollback lock files,
/// falling back to the database directory if creating a gate there is denied.
/// An explicit `SQLITE_VFS_LOCK_DIR` selects an existing absolute directory
/// instead. All processes that need to rendezvous across directories must be
/// able to use the same shared lock directory.
pub struct UnixVfs {
    pub(super) name: &'static [u8],
    style: LockingStyle,
    platform: Option<Arc<dyn UnixPlatform>>,
    pub(super) builtin: bool,
    fault_hooks: Option<Arc<Faults>>,
    pub(super) temp_dir: Option<PathBuf>,
}

impl Default for UnixVfs {
    fn default() -> Self {
        Self::new(
            b"unix",
            if cfg!(target_os = "macos") {
                LockingStyle::Auto
            } else {
                LockingStyle::Posix
            },
        )
    }
}

impl UnixVfs {
    pub fn new(name: &'static [u8], style: LockingStyle) -> Self {
        Self {
            name,
            style,
            platform: None,
            builtin: false,
            fault_hooks: None,
            temp_dir: None,
        }
    }

    pub fn with_platform(mut self, platform: Arc<dyn UnixPlatform>) -> Self {
        self.platform = Some(platform);
        self
    }

    pub fn with_faults(mut self, hooks: Arc<Faults>) -> Self {
        self.fault_hooks = Some(hooks);
        self
    }

    pub fn with_temp_dir(mut self, path: PathBuf) -> Self {
        self.temp_dir = Some(path);
        self
    }

    pub(super) fn platform_override(&self) -> Option<&Arc<dyn UnixPlatform>> {
        self.platform
            .as_ref()
            .or_else(|| self.builtin.then(|| BUILTIN_PLATFORM.get()).flatten())
    }

    fn platform(&self) -> &Arc<dyn UnixPlatform> {
        self.platform_override().unwrap_or(&STD_PLATFORM)
    }

    fn simulate_io(&self, code: ResultCode) -> DbResult<()> {
        if let Some(hooks) = &self.fault_hooks {
            hooks.io(code)?;
        }
        Ok(())
    }

    fn unix_open(
        &self,
        name: Option<&FileName>,
        mut flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        validate_open(name, flags)?;
        let kind = flags.file_type();
        let main_db = kind == OpenFlags::MAIN_DB;
        let platform = self.platform();
        let pid = std::process::id();
        if RANDOMNESS_PID.swap(pid, Ordering::Relaxed) != pid {
            sqlite3_randomness(None, None)?;
        }
        let read_only = flags.contains(OpenFlags::READ_ONLY);
        let delete = flags.contains(OpenFlags::DELETE_ON_CLOSE);
        let new_journal = flags.contains(OpenFlags::CREATE)
            && matches!(
                kind,
                OpenFlags::MAIN_JOURNAL | OpenFlags::SUPER_JOURNAL | OpenFlags::WAL
            );

        let (file, path) = match name {
            Some(name) => {
                let path = Path::new(OsStr::from_bytes(&name.path));
                let permissions = find_create_file_mode(name, flags)?;
                let mode = permissions.map(|permissions| permissions.mode);
                let file = match Self::open_named(platform, path, flags, mode, main_db) {
                    Ok(file) => file,
                    Err(error)
                        if new_journal
                            && error.raw_os_error() == Some(EACCES)
                            && system_stat(path).is_err() =>
                    {
                        return Err(report(READONLY_DIRECTORY, "open", Some(path), &error));
                    }
                    Err(error)
                        if !read_only
                            && !flags.contains(OpenFlags::EXCLUSIVE)
                            && error.kind() != io::ErrorKind::IsADirectory =>
                    {
                        flags = flags.read_only();
                        Self::open_named(platform, path, flags, mode, main_db).map_err(|error| {
                            report(ResultCode::CANTOPEN, "open", Some(path), &error)
                        })?
                    }
                    Err(error) => {
                        return Err(report(ResultCode::CANTOPEN, "open", Some(path), &error))
                    }
                };
                if matches!(kind, OpenFlags::WAL | OpenFlags::MAIN_JOURNAL) {
                    if let Some((uid, gid)) = permissions.and_then(|permissions| permissions.owner)
                    {
                        robust_fchown(&file, uid, gid, platform.effective_uid());
                    }
                }
                (file, path.to_path_buf())
            }
            None => self.open_temporary()?,
        };
        if delete {
            let _ = system_unlink(&path);
        }
        let filesystem = platform
            .filesystem(&file)
            .transpose()
            .map_err(|error| report(IOERR_ACCESS, "fstatfs", Some(&path), &error))?;
        let use_proxy = main_db && self.use_proxy(filesystem.as_ref(), flags);
        let read_only_shm = flags.contains(OpenFlags::URI)
            && name.is_some_and(|name| {
                name.parameters
                    .iter()
                    .find(|(key, _)| key.as_ref() == b"readonly_shm")
                    .is_some_and(|(_, value)| {
                        [b"yes".as_slice(), b"true", b"on"]
                            .iter()
                            .any(|boolean| value.eq_ignore_ascii_case(boolean))
                            || (value.first().is_some_and(u8::is_ascii_digit) && atoi(value) != 0)
                    })
            });
        let mut file =
            self.fill_in_unix_file(file, path, flags, new_journal, filesystem, read_only_shm)?;
        if use_proxy {
            file.set_lock_proxy(Some(Path::new(":auto:")))?;
        }
        Ok((Box::new(part_01::UnixIoFile::new(file, self, name)), flags))
    }

    fn open_named(
        platform: &Arc<dyn UnixPlatform>,
        path: &Path,
        flags: OpenFlags,
        mode: Option<u32>,
        main_db: bool,
    ) -> io::Result<File> {
        if main_db && !flags.contains(OpenFlags::EXCLUSIVE) {
            if let Some(file) =
                platform.reusable_descriptor(path, flags.contains(OpenFlags::READ_ONLY))
            {
                return Ok(file);
            }
        }
        robust_open(path, flags, mode)
    }

    fn fill_in_unix_file(
        &self,
        file: File,
        path: PathBuf,
        flags: OpenFlags,
        dirsync: bool,
        filesystem: Option<UnixFilesystem>,
        read_only_shm: bool,
    ) -> DbResult<UnixFile> {
        let platform = self.platform();
        let style = if self.style == LockingStyle::Proxy {
            LockingStyle::Auto
        } else {
            self.style
        };
        let style = select_locking_style(style, platform.as_ref(), &file, filesystem.as_ref());
        let locking = Self::select_locking(platform, &file, &path, flags, style, read_only_shm)?;
        let opened_inode = opened_inode(&locking, &file, &path)?;
        let mmap_limit = {
            let config = SQLITE3_CONFIG.read().expect("SQLite configuration");
            config.mmap_size.clamp(0, config.max_mmap_size.max(0)) as u64
        };
        if let Some(faults) = &self.fault_hooks {
            faults.opened();
        }
        Ok(UnixFile {
            file: Some(file),
            opened_inode,
            released: false,
            path,
            locking,
            dirsync,
            last_errno: 0,
            faults: self.fault_hooks.clone(),
            platform: Arc::clone(platform),
            mapping: None,
            mmap_limit,
            proxy: None,
            open_flags: flags,
            style,
            read_only_shm,
            read_only_filesystem: filesystem.is_some_and(|filesystem| filesystem.read_only),
        })
    }

    fn select_locking(
        platform: &Arc<dyn UnixPlatform>,
        file: &File,
        path: &Path,
        flags: OpenFlags,
        style: LockingStyle,
        read_only_shm: bool,
    ) -> DbResult<Locking> {
        Ok(match (flags.file_type(), style) {
            (kind, _) if kind != OpenFlags::MAIN_DB => Locking::None,
            (_, LockingStyle::None) => Locking::None,
            (_, LockingStyle::DotFile) => Locking::DotFile(
                path_with_suffix(path, part_01::DOTLOCK_SUFFIX),
                LockLevel::None,
            ),
            (_, LockingStyle::Flock) => Locking::Flock(LockLevel::None),
            (_, style) => Locking::Platform(platform.database_locking_with_uri(
                path,
                file,
                style,
                flags.contains(OpenFlags::READ_ONLY),
                read_only_shm,
            )?),
        })
    }

    fn use_proxy(&self, filesystem: Option<&UnixFilesystem>, flags: OpenFlags) -> bool {
        if self.style == LockingStyle::Proxy {
            return true;
        }
        if !cfg!(target_os = "macos") || !flags.contains(OpenFlags::AUTO_PROXY) {
            return false;
        }
        if let Some(force) = env::var_os("SQLITE_FORCE_PROXY_LOCKING") {
            return atoi(force.as_bytes()) > 0;
        }
        filesystem.is_some_and(|filesystem| !filesystem.local)
    }

    fn open_temporary(&self) -> DbResult<(File, PathBuf)> {
        self.simulate_io(ResultCode::IOERR)?;
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE;
        for dir in Self::temp_directories(self.temp_dir.clone(), self.builtin) {
            if !system_stat(&dir).is_ok_and(|metadata| metadata.is_dir())
                || self
                    .platform_override()
                    .and_then(|platform| platform.access(&dir, false, true, true))
                    .is_some_and(|result| !result.is_ok_and(|accessible| accessible))
            {
                continue;
            }
            // With std, creating the actual temporary file checks write and
            // search permission without a separate, racy directory probe.
            for attempt in 0..=10 {
                let path = self.temp_name(&dir)?;
                match robust_open(&path, flags, Some(0o600)) {
                    Ok(file) => return Ok((file, path)),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                        if attempt == 10 {
                            return Err(DbError::new(
                                ResultCode::ERROR,
                                "temporary filename collision limit",
                            ));
                        }
                    }
                    Err(error)
                        if matches!(
                            error.kind(),
                            io::ErrorKind::PermissionDenied
                                | io::ErrorKind::NotFound
                                | io::ErrorKind::ReadOnlyFilesystem
                        ) =>
                    {
                        break
                    }
                    Err(error) => {
                        return Err(report(
                            ResultCode::CANTOPEN,
                            "open temporary file",
                            Some(&path),
                            &error,
                        ))
                    }
                }
            }
        }
        Err(DbError::new(
            IOERR_GETTEMPPATH,
            "no writable SQLite temporary directory",
        ))
    }

    pub(super) fn temp_directories(
        configured: Option<PathBuf>,
        builtin: bool,
    ) -> impl Iterator<Item = PathBuf> {
        let configured = configured.or_else(|| {
            if builtin {
                BUILTIN_TEMP_DIRECTORY
                    .read()
                    .expect("Unix temporary directory setting")
                    .clone()
            } else {
                None
            }
        });
        [
            configured,
            env::var_os("SQLITE_TMPDIR").map(PathBuf::from),
            env::var_os("TMPDIR").map(PathBuf::from),
            Some(PathBuf::from("/var/tmp")),
            Some(PathBuf::from("/usr/tmp")),
            Some(PathBuf::from("/tmp")),
            Some(PathBuf::from(".")),
        ]
        .into_iter()
        .flatten()
    }

    pub(super) fn temp_candidate(&self, dir: &Path) -> DbResult<PathBuf> {
        let mut bytes = [0; size_of::<u64>()];
        sqlite3_randomness(Some(&DefaultVfsEntropy), Some(&mut bytes))?;
        let name = format!("{SQLITE_TEMP_FILE_PREFIX}{:x}", u64::from_ne_bytes(bytes));
        Ok(path_with_suffix(dir, &format!("/{name}")))
    }

    fn temp_name(&self, dir: &Path) -> DbResult<PathBuf> {
        let path = self.temp_candidate(dir)?;
        if path.as_os_str().as_bytes().len() + 2 > self.max_pathname() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "temporary filename is too long",
            ));
        }
        Ok(path)
    }

    fn check_access(&self, path: &Path, write: bool) -> bool {
        match self
            .platform_override()
            .and_then(|platform| platform.access(path, true, write, false))
        {
            Some(result) => result.is_ok_and(|accessible| accessible),
            None => system_access(
                path,
                if write {
                    Access::ReadWrite
                } else {
                    Access::ReadOnly
                },
            ),
        }
    }
}

struct DefaultVfsEntropy;

impl EntropySource for DefaultVfsEntropy {
    fn fill_entropy(&self, output: &mut [u8]) -> DbResult<()> {
        if let Some(default) = vfs_find(None)? {
            VfsEntropy(default.as_ref()).fill_entropy(output)
        } else {
            output.fill(0);
            Ok(())
        }
    }
}

impl Vfs for UnixVfs {
    fn name(&self) -> &[u8] {
        self.name
    }

    fn version(&self) -> u8 {
        3
    }

    fn max_pathname(&self) -> usize {
        UNIX_MAX_PATHNAME
    }

    fn open(
        &self,
        path: Option<&FileName>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        self.unix_open(path, flags)
    }

    fn delete(&self, path: &Path, sync_directory: bool) -> DbResult<()> {
        self.simulate_io(IOERR_DELETE)?;
        system_unlink(path).map_err(|error| {
            if error.kind() == io::ErrorKind::NotFound {
                DbError::new(IOERR_DELETE_NOENT, "file to delete does not exist")
            } else {
                report(IOERR_DELETE, "unlink", Some(path), &error)
            }
        })?;
        if sync_directory {
            sync_parent(path)?;
        }
        Ok(())
    }

    fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
        self.simulate_io(IOERR_ACCESS)?;
        if mode == Access::Exists {
            return Ok(
                system_stat(path).is_ok_and(|metadata| !metadata.is_file() || metadata.len() > 0)
            );
        }
        Ok(self.check_access(path, mode == Access::ReadWrite))
    }

    fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
        DbPath::resolve(path, capacity)
    }

    fn dl_open(&self, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
        if let Some(loader) = self.builtin.then(|| BUILTIN_LOADER.get()).flatten() {
            return loader.open(path);
        }
        self.platform().open_extension(path)
    }

    fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
        output.fill(0);
        let pid = std::process::id();
        RANDOMNESS_PID.store(pid, Ordering::Relaxed);
        match system_open(Path::new("/dev/urandom"), OpenOptions::new().read(true)) {
            Ok(mut file) => {
                // xRandomness returns the requested length even if read fails.
                let _ = system_read(&mut file, output);
                Ok(output.len())
            }
            Err(_) => {
                let seconds = i64::try_from(unix_millis(SystemTime::now()).div_euclid(1000))
                    .map_err(|_| {
                        DbError::new(ResultCode::ERROR, "system time outside Unix range")
                    })?;
                let mut seed = [0; size_of::<i64>() + size_of::<u32>()];
                seed[..8].copy_from_slice(&seconds.to_ne_bytes());
                seed[8..].copy_from_slice(&pid.to_ne_bytes());
                let len = output.len().min(seed.len());
                output[..len].copy_from_slice(&seed[..len]);
                Ok(len)
            }
        }
    }

    fn sleep(&self, duration: Duration) -> Duration {
        std::thread::sleep(duration);
        duration
    }

    fn current_time(&self) -> DbResult<f64> {
        julian_millis(SystemTime::now()).map(|value| value as f64 / 86_400_000.0)
    }

    fn current_time_int64(&self) -> Option<DbResult<i64>> {
        Some(julian_millis(SystemTime::now()))
    }

    fn last_error(&self) -> i32 {
        io::Error::last_os_error()
            .raw_os_error()
            .unwrap_or_default()
    }

    fn faults(&self) -> Option<&Arc<Faults>> {
        self.fault_hooks.as_ref()
    }
}

pub(crate) fn register_builtins(registry: &mut VfsRegistry) -> DbResult<()> {
    // Keep builtin identities stable across OS shutdown and reinitialization.
    type Builtin = (&'static [u8], Arc<dyn Vfs>);
    static BUILTINS: std::sync::LazyLock<Vec<Builtin>> = std::sync::LazyLock::new(|| {
        let builtin = |mut vfs: UnixVfs| -> Builtin {
            vfs.builtin = true;
            (vfs.name, Arc::new(vfs))
        };
        let mut vfs = vec![
            builtin(UnixVfs::default()),
            builtin(UnixVfs::new(b"unix-none", LockingStyle::None)),
            builtin(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile)),
            builtin(UnixVfs::new(b"unix-excl", LockingStyle::Exclusive)),
        ];
        if cfg!(target_os = "macos") {
            for (name, style) in [
                (b"unix-posix".as_slice(), LockingStyle::Posix),
                (b"unix-flock".as_slice(), LockingStyle::Flock),
                (b"unix-afp".as_slice(), LockingStyle::Afp),
                (b"unix-nfs".as_slice(), LockingStyle::Nfs),
                (b"unix-proxy".as_slice(), LockingStyle::Proxy),
            ] {
                vfs.push(builtin(UnixVfs::new(name, style)));
            }
        }
        vfs
    });
    for (index, (name, vfs)) in BUILTINS.iter().enumerate() {
        registry.register_named(Arc::clone(vfs), name, index == 0)?;
    }
    Ok(())
}

fn validate_open(name: Option<&FileName>, flags: OpenFlags) -> DbResult<()> {
    let read_only = flags.contains(OpenFlags::READ_ONLY);
    let read_write = flags.contains(OpenFlags::READ_WRITE);
    let create = flags.contains(OpenFlags::CREATE);
    let exclusive = flags.contains(OpenFlags::EXCLUSIVE);
    let delete = flags.contains(OpenFlags::DELETE_ON_CLOSE);
    let kind = flags.file_type();
    let persistent = matches!(
        kind,
        OpenFlags::MAIN_DB | OpenFlags::MAIN_JOURNAL | OpenFlags::SUPER_JOURNAL | OpenFlags::WAL
    );
    if read_only == read_write
        || (create && !read_write)
        || ((exclusive || delete) && !create)
        || (persistent && (delete || name.is_none()))
        || (name.is_none() && !(delete && exclusive))
        || !matches!(
            kind,
            OpenFlags::MAIN_DB
                | OpenFlags::TEMP_DB
                | OpenFlags::TRANSIENT_DB
                | OpenFlags::MAIN_JOURNAL
                | OpenFlags::TEMP_JOURNAL
                | OpenFlags::SUBJOURNAL
                | OpenFlags::SUPER_JOURNAL
                | OpenFlags::WAL
        )
    {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "invalid Unix VFS open flags",
        ));
    }
    if name.is_some_and(|name| name.path.contains(&0)) {
        return Err(DbError::new(
            ResultCode::CANTOPEN,
            "Unix filename contains NUL",
        ));
    }
    Ok(())
}

fn select_locking_style(
    style: LockingStyle,
    platform: &dyn UnixPlatform,
    file: &File,
    filesystem: Option<&UnixFilesystem>,
) -> LockingStyle {
    if style != LockingStyle::Auto {
        return style;
    }
    let name = match filesystem {
        Some(filesystem) if filesystem.read_only => return LockingStyle::None,
        Some(filesystem) => filesystem.name.as_slice(),
        None => b"",
    };
    match name {
        b"hfs" | b"ufs" => LockingStyle::Posix,
        b"afpfs" | b"smbfs" => LockingStyle::Afp,
        b"webdav" => LockingStyle::None,
        _ => match platform.supports_posix_locks(file) {
            Some(true) if name == b"nfs" => LockingStyle::Nfs,
            Some(true) => LockingStyle::Posix,
            Some(false) => LockingStyle::DotFile,
            None => LockingStyle::Auto,
        },
    }
}

#[derive(Clone, Copy)]
struct CreateMode {
    mode: u32,
    owner: Option<(u32, u32)>,
}

fn mode_from_metadata(metadata: fs::Metadata) -> Option<CreateMode> {
    let mode = metadata.mode() & 0o777;
    (mode != 0).then(|| CreateMode {
        mode,
        owner: Some((metadata.uid(), metadata.gid())),
    })
}

fn get_file_mode(path: &Path) -> DbResult<Option<CreateMode>> {
    system_stat(path)
        .map(mode_from_metadata)
        .map_err(|error| report(IOERR_FSTAT, "stat", Some(path), &error))
}

fn find_create_file_mode(name: &FileName, flags: OpenFlags) -> DbResult<Option<CreateMode>> {
    if matches!(flags.file_type(), OpenFlags::WAL | OpenFlags::MAIN_JOURNAL) {
        if let Some(index) = name.path.iter().rposition(|&b| b == b'-' || b == b'.') {
            if index != 0 && name.path[index] == b'-' {
                return get_file_mode(Path::new(OsStr::from_bytes(&name.path[..index])));
            }
        }
    } else if flags.contains(OpenFlags::DELETE_ON_CLOSE) {
        return Ok(Some(CreateMode {
            mode: 0o600,
            owner: None,
        }));
    } else if flags.contains(OpenFlags::URI) {
        if let Some((_, modeof)) = name
            .parameters
            .iter()
            .find(|(key, _)| key.as_ref() == b"modeof")
        {
            if let Ok(metadata) = system_stat(Path::new(OsStr::from_bytes(modeof))) {
                return Ok(mode_from_metadata(metadata));
            }
        }
    }
    Ok(None)
}

pub(super) fn path_with_suffix(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_os_string();
    name.push(suffix);
    name.into()
}

fn sync_parent(path: &Path) -> DbResult<()> {
    // Like unixDelete(), a directory that cannot be opened is not synced.
    if let Ok(Some(directory)) = system_open_directory(path) {
        retry(|| sync_directory(&directory))
            .map_err(|error| report(IOERR_DIR_FSYNC, "fsync directory", Some(path), &error))?;
    }
    Ok(())
}

pub(super) fn std_access(path: &Path, write: bool) -> bool {
    let Ok(metadata) = system_stat(path) else {
        return false;
    };
    if metadata.is_file() {
        // Check with the effective credentials, without creating or changing
        // the file. Do not block if the path is replaced with a FIFO.
        return retry(|| {
            OpenOptions::new()
                .read(true)
                .write(write)
                .custom_flags(O_NONBLOCK)
                .open(path)
        })
        .is_ok();
    }

    let directory = metadata.is_dir();
    if directory {
        let readable = retry(|| fs::read_dir(path)).is_ok();
        if !readable || !write {
            return readable;
        }
    }

    let required = if directory {
        0o2 // Directory read permission was checked by read_dir.
    } else if write {
        0o6
    } else {
        0o4
    };
    std_mode_access(path, &metadata, required)
}

pub(super) fn std_temp_dir_access(path: &Path, metadata: &fs::Metadata) -> bool {
    std_mode_access(path, metadata, 0o3) && retry(|| fs::metadata(path.join("."))).is_ok()
}

fn std_mode_access(path: &Path, metadata: &fs::Metadata, required: u32) -> bool {
    // Std cannot probe write access without changing the directory or opening
    // the file. Mode bits cannot account for all ACLs and mount restrictions.
    let (uid, gid) = match unix_file_credentials() {
        Ok(ids) => ids,
        Err(error) => {
            report(
                IOERR_ACCESS,
                "get Unix access credentials",
                Some(path),
                &error,
            );
            return false;
        }
    };
    if uid == 0 {
        return true;
    }
    let shift = if uid == metadata.uid() {
        6
    } else if gid == metadata.gid() {
        3
    } else {
        0
    };
    (metadata.mode() >> shift) & required == required
}

pub(super) fn unix_file_credentials() -> io::Result<(u32, u32)> {
    // The kernel records the creator's credentials on an unbound Unix socket.
    let socket = File::from(OwnedFd::from(UnixDatagram::unbound()?));
    let metadata = socket.metadata()?;
    Ok((metadata.uid(), metadata.gid()))
}

pub(super) fn report(
    code: ResultCode,
    operation: &str,
    path: Option<&Path>,
    error: &io::Error,
) -> DbError {
    let message = match path {
        Some(path) => format!("{operation} {}: {error}", path.display()),
        None => format!("{operation}: {error}"),
    };
    let sink = SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration")
        .log
        .clone();
    if let Some(sink) = sink {
        sink(code, message.as_bytes());
    }
    DbError::new(code, message)
}

fn unix_millis(time: SystemTime) -> i128 {
    match time.duration_since(UNIX_EPOCH) {
        Ok(duration) => duration.as_millis() as i128,
        Err(error) => {
            let duration = error.duration();
            -(duration.as_millis() as i128) - i128::from(duration.subsec_nanos() % 1_000_000 != 0)
        }
    }
}

fn julian_millis(time: SystemTime) -> DbResult<i64> {
    i64::try_from(i128::from(JULIAN_UNIX_EPOCH_MS) + unix_millis(time))
        .map_err(|_| DbError::new(ResultCode::ERROR, "system time outside Julian range"))
}

struct DbPath {
    bytes: Vec<u8>,
    capacity: usize,
    symlinks: usize,
}

impl DbPath {
    fn resolve(input: &Path, capacity: usize) -> DbResult<FullPath> {
        let mut path = Self {
            bytes: Vec::new(),
            capacity,
            symlinks: 0,
        };
        if !input.is_absolute() {
            let cwd = system_current_dir()
                .map_err(|error| report(ResultCode::CANTOPEN, "getcwd", Some(input), &error))?;
            if cwd.as_os_str().as_bytes().len() >= SQLITE_MAX_PATHLEN {
                return Err(DbError::new(
                    ResultCode::CANTOPEN,
                    "working directory is too long",
                ));
            }
            path.append_all(cwd.as_os_str().as_bytes())?;
        }
        path.append_all(input.as_os_str().as_bytes())?;
        if path.bytes.len() < 2 {
            return Err(DbError::new(
                ResultCode::CANTOPEN,
                "empty SQLite full pathname",
            ));
        }
        Ok(FullPath {
            path: OsString::from_vec(path.bytes).into(),
            resolved_symlink: path.symlinks != 0,
        })
    }

    fn append_all(&mut self, bytes: &[u8]) -> DbResult<()> {
        if bytes.contains(&0) {
            return Err(DbError::new(ResultCode::CANTOPEN, "pathname contains NUL"));
        }
        for element in bytes
            .split(|&byte| byte == b'/')
            .filter(|element| !element.is_empty())
        {
            self.append_one(element)?;
        }
        Ok(())
    }

    fn append_one(&mut self, element: &[u8]) -> DbResult<()> {
        match element {
            b"." => return Ok(()),
            b".." => {
                if let Some(slash) = self.bytes.iter().rposition(|&byte| byte == b'/') {
                    self.bytes.truncate(slash);
                }
                return Ok(());
            }
            _ => {}
        }
        let prior = self.bytes.len();
        if prior
            .checked_add(element.len())
            .and_then(|len| len.checked_add(2))
            .is_none_or(|len| len >= self.capacity)
        {
            return Err(DbError::new(
                ResultCode::CANTOPEN,
                "SQLite full pathname is too long",
            ));
        }
        self.bytes.try_reserve(element.len() + 1)?;
        self.bytes.push(b'/');
        self.bytes.extend_from_slice(element);
        let path = Path::new(OsStr::from_bytes(&self.bytes));
        match system_lstat(path) {
            Ok(metadata) if metadata.is_symlink() => {
                if self.symlinks > SQLITE_MAX_SYMLINK {
                    return Err(DbError::new(
                        ResultCode::CANTOPEN,
                        "too many symbolic links",
                    ));
                }
                self.symlinks += 1;
                let target = system_readlink(path).map_err(|error| {
                    report(ResultCode::CANTOPEN, "readlink", Some(path), &error)
                })?;
                let bytes = target.as_os_str().as_bytes();
                if bytes.is_empty() || bytes.len() >= SQLITE_MAX_PATHLEN {
                    return Err(DbError::new(
                        ResultCode::CANTOPEN,
                        "invalid symbolic link length",
                    ));
                }
                self.bytes
                    .truncate(if target.is_absolute() { 0 } else { prior });
                self.append_all(bytes)?;
            }
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(report(ResultCode::CANTOPEN, "lstat", Some(path), &error)),
        }
        Ok(())
    }
}

pub(super) enum Locking {
    None,
    DotFile(PathBuf, LockLevel),
    Flock(LockLevel),
    Platform(Box<dyn UnixLocking>),
}

impl Locking {
    fn close(self, file: Option<File>) -> DbResult<()> {
        match (self, file) {
            (Self::Platform(locking), Some(file)) => locking.close(file),
            (Self::Platform(locking), None) => locking.close_invalidated(),
            _ => Ok(()),
        }
    }
}

pub(super) enum UnixMapping {
    Platform(Box<dyn FileMapping>),
    Buffered(Vec<u8>),
}

pub(super) struct UnixFile {
    pub(super) file: Option<File>,
    pub(super) opened_inode: Option<u64>,
    released: bool,
    pub(super) path: PathBuf,
    pub(super) locking: Locking,
    pub(super) dirsync: bool,
    pub(super) last_errno: i32,
    pub(super) faults: Option<Arc<Faults>>,
    pub(super) platform: Arc<dyn UnixPlatform>,
    pub(super) mapping: Option<UnixMapping>,
    pub(super) mmap_limit: u64,
    pub(super) proxy: Option<ProxyLockingContext>,
    pub(super) open_flags: OpenFlags,
    pub(super) style: LockingStyle,
    read_only_shm: bool,
    read_only_filesystem: bool,
}

fn opened_inode(locking: &Locking, file: &File, path: &Path) -> DbResult<Option<u64>> {
    let Locking::Platform(locking) = locking else {
        return Ok(None);
    };
    if let Some(inode) = locking.opened_inode() {
        return Ok(Some(inode));
    }
    retry(|| file.metadata())
        .map(|stat| Some(stat.ino()))
        .map_err(|error| report(IOERR_FSTAT, "fstat", Some(path), &error))
}

impl UnixFile {
    pub(super) fn descriptor(&self) -> &File {
        self.file.as_ref().expect("open Unix descriptor")
    }

    pub(super) fn io_error(
        &mut self,
        code: ResultCode,
        operation: &str,
        error: &io::Error,
    ) -> DbError {
        self.last_errno = error.raw_os_error().unwrap_or(0);
        report(code, operation, Some(&self.path), error)
    }

    pub(super) fn fault(&self, code: ResultCode) -> DbResult<()> {
        if let Some(faults) = &self.faults {
            faults.io(code)?;
        }
        Ok(())
    }

    pub(super) fn lock_level(&self) -> LockLevel {
        if let Some(proxy) = &self.proxy {
            return proxy
                .lock
                .as_ref()
                .map_or(LockLevel::None, ProxyFile::level);
        }
        match &self.locking {
            Locking::Flock(level) | Locking::DotFile(_, level) => *level,
            Locking::Platform(locking) => locking.level(),
            _ => LockLevel::None,
        }
    }

    pub(super) fn release(&mut self) -> DbResult<()> {
        if std::mem::replace(&mut self.released, true) {
            return Ok(());
        }
        // Release scoped mappings before closing the resources that back them.
        self.mapping = None;
        let proxy = self.proxy.take().map_or(Ok(()), ProxyLockingContext::close);
        let unmap = self.shm_unmap(false);
        let unlock = if self.file.is_some() || matches!(self.locking, Locking::DotFile(..)) {
            self.unlock(LockLevel::None)
        } else {
            Ok(())
        };
        let close = std::mem::replace(&mut self.locking, Locking::None).close(self.file.take());
        if let Some(faults) = &self.faults {
            faults.closed();
        }
        proxy.and(unmap).and(unlock).and(close)
    }

    fn set_lock_proxy(&mut self, path: Option<&Path>) -> DbResult<()> {
        let Some(path) = path else {
            return if self.proxy.is_some() {
                Err(DbError::new(
                    ResultCode::ERROR,
                    "cannot disable proxy locking",
                ))
            } else {
                Ok(())
            };
        };
        let automatic = path == Path::new(":auto:");
        if let Some(proxy) = &mut self.proxy {
            if automatic || proxy.path.as_deref() == Some(path) {
                return Ok(());
            }
            if proxy
                .lock
                .as_ref()
                .is_some_and(|lock| lock.level() != LockLevel::None)
            {
                return Err(busy());
            }
            if path.as_os_str().is_empty() {
                return Ok(());
            }
            validate_proxy_path(path)?;
            if let Some(lock) = proxy.lock.take() {
                lock.close()?;
            }
            proxy.path = Some(path.to_owned());
            return Ok(());
        }
        if self.lock_level() != LockLevel::None {
            return Err(busy());
        }
        let platform = self.platform.as_ref();
        let requested = if automatic || path.as_os_str().is_empty() {
            None
        } else {
            validate_proxy_path(path)?;
            Some(path.to_owned())
        };
        let conch_path = proxy_conch_path(&self.path)?;
        let conch = match ProxyFile::open(platform, &conch_path, false) {
            Ok(file) => Some(file),
            Err(error)
                if error.code == ResultCode::CANTOPEN
                    && self.open_flags.contains(OpenFlags::READ_ONLY)
                    && matches!(conch_path.try_exists(), Ok(false))
                    && self.read_only_filesystem =>
            {
                None
            }
            Err(error) => return Err(error),
        };
        self.proxy = Some(ProxyLockingContext {
            conch,
            path: requested,
            lock: None,
        });
        Ok(())
    }

    pub(super) fn with_proxy<T>(
        &mut self,
        apply: impl FnOnce(Option<&mut ProxyFile>) -> DbResult<T>,
    ) -> DbResult<T> {
        let mut proxy = self.proxy.take().expect("configured proxy locking");
        let platform = self.platform.clone();
        let result = proxy
            .take_conch(platform.as_ref(), self)
            .and_then(|()| apply(proxy.lock.as_mut()));
        if let Some((_, locking)) = proxy.lock.as_mut().and_then(|lock| lock.handle.as_mut()) {
            record_lock_errno(&mut self.last_errno, locking.as_mut(), &result);
        }
        self.proxy = Some(proxy);
        result
    }

    fn reopen_proxy_database(&mut self) -> DbResult<()> {
        self.require_descriptor(ResultCode::CANTOPEN, "reopen database")?;
        let flags = self.open_flags;
        let file = UnixVfs::open_named(&self.platform, &self.path, flags, None, true)
            .map_err(|error| self.io_error(ResultCode::CANTOPEN, "reopen database", &error))?;
        let locking = UnixVfs::select_locking(
            &self.platform,
            &file,
            &self.path,
            flags,
            self.style,
            self.read_only_shm,
        )?;
        let opened_inode = opened_inode(&locking, &file, &self.path)?;
        self.mapping = None;
        self.opened_inode = opened_inode;
        let old_file = self.file.replace(file);
        std::mem::replace(&mut self.locking, locking).close(old_file)
    }

    pub(super) fn unix_mapfile(&mut self) -> DbResult<()> {
        self.mapping = None;
        if self.mmap_limit == 0 {
            return Ok(());
        }
        self.require_descriptor(IOERR_FSTAT, "fstat")?;
        let length = retry_fstat(self.descriptor())
            .map_err(|error| self.io_error(IOERR_FSTAT, "fstat", &error))?
            .len()
            .min(self.mmap_limit);
        if let Ok(length) = usize::try_from(length) {
            if length > 0 {
                let mapping = self.platform.map_readonly(self.descriptor(), length);
                match mapping {
                    Ok(Some(mapping)) => self.mapping = Some(UnixMapping::Platform(mapping)),
                    Ok(None) => self.mapping = Some(UnixMapping::Buffered(Vec::new())),
                    Err(error) => {
                        self.mmap_limit = 0;
                        report(ResultCode::OK, "mmap", Some(&self.path), &error);
                    }
                }
            }
        }
        Ok(())
    }
}

impl Drop for UnixFile {
    fn drop(&mut self) {
        let _ = self.release();
    }
}

impl UnixFile {
    pub(super) fn check_reserved_lock(&mut self) -> DbResult<bool> {
        if matches!(self.locking, Locking::None) && self.proxy.is_none() {
            return Ok(false);
        }
        self.fault(IOERR_CHECKRESERVEDLOCK)?;
        if self.proxy.is_some() {
            return self.with_proxy(|lock| lock.map_or(Ok(false), ProxyFile::check_reserved_lock));
        }
        if matches!(self.locking, Locking::Platform(_)) {
            self.require_descriptor(IOERR_CHECKRESERVEDLOCK, "check reserved lock")?;
        }
        match &mut self.locking {
            Locking::None | Locking::Flock(_) => Ok(false),
            Locking::DotFile(path, held) => {
                Ok(*held == LockLevel::None && system_access(path, Access::Exists))
            }
            Locking::Platform(locking) => {
                let file = self.file.as_ref().expect("open Unix descriptor");
                let result = locking.check_reserved_lock(file);
                record_lock_errno(&mut self.last_errno, locking.as_mut(), &result);
                result
            }
        }
    }

    pub(super) fn io_methods(&self) -> IoMethods {
        if self.proxy.is_some() {
            return IoMethods::V1;
        }
        match &self.locking {
            Locking::None => IoMethods::V3_NO_SHM,
            Locking::Platform(locking)
                if !matches!(self.style, LockingStyle::Afp | LockingStyle::Nfs) =>
            {
                let mut methods = locking.io_methods();
                methods.shared_memory &= methods.version >= 2;
                methods
            }
            _ => IoMethods::V1,
        }
    }

    pub(super) fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
        match control {
            FileControl::LockState(level) => *level = self.lock_level(),
            FileControl::GetLockProxyFile(path) => {
                if self.proxy.is_some() {
                    // This control is only a hint to try to acquire the conch.
                    let _ = self.with_proxy(|_| Ok(()));
                }
                *path = self.proxy.as_ref().map(|proxy| {
                    proxy
                        .path
                        .clone()
                        .unwrap_or_else(|| PathBuf::from(":auto: (not held)"))
                });
            }
            FileControl::SetLockProxyFile(path) => self.set_lock_proxy(path)?,
            FileControl::LastErrno(err) => *err = self.last_errno,
            FileControl::MmapSize(size) => {
                let requested = *size;
                *size = self.mmap_limit as i64;
                if requested >= 0 {
                    let max = SQLITE3_CONFIG
                        .read()
                        .expect("SQLite configuration")
                        .max_mmap_size
                        .max(0);
                    let mut limit = requested.min(max) as u64;
                    if usize::BITS < 64 {
                        limit &= 0x7fff_ffff;
                    }
                    if self.mmap_limit != limit {
                        self.mmap_limit = limit;
                        if self.mapping.take().is_some() {
                            self.unix_mapfile()?;
                        }
                    }
                }
            }
            _ => {
                return Err(DbError::new(
                    ResultCode::NOTFOUND,
                    "unknown Unix VFS file control",
                ))
            }
        }
        Ok(())
    }

    pub(super) fn shm_map(
        &mut self,
        page: u32,
        page_size: usize,
        extend: bool,
    ) -> DbResult<ShmMapping<'_>> {
        let supported = self.io_methods().shared_memory;
        match (&mut self.locking, supported) {
            (Locking::Platform(locking), true) => locking.shm_map(page, page_size, extend),
            _ => Err(DbError::new(
                IOERR_SHMMAP,
                "Unix locking style does not support WAL shared memory",
            )),
        }
    }

    pub(super) fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        lock.validate(slot, count)?;
        let supported = self.io_methods().shared_memory;
        match (&mut self.locking, supported) {
            (Locking::Platform(locking), true) => locking.shm_lock(slot, count, lock),
            _ => Err(DbError::new(
                IOERR_SHMLOCK,
                "Unix locking style does not support WAL shared memory",
            )),
        }
    }

    pub(super) fn shm_barrier(&self) {
        match (&self.locking, self.io_methods().shared_memory) {
            (Locking::Platform(locking), true) => locking.shm_barrier(),
            _ => std::sync::atomic::fence(Ordering::SeqCst),
        }
    }

    pub(super) fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
        let supported = self.io_methods().shared_memory;
        match (&mut self.locking, supported) {
            (Locking::Platform(locking), true) => locking.shm_unmap(delete),
            _ => Ok(()),
        }
    }

    pub(super) fn fetch(&mut self, offset: u64, len: usize) -> DbResult<Option<&[u8]>> {
        if self.mmap_limit == 0 {
            return Ok(None);
        }
        let Some(end) = offset.checked_add(len as u64) else {
            return Ok(None);
        };
        let Some(padded) = end.checked_add(FETCH_PADDING) else {
            return Ok(None);
        };
        if padded > self.mmap_limit {
            return Ok(None);
        }
        // A platform mapping may be an owned snapshot, not a coherent mapping.
        if !matches!(self.mapping, Some(UnixMapping::Buffered(_))) {
            self.unix_mapfile()?;
        }
        match &mut self.mapping {
            Some(UnixMapping::Platform(mapping)) if padded <= mapping.bytes().len() as u64 => {
                Ok(mapping.bytes().get(offset as usize..end as usize))
            }
            Some(UnixMapping::Buffered(bytes)) => {
                let file = self.file.as_ref().expect("open Unix descriptor");
                let file_len = file
                    .metadata()
                    .map_err(|error| {
                        self.last_errno = error.raw_os_error().unwrap_or(0);
                        report(IOERR_FSTAT, "fstat", Some(&self.path), &error)
                    })?
                    .len();
                if padded > file_len {
                    return Ok(None);
                }
                // A scoped fetch only needs the requested bytes. Read them
                // anew to observe writes through other file handles.
                bytes.try_reserve(len.saturating_sub(bytes.len()))?;
                bytes.resize(len, 0);
                match file.read_exact_at(bytes, offset) {
                    Ok(()) => Ok(Some(bytes)),
                    Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(None),
                    Err(error) => {
                        self.last_errno = error.raw_os_error().unwrap_or(0);
                        Err(report(IOERR_READ, "pread", Some(&self.path), &error))
                    }
                }
            }
            _ => Ok(None),
        }
    }

    pub(super) fn unfetch(&mut self) -> DbResult<()> {
        self.mapping = None;
        Ok(())
    }
}

pub(super) fn checked_offset(offset: u64, delta: usize, code: ResultCode) -> DbResult<u64> {
    offset
        .checked_add(delta as u64)
        .filter(|&value| value <= i64::MAX as u64)
        .ok_or_else(|| DbError::new(code, "Unix file offset out of range"))
}

pub(super) struct ProxyFile {
    path: PathBuf,
    handle: Option<(File, Box<dyn UnixLocking>)>,
    read_only: bool,
}

impl ProxyFile {
    fn open(platform: &dyn UnixPlatform, path: &Path, lock_file: bool) -> DbResult<Self> {
        validate_proxy_path(path)?;
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE;
        let mut opened = platform
            .reusable_descriptor(path, false)
            .map_or_else(|| robust_open(path, flags, None), Ok);
        if lock_file
            && opened
                .as_ref()
                .is_err_and(|error| error.kind() == io::ErrorKind::NotFound)
        {
            if let Some(parent) = path
                .parent()
                .filter(|parent| !parent.as_os_str().is_empty())
            {
                if DirBuilder::new()
                    .recursive(true)
                    .mode(0o755)
                    .create(parent)
                    .is_ok()
                {
                    opened = robust_open(path, flags, None);
                }
            }
        }
        let read_only = opened.is_err();
        let file = opened
            .or_else(|_| {
                platform
                    .reusable_descriptor(path, true)
                    .map_or_else(|| robust_open(path, OpenFlags::READ_ONLY, None), Ok)
            })
            .map_err(|error| {
                let code = if lock_file {
                    ResultCode::BUSY
                } else {
                    match error.raw_os_error() {
                        Some(EACCES) => ResultCode::PERM,
                        Some(EIO) => IOERR_LOCK,
                        _ => ResultCode::CANTOPEN,
                    }
                };
                report(code, "open proxy file", Some(path), &error)
            })?;
        Self::attach(platform, path, file, read_only)
    }

    fn attach(
        platform: &dyn UnixPlatform,
        path: &Path,
        file: File,
        read_only: bool,
    ) -> DbResult<Self> {
        let locking = platform.database_locking(path, &file, LockingStyle::Auto, read_only)?;
        Ok(Self {
            path: path.to_owned(),
            handle: Some((file, locking)),
            read_only,
        })
    }

    fn file(&self) -> &File {
        &self.handle.as_ref().expect("open proxy file").0
    }

    fn level(&self) -> LockLevel {
        self.handle.as_ref().expect("open proxy file").1.level()
    }

    pub(super) fn lock(&mut self, level: LockLevel) -> DbResult<()> {
        let (file, locking) = self.handle.as_mut().expect("open proxy file");
        locking.lock(file, level)
    }

    pub(super) fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
        let (file, locking) = self.handle.as_mut().expect("open proxy file");
        locking.unlock(file, level)
    }

    fn check_reserved_lock(&mut self) -> DbResult<bool> {
        let (file, locking) = self.handle.as_mut().expect("open proxy file");
        locking.check_reserved_lock(file)
    }

    fn release(&mut self) -> DbResult<()> {
        let Some((file, mut locking)) = self.handle.take() else {
            return Ok(());
        };
        let unlock = locking.unlock(&file, LockLevel::None);
        unlock.and(locking.close(file))
    }

    fn close(mut self) -> DbResult<()> {
        self.release()
    }

    fn read_conch(
        &self,
        buffer: &mut [u8; PROXY_MAXCONCHLEN],
        code: ResultCode,
    ) -> DbResult<usize> {
        let mut filled = 0;
        while filled < buffer.len() {
            let count = retry(|| self.file().read_at(&mut buffer[filled..], filled as u64))
                .map_err(|error| report(code, "read conch", Some(&self.path), &error))?;
            if count == 0 {
                break;
            }
            filled += count;
        }
        Ok(filled)
    }

    fn lock_conch(
        &mut self,
        platform: &dyn UnixPlatform,
        host: [u8; PROXY_HOSTIDLEN],
        level: LockLevel,
    ) -> DbResult<()> {
        let mut original_mtime = None;
        for attempt in 0..3 {
            match self.lock(level) {
                Err(error) if error.code == ResultCode::BUSY => {}
                result => return result,
            }
            let mtime = self
                .file()
                .metadata()
                .and_then(|metadata| metadata.modified())
                .map_err(|error| report(IOERR_LOCK, "stat conch", Some(&self.path), &error))?;
            if attempt == 0 {
                original_mtime = Some(mtime);
                std::thread::sleep(Duration::from_millis(500));
                continue;
            }
            if original_mtime != Some(mtime) {
                return Err(busy());
            }
            let mut buffer = [0; PROXY_MAXCONCHLEN];
            let len = self.read_conch(&mut buffer, IOERR_LOCK)?;
            if !ConchRecord::parse(&buffer[..len]).is_some_and(|record| record.host_id == host)
                || self
                    .handle
                    .as_ref()
                    .expect("open conch")
                    .1
                    .has_other_shared_locks()
                    != Some(false)
            {
                return Err(busy());
            }
            if attempt == 1 {
                std::thread::sleep(Duration::from_secs(10));
                continue;
            }
            self.break_conch(platform, &buffer[..len])?;
            if level == LockLevel::Exclusive {
                self.lock(LockLevel::Shared)?;
            }
            return self.lock(level);
        }
        unreachable!("bounded conch lock attempts")
    }

    fn break_conch(&mut self, platform: &dyn UnixPlatform, record: &[u8]) -> DbResult<()> {
        let mut path = self.path.as_os_str().as_bytes().to_vec();
        path.truncate(path.len() - b"conch".len());
        path.extend_from_slice(b"break");
        let temp = PathBuf::from(OsString::from_vec(path));
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE;
        let file = robust_open(&temp, flags, None).map_err(|error| {
            report(
                ResultCode::BUSY,
                "create conch replacement",
                Some(&temp),
                &error,
            )
        })?;
        let replacement = match Self::attach(platform, &self.path, file, false) {
            Ok(file) => file,
            Err(error) => {
                let _ = fs::remove_file(&temp);
                return Err(error);
            }
        };
        if let Err(error) = replacement
            .file()
            .write_all_at(record, 0)
            .and_then(|()| fs::rename(&temp, &self.path))
        {
            let _ = fs::remove_file(&temp);
            return Err(report(
                ResultCode::BUSY,
                "replace stale conch",
                Some(&self.path),
                &error,
            ));
        }
        std::mem::replace(self, replacement).close()
    }
}

impl Drop for ProxyFile {
    fn drop(&mut self) {
        let _ = self.release();
    }
}

pub(super) struct ProxyLockingContext {
    conch: Option<ProxyFile>,
    path: Option<PathBuf>,
    lock: Option<ProxyFile>,
}

impl ProxyLockingContext {
    fn take_conch(&mut self, platform: &dyn UnixPlatform, db: &mut UnixFile) -> DbResult<()> {
        let Some(conch) = &mut self.conch else {
            return Ok(()); // Missing conch on a read-only filesystem.
        };
        if self.lock.is_some() {
            return Ok(());
        }
        db.require_descriptor(IOERR_LOCK, "take proxy conch")?;
        let host = platform
            .proxy_host_id()
            .map_err(|error| db.io_error(ResultCode::IOERR, "get proxy host ID", &error))?;
        let result = Self::open_proxy(conch, self.path.as_deref(), platform, db, host);
        match result {
            Ok(lock) => {
                self.path = Some(lock.path.clone());
                self.lock = Some(lock);
                Ok(())
            }
            Err(error) => {
                let _ = conch.unlock(LockLevel::None);
                Err(error)
            }
        }
    }

    fn open_proxy(
        conch: &mut ProxyFile,
        requested: Option<&Path>,
        platform: &dyn UnixPlatform,
        db: &mut UnixFile,
        host: [u8; PROXY_HOSTIDLEN],
    ) -> DbResult<ProxyFile> {
        conch.lock_conch(platform, host, LockLevel::Shared)?;
        let mut buffer = [0; PROXY_MAXCONCHLEN];
        let len = conch.read_conch(&mut buffer, IOERR_READ)?;
        let record = ConchRecord::parse(&buffer[..len]);
        let same_host = record.as_ref().filter(|record| record.host_id == host);
        if let Some(record) = same_host {
            if let Some(requested) = requested {
                let stored = &buffer[PROXY_PATHINDEX..len];
                let requested_bytes = requested.as_os_str().as_bytes();
                let matches = if stored.contains(&0) {
                    requested == record.lock_path
                } else {
                    requested_bytes.starts_with(stored)
                };
                if matches {
                    db.reopen_proxy_database()?;
                    return ProxyFile::open(platform, requested, true);
                }
            } else {
                let bytes = record.lock_path.as_os_str().as_bytes();
                let old_path = Path::new(OsStr::from_bytes(
                    &bytes[..bytes.len().min(SQLITE_MAX_PATHLEN - 1)],
                ));
                db.reopen_proxy_database()?;
                match ProxyFile::open(platform, old_path, true) {
                    Err(error) if error.code != ResultCode::NOMEM => {}
                    result => return result,
                }
            }
        }
        if conch.read_only {
            return Err(busy());
        }
        let auto_path;
        let path = if let Some(path) = requested {
            path
        } else {
            let directory = platform
                .proxy_lock_directory()
                .map_err(|error| db.io_error(IOERR_LOCK, "get proxy lock directory", &error))?;
            auto_path = proxy_auto_lock_path(&directory, &db.path, SQLITE_MAX_PATHLEN)?;
            &auto_path
        };
        let now = SystemTime::now();
        let _ = conch
            .file()
            .set_times(FileTimes::new().set_accessed(now).set_modified(now));
        if same_host.is_some()
            && conch
                .handle
                .as_ref()
                .expect("open conch")
                .1
                .has_other_shared_locks()
                == Some(true)
        {
            return Err(busy());
        }
        conch.lock_conch(platform, host, LockLevel::Exclusive)?;
        let bytes = ConchRecord {
            host_id: host,
            lock_path: path,
        }
        .encode()?;
        let _ = robust_ftruncate(conch.file(), bytes.len() as u64);
        let write = retry(|| conch.file().write_all_at(&bytes, 0))
            .map_err(|error| db.io_error(IOERR_WRITE, "write conch", &error));
        let _ = retry(|| conch.file().sync_all());
        if write.is_ok() && record.is_none() {
            if let Ok(metadata) = db.descriptor().metadata() {
                let _ = conch
                    .file()
                    .set_permissions(fs::Permissions::from_mode(metadata.mode() & 0o666));
            }
        }
        let downgrade = conch.unlock(LockLevel::Shared);
        write.and(downgrade)?;
        db.reopen_proxy_database()?;
        ProxyFile::open(platform, path, true)
    }

    fn close(self) -> DbResult<()> {
        let lock = self.lock.map_or(Ok(()), ProxyFile::close);
        lock.and(self.conch.map_or(Ok(()), ProxyFile::close))
    }
}

fn validate_proxy_path(path: &Path) -> DbResult<()> {
    let bytes = path.as_os_str().as_bytes();
    if bytes.is_empty() || bytes.contains(&0) || bytes.len() >= SQLITE_MAX_PATHLEN {
        return Err(DbError::new(IOERR_LOCK, "invalid proxy lock pathname"));
    }
    Ok(())
}

/// The byte-valued v2 conch header and the path written by proxy locking.
#[derive(Debug, PartialEq, Eq)]
pub struct ConchRecord<'a> {
    pub host_id: [u8; PROXY_HOSTIDLEN],
    pub lock_path: &'a Path,
}

impl<'a> ConchRecord<'a> {
    pub fn parse(bytes: &'a [u8]) -> Option<Self> {
        if bytes.first() != Some(&PROXY_CONCHVERSION)
            || !(PROXY_PATHINDEX + 1..=PROXY_MAXCONCHLEN).contains(&bytes.len())
        {
            return None;
        }
        let host_id = bytes[PROXY_HEADERLEN..PROXY_PATHINDEX].try_into().ok()?;
        let path = &bytes[PROXY_PATHINDEX..];
        let path = &path[..path.iter().position(|&b| b == 0).unwrap_or(path.len())];
        Some(Self {
            host_id,
            lock_path: Path::new(OsStr::from_bytes(path)),
        })
    }

    pub fn encode(&self) -> DbResult<Vec<u8>> {
        validate_proxy_path(self.lock_path)?;
        let path = self.lock_path.as_os_str().as_bytes();
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(PROXY_PATHINDEX + path.len())?;
        bytes.push(PROXY_CONCHVERSION);
        bytes.extend_from_slice(&self.host_id);
        bytes.extend_from_slice(path);
        Ok(bytes)
    }
}

pub fn proxy_conch_path(database: &Path) -> DbResult<PathBuf> {
    let path = database.as_os_str().as_bytes();
    let start = path
        .iter()
        .rposition(|&byte| byte == b'/')
        .map_or(0, |index| index + 1);
    if start == path.len() || path.contains(&0) || path.len() + 7 >= SQLITE_MAX_PATHLEN {
        return Err(DbError::new(IOERR_LOCK, "invalid conch pathname"));
    }
    let mut name = Vec::new();
    name.try_reserve_exact(path.len() + 7)?;
    name.extend_from_slice(&path[..start]);
    name.push(b'.');
    name.extend_from_slice(&path[start..]);
    name.extend_from_slice(b"-conch");
    Ok(OsString::from_vec(name).into())
}

pub fn proxy_auto_lock_path(
    directory: &Path,
    database: &Path,
    capacity: usize,
) -> DbResult<PathBuf> {
    let directory = directory.as_os_str().as_bytes();
    let database = database.as_os_str().as_bytes();
    let slash = usize::from(!directory.ends_with(b"/"));
    let suffix = b":auto:";
    let required = directory.len() + slash + suffix.len() + 1;
    if directory.is_empty()
        || directory.contains(&0)
        || database.contains(&0)
        || required > capacity
    {
        return Err(DbError::new(
            IOERR_LOCK,
            "invalid proxy directory or database path",
        ));
    }
    let len = (capacity - required).min(database.len());
    let mut name = Vec::new();
    name.try_reserve_exact(required + len - 1)?;
    name.extend_from_slice(directory);
    if slash != 0 {
        name.push(b'/');
    }
    name.extend(
        database[..len]
            .iter()
            .map(|&byte| if byte == b'/' { b'_' } else { byte }),
    );
    name.extend_from_slice(suffix);
    Ok(OsString::from_vec(name).into())
}

pub(super) fn busy() -> DbError {
    DbError::new(ResultCode::BUSY, "Unix database lock is busy")
}

struct StdUnix;

impl UnixPlatform for StdUnix {
    fn supports_powersafe_overwrite(&self, _file: &File) -> bool {
        // The built-in Unix VFS follows SQLite's PSOW policy. The open mode
        // (including psow=off) and file control still decide whether to use it.
        true
    }

    fn database_locking(
        &self,
        path: &Path,
        file: &File,
        style: LockingStyle,
        read_only: bool,
    ) -> DbResult<Box<dyn UnixLocking>> {
        self.database_locking_with_uri(path, file, style, read_only, false)
    }

    fn database_locking_with_uri(
        &self,
        path: &Path,
        file: &File,
        style: LockingStyle,
        read_only: bool,
        read_only_shm: bool,
    ) -> DbResult<Box<dyn UnixLocking>> {
        Ok(Box::new(StdLocking {
            inode: StdInode::get(path, file)?,
            level: LockLevel::None,
            reserved: None,
            pending: None,
            process_exclusive: style == LockingStyle::Exclusive && !read_only,
            read_only,
            read_only_shm,
            shm: None,
            lock_errno: None,
        }))
    }

    fn effective_uid(&self) -> Option<u32> {
        match system_effective_uid() {
            Ok(uid) => Some(uid),
            Err(error) => {
                report(ResultCode::OK, "get Unix effective user ID", None, &error);
                None
            }
        }
    }

    fn proxy_host_id(&self) -> io::Result<[u8; PROXY_HOSTIDLEN]> {
        if let Ok(bytes) = fs::read("/etc/machine-id") {
            let bytes = bytes.trim_ascii();
            if bytes.len() == 32 {
                if let Ok(id) = std::str::from_utf8(bytes) {
                    if let Ok(id) = u128::from_str_radix(id, 16) {
                        return Ok(id.to_be_bytes());
                    }
                }
            }
        }
        let root = fs::metadata("/")?;
        let created = root.created()?;
        let mut id = unix_millis(created).to_be_bytes();
        id[..8].copy_from_slice(&root.dev().to_be_bytes());
        Ok(id)
    }

    fn proxy_lock_directory(&self) -> io::Result<PathBuf> {
        Ok(env::temp_dir().join("sqliteplocks"))
    }
}

type InodeId = (u64, u64);
static STD_INODES: LazyLock<Mutex<HashMap<InodeId, Weak<StdInode>>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

fn birth_stamp(metadata: &fs::Metadata) -> u128 {
    metadata
        .created()
        .ok()
        .and_then(|time| time.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |time| time.as_nanos())
}

fn coordination_name((device, inode): InodeId, birth: u128, role: &str) -> String {
    format!(".sqlite-rs-{device:x}-{inode:x}-{birth:x}-{role}")
}

fn open_coordination(path: &Path) -> io::Result<File> {
    retry(|| {
        OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_NONBLOCK)
            .open(path)
    })
}

fn open_shm_coordination(path: &Path) -> io::Result<File> {
    if fs::symlink_metadata(path)?.is_dir() {
        open_coordination(&path.join("gate")).map_err(|error| {
            if error.kind() == io::ErrorKind::NotFound {
                io::Error::new(io::ErrorKind::InvalidData, "incomplete WAL coordination gate")
            } else {
                error
            }
        })
    } else {
        open_coordination(path)
    }
}

fn stage_coordination(path: &Path) -> io::Result<PathBuf> {
    static NEXT_STAGE: AtomicU32 = AtomicU32::new(0);
    loop {
        let serial = NEXT_STAGE.fetch_add(1, Ordering::Relaxed);
        let stage = path.with_file_name(format!(
            ".sqlite-rs-stage-{}-{serial:x}",
            std::process::id()
        ));
        match retry(|| DirBuilder::new().mode(0o700).create(&stage)) {
            Ok(()) => return Ok(stage),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    }
}

fn remove_staged_coordination(stage: &Path, gate: &Path) -> io::Result<()> {
    match retry(|| fs::remove_file(gate)) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    retry(|| fs::remove_dir(stage))
}

const LOCK_DIR_ENV: &str = "SQLITE_VFS_LOCK_DIR";

struct DatabaseCoordination {
    directory: PathBuf,
    fallback: bool,
}

struct DatabaseGatePaths<'a> {
    primary: &'a Path,
    adjacent: Option<&'a Path>,
}

static DATABASE_COORDINATION: LazyLock<DatabaseCoordination> = LazyLock::new(|| {
    if let Some(dir) = env::var_os(LOCK_DIR_ENV) {
        return DatabaseCoordination {
            directory: PathBuf::from(dir),
            fallback: false,
        };
    }
    // Test subprocesses share the build's writable namespace even when
    // a test changes TMPDIR.
    #[cfg(test)]
    let directory = option_env!("TMPDIR")
        .filter(|dir| Path::new(dir).is_absolute())
        .unwrap_or("/tmp");
    #[cfg(not(test))]
    let directory = "/tmp";
    DatabaseCoordination {
        directory: PathBuf::from(directory),
        fallback: true,
    }
});

fn database_coordination_directory() -> &'static Path {
    &DATABASE_COORDINATION.directory
}

#[cfg(test)]
pub(super) fn clean_test_database_gates(dir: &Path) {
    for entry in fs::read_dir(dir).unwrap() {
        let metadata = fs::symlink_metadata(entry.unwrap().path()).unwrap();
        if metadata.is_file() {
            let id = (metadata.dev(), metadata.ino());
            for role in ["pending", "reserved"] {
                let path = database_coordination_directory().join(coordination_name(
                    id,
                    birth_stamp(&metadata),
                    role,
                ));
                let result = fs::symlink_metadata(&path).and_then(|metadata| {
                    if metadata.is_dir() {
                        fs::remove_dir_all(&path)
                    } else {
                        fs::remove_file(&path)
                    }
                });
                match result {
                    Ok(()) => {}
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                    Err(error) => panic!("remove test database coordination file: {error}"),
                }
            }
        }
    }
}

pub(super) struct StdInode {
    pub(super) path: PathBuf,
    mode: u32,
    owner: (u32, u32),
    id: InodeId,
    birth: u128,
    db: Mutex<StdDbLock>,
    shm: Mutex<Weak<StdShmGeneration>>,
}

#[derive(Default)]
struct StdDbLock {
    file: Option<StdFileLock>,
    readers: usize,
    reserved: bool,
    pending: bool,
    process_exclusive: bool,
}

impl StdInode {
    pub(super) fn get(path: &Path, file: &File) -> DbResult<Arc<Self>> {
        let metadata =
            retry_fstat(file).map_err(|error| report(IOERR_FSTAT, "fstat", Some(path), &error))?;
        let id = (metadata.dev(), metadata.ino());
        if let Some(inode) = STD_INODES
            .lock()
            .expect("Unix inode table")
            .get(&id)
            .and_then(Weak::upgrade)
        {
            return Ok(inode);
        }
        let basename = path
            .file_name()
            .ok_or_else(|| DbError::new(ResultCode::CANTOPEN, "no Unix database filename"))?;
        let parent = path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        // Resolve only the directory: a proxy conch can be opened before rename.
        let parent = fs::canonicalize(parent).map_err(|error| {
            report(
                ResultCode::CANTOPEN,
                "resolve database directory",
                Some(path),
                &error,
            )
        })?;
        let mut inodes = STD_INODES.lock().expect("Unix inode table");
        if let Some(inode) = inodes.get(&id).and_then(Weak::upgrade) {
            return Ok(inode);
        }
        inodes.retain(|_, inode| inode.strong_count() != 0);
        inodes.try_reserve(1)?;
        let inode = Arc::new(Self {
            path: parent.join(basename),
            mode: metadata.mode() & 0o777,
            owner: (metadata.uid(), metadata.gid()),
            id,
            birth: birth_stamp(&metadata),
            db: Mutex::default(),
            shm: Mutex::default(),
        });
        inodes.insert(id, Arc::downgrade(&inode));
        Ok(inode)
    }

    pub(super) fn coordination_path(&self, role: &str) -> PathBuf {
        let name = coordination_name(self.id, self.birth, role);
        if matches!(role, "pending" | "reserved") {
            database_coordination_directory().join(name)
        } else {
            self.path.with_file_name(name)
        }
    }

    // Coordination files persist to keep the flock inode stable across opens.
    pub(super) fn coordination(&self, role: &str, create: bool) -> io::Result<File> {
        let path = self.coordination_path(role);
        if matches!(role, "pending" | "reserved") {
            return self.database_gate(&path, create);
        }
        let file = match open_shm_coordination(&path) {
            Err(error) if create && error.kind() == io::ErrorKind::NotFound => {
                self.publish_shm_coordination(&path)
            }
            result => result,
        }?;
        if !file.metadata()?.is_file() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        Ok(file)
    }

    fn database_gate(&self, path: &Path, create: bool) -> io::Result<File> {
        if !path.is_absolute() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "SQLITE_VFS_LOCK_DIR must be an absolute path",
            ));
        }
        let adjacent = DATABASE_COORDINATION.fallback.then(|| {
            self.path
                .with_file_name(path.file_name().expect("lock gate name"))
        });
        let paths = DatabaseGatePaths {
            primary: path,
            adjacent: adjacent.as_deref(),
        };
        match self.open_database_gates(&paths, None) {
            Err(error) if create && error.kind() == io::ErrorKind::NotFound => {}
            result => return result,
        }
        match (self.publish_database_gate(path, &paths), paths.adjacent) {
            (Err(error), Some(adjacent))
                if error.kind() == io::ErrorKind::PermissionDenied && adjacent != path =>
            {
                match self.open_database_gates(&paths, None) {
                    Err(missing) if missing.kind() == io::ErrorKind::NotFound => {
                        self.publish_database_gate(adjacent, &paths)
                    }
                    result => result,
                }
            }
            (result, _) => result,
        }
    }

    fn open_database_gates(
        &self,
        paths: &DatabaseGatePaths<'_>,
        publication: Option<&StdFileLock>,
    ) -> io::Result<File> {
        let Some(adjacent) = paths.adjacent else {
            return self.open_database_gate(paths.primary);
        };
        match self.open_database_gate(adjacent) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            result => return result,
        }
        let primary = self.open_database_gate(paths.primary);
        if primary.is_err() || publication.is_some() {
            return primary;
        }
        // A hard-link alias can publish primary while this directory is
        // committing fallback. Wait for that decision before returning primary.
        let _selection = self.lock_database_gate_directory(false)?;
        match self.open_database_gate(adjacent) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => primary,
            result => result,
        }
    }

    fn lock_database_gate_directory(&self, exclusive: bool) -> io::Result<StdFileLock> {
        let directory = retry(|| File::open(self.path.parent().expect("canonical database path")))?;
        retry(|| {
            if exclusive {
                directory.lock()
            } else {
                directory.lock_shared()
            }
        })?;
        Ok(StdFileLock::new(directory))
    }

    fn publish_shm_coordination(&self, path: &Path) -> io::Result<File> {
        let uid = system_effective_uid()?;
        let stage = stage_coordination(path)?;
        let staged_gate = stage.join("gate");
        let result = (|| {
            let file = retry(|| {
                OpenOptions::new()
                    .read(true)
                    .write(true)
                    .create_new(true)
                    .mode(0o600)
                    .open(&staged_gate)
            })?;
            self.apply_owner(&file, uid)?;
            if file.metadata()?.mode() & 0o777 != self.mode {
                file.set_permissions(fs::Permissions::from_mode(self.mode))?;
            }
            fs::set_permissions(&stage, fs::Permissions::from_mode(0o711))?;
            // A directory rename cannot replace a nonempty directory or a flat gate.
            retry(|| fs::rename(&stage, path))?;
            Ok(file)
        })();
        match result {
            Ok(file) => Ok(file),
            Err(error) => {
                remove_staged_coordination(&stage, &staged_gate)?;
                match open_shm_coordination(path) {
                    Err(missing) if missing.kind() == io::ErrorKind::NotFound => Err(error),
                    result => result,
                }
            }
        }
    }

    fn open_database_gate(&self, path: &Path) -> io::Result<File> {
        let container = fs::symlink_metadata(path)?;
        if !container.is_dir() {
            // Continue to use an existing owner-created gate from the flat layout.
            let file = open_coordination(path)?;
            let metadata = file.metadata()?;
            if !metadata.is_file() {
                return Err(io::ErrorKind::InvalidData.into());
            }
            if metadata.uid() != self.owner.0 {
                return Err(io::ErrorKind::PermissionDenied.into());
            }
            return Ok(file);
        }

        let file = open_coordination(&path.join("gate")).map_err(|error| {
            if error.kind() == io::ErrorKind::NotFound {
                io::Error::new(io::ErrorKind::InvalidData, "incomplete database lock gate")
            } else {
                error
            }
        })?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let group_writer = self.mode & 0o060 == 0o060
            && metadata.gid() == self.owner.1
            && metadata.mode() & 0o062 == self.mode & 0o062;
        if container.mode() & 0o022 != 0
            || (container.uid() != 0 && container.uid() != metadata.uid())
            || !(metadata.uid() == self.owner.0 || group_writer || self.mode & 0o006 == 0o006)
        {
            return Err(io::Error::from(io::ErrorKind::PermissionDenied));
        }
        Ok(file)
    }

    fn publish_database_gate(
        &self,
        path: &Path,
        paths: &DatabaseGatePaths<'_>,
    ) -> io::Result<File> {
        let uid = system_effective_uid()?;
        let other_writer = self.mode & 0o006 == 0o006;
        let group_writer = uid != 0 && uid != self.owner.0 && !other_writer;
        if group_writer && self.mode & 0o060 != 0o060 {
            return Err(io::ErrorKind::PermissionDenied.into());
        }

        let stage = stage_coordination(path)?;
        let staged_gate = stage.join("gate");
        let result = (|| {
            let file = system_open(
                &staged_gate,
                OpenOptions::new()
                    .read(true)
                    .write(true)
                    .create_new(true)
                    .mode(0o600),
            )?;
            self.apply_owner(&file, uid)?;
            if uid != 0
                && (group_writer
                    || (self.mode & 0o044 == 0o040 && file.metadata()?.gid() != self.owner.1))
            {
                system_fchown(&file, uid, self.owner.1)?;
            }
            // The database owner need not belong to its writable group.
            // Gates contain no data and need only a read descriptor for flock.
            let mode = (self.mode & 0o666)
                | if uid != self.owner.0 { 0o400 } else { 0 }
                | if group_writer { 0o004 } else { 0 };
            file.set_permissions(fs::Permissions::from_mode(mode))?;
            fs::set_permissions(&stage, fs::Permissions::from_mode(0o711))?;
            self.open_database_gate(&stage)?;
            // Both publishers use the database directory, even if a process
            // cannot open /tmp. Recheck both names before either rename.
            let _publication = if paths.adjacent.is_some() {
                let lock = self.lock_database_gate_directory(true)?;
                match self.open_database_gates(paths, Some(&lock)) {
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                    result => return result.map(|existing| (existing, false)),
                }
                Some(lock)
            } else {
                None
            };
            // Unix rename cannot replace a nonempty directory or a flat gate.
            retry(|| fs::rename(&stage, path))?;
            Ok((file, true))
        })();
        match result {
            Ok((file, true)) => Ok(file),
            Ok((file, false)) => {
                remove_staged_coordination(&stage, &staged_gate)?;
                Ok(file)
            }
            Err(error) => {
                remove_staged_coordination(&stage, &staged_gate)?;
                match self.open_database_gates(paths, None) {
                    Err(missing) if missing.kind() == io::ErrorKind::NotFound => Err(error),
                    result => result,
                }
            }
        }
    }

    fn apply_owner(&self, file: &File, effective_uid: u32) -> io::Result<()> {
        if effective_uid == 0 {
            let metadata = file.metadata()?;
            if (metadata.uid(), metadata.gid()) != self.owner {
                system_fchown(file, self.owner.0, self.owner.1)?;
            }
        }
        Ok(())
    }

    fn has_live_file_shm(&self) -> bool {
        self.shm
            .lock()
            .expect("Unix inode WAL generation")
            .upgrade()
            .is_some_and(|generation| {
                matches!(generation.storage, StdShmStorage::File { .. })
                    && !generation.node.state.lock().expect("Unix WAL node").retired
            })
    }

    pub(super) fn gate(
        &self,
        role: &str,
        create: bool,
        code: ResultCode,
    ) -> DbResult<Option<File>> {
        self.open_gate(role, create)
            .map_err(|error| coord_error(code, role, &self.path, &error))
    }

    fn open_gate(&self, role: &str, create: bool) -> io::Result<Option<File>> {
        match self.coordination(role, create) {
            Ok(file) => Ok(Some(file)),
            Err(error) if !create && error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }

    pub(super) fn lock_shm_gate(&self, code: ResultCode) -> DbResult<StdFileLock> {
        let gate = self
            .coordination("shm-gate", false)
            .map_err(|error| coord_error(code, "open shm gate", &self.path, &error))?;
        self.hold_shm_gate(gate, code)
    }

    fn lock_shm_gate_if_present(&self, code: ResultCode) -> DbResult<Option<StdFileLock>> {
        self.gate("shm-gate", false, code)?
            .map(|gate| self.hold_shm_gate(gate, code))
            .transpose()
    }

    fn hold_shm_gate(&self, gate: File, code: ResultCode) -> DbResult<StdFileLock> {
        retry(|| gate.lock())
            .map_err(|error| coord_error(code, "lock shm gate", &self.path, &error))?;
        Ok(StdFileLock::new(gate))
    }
}

struct StdLocking {
    inode: Arc<StdInode>,
    level: LockLevel,
    reserved: Option<StdFileLock>,
    pending: Option<StdFileLock>,
    process_exclusive: bool,
    read_only: bool,
    read_only_shm: bool,
    shm: Option<StdShm>,
    lock_errno: Option<i32>,
}

pub(super) fn coord_error(
    code: ResultCode,
    operation: &str,
    path: &Path,
    error: &io::Error,
) -> DbError {
    DbError::new(code, format!("{operation} {}: {error}", path.display()))
}

struct LockError {
    error: DbError,
    errno: Option<i32>,
}

impl LockError {
    fn os(code: ResultCode, operation: &str, path: &Path, error: io::Error) -> Self {
        Self {
            errno: error.raw_os_error(),
            error: coord_error(code, operation, path, &error),
        }
    }
}

impl From<DbError> for LockError {
    fn from(error: DbError) -> Self {
        Self { error, errno: None }
    }
}

impl From<LockError> for DbError {
    fn from(error: LockError) -> Self {
        error.error
    }
}

type LockResult<T> = Result<T, LockError>;

pub(super) struct StdFileLock(Option<File>);

impl StdFileLock {
    fn new(file: File) -> Self {
        Self(Some(file))
    }

    pub(super) fn file(&self) -> &File {
        self.0.as_ref().expect("held Unix lock descriptor")
    }

    fn release(&mut self, code: ResultCode, path: &Path) -> LockResult<()> {
        self.unlock(code, path)?;
        self.0 = None;
        Ok(())
    }

    fn unlock(&self, code: ResultCode, path: &Path) -> LockResult<()> {
        retry(|| {
            #[cfg(test)]
            if let Some(result) =
                TEST_UNLOCK.with(|hook| hook.get().map(|unlock| unlock(self.file())))
            {
                return result;
            }
            self.file().unlock()
        })
        .map_err(|error| LockError::os(code, "flock unlock", path, error))?;
        Ok(())
    }
}

#[cfg(test)]
type TestUnlock = fn(&File) -> io::Result<()>;

#[cfg(test)]
thread_local! {
    static TEST_UNLOCK: std::cell::Cell<Option<TestUnlock>> = const { std::cell::Cell::new(None) };
    static TEST_DB_FLOCK: std::cell::Cell<Option<fn(LockLevel)>> = const { std::cell::Cell::new(None) };
    static TEST_SHM_GROWTH: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
}

impl Drop for StdFileLock {
    fn drop(&mut self) {
        // A forked child can still hold a copy of the descriptor until exec.
        if let Some(file) = &self.0 {
            let _ = retry(|| file.unlock());
        }
    }
}

// Native lock operations hold internal guards. Do not invoke the log sink under them.
fn lock_result(result: Result<(), TryLockError>, code: ResultCode, path: &Path) -> LockResult<()> {
    match result {
        Ok(()) => Ok(()),
        Err(TryLockError::WouldBlock) if code == IOERR_RDLOCK => Err(LockError::os(
            IOERR_RDLOCK,
            "restore shared database flock",
            path,
            io::Error::from_raw_os_error(EWOULDBLOCK),
        )),
        Err(TryLockError::WouldBlock) => Err(busy().into()),
        Err(TryLockError::Error(error)) if code == IOERR_LOCK => {
            let code = sqlite_error_from_posix_error(&error, code);
            if code == ResultCode::BUSY {
                Err(busy().into())
            } else {
                Err(LockError::os(code, "flock", path, error))
            }
        }
        Err(TryLockError::Error(error)) => Err(LockError::os(code, "flock", path, error)),
    }
}

impl StdLocking {
    fn record<T>(&mut self, result: LockResult<T>) -> DbResult<T> {
        self.lock_errno = result.as_ref().err().and_then(|error| error.errno);
        result.map_err(Into::into)
    }

    fn lock_writer_gate(&self, role: &str) -> LockResult<StdFileLock> {
        let file = self
            .inode
            .coordination(role, true)
            .map_err(|error| LockError::os(IOERR_LOCK, role, &self.inode.path, error))?;
        lock_result(file.try_lock(), IOERR_LOCK, &self.inode.path)?;
        Ok(StdFileLock::new(file))
    }

    fn lock_reader_gate(&self, gate: Option<File>) -> LockResult<Option<StdFileLock>> {
        gate.map(|file| {
            lock_result(file.try_lock_shared(), IOERR_LOCK, &self.inode.path)?;
            Ok(StdFileLock::new(file))
        })
        .transpose()
    }

    fn upgrade_database_lock(&self, state: &StdDbLock) -> LockResult<()> {
        let path = &self.inode.path;
        let db = state
            .file
            .as_ref()
            .expect("Unix database lock descriptor")
            .file();
        #[cfg(test)]
        TEST_DB_FLOCK.with(|hook| {
            if let Some(hook) = hook.get() {
                hook(LockLevel::Exclusive);
            }
        });
        let result = lock_result(db.try_lock(), IOERR_LOCK, path);
        if result.is_err() {
            // flock upgrades may discard the prior shared lock on failure.
            lock_result(db.try_lock_shared(), IOERR_RDLOCK, path)?;
        }
        result
    }

    fn release_lock(&mut self, target: LockLevel, terminal: bool) -> LockResult<()> {
        if self.level <= target {
            return Ok(());
        }
        let path = &self.inode.path;
        let mut state = self.inode.db.lock().expect("Unix database lock");
        let mut result = final_unlock(&mut state, self.level, target, path);
        if result.is_err() {
            if !terminal {
                return result;
            }
            // A consumed handle cannot retry its last unlock. Drop the
            // descriptor rather than leaving a reader in the inode table.
            debug_assert_eq!(state.readers, 1);
            state.file = None;
            state.readers -= 1;
        }
        if self.level >= LockLevel::Pending {
            if let Some(mut pending) = self.pending.take() {
                result = result.and(pending.release(IOERR_UNLOCK, path));
            }
            state.pending = false;
        }
        if self.level >= LockLevel::Reserved {
            if let Some(mut reserved) = self.reserved.take() {
                result = result.and(reserved.release(IOERR_UNLOCK, path));
            }
            state.reserved = false;
        }
        self.level = target;
        result
    }
}

fn final_unlock(
    state: &mut StdDbLock,
    from: LockLevel,
    to: LockLevel,
    path: &Path,
) -> LockResult<()> {
    if !state.process_exclusive {
        let db = state.file.as_mut().expect("Unix database lock descriptor");
        if to == LockLevel::None && state.readers == 1 {
            db.release(IOERR_UNLOCK, path)?;
            state.file = None;
        } else if from == LockLevel::Exclusive {
            lock_result(db.file().try_lock_shared(), IOERR_RDLOCK, path)?;
        }
    }
    if to == LockLevel::None {
        state.readers -= 1;
    }
    Ok(())
}

impl StdLocking {
    fn acquire_db_lock(&mut self, file: &File, level: LockLevel) -> LockResult<()> {
        if self.level >= level {
            return Ok(());
        }
        let path = &self.inode.path;
        let mut state = self.inode.db.lock().expect("Unix database lock");
        if level == LockLevel::Shared {
            if state.pending {
                return Err(busy().into());
            }
            if state.readers == 0 && !state.process_exclusive {
                let open_pending = || self.inode.open_gate("pending", false);
                let entry = if self.read_only {
                    open_pending()
                } else {
                    self.inode
                        .coordination("pending", true)
                        .map(Some)
                        .or_else(|error| match error.kind() {
                            io::ErrorKind::PermissionDenied
                            | io::ErrorKind::ReadOnlyFilesystem
                            | io::ErrorKind::StorageFull
                            | io::ErrorKind::QuotaExceeded => open_pending(),
                            _ => Err(error),
                        })
                }
                .map_err(|error| LockError::os(IOERR_LOCK, "pending", path, error))?;
                let entry = self.lock_reader_gate(entry)?;
                #[cfg(test)]
                TEST_DB_FLOCK.with(|hook| {
                    if let Some(hook) = hook.get() {
                        hook(LockLevel::Shared);
                    }
                });
                let db = file.try_clone().map_err(|error| {
                    LockError::os(IOERR_LOCK, "clone lock descriptor", path, error)
                })?;
                let process_exclusive = self.process_exclusive && !self.inode.has_live_file_shm();
                lock_result(
                    if process_exclusive {
                        db.try_lock()
                    } else {
                        db.try_lock_shared()
                    },
                    IOERR_LOCK,
                    path,
                )?;
                let db = StdFileLock::new(db);
                // If there was no gate, confirm admission again after taking
                // the underlying database lock.
                let _entry = if entry.is_none() {
                    self.lock_reader_gate(
                        open_pending()
                            .map_err(|error| LockError::os(IOERR_LOCK, "pending", path, error))?,
                    )?
                } else {
                    entry
                };
                state.process_exclusive = process_exclusive;
                state.file = Some(db);
            }
            state.readers += 1;
            self.level = LockLevel::Shared;
            return Ok(());
        }
        if self.level == LockLevel::None || level == LockLevel::Pending {
            return Err(DbError::new(IOERR_LOCK, "invalid Unix database lock transition").into());
        }
        if self.read_only {
            return Err(DbError::new(IOERR_LOCK, "cannot write-lock a read-only database").into());
        }
        if self.level == LockLevel::Shared && state.reserved {
            return Err(busy().into());
        }
        if level == LockLevel::Reserved {
            if !state.process_exclusive {
                if self.process_exclusive && !self.inode.has_live_file_shm() {
                    // This handle joined a local SHARED cohort without
                    // taking a system lock. Promote it on the first write.
                    let _entry = self.lock_writer_gate("pending")?;
                    self.upgrade_database_lock(&state)?;
                    state.process_exclusive = true;
                } else {
                    self.reserved = Some(self.lock_writer_gate("reserved")?);
                }
            }
            state.reserved = true;
            self.level = level;
            return Ok(());
        }

        let direct = self.level == LockLevel::Shared;
        if direct && state.readers > 1 {
            return Err(busy().into());
        }
        let mut entry = if self.pending.is_none() && !state.process_exclusive {
            Some(self.lock_writer_gate("pending")?)
        } else {
            None
        };
        if !direct && self.level == LockLevel::Reserved {
            self.pending = entry.take();
            state.pending = true;
            self.level = LockLevel::Pending;
        }
        let result = if state.readers > 1 {
            Err(busy().into())
        } else if state.process_exclusive {
            Ok(())
        } else {
            let result = self.upgrade_database_lock(&state);
            if result.is_ok() && self.process_exclusive && !self.inode.has_live_file_shm() {
                state.process_exclusive = true;
            }
            result
        };
        if result.is_ok() {
            if direct {
                self.pending = entry;
            }
            state.pending = true;
            state.reserved = true;
            self.level = level;
        }
        result
    }

    fn reserved_db_lock(&self) -> LockResult<bool> {
        let state = self.inode.db.lock().expect("Unix database lock");
        if state.reserved {
            return Ok(true);
        }
        let path = &self.inode.path;
        let Some(gate) = self
            .inode
            .open_gate("reserved", false)
            .map_err(|error| LockError::os(IOERR_CHECKRESERVEDLOCK, "reserved", path, error))?
        else {
            return Ok(false);
        };
        match gate.try_lock_shared() {
            Ok(()) => {
                drop(StdFileLock::new(gate));
                Ok(false)
            }
            Err(TryLockError::WouldBlock) => Ok(true),
            Err(TryLockError::Error(error)) => Err(LockError::os(
                IOERR_CHECKRESERVEDLOCK,
                "probe reserved",
                path,
                error,
            )),
        }
    }
}

impl UnixLocking for StdLocking {
    fn io_methods(&self) -> IoMethods {
        IoMethods {
            version: 3,
            shared_memory: true,
        }
    }

    fn lock(&mut self, file: &File, level: LockLevel) -> DbResult<()> {
        let result = self.acquire_db_lock(file, level);
        self.record(result)
    }

    fn unlock(&mut self, _: &File, level: LockLevel) -> DbResult<()> {
        let result = self.release_lock(level, false);
        self.record(result)
    }

    fn check_reserved_lock(&mut self, _: &File) -> DbResult<bool> {
        let result = self.reserved_db_lock();
        self.record(result)
    }

    fn take_lock_errno(&mut self) -> Option<i32> {
        self.lock_errno.take()
    }

    fn opened_inode(&self) -> Option<u64> {
        Some(self.inode.id.1)
    }

    fn level(&self) -> LockLevel {
        self.level
    }

    fn has_other_shared_locks(&self) -> Option<bool> {
        let state = self.inode.db.lock().expect("Unix database lock");
        // Never replace a conch based only on our process's view of a flock.
        (state.readers > usize::from(self.level != LockLevel::None)).then_some(true)
    }

    fn shm_map(&mut self, page: u32, page_size: usize, extend: bool) -> DbResult<ShmMapping<'_>> {
        let end = u64::from(page)
            .checked_add(1)
            .and_then(|count| count.checked_mul(page_size as u64))
            .filter(|&len| page_size != 0 && len <= i64::MAX as u64)
            .ok_or_else(|| DbError::new(IOERR_SHMSIZE, "invalid WAL shared-memory region"))?;
        if self.shm.is_none() {
            let db = self.inode.db.lock().expect("Unix database lock");
            self.shm = Some(StdShm::open(
                &self.inode,
                self.read_only_shm,
                db.process_exclusive,
            )?);
        }
        self.shm
            .as_mut()
            .expect("attached WAL index")
            .map(&self.inode, page_size, end, extend)
    }

    fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        lock.validate(slot, count)?;
        let shm = self
            .shm
            .as_mut()
            .ok_or_else(|| DbError::new(IOERR_SHMLOCK, "no open Unix WAL shared-memory node"))?;
        if matches!(lock, ShmLock::LockExclusive | ShmLock::LockShared) {
            if let StdShmStorage::File { valid, .. } = &shm.generation.storage {
                check_shm_generation(valid, IOERR_SHMLOCK)?;
            }
        }
        if shm.read_only && lock == ShmLock::LockExclusive {
            return Err(DbError::new(
                ResultCode::BUSY,
                "cannot exclusively lock a read-only WAL index",
            ));
        }
        shm.attachment.lock(slot, count, lock)
    }

    fn shm_attachment(&mut self) -> Option<&mut UnixShmAttachment> {
        self.shm.as_mut().map(|shm| &mut shm.attachment)
    }

    fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
        self.shm
            .take()
            .map_or(Ok(()), |mut shm| shm.attachment.detach(delete))
    }

    fn close(self: Box<Self>, _: File) -> DbResult<()> {
        self.close_invalidated()
    }

    fn close_invalidated(mut self: Box<Self>) -> DbResult<()> {
        self.release_lock(LockLevel::None, true).map_err(Into::into)
    }
}

struct StdShm {
    attachment: UnixShmAttachment,
    generation: Arc<StdShmGeneration>,
    read_only: bool,
    region: Option<StdShmRegion>,
}

struct StdShmGeneration {
    node: Arc<UnixShmNode>,
    path: PathBuf,
    storage: StdShmStorage,
    read_only: bool,
}

enum StdShmStorage {
    Memory(Arc<Mutex<Vec<u8>>>),
    File {
        lifetime: Arc<Mutex<StdShmState>>,
        valid: Arc<AtomicBool>,
    },
}

struct LocalShmLocks;

impl UnixShmBacking for LocalShmLocks {
    fn system_lock(&self, _: u64, _: usize, _: ShmLock) -> DbResult<()> {
        // The database's process-exclusive lock makes the node's local locks sufficient.
        Ok(())
    }

    fn has_external_reader(&self, _: u16, _: u16) -> DbResult<bool> {
        Ok(false)
    }

    fn purge(&self, _: bool) -> DbResult<()> {
        Ok(())
    }
}

struct StdShmState {
    live: Option<StdFileLock>,
    file: Arc<File>,
    read_only: bool,
}

impl StdShm {
    fn open(
        inode: &Arc<StdInode>,
        force_read_only: bool,
        process_exclusive: bool,
    ) -> DbResult<Self> {
        let mut cached = inode.shm.lock().expect("Unix inode WAL generation");
        if let Some(generation) = cached.upgrade() {
            if let Some(attachment) = generation.node.attach() {
                return Ok(Self {
                    attachment,
                    read_only: generation.read_only,
                    generation,
                    region: None,
                });
            }
        }
        let path = path_with_suffix(&inode.path, "-shm");
        let (storage, backing, read_only): (_, Box<dyn UnixShmBacking>, _) = if process_exclusive {
            (
                StdShmStorage::Memory(Arc::default()),
                Box::new(LocalShmLocks),
                false,
            )
        } else {
            let state = StdShmState::open(inode, &path, force_read_only)?;
            let read_only = state.read_only;
            let wal_file = Arc::clone(&state.file);
            let lifetime = Arc::new(Mutex::new(state));
            let valid = Arc::new(AtomicBool::new(true));
            let backing = Box::new(StdShmLocks {
                inode: Arc::clone(inode),
                lifetime: Arc::clone(&lifetime),
                valid: Arc::clone(&valid),
                wal_file,
                slots: Mutex::default(),
            });
            (StdShmStorage::File { lifetime, valid }, backing, read_only)
        };
        let node = Arc::new(UnixShmNode::new(backing));
        let generation = Arc::new(StdShmGeneration {
            node,
            path,
            storage,
            read_only,
        });
        let attachment = generation.node.attach().expect("new Unix WAL node");
        *cached = Arc::downgrade(&generation);
        Ok(Self {
            attachment,
            generation,
            read_only,
            region: None,
        })
    }

    fn map(
        &mut self,
        inode: &StdInode,
        size: usize,
        end: u64,
        extend: bool,
    ) -> DbResult<ShmMapping<'_>> {
        if self
            .region
            .as_ref()
            .is_some_and(|region| region.size != size)
        {
            return Err(DbError::new(
                IOERR_SHMSIZE,
                "WAL shared-memory region size changed",
            ));
        }
        let path = &self.generation.path;
        if let StdShmStorage::Memory(bytes) = &self.generation.storage {
            let required = usize::try_from(end)
                .map_err(|_| DbError::new(IOERR_SHMSIZE, "WAL region exceeds address space"))?;
            let mut data = bytes.lock().expect("local WAL index");
            if data.len() < required {
                let extra = required - data.len();
                data.try_reserve(extra)?;
                data.resize(required, 0);
            }
            let region = self.region.insert(StdShmRegion {
                storage: StdShmRegionStorage::Memory(Arc::clone(bytes)),
                offset: end - size as u64,
                size,
            });
            return Ok(ShmMapping::ReadWrite(region));
        }
        let StdShmStorage::File { lifetime, valid } = &self.generation.storage else {
            unreachable!("native WAL backing")
        };
        check_shm_generation(valid, IOERR_SHMMAP)?;
        let file = {
            let mut state = lifetime.lock().expect("Unix WAL lifetime");
            if state.live.is_none() {
                state.join_live(inode, path)?;
            }
            Arc::clone(&state.file)
        };
        let file_len = || {
            file.metadata()
                .map(|metadata| metadata.len())
                .map_err(|error| coord_error(IOERR_SHMSIZE, "stat WAL index", path, &error))
        };
        if file_len()? < end {
            if !extend {
                return Ok(if self.read_only {
                    ShmMapping::ReadOnlyUnmapped
                } else {
                    ShmMapping::Unmapped
                });
            }
            #[cfg(test)]
            if let Some(grow) = TEST_SHM_GROWTH.take() {
                grow();
            }
            let _gate = inode.lock_shm_gate(IOERR_SHMSIZE)?;
            let mut len = file_len()?;
            if len < end {
                if self.read_only {
                    return Err(DbError::new(
                        IOERR_SHMSIZE,
                        "cannot extend a read-only WAL index",
                    ));
                }
                const PAGE: u64 = 4096;
                while len < end {
                    len = ((len / PAGE + 1) * PAGE).min(end);
                    match system_pwrite(&file, &[0], len - 1) {
                        Ok(1) => {}
                        Ok(_) => {
                            return Err(coord_error(
                                IOERR_SHMSIZE,
                                "extend WAL index",
                                path,
                                &io::ErrorKind::WriteZero.into(),
                            ))
                        }
                        Err(error) => {
                            return Err(coord_error(
                                IOERR_SHMSIZE,
                                "extend WAL index",
                                path,
                                &error,
                            ))
                        }
                    }
                }
            }
        }
        let region = self.region.insert(StdShmRegion {
            storage: StdShmRegionStorage::File(file, Arc::clone(valid)),
            offset: end - size as u64,
            size,
        });
        Ok(if self.read_only {
            ShmMapping::ReadOnly(region)
        } else {
            ShmMapping::ReadWrite(region)
        })
    }
}

impl StdShmState {
    fn open(inode: &StdInode, path: &Path, force_read_only: bool) -> DbResult<Self> {
        let readonly_flags = OpenFlags::READ_ONLY;
        let writable_flags = OpenFlags::READ_WRITE | OpenFlags::CREATE;
        let acquire = |role| match inode.coordination(role, true) {
            Ok(file) => Ok(Some(file)),
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::PermissionDenied | io::ErrorKind::ReadOnlyFilesystem
                ) =>
            {
                inode.gate(role, false, IOERR_SHMOPEN)
            }
            Err(error) => Err(coord_error(IOERR_SHMOPEN, role, path, &error)),
        };
        let open_read_only = || {
            robust_open(path, readonly_flags, None)
                .map_err(|error| coord_error(ResultCode::CANTOPEN, "open WAL index", path, &error))
        };
        let gate = if force_read_only {
            // Only writable attachments initialize the index and its sidecars.
            inode.gate("shm-gate", false, IOERR_SHMOPEN)?
        } else {
            acquire("shm-gate")?
        };
        let held_gate = gate
            .map(|gate| inode.hold_shm_gate(gate, IOERR_SHMOPEN))
            .transpose()?;
        let writable = (!force_read_only && held_gate.is_some())
            .then(|| robust_open(path, writable_flags, Some(inode.mode)));
        let read_only = writable.as_ref().is_none_or(|result| result.is_err());
        let file = match writable {
            Some(Ok(file)) => file,
            _ => open_read_only()?,
        };
        // As in unixOpenSharedMemory, even a read-only descriptor may have
        // its owner corrected by root. Failure does not prevent attachment.
        if system_effective_uid().ok() == Some(0) {
            let _ = system_fchown(&file, inode.owner.0, inode.owner.1);
        }
        let mut state = Self {
            live: None,
            file: Arc::new(file),
            read_only,
        };
        if !read_only {
            let live = inode
                .coordination("shm-live", true)
                .map_err(|error| coord_error(IOERR_SHMOPEN, "shm-live", path, &error))?;
            let live = StdFileLock::new(live);
            match robust_flock(|| live.file().try_lock()) {
                Ok(()) => {
                    // An uncoordinated read-only detach may already be
                    // deleting this inode. Do not initialize an unlinked index.
                    let index_lock = state.file.try_clone().map_err(|error| {
                        coord_error(IOERR_SHMOPEN, "duplicate WAL index", path, &error)
                    })?;
                    lock_result(
                        robust_flock(|| index_lock.try_lock_shared()),
                        IOERR_SHMOPEN,
                        path,
                    )?;
                    let _index_lock = StdFileLock::new(index_lock);
                    if !wal_file_is_named(&state.file, path, IOERR_SHMOPEN)? {
                        return Err(busy());
                    }
                    // First writable attachment discards the stale index.
                    for slot in (0..WAL_LOCK_COUNT).filter(|&slot| slot != FIRST_WAL_READER_SLOT) {
                        inode.gate(&format!("shm-slot-{slot}"), true, IOERR_SHMOPEN)?;
                    }
                    robust_ftruncate(&state.file, 3).map_err(|error| {
                        coord_error(IOERR_SHMOPEN, "reset WAL index", path, &error)
                    })?;
                }
                Err(TryLockError::WouldBlock) => {}
                Err(TryLockError::Error(error)) => {
                    return Err(coord_error(
                        IOERR_SHMOPEN,
                        "lock shm lifetime",
                        path,
                        &error,
                    ));
                }
            }
            lock_result(
                robust_flock(|| live.file().try_lock_shared()),
                IOERR_SHMOPEN,
                path,
            )?;
            state.live = Some(live);
        }
        Ok(state)
    }

    fn join_live(&mut self, inode: &StdInode, path: &Path) -> DbResult<()> {
        debug_assert!(self.read_only && self.live.is_none());
        let cant_init = || DbError::new(READONLY_CANTINIT, "WAL index has no live initializer");
        let _gate = inode
            .lock_shm_gate_if_present(IOERR_SHMOPEN)?
            .ok_or_else(cant_init)?;
        let live = StdFileLock::new(
            inode
                .gate("shm-live", false, IOERR_SHMOPEN)?
                .ok_or_else(cant_init)?,
        );
        match robust_flock(|| live.file().try_lock()) {
            Ok(()) => return Err(cant_init()),
            Err(TryLockError::WouldBlock) => {}
            Err(TryLockError::Error(error)) => {
                return Err(coord_error(
                    IOERR_SHMOPEN,
                    "lock shm lifetime",
                    path,
                    &error,
                ));
            }
        }
        lock_result(
            robust_flock(|| live.file().try_lock_shared()),
            IOERR_SHMOPEN,
            path,
        )?;
        // The lifetime sidecar survives an unlink of -shm. Do not apply a
        // new initializer's lifetime lock to a different, stale descriptor.
        if !wal_file_is_named(&self.file, path, IOERR_SHMOPEN)? {
            return Err(cant_init());
        }
        self.live = Some(live);
        Ok(())
    }
}

pub(super) struct StdShmLocks {
    pub(super) inode: Arc<StdInode>,
    lifetime: Arc<Mutex<StdShmState>>,
    valid: Arc<AtomicBool>,
    wal_file: Arc<File>,
    pub(super) slots: Mutex<[Option<StdFileLock>; WAL_LOCK_COUNT]>,
}

impl StdShmLocks {
    fn clone_wal_file(&self, code: ResultCode) -> DbResult<File> {
        self.wal_file
            .try_clone()
            .map_err(|error| coord_error(code, "duplicate WAL index", &self.inode.path, &error))
    }

    pub(super) fn slot_file(
        &self,
        slot: usize,
        create: bool,
        code: ResultCode,
    ) -> DbResult<Option<File>> {
        if slot == FIRST_WAL_READER_SLOT {
            // Both readers and writers use the opened -shm inode for
            // WAL_READ_LOCK(0), even when no coordination files can be created.
            self.clone_wal_file(code).map(Some)
        } else {
            self.inode.gate(&format!("shm-slot-{slot}"), create, code)
        }
    }
}

impl UnixShmBacking for StdShmLocks {
    fn has_external_reader(&self, local_shared: u16, local_exclusive: u16) -> DbResult<bool> {
        check_shm_generation(&self.valid, IOERR_SHMLOCK)?;
        self.probe_external_reader(local_shared, local_exclusive)
    }

    fn system_lock(&self, offset: u64, count: usize, lock: ShmLock) -> DbResult<()> {
        let path = &self.inode.path;
        let slot = offset
            .checked_sub(UNIX_SHM_BASE)
            .and_then(|slot| usize::try_from(slot).ok())
            .ok_or_else(|| DbError::new(IOERR_SHMLOCK, "invalid WAL lock offset"))?;
        lock.validate(slot, count)?;
        let _gate = if slot == FIRST_WAL_READER_SLOT
            && matches!(lock, ShmLock::LockShared | ShmLock::UnlockShared)
        {
            self.inode.lock_shm_gate_if_present(IOERR_SHMLOCK)?
        } else {
            Some(self.inode.lock_shm_gate(IOERR_SHMLOCK)?)
        };
        let mut slots = self.slots.lock().expect("Unix WAL slots");
        let range = slot..slot + count;
        // A reader that saw no gate can still race with its creation. Make
        // reader slot zero the last transition in any range visible to it.
        let ordered = || {
            range
                .clone()
                .filter(|&i| i != FIRST_WAL_READER_SLOT)
                .chain(range.clone().find(|&i| i == FIRST_WAL_READER_SLOT))
        };
        if matches!(lock, ShmLock::UnlockShared | ShmLock::UnlockExclusive) {
            let mut released = 0_u16;
            for i in ordered() {
                if let Some(file) = &slots[i] {
                    if let Err(error) = file.unlock(IOERR_SHMLOCK, path) {
                        for j in ordered().filter(|&j| released & (1 << j) != 0) {
                            let file = slots[j].as_ref().expect("released WAL lock descriptor");
                            if robust_flock(|| file.file().try_lock()).is_err() {
                                slots[j] = None;
                                self.valid.store(false, Ordering::Release);
                            }
                        }
                        return Err(error.into());
                    }
                    released |= 1 << i;
                }
            }
            for i in ordered() {
                if released & (1 << i) != 0 {
                    let mut file = slots[i].take().expect("released WAL lock descriptor");
                    file.0 = None;
                }
            }
            return Ok(());
        }
        check_shm_generation(&self.valid, IOERR_SHMLOCK)?;
        // Stage the full range before committing it; the gate also hides partial
        // acquisition from other processes using this backend.
        let mut acquiring: [Option<StdFileLock>; WAL_LOCK_COUNT] = std::array::from_fn(|_| None);
        for i in ordered() {
            let file = self
                .slot_file(i, true, IOERR_SHMLOCK)?
                .ok_or_else(|| DbError::new(IOERR_SHMLOCK, "missing Unix WAL slot descriptor"))?;
            let result = robust_flock(|| match lock {
                ShmLock::LockShared => file.try_lock_shared(),
                ShmLock::LockExclusive => file.try_lock(),
                _ => unreachable!(),
            });
            lock_result(result, IOERR_SHMLOCK, path)?;
            acquiring[i] = Some(StdFileLock::new(file));
        }
        for i in range {
            slots[i] = acquiring[i].take();
        }
        Ok(())
    }

    fn purge(&self, delete: bool) -> DbResult<()> {
        self.slots
            .lock()
            .expect("Unix WAL slots")
            .fill_with(|| None);
        let mut state = self.lifetime.lock().expect("Unix WAL lifetime");
        let live = state.live.take();
        if !delete {
            return Ok(());
        }
        let path = &self.inode.path;
        let gate = self.inode.lock_shm_gate_if_present(IOERR_SHMLOCK)?;
        let live = match live {
            Some(live) => Some(live),
            None => self
                .inode
                .gate("shm-live", false, IOERR_SHMLOCK)?
                .map(StdFileLock::new),
        };
        if let Some(live) = &live {
            match robust_flock(|| live.file().try_lock()) {
                Ok(()) => {}
                Err(TryLockError::WouldBlock) => return Ok(()),
                Err(TryLockError::Error(error)) => {
                    return Err(coord_error(
                        IOERR_SHMLOCK,
                        "lock shm lifetime",
                        path,
                        &error,
                    ));
                }
            }
        }
        // Readers without a lifetime lock can still hold slot zero.
        let reader_zero = self.clone_wal_file(IOERR_SHMLOCK)?;
        let _reader_zero = match robust_flock(|| reader_zero.try_lock()) {
            Ok(()) => StdFileLock::new(reader_zero),
            Err(TryLockError::WouldBlock) => return Ok(()),
            Err(TryLockError::Error(error)) => {
                return Err(coord_error(
                    IOERR_SHMLOCK,
                    "lock WAL reader zero for deletion",
                    path,
                    &error,
                ));
            }
        };
        let shm = path_with_suffix(path, "-shm");
        // If a writer installed a gate before we obtained reader zero, defer
        // to it. A later initializer checks the inode under reader zero.
        if gate.is_none() && self.inode.gate("shm-gate", false, IOERR_SHMLOCK)?.is_some() {
            return Ok(());
        }
        if wal_file_is_named(&self.wal_file, &shm, IOERR_DELETE)? {
            // Like unixShmUnmap, deletion after detaching is best effort.
            let _ = system_unlink(&shm);
        }
        Ok(())
    }
}

fn wal_file_is_named(file: &File, path: &Path, code: ResultCode) -> DbResult<bool> {
    let stat_error = |error| coord_error(code, "stat WAL index", path, &error);
    let opened = file.metadata().map_err(stat_error)?;
    match fs::symlink_metadata(path) {
        Ok(named) => Ok((named.dev(), named.ino()) == (opened.dev(), opened.ino())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(stat_error(error)),
    }
}

struct StdShmRegion {
    storage: StdShmRegionStorage,
    offset: u64,
    size: usize,
}

enum StdShmRegionStorage {
    Memory(Arc<Mutex<Vec<u8>>>),
    File(Arc<File>, Arc<AtomicBool>),
}

fn check_shm_generation(valid: &AtomicBool, code: ResultCode) -> DbResult<()> {
    if valid.load(Ordering::Acquire) {
        Ok(())
    } else {
        Err(DbError::new(code, "WAL index lock generation invalidated"))
    }
}

impl StdShmRegion {
    fn range(&self, offset: usize, len: usize) -> DbResult<u64> {
        if offset <= self.size && len <= self.size - offset {
            Ok(self.offset + offset as u64)
        } else {
            Err(DbError::new(
                IOERR_SHMMAP,
                "WAL shared-memory access outside the region",
            ))
        }
    }
}

impl ShmRegion for StdShmRegion {
    fn len(&self) -> usize {
        self.size
    }

    fn read(&self, offset: usize, output: &mut [u8]) -> DbResult<()> {
        let offset = self.range(offset, output.len())?;
        match &self.storage {
            StdShmRegionStorage::Memory(bytes) => {
                let offset = offset as usize;
                output.copy_from_slice(
                    &bytes.lock().expect("local WAL index")[offset..offset + output.len()],
                );
                Ok(())
            }
            StdShmRegionStorage::File(file, valid) => {
                check_shm_generation(valid, IOERR_SHMMAP)?;
                file.read_exact_at(output, offset).map_err(|error| {
                    coord_error(IOERR_SHMMAP, "read WAL index", Path::new("-shm"), &error)
                })
            }
        }
    }

    fn write(&mut self, offset: usize, input: &[u8]) -> DbResult<()> {
        let offset = self.range(offset, input.len())?;
        match &self.storage {
            StdShmRegionStorage::Memory(bytes) => {
                let offset = offset as usize;
                bytes.lock().expect("local WAL index")[offset..offset + input.len()]
                    .copy_from_slice(input);
                Ok(())
            }
            StdShmRegionStorage::File(file, valid) => {
                check_shm_generation(valid, IOERR_SHMMAP)?;
                file.write_all_at(input, offset).map_err(|error| {
                    coord_error(IOERR_SHMMAP, "write WAL index", Path::new("-shm"), &error)
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::os::{
        os_access, os_delete, os_dl_close, os_dl_error, os_dl_open, os_dl_sym, os_get_last_error,
        os_open, os_open_malloc, os_open_with_pager_names, vfs_register, vfs_unregister, OsFile,
        PagerFileKind, PagerOpenNames,
    };
    use crate::os_common::FaultState;
    use part_01::{IOCAP_POWERSAFE_OVERWRITE, NULL_IO, POWERSAFE_OVERWRITE, TEMP_FILENAME};
    use std::any::Any;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::fs::symlink;
    use std::os::unix::process::CommandExt;
    use std::process::{Child, ChildStdout, Command, Stdio};
    use std::sync::atomic::AtomicUsize;

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            Self::in_dir(&env::temp_dir())
        }

        fn in_dir(base: &Path) -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let base = fs::canonicalize(base).unwrap();
            for _ in 0..100 {
                let counter = NEXT.fetch_add(1, Ordering::Relaxed);
                let path = base.join(format!("sqlite-vfs-{}-{counter}", std::process::id()));
                match DirBuilder::new().mode(0o700).create(&path) {
                    Ok(()) => return Self(path),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("create test directory: {error}"),
                }
            }
            panic!("test directory collision limit");
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            clean_test_database_gates(&self.0);
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn filename(path: &Path) -> FileName {
        FileName {
            path: path.as_os_str().as_bytes().into(),
            parameters: Vec::new(),
        }
    }

    struct PagerNameVfs<'a> {
        unix: &'a UnixVfs,
        names: &'a [FileName; 3],
    }

    impl Vfs for PagerNameVfs<'_> {
        fn name(&self) -> &[u8] {
            b"pager-name-vfs"
        }

        fn max_pathname(&self) -> usize {
            self.unix.max_pathname()
        }

        fn open(
            &self,
            _path: Option<&FileName>,
            _flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            panic!("pager open bypassed the filename-set hook");
        }

        fn open_with_pager_names(
            &self,
            names: PagerOpenNames<'_>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            let [database, journal, wal] = self.names;
            assert_eq!(names.database.path, database.path);
            assert_eq!(names.journal.path, journal.path);
            assert_eq!(names.wal.path, wal.path);
            assert_eq!(names.uri_parameters(), database.parameters.as_slice());
            assert!(matches!(
                (names.kind, flags.file_type()),
                (PagerFileKind::Database, OpenFlags::MAIN_DB)
                    | (PagerFileKind::Journal, OpenFlags::MAIN_JOURNAL)
                    | (PagerFileKind::Wal, OpenFlags::WAL)
            ));
            self.unix.open(Some(names.active_name()), flags)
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
    }

    #[test]
    fn pager_opens_pass_all_names_to_adapters_and_the_active_name_to_legacy_vfses() {
        let dir = Scratch::new();
        let mut names = [("db", b'd'), ("db-log", b'j'), ("db-ahead", b'w')].map(|(name, byte)| {
            let path = dir.0.join(name);
            fs::write(&path, [byte]).unwrap();
            filename(&path)
        });
        names[0].parameters = vec![(b"key"[..].into(), b"\xff"[..].into())];
        let [database, journal, wal] = &names;
        let unix = UnixVfs::new(b"unix-none", LockingStyle::None);
        let adapter = PagerNameVfs {
            unix: &unix,
            names: &names,
        };
        for vfs in [&unix as &dyn Vfs, &adapter] {
            for (kind, file_type, byte) in [
                (PagerFileKind::Database, OpenFlags::MAIN_DB, b'd'),
                (PagerFileKind::Journal, OpenFlags::MAIN_JOURNAL, b'j'),
                (PagerFileKind::Wal, OpenFlags::WAL, b'w'),
            ] {
                let names = PagerOpenNames {
                    kind,
                    database,
                    journal,
                    wal,
                };
                let flags = OpenFlags::READ_ONLY | OpenFlags::URI | file_type;
                let (mut file, actual) =
                    os_open_with_pager_names(vfs, names, flags | OpenFlags::from_bits(0x0001_0000))
                        .unwrap();
                let mut data = [0];
                file.read(0, &mut data).unwrap();
                assert_eq!(data, [byte]);
                assert_eq!(actual, flags);
            }
        }
    }

    fn test_child(name: &str) -> Command {
        let mut command = Command::new(env::current_exe().unwrap());
        let module = module_path!().strip_prefix("vfs::").unwrap();
        command.arg("--exact").arg(format!("{module}::{name}"));
        command
    }

    fn run_test_child(command: &mut Command) {
        let output = command.output().unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_sync_only_requests_full_sync_for_the_full_flag() {
        const CHILD: &str = "SQLITE_VFS_TEST_MACOS_FILE_SYNC";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("macos_sync_only_requests_full_sync_for_the_full_flag").env(CHILD, "1"),
            );
            return;
        }

        static CALLS: Mutex<Vec<(bool, bool)>> = Mutex::new(Vec::new());
        part_01::install_builtin_unix_file_sync(|file, full| {
            CALLS
                .lock()
                .unwrap()
                .push((file.metadata()?.is_dir(), full));
            Ok(())
        })
        .unwrap();
        let dir = Scratch::new();
        let db = dir.0.join("db");
        fs::write(&db, []).unwrap();
        let path = path_with_suffix(&db, "-journal");
        let vfs = UnixVfs::default();
        let mut journal = os_open(
            &vfs,
            Some(&filename(&path)),
            OpenFlags::MAIN_JOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap()
        .0;
        journal.write(0, b"journal").unwrap();
        journal.sync(SyncFlags::NORMAL).unwrap();
        journal
            .sync(SyncFlags::FULL | SyncFlags::DATA_ONLY)
            .unwrap();
        journal.close();
        vfs.delete(&path, true).unwrap();
        assert_eq!(
            *CALLS.lock().unwrap(),
            [(false, false), (true, false), (false, true), (true, false)]
        );
    }

    fn wait_for_wal_child(command: &mut Command) -> io::Result<(Child, BufReader<ChildStdout>)> {
        let mut child = command
            .arg("--nocapture")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut transcript = String::new();
        loop {
            let start = transcript.len();
            if stdout.read_line(&mut transcript)? == 0 {
                return Err(io::Error::other(format!(
                    "WAL child exited before ready: {}\n{transcript}",
                    child.wait()?
                )));
            }
            if transcript[start..].trim() == "WAL child ready" {
                return Ok((child, stdout));
            }
        }
    }

    fn release_wal_child(mut child: Child, mut stdout: BufReader<ChildStdout>) {
        child.stdin.take().unwrap().write_all(b"x").unwrap();
        let mut transcript = String::new();
        stdout.read_to_string(&mut transcript).unwrap();
        assert!(child.wait().unwrap().success(), "{transcript}");
    }

    fn hold_wal_child_open() {
        println!("WAL child ready");
        io::stdout().flush().unwrap();
        io::stdin().read_exact(&mut [0]).unwrap();
    }

    #[test]
    fn native_rollback_lock_retains_pending_after_busy_upgrade() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let name = filename(&path);
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let vfs = UnixVfs::default();
        let mut writer = os_open(&vfs, Some(&name), flags).unwrap().0;
        let mut reader = os_open(&vfs, Some(&name), flags).unwrap().0;
        let mut newcomer = os_open(&vfs, Some(&name), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        reader.lock(LockLevel::Shared).unwrap();
        assert_eq!(
            writer.lock(LockLevel::Exclusive).unwrap_err().code,
            ResultCode::BUSY
        );
        let mut level = LockLevel::None;
        writer
            .file_control(FileControl::LockState(&mut level))
            .unwrap();
        assert_eq!(level, LockLevel::Shared);
        writer.lock(LockLevel::Reserved).unwrap();
        newcomer.lock(LockLevel::Shared).unwrap();
        assert!(reader.check_reserved_lock().unwrap());
        assert_eq!(
            reader.lock(LockLevel::Reserved).unwrap_err().code,
            ResultCode::BUSY
        );
        newcomer.unlock(LockLevel::None).unwrap();
        assert_eq!(
            writer.lock(LockLevel::Exclusive).unwrap_err().code,
            ResultCode::BUSY
        );
        writer
            .file_control(FileControl::LockState(&mut level))
            .unwrap();
        assert_eq!(level, LockLevel::Pending);
        assert_eq!(
            newcomer.lock(LockLevel::Shared).unwrap_err().code,
            ResultCode::BUSY
        );
        reader.close_free();
        writer.lock(LockLevel::Exclusive).unwrap();
        writer.unlock(LockLevel::Shared).unwrap();
        assert!(!newcomer.check_reserved_lock().unwrap());
        newcomer.lock(LockLevel::Shared).unwrap();
    }

    #[test]
    fn native_exclusive_handle_promotes_a_local_shared_cohort() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_EXCLUSIVE_CHILD";
        const CHILD_BUSY: &str = "SQLITE_VFS_TEST_EXCLUSIVE_CHILD_BUSY";
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let name = filename(Path::new(&path));
            let mut reader = os_open(&UnixVfs::default(), Some(&name), flags).unwrap().0;
            let lock = reader.lock(LockLevel::Shared);
            if env::var_os(CHILD_BUSY).is_some() {
                assert_eq!(lock.unwrap_err().code, ResultCode::BUSY);
            } else {
                lock.unwrap();
            }
            return;
        }

        let dir = Scratch::new();
        let path = dir.0.join("db");
        let name = filename(&path);
        let unix = UnixVfs::default();
        let unix_excl = UnixVfs::new(b"unix-excl", LockingStyle::Exclusive);
        fs::write(&path, b"db").unwrap();
        let mut reader = os_open(&unix, Some(&name), flags.read_only()).unwrap().0;
        let mut writer = os_open(&unix_excl, Some(&name), flags).unwrap().0;
        let mut child = test_child("native_exclusive_handle_promotes_a_local_shared_cohort");
        child.env(CHILD_DB, &path).env_remove(CHILD_BUSY);

        reader.lock(LockLevel::Shared).unwrap();
        writer.lock(LockLevel::Shared).unwrap();
        run_test_child(&mut child);
        writer.lock(LockLevel::Reserved).unwrap();
        run_test_child(child.env(CHILD_BUSY, "1"));
        writer.close_free();
        reader.unlock(LockLevel::None).unwrap();
        run_test_child(&mut child);
        reader.close_free();
        run_test_child(child.env_remove(CHILD_BUSY));
    }

    #[test]
    fn native_shared_admission_reuses_local_lock_during_external_pending() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_PENDING_CHILD";
        const GATES: &str = "SQLITE_VFS_TEST_PENDING_GATES";
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let name = filename(Path::new(&path));
            let mut writer = os_open(&vfs, Some(&name), flags).unwrap().0;
            writer.lock(LockLevel::Shared).unwrap();
            writer.lock(LockLevel::Reserved).unwrap();
            assert_eq!(
                writer.lock(LockLevel::Exclusive).unwrap_err().code,
                ResultCode::BUSY
            );
            let mut level = LockLevel::None;
            writer
                .file_control(FileControl::LockState(&mut level))
                .unwrap();
            assert_eq!(level, LockLevel::Pending);
            println!("external writer pending");
            std::io::stdin().read_exact(&mut [0]).unwrap();
            writer.lock(LockLevel::Exclusive).unwrap();
            return;
        }
        let Some(gates) = env::var_os(GATES) else {
            let dir = Scratch::new();
            run_test_child(
                test_child("native_shared_admission_reuses_local_lock_during_external_pending")
                    .env(GATES, &dir.0)
                    .env(LOCK_DIR_ENV, &dir.0),
            );
            return;
        };

        let dir = Scratch::new();
        let path = dir.0.join("db");
        let name = filename(&path);
        let mut reader = os_open(&vfs, Some(&name), flags | OpenFlags::CREATE)
            .unwrap()
            .0;
        let mut peer = os_open(&vfs, Some(&name), flags).unwrap().0;
        reader.lock(LockLevel::Shared).unwrap();
        assert_eq!(fs::read_dir(gates).unwrap().count(), 1);
        let alias_dir = dir.0.join("alias");
        fs::create_dir(&alias_dir).unwrap();
        let alias = alias_dir.join("db-link");
        let renamed = match fs::hard_link(&path, &alias) {
            Ok(()) => false,
            Err(error) if error.kind() == io::ErrorKind::PermissionDenied => {
                eprintln!(
                    "hard links unavailable ({error}); testing the same inode across a rename"
                );
                fs::rename(&path, &alias).unwrap();
                true
            }
            Err(error) => panic!("create database hard link: {error}"),
        };
        let child_tmp = dir.0.join("child-tmp");
        fs::create_dir(&child_tmp).unwrap();
        let mut child =
            test_child("native_shared_admission_reuses_local_lock_during_external_pending")
                .arg("--nocapture")
                .env(CHILD_DB, &alias)
                .env("TMPDIR", &child_tmp)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut transcript = String::new();
        while !transcript.contains("external writer pending") {
            assert_ne!(
                stdout.read_line(&mut transcript).unwrap(),
                0,
                "{transcript}"
            );
        }

        let joined = peer.lock(LockLevel::Shared);
        let reserved = peer.check_reserved_lock();
        let reserve_attempt = peer.lock(LockLevel::Reserved);
        peer.unlock(LockLevel::None).unwrap();
        reader.unlock(LockLevel::None).unwrap();
        let entered_without_cohort = peer.lock(LockLevel::Shared);
        peer.unlock(LockLevel::None).unwrap();
        child.stdin.take().unwrap().write_all(b"x").unwrap();
        stdout.read_to_string(&mut transcript).unwrap();
        assert!(child.wait().unwrap().success(), "{transcript}");
        if renamed {
            fs::rename(&alias, &path).unwrap();
        }
        joined.unwrap();
        assert!(reserved.unwrap());
        assert_eq!(reserve_attempt.unwrap_err().code, ResultCode::BUSY);
        assert_eq!(entered_without_cohort.unwrap_err().code, ResultCode::BUSY);
    }

    #[test]
    fn first_shared_cohort_holds_new_gate_before_taking_database_flock() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_FIRST_PENDING_GATE";
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let mut reader = os_open(&vfs, Some(&filename(Path::new(&path))), flags)
                .unwrap()
                .0;
            TEST_DB_FLOCK.set(Some(|level| {
                assert_eq!(level, LockLevel::Shared);
                hold_wal_child_open();
            }));
            reader.lock(LockLevel::Shared).unwrap();
            return;
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        let existing_reader = File::open(&path).unwrap();
        existing_reader.try_lock_shared().unwrap();
        let inode = StdInode::get(&path, &existing_reader).unwrap();
        assert!(!inode.coordination_path("pending").exists());
        let (child, stdout) = wait_for_wal_child(
            test_child("first_shared_cohort_holds_new_gate_before_taking_database_flock")
                .env(CHILD_DB, &path),
        )
        .unwrap();
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        writer.lock(LockLevel::Reserved).unwrap();
        let attempt = writer.lock(LockLevel::Exclusive);
        let mut level = LockLevel::None;
        writer
            .file_control(FileControl::LockState(&mut level))
            .unwrap();
        release_wal_child(child, stdout);
        assert_eq!(attempt.unwrap_err().code, ResultCode::BUSY);
        assert_eq!(level, LockLevel::Reserved);
        assert_eq!(
            writer.lock(LockLevel::Exclusive).unwrap_err().code,
            ResultCode::BUSY
        );
        writer
            .file_control(FileControl::LockState(&mut level))
            .unwrap();
        assert_eq!(level, LockLevel::Pending);
    }

    #[test]
    fn absent_pending_gate_does_not_require_space_for_shared_lock() {
        const CHILD: &str = "SQLITE_VFS_TEST_PENDING_CREATE_FAILURE";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("absent_pending_gate_does_not_require_space_for_shared_lock")
                    .env(CHILD, "1"),
            );
            return;
        }

        static FAILURE: Mutex<Option<io::ErrorKind>> = Mutex::new(None);
        fn open(path: &Path, options: &OpenOptions) -> io::Result<File> {
            if path.file_name() == Some(OsStr::new("gate")) {
                if let Some(failure) = FAILURE.lock().unwrap().take() {
                    return Err(failure.into());
                }
            }
            options.open(path)
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        let inode = StdInode::get(&path, &File::open(&path).unwrap()).unwrap();
        let pending = inode.coordination_path("pending");
        let mut reader = os_open(
            &UnixVfs::default(),
            Some(&filename(&path)),
            OpenFlags::READ_WRITE | OpenFlags::MAIN_DB,
        )
        .unwrap()
        .0;
        unix_set_system_call(Some("open"), Some(UnixSyscall::Open(open))).unwrap();
        for failure in [
            io::ErrorKind::StorageFull,
            io::ErrorKind::ReadOnlyFilesystem,
        ] {
            *FAILURE.lock().unwrap() = Some(failure);
            reader.lock(LockLevel::Shared).unwrap();
            assert!(FAILURE.lock().unwrap().is_none());
            assert!(!pending.exists());
            reader.unlock(LockLevel::None).unwrap();
        }

        // An existing, unusable gate must not be treated as an absent gate.
        fs::create_dir(&pending).unwrap();
        assert_eq!(reader.lock(LockLevel::Shared).unwrap_err().code, IOERR_LOCK);
    }

    #[test]
    fn default_database_gates_fall_back_to_the_database_directory() {
        const CHILD: &str = "SQLITE_VFS_TEST_DEFAULT_GATE_FALLBACK";
        const WRITER_DB: &str = "SQLITE_VFS_TEST_DEFAULT_GATE_FALLBACK_WRITER";
        static PAUSE_FALLBACK: AtomicBool = AtomicBool::new(false);
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let vfs = UnixVfs::default();

        fn deny_shared_gate(path: &Path, options: &OpenOptions) -> io::Result<File> {
            if path.file_name() == Some(OsStr::new("gate")) {
                if path.parent().and_then(Path::parent) == Some(database_coordination_directory()) {
                    return Err(io::Error::from_raw_os_error(1));
                }
                if PAUSE_FALLBACK.swap(false, Ordering::Relaxed) {
                    hold_wal_child_open();
                }
            }
            options.open(path)
        }

        if let Some(path) = env::var_os(WRITER_DB) {
            unix_set_system_call(Some("open"), Some(UnixSyscall::Open(deny_shared_gate))).unwrap();
            let mut writer = os_open(&vfs, Some(&filename(Path::new(&path))), flags)
                .unwrap()
                .0;
            writer.lock(LockLevel::Shared).unwrap();
            PAUSE_FALLBACK.store(true, Ordering::Relaxed);
            writer.lock(LockLevel::Reserved).unwrap();
            assert_eq!(
                writer.lock(LockLevel::Exclusive).unwrap_err().code,
                ResultCode::BUSY
            );
            hold_wal_child_open();
            writer.lock(LockLevel::Exclusive).unwrap();
            writer.unlock(LockLevel::None).unwrap();
            return;
        }
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("default_database_gates_fall_back_to_the_database_directory")
                    .env_remove(LOCK_DIR_ENV)
                    .env(CHILD, "1"),
            );
            return;
        }

        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        let inode = StdInode::get(&path, &File::open(&path).unwrap()).unwrap();
        let (mut writer, mut stdout) = wait_for_wal_child(
            test_child("default_database_gates_fall_back_to_the_database_directory")
                .env(WRITER_DB, &path),
        )
        .unwrap();
        let mut peer = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        peer.lock(LockLevel::Shared).unwrap();

        // Publish primary while the restricted writer is staging its fallback.
        // Retaining the descriptor detects a split even if later opens find
        // only the adjacent gate.
        let competing_gate = inode.coordination("reserved", true).unwrap();
        writer.stdin.as_mut().unwrap().write_all(b"x").unwrap();

        let mut ready = String::new();
        stdout.read_line(&mut ready).unwrap();
        assert_eq!(ready.trim(), "WAL child ready");
        let competing_lock = competing_gate.try_lock();
        let reserved = peer.check_reserved_lock();
        let reserve_attempt = peer.lock(LockLevel::Reserved);
        peer.unlock(LockLevel::None).unwrap();
        let admission = peer.lock(LockLevel::Shared);
        peer.close_free();
        release_wal_child(writer, stdout);

        assert!(matches!(competing_lock, Err(TryLockError::WouldBlock)));
        assert!(reserved.unwrap());
        assert_eq!(reserve_attempt.unwrap_err().code, ResultCode::BUSY);
        assert_eq!(admission.unwrap_err().code, ResultCode::BUSY);
        let adjacent = |role| {
            inode
                .path
                .with_file_name(coordination_name(inode.id, inode.birth, role))
        };
        assert!(adjacent("pending").is_dir());
        assert!(!inode.coordination_path("pending").exists());
        assert!(!adjacent("reserved").exists());
    }

    #[test]
    fn failed_gate_initialization_leaves_no_gate_and_can_retry() {
        const CHILD: &str = "SQLITE_VFS_TEST_GATE_PUBLICATION_FAILURE";
        if env::var_os(CHILD).is_none() {
            let dir = Scratch::new();
            run_test_child(
                test_child("failed_gate_initialization_leaves_no_gate_and_can_retry")
                    .env(CHILD, "1")
                    .env(LOCK_DIR_ENV, &dir.0),
            );
            return;
        }

        fn fail_chown(_: &File, _: u32, _: u32) -> io::Result<()> {
            Err(io::Error::from_raw_os_error(EIO))
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        let descriptor = File::open(&path).unwrap();
        let mut inode = Arc::into_inner(StdInode::get(&path, &descriptor).unwrap()).unwrap();
        let original_owner = inode.owner;
        let before = fs::read_dir(database_coordination_directory())
            .unwrap()
            .count();
        inode.owner.0 ^= 1;
        unix_set_system_call(Some("geteuid"), Some(UnixSyscall::Geteuid(|| Ok(0)))).unwrap();
        unix_set_system_call(Some("fchown"), Some(UnixSyscall::Fchown(fail_chown))).unwrap();
        assert_eq!(
            inode
                .coordination("pending", true)
                .unwrap_err()
                .raw_os_error(),
            Some(EIO)
        );
        assert_eq!(
            fs::read_dir(database_coordination_directory())
                .unwrap()
                .count(),
            before
        );
        unix_set_system_call(Some("fchown"), None).unwrap();
        inode.owner = original_owner;

        let pending = inode.coordination_path("pending");
        let gate = inode.coordination("pending", true).unwrap();
        gate.try_lock().unwrap();
        let paths = DatabaseGatePaths {
            primary: &pending,
            adjacent: None,
        };
        let second = inode.publish_database_gate(&pending, &paths).unwrap();
        assert!(matches!(
            second.try_lock_shared(),
            Err(TryLockError::WouldBlock)
        ));
        assert_eq!(
            fs::read_dir(database_coordination_directory())
                .unwrap()
                .count(),
            before + 1
        );
    }

    #[test]
    fn non_owner_can_publish_database_gate_for_its_group() {
        if StdUnix.effective_uid() == Some(0) {
            return; // The real cross-UID case below covers this path as root.
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o660)).unwrap();
        let descriptor = File::open(&path).unwrap();
        fchown(&descriptor, None, Some(unix_file_credentials().unwrap().1)).unwrap();
        let mut inode = Arc::into_inner(StdInode::get(&path, &descriptor).unwrap()).unwrap();
        inode.owner.0 ^= 1;
        let gate = inode.coordination("reserved", true).unwrap();
        assert_eq!(gate.metadata().unwrap().mode() & 0o777, 0o664);
        gate.try_lock().unwrap();
        let second = inode.coordination("reserved", false).unwrap();
        assert!(matches!(
            second.try_lock_shared(),
            Err(TryLockError::WouldBlock)
        ));
    }

    #[test]
    fn group_writer_can_reserve_before_database_owner_opens() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_GROUP_WRITER_DB";
        const OWNER: u32 = 65533;
        const WRITER: u32 = 65534;
        const GROUP: u32 = 65534;
        if let Some(path) = env::var_os(CHILD_DB) {
            let uid = StdUnix.effective_uid().unwrap();
            let mut db = os_open(
                &UnixVfs::default(),
                Some(&filename(Path::new(&path))),
                OpenFlags::READ_WRITE | OpenFlags::MAIN_DB,
            )
            .unwrap()
            .0;
            db.lock(LockLevel::Shared).unwrap();
            if uid == WRITER {
                db.lock(LockLevel::Reserved).unwrap();
                hold_wal_child_open();
            } else {
                assert_eq!(uid, OWNER);
                assert!(db.check_reserved_lock().unwrap());
                assert_eq!(
                    db.lock(LockLevel::Reserved).unwrap_err().code,
                    ResultCode::BUSY
                );
            }
            return;
        }
        if StdUnix.effective_uid() != Some(0) {
            return;
        }

        let dir = Scratch::in_dir(Path::new("/tmp"));
        fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o755)).unwrap();
        let gates = dir.0.join("gates");
        fs::create_dir(&gates).unwrap();
        fs::set_permissions(&gates, fs::Permissions::from_mode(0o1777)).unwrap();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        fchown(File::open(&path).unwrap(), Some(OWNER), Some(GROUP)).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o660)).unwrap();
        let aliases = dir.0.join("aliases");
        fs::create_dir(&aliases).unwrap();
        let alias = aliases.join("alias");
        let child = test_child("group_writer_can_reserve_before_database_owner_opens");
        let executable = dir.0.join("group-test");
        fs::copy(child.get_program(), &executable).unwrap();
        let command = |uid, path: &Path| {
            let mut command = Command::new(&executable);
            command
                .args(child.get_args())
                .uid(uid)
                .gid(if uid == OWNER { OWNER } else { GROUP })
                .env(LOCK_DIR_ENV, &gates)
                .env(CHILD_DB, path);
            command
        };
        let (writer, stdout) = wait_for_wal_child(&mut command(WRITER, &path)).unwrap();
        match fs::hard_link(&path, &alias) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::PermissionDenied => {
                fs::rename(&path, &alias).unwrap();
            }
            Err(error) => panic!("create database hard link: {error}"),
        }
        run_test_child(&mut command(OWNER, &alias));
        release_wal_child(writer, stdout);
    }

    #[test]
    fn direct_exclusive_attempt_does_not_report_external_reserved_ownership() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_DIRECT_EXCLUSIVE";
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let mut writer = os_open(&vfs, Some(&filename(Path::new(&path))), flags)
                .unwrap()
                .0;
            writer.lock(LockLevel::Shared).unwrap();
            TEST_DB_FLOCK.set(Some(|level| {
                assert_eq!(level, LockLevel::Exclusive);
                hold_wal_child_open();
            }));
            assert_eq!(
                writer.lock(LockLevel::Exclusive).unwrap_err().code,
                ResultCode::BUSY
            );
            return;
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let mut reader = os_open(&vfs, Some(&filename(&path)), flags | OpenFlags::CREATE)
            .unwrap()
            .0;
        reader.lock(LockLevel::Shared).unwrap();
        let (child, stdout) = wait_for_wal_child(
            test_child("direct_exclusive_attempt_does_not_report_external_reserved_ownership")
                .env(CHILD_DB, &path),
        )
        .unwrap();
        let reserved = reader.check_reserved_lock();
        release_wal_child(child, stdout);
        assert!(!reserved.unwrap());
    }

    #[test]
    fn database_lock_errors_distinguish_acquisition_and_downgrade() {
        let path = Path::new("db");
        let interrupted = || TryLockError::Error(io::Error::from_raw_os_error(4));
        let result = lock_result(Err(interrupted()), IOERR_LOCK, path).unwrap_err();
        assert_eq!(result.error.code, ResultCode::BUSY);
        assert_eq!(result.errno, None);
        let no_locks = if cfg!(target_os = "macos") { 77 } else { 37 };
        let result = lock_result(
            Err(TryLockError::Error(io::Error::from_raw_os_error(no_locks))),
            IOERR_LOCK,
            path,
        )
        .unwrap_err();
        assert_eq!(result.error.code, ResultCode::BUSY);
        let result = lock_result(
            Err(TryLockError::Error(io::Error::from_raw_os_error(1))),
            IOERR_LOCK,
            path,
        )
        .unwrap_err();
        assert_eq!(result.error.code, ResultCode::PERM);
        assert_eq!(result.errno, Some(1));
        let result = lock_result(Err(interrupted()), IOERR_RDLOCK, path).unwrap_err();
        assert_eq!(result.error.code, IOERR_RDLOCK);
        assert_eq!(result.errno, Some(4));
        let result = lock_result(Err(TryLockError::WouldBlock), IOERR_RDLOCK, path).unwrap_err();
        assert_eq!(result.error.code, IOERR_RDLOCK);
        assert_eq!(result.errno, Some(EWOULDBLOCK));
    }

    #[test]
    fn closing_invalidated_database_retires_locks_after_persistent_unlock_failure() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let mut writer = vfs.open(Some(&filename(&path)), flags).unwrap().0;
        let mut idle = vfs.open(Some(&filename(&path)), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        writer.lock(LockLevel::Reserved).unwrap();
        writer.lock(LockLevel::Exclusive).unwrap();
        writer
            .file_control(FileControl::Custom {
                opcode: NULL_IO,
                argument: &mut (),
            })
            .unwrap();
        TEST_UNLOCK.set(Some(|_| Err(io::Error::from_raw_os_error(EIO))));
        let closed = writer.close();
        TEST_UNLOCK.set(None);
        assert_eq!(closed.unwrap_err().code, IOERR_UNLOCK);
        assert!(!idle.check_reserved_lock().unwrap());
        idle.lock(LockLevel::Shared).unwrap();
        idle.lock(LockLevel::Reserved).unwrap();
        idle.lock(LockLevel::Exclusive).unwrap();
    }

    #[test]
    fn native_wal_regions_share_bytes_and_slot_ranges_are_atomic() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let name = filename(&path);
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let mut writer = os_open(&vfs, Some(&name), flags).unwrap().0;
        let mut reader = os_open(&vfs, Some(&name), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        reader.lock(LockLevel::Shared).unwrap();
        assert!(writer.io_methods().unwrap().shared_memory);
        assert!(matches!(
            writer.shm_map(1, 32768, false).unwrap(),
            ShmMapping::Unmapped
        ));
        reader.shm_lock(0, 1, ShmLock::LockShared).unwrap_err();
        let ShmMapping::ReadWrite(region) = writer.shm_map(1, 32768, true).unwrap() else {
            panic!("expected a writable WAL-index region");
        };
        region.write(1, &[1, 2, 3]).unwrap();
        assert_eq!(region.write(32767, &[1, 2]).unwrap_err().code, IOERR_SHMMAP);
        writer.shm_barrier().unwrap();
        let ShmMapping::ReadWrite(region) = reader.shm_map(1, 32768, false).unwrap() else {
            panic!("expected an existing WAL-index region");
        };
        let mut bytes = [0; 5];
        region.read(0, &mut bytes).unwrap();
        assert_eq!(bytes, [0, 1, 2, 3, 0]);
        reader.shm_lock(7, 1, ShmLock::LockShared).unwrap();
        assert_eq!(
            writer
                .shm_lock(6, 2, ShmLock::LockExclusive)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        reader.shm_lock(6, 1, ShmLock::LockExclusive).unwrap();
        reader.shm_lock(6, 1, ShmLock::UnlockExclusive).unwrap();
        reader.shm_lock(7, 1, ShmLock::UnlockShared).unwrap();
        writer.shm_lock(6, 2, ShmLock::LockExclusive).unwrap();
        writer.shm_lock(6, 2, ShmLock::UnlockExclusive).unwrap();
        writer.shm_unmap(true).unwrap();
        let shm = path_with_suffix(&path, "-shm");
        assert!(shm.try_exists().unwrap());
        reader.shm_unmap(true).unwrap();
        assert!(!shm.try_exists().unwrap());
    }

    #[test]
    fn native_wal_range_unlock_restores_the_released_prefix() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_WAL_UNLOCK_RANGE";
        const SHOULD_BE_BUSY: &str = "SQLITE_VFS_TEST_WAL_UNLOCK_BUSY";
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let mut reader = os_open(&vfs, Some(&filename(Path::new(&path))), flags)
                .unwrap()
                .0;
            reader.lock(LockLevel::Shared).unwrap();
            reader.shm_map(0, 32_768, false).unwrap();
            for slot in 6..8 {
                let result = reader.shm_lock(slot, 1, ShmLock::LockExclusive);
                if env::var_os(SHOULD_BE_BUSY).is_some() {
                    assert_eq!(result.unwrap_err().code, ResultCode::BUSY);
                } else {
                    result.unwrap();
                    reader.shm_lock(slot, 1, ShmLock::UnlockExclusive).unwrap();
                }
            }
            return;
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags | OpenFlags::CREATE)
            .unwrap()
            .0;
        writer.lock(LockLevel::Shared).unwrap();
        writer.shm_map(0, 32_768, true).unwrap();
        writer.shm_lock(6, 2, ShmLock::LockExclusive).unwrap();
        static RELEASED: AtomicUsize = AtomicUsize::new(0);
        TEST_UNLOCK.set(Some(|file| {
            if RELEASED.fetch_add(1, Ordering::Relaxed) == 1 {
                return Err(io::Error::from_raw_os_error(EIO));
            }
            file.unlock()
        }));
        let released = writer.shm_lock(6, 2, ShmLock::UnlockExclusive);
        TEST_UNLOCK.set(None);
        assert_eq!(RELEASED.load(Ordering::Relaxed), 2);
        assert_eq!(released.unwrap_err().code, IOERR_SHMLOCK);
        let mut child = test_child("native_wal_range_unlock_restores_the_released_prefix");
        child.env(CHILD_DB, &path);
        run_test_child(child.env(SHOULD_BE_BUSY, "1"));
        writer.shm_lock(6, 2, ShmLock::UnlockExclusive).unwrap();
        run_test_child(child.env_remove(SHOULD_BE_BUSY));
    }

    #[test]
    fn process_exclusive_wal_uses_shared_local_memory_without_named_backing() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o500)).unwrap();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let mut writer = os_open(
            &UnixVfs::new(b"unix-excl", LockingStyle::Exclusive),
            Some(&filename(&path)),
            flags,
        )
        .unwrap()
        .0;
        let mut reader = os_open(&UnixVfs::default(), Some(&filename(&path)), flags)
            .unwrap()
            .0;
        writer.lock(LockLevel::Shared).unwrap();
        reader.lock(LockLevel::Shared).unwrap();
        let mapped = writer.shm_map(0, 32_768, false);
        fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o700)).unwrap();
        let ShmMapping::ReadWrite(region) = mapped.unwrap() else {
            panic!("expected writable local WAL index");
        };
        let mut output = [0xff; 5];
        region.read(10, &mut output).unwrap();
        assert_eq!(output, [0; 5]);
        region.write(10, b"local").unwrap();
        writer.shm_lock(0, 2, ShmLock::LockExclusive).unwrap();
        let ShmMapping::ReadWrite(region) = reader.shm_map(0, 32_768, false).unwrap() else {
            panic!("expected the existing local WAL index");
        };
        region.read(10, &mut output).unwrap();
        assert_eq!(&output, b"local");
        assert_eq!(
            reader.shm_lock(1, 1, ShmLock::LockShared).unwrap_err().code,
            ResultCode::BUSY
        );
        writer.shm_unmap(true).unwrap();
        reader.shm_lock(1, 1, ShmLock::LockShared).unwrap();
        reader.shm_unmap(true).unwrap();
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
    }

    #[test]
    fn wal_extension_preserves_page_tails_written_before_gate_acquisition() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let mut larger = os_open(&vfs, Some(&filename(&path)), flags | OpenFlags::CREATE)
            .unwrap()
            .0;
        let mut smaller = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        larger.lock(LockLevel::Shared).unwrap();
        smaller.lock(LockLevel::Shared).unwrap();
        assert!(matches!(
            larger.shm_map(0, 32_768, false).unwrap(),
            ShmMapping::Unmapped
        ));

        TEST_SHM_GROWTH.set(Some(Box::new(move || {
            let ShmMapping::ReadWrite(region) = smaller.shm_map(0, 32_768, true).unwrap() else {
                panic!("expected smaller WAL extension");
            };
            region.write(4095, b"x").unwrap();
        })));
        assert!(matches!(
            larger.shm_map(1, 32_768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        let ShmMapping::ReadWrite(region) = larger.shm_map(0, 32_768, false).unwrap() else {
            panic!("expected the existing WAL region");
        };
        let mut byte = [0];
        region.read(4095, &mut byte).unwrap();
        assert_eq!(&byte, b"x");
    }

    #[test]
    fn read_only_wal_unmap_deletes_only_after_live_peer_exits() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_WAL_READ_ONLY_UNLINK";
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let mut writer = os_open(&vfs, Some(&filename(Path::new(&path))), flags)
                .unwrap()
                .0;
            writer.lock(LockLevel::Shared).unwrap();
            writer.shm_map(0, 32_768, true).unwrap();
            hold_wal_child_open();
            return;
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        let (child, stdout) = wait_for_wal_child(
            test_child("read_only_wal_unmap_deletes_only_after_live_peer_exits")
                .env(CHILD_DB, &path),
        )
        .unwrap();
        let mut reader = open_readonly_shm(&vfs, &path);
        assert!(matches!(
            reader.shm_map(0, 32_768, false).unwrap(),
            ShmMapping::ReadOnly(_)
        ));
        reader.shm_unmap(true).unwrap();
        let shm = path_with_suffix(&path, "-shm");
        assert!(shm.exists());
        assert!(matches!(
            reader.shm_map(0, 32_768, false).unwrap(),
            ShmMapping::ReadOnly(_)
        ));
        release_wal_child(child, stdout);
        reader.shm_unmap(true).unwrap();
        assert!(!shm.exists());
    }

    #[test]
    fn read_only_wal_unmap_retires_attachment_even_if_unlink_is_denied() {
        const CHILD: &str = "SQLITE_VFS_TEST_WAL_UNLINK_DENIED";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("read_only_wal_unmap_retires_attachment_even_if_unlink_is_denied")
                    .env(CHILD, "1"),
            );
            return;
        }

        static UNLINKS: AtomicUsize = AtomicUsize::new(0);
        fn deny_unlink(path: &Path) -> io::Result<()> {
            assert_eq!(path.file_name(), Some(OsStr::new("db-shm")));
            UNLINKS.fetch_add(1, Ordering::Relaxed);
            Err(io::ErrorKind::PermissionDenied.into())
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let shm = path_with_suffix(&path, "-shm");
        fs::write(&path, b"db").unwrap();
        fs::write(&shm, b"stale index").unwrap();
        let vfs = UnixVfs::default();
        let mut reader = open_readonly_shm(&vfs, &path);
        assert_eq!(
            reader.shm_map(0, 32_768, false).err().unwrap().code,
            READONLY_CANTINIT
        );
        reader
            .shm_lock(FIRST_WAL_READER_SLOT, 1, ShmLock::LockShared)
            .unwrap();
        let inode = StdInode::get(&path, &File::open(&path).unwrap()).unwrap();
        let lifetime = inode.coordination_path("shm-live");
        let gate = inode.coordination_path("shm-gate");
        assert!(!gate.exists() && !lifetime.exists());
        unix_set_system_call(Some("unlink"), Some(UnixSyscall::Unlink(deny_unlink))).unwrap();
        reader.shm_unmap(true).unwrap();
        assert_eq!(UNLINKS.load(Ordering::Relaxed), 1);
        assert!(!gate.exists() && !lifetime.exists());
        assert!(shm.exists());
        assert_eq!(
            reader
                .shm_lock(FIRST_WAL_READER_SLOT, 1, ShmLock::LockShared)
                .unwrap_err()
                .code,
            IOERR_SHMLOCK
        );
        reader.shm_unmap(true).unwrap();
        assert_eq!(UNLINKS.load(Ordering::Relaxed), 1);

        unix_set_system_call(Some("unlink"), None).unwrap();
        assert_eq!(
            reader.shm_map(0, 32_768, false).err().unwrap().code,
            READONLY_CANTINIT
        );
        reader.shm_unmap(true).unwrap();
        assert!(!shm.exists());
        assert!(!gate.exists() && !lifetime.exists());
    }

    #[test]
    fn native_readonly_shm_reuses_local_writable_generation() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        assert!(matches!(
            writer.shm_map(0, 32768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));

        let mut reader = open_readonly_shm(&vfs, &path);
        assert!(matches!(
            reader.shm_map(0, 32768, false).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        reader.shm_lock(5, 1, ShmLock::LockExclusive).unwrap();
        assert_eq!(
            writer.shm_lock(5, 1, ShmLock::LockShared).unwrap_err().code,
            ResultCode::BUSY
        );
        let ShmMapping::ReadWrite(region) = reader.shm_map(1, 32768, true).unwrap() else {
            panic!("the local peer can extend the writable generation");
        };
        region.write(8, b"index").unwrap();
        let ShmMapping::ReadWrite(region) = writer.shm_map(1, 32768, false).unwrap() else {
            panic!("expected the new region to be visible to the original writer");
        };
        let mut bytes = [0; 5];
        region.read(8, &mut bytes).unwrap();
        assert_eq!(&bytes, b"index");

        writer.shm_unmap(true).unwrap();
        let shm = path_with_suffix(&path, "-shm");
        assert!(shm.exists());
        reader.shm_lock(5, 1, ShmLock::UnlockExclusive).unwrap();
        reader.shm_unmap(true).unwrap();
        assert!(!shm.exists());
    }

    fn open_readonly_shm(vfs: &UnixVfs, path: &Path) -> OsFile {
        let mut name = filename(path);
        name.parameters
            .push((b"readonly_shm"[..].into(), b"yes"[..].into()));
        let mut reader = os_open(
            vfs,
            Some(&name),
            OpenFlags::READ_ONLY | OpenFlags::MAIN_DB | OpenFlags::URI,
        )
        .unwrap()
        .0;
        reader.lock(LockLevel::Shared).unwrap();
        reader
    }

    #[test]
    fn native_read_only_wal_join_cannot_initialize_or_extend_an_index() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_READ_ONLY_SHM_CHILD";
        const INITIALIZER: &str = "SQLITE_VFS_TEST_SHM_INITIALIZER";
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(path) = env::var_os(CHILD_DB) {
            let path = Path::new(&path);
            if env::var_os(INITIALIZER).is_some() {
                let mut writer = os_open(&vfs, Some(&filename(path)), flags).unwrap().0;
                writer.lock(LockLevel::Shared).unwrap();
                let ShmMapping::ReadWrite(region) = writer.shm_map(0, 32768, true).unwrap() else {
                    panic!("the external process can initialize the WAL index");
                };
                region.write(8, b"fresh").unwrap();
                hold_wal_child_open();
                return;
            }

            let mut reader = open_readonly_shm(&vfs, path);
            let ShmMapping::ReadOnly(region) = reader.shm_map(0, 32768, false).unwrap() else {
                panic!("a separate process must open its own read-only backing");
            };
            let mut bytes = [0; 5];
            region.read(8, &mut bytes).unwrap();
            assert_eq!(&bytes, b"index");
            assert!(matches!(
                reader.shm_map(1, 32768, false).unwrap(),
                ShmMapping::ReadOnlyUnmapped
            ));
            assert_eq!(
                reader.shm_map(1, 32768, true).err().unwrap().code,
                IOERR_SHMSIZE
            );
            assert_eq!(
                reader
                    .shm_lock(5, 1, ShmLock::LockExclusive)
                    .unwrap_err()
                    .code,
                ResultCode::BUSY
            );
            reader.shm_lock(5, 1, ShmLock::LockShared).unwrap();
            reader.shm_lock(5, 1, ShmLock::UnlockShared).unwrap();

            let mut peer = os_open(&vfs, Some(&filename(path)), flags).unwrap().0;
            peer.lock(LockLevel::Shared).unwrap();
            assert!(matches!(
                peer.shm_map(0, 32768, false).unwrap(),
                ShmMapping::ReadOnly(_)
            ));
            return;
        }

        let dir = Scratch::new();
        let path = dir.0.join("db");
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags | OpenFlags::CREATE)
            .unwrap()
            .0;
        writer.lock(LockLevel::Shared).unwrap();
        let mut reader = open_readonly_shm(&vfs, &path);
        let Err(error) = reader.shm_map(0, 32768, false) else {
            panic!("the read-only connection cannot create a missing WAL index");
        };
        assert_eq!(error.code, ResultCode::CANTOPEN);
        let ShmMapping::ReadWrite(region) = writer.shm_map(0, 32768, true).unwrap() else {
            panic!("expected a writable WAL-index region");
        };
        region.write(8, b"index").unwrap();
        run_test_child(
            test_child("native_read_only_wal_join_cannot_initialize_or_extend_an_index")
                .env(CHILD_DB, &path),
        );
        writer.shm_unmap(false).unwrap();
        let Err(error) = reader.shm_map(0, 32768, false) else {
            panic!("a stale WAL index requires a writable initializer");
        };
        assert_eq!(error.code, READONLY_CANTINIT);
        let shm_path = path_with_suffix(&path, "-shm");
        let stale = fs::read(&shm_path).unwrap();
        assert_eq!(
            writer.shm_map(0, 32768, true).err().unwrap().code,
            READONLY_CANTINIT
        );
        assert_eq!(fs::read(&shm_path).unwrap(), stale);

        let (child, stdout) = wait_for_wal_child(
            test_child("native_read_only_wal_join_cannot_initialize_or_extend_an_index")
                .env(CHILD_DB, &path)
                .env(INITIALIZER, "1"),
        )
        .unwrap();
        let ShmMapping::ReadOnly(region) = reader.shm_map(0, 32768, false).unwrap() else {
            panic!("the original attachment can now read the live index");
        };
        let mut bytes = [0; 5];
        region.read(8, &mut bytes).unwrap();
        assert_eq!(&bytes, b"fresh");
        assert!(matches!(
            writer.shm_map(0, 32768, false).unwrap(),
            ShmMapping::ReadOnly(_)
        ));
        release_wal_child(child, stdout);
        reader.shm_unmap(false).unwrap();
        writer.shm_unmap(false).unwrap();
        assert!(matches!(
            writer.shm_map(0, 32768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
    }

    #[test]
    fn native_stale_readonly_shm_locks_reader_zero_without_sidecars() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_STALE_READONLY_SHM";
        let vfs = UnixVfs::default();
        let slot = FIRST_WAL_READER_SLOT;
        if let Some(db) = env::var_os(CHILD_DB) {
            let path = Path::new(&db);
            let dir = path.parent().unwrap();
            assert_eq!(
                File::create(dir.join("permission-probe"))
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::PermissionDenied
            );
            let mut reader = open_readonly_shm(&vfs, path);
            assert_eq!(
                reader.shm_map(0, 32768, false).err().unwrap().code,
                READONLY_CANTINIT
            );
            reader.shm_lock(slot, 1, ShmLock::LockShared).unwrap();
            assert_eq!(fs::read_dir(dir).unwrap().count(), 2);
            reader.shm_lock(slot, 1, ShmLock::UnlockShared).unwrap();
            reader.shm_lock(slot, 1, ShmLock::LockShared).unwrap();
            hold_wal_child_open();
            reader.shm_lock(slot, 1, ShmLock::UnlockShared).unwrap();
            return;
        }

        let root = StdUnix.effective_uid() == Some(0);
        let dir = if root {
            Scratch::in_dir(Path::new("/tmp"))
        } else {
            Scratch::new()
        };
        let path = dir.0.join("db");
        let shm_path = path_with_suffix(&path, "-shm");
        fs::write(&path, b"database").unwrap();
        fs::write(&shm_path, b"stale index").unwrap();
        for path in [&path, &shm_path] {
            fs::set_permissions(path, fs::Permissions::from_mode(0o644)).unwrap();
        }
        fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o555)).unwrap();
        let mut command =
            test_child("native_stale_readonly_shm_locks_reader_zero_without_sidecars");
        if root {
            command.gid(65534).uid(65534);
        }
        let waiting = wait_for_wal_child(command.env(CHILD_DB, &path));
        fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o755)).unwrap();
        let (child, stdout) = waiting.unwrap();

        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        assert!(matches!(
            writer.shm_map(0, 32768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        assert_eq!(
            writer
                .shm_lock(slot - 1, 2, ShmLock::LockExclusive)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        writer
            .shm_lock(slot - 1, 1, ShmLock::LockExclusive)
            .unwrap();
        writer
            .shm_lock(slot - 1, 1, ShmLock::UnlockExclusive)
            .unwrap();
        writer.shm_unmap(true).unwrap();
        assert!(shm_path.exists());
        release_wal_child(child, stdout);
        assert!(matches!(
            writer.shm_map(0, 32768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        writer
            .shm_lock(slot - 1, 2, ShmLock::LockExclusive)
            .unwrap();
        writer
            .shm_lock(slot - 1, 2, ShmLock::UnlockExclusive)
            .unwrap();
        writer.shm_unmap(true).unwrap();
        assert!(!shm_path.exists());
    }

    #[test]
    fn registered_native_vfs_coordinates_with_a_separate_process() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_NATIVE_WAL_CHILD";
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        if let Some(db) = env::var_os(CHILD_DB) {
            let vfs = vfs_find(None).unwrap().unwrap();
            assert_eq!(vfs.name(), b"unix");
            let mut reader = os_open(vfs.as_ref(), Some(&filename(Path::new(&db))), flags)
                .unwrap()
                .0;
            reader.lock(LockLevel::Shared).unwrap();
            assert!(reader.check_reserved_lock().unwrap());
            assert_eq!(
                reader.lock(LockLevel::Reserved).unwrap_err().code,
                ResultCode::BUSY
            );
            let ShmMapping::ReadWrite(region) = reader.shm_map(0, 32768, false).unwrap() else {
                panic!("expected the first process's WAL index");
            };
            let mut bytes = [0; 4];
            region.read(12, &mut bytes).unwrap();
            assert_eq!(&bytes, b"wal!");
            assert_eq!(
                reader.shm_lock(0, 1, ShmLock::LockShared).unwrap_err().code,
                ResultCode::BUSY
            );
            reader.shm_unmap(true).unwrap();
            return;
        }

        let dir = Scratch::new();
        let path = dir.0.join("db");
        let vfs = UnixVfs::default();
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags | OpenFlags::CREATE)
            .unwrap()
            .0;
        writer.lock(LockLevel::Shared).unwrap();
        writer.lock(LockLevel::Reserved).unwrap();
        let ShmMapping::ReadWrite(region) = writer.shm_map(0, 32768, true).unwrap() else {
            panic!("expected a writable WAL-index region");
        };
        region.write(12, b"wal!").unwrap();
        writer.shm_lock(0, 1, ShmLock::LockExclusive).unwrap();
        run_test_child(
            test_child("registered_native_vfs_coordinates_with_a_separate_process")
                .env(CHILD_DB, &path),
        );
        assert!(path_with_suffix(&path, "-shm").exists());
        writer.shm_lock(0, 1, ShmLock::UnlockExclusive).unwrap();
        writer.shm_unmap(true).unwrap();
    }

    #[test]
    fn registered_native_fetch_refreshes_scoped_bytes_and_preserves_limit() {
        const CHILD: &str = "SQLITE_VFS_TEST_NATIVE_FETCH_CHILD";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("registered_native_fetch_refreshes_scoped_bytes_and_preserves_limit")
                    .env(CHILD, "1"),
            );
            return;
        }

        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, [7; 512]).unwrap();
        let vfs = vfs_find(None).unwrap().unwrap();
        let mut file = os_open(
            vfs.as_ref(),
            Some(&filename(&path)),
            OpenFlags::READ_ONLY | OpenFlags::MAIN_DB,
        )
        .unwrap()
        .0;
        file.file_control(FileControl::MmapSize(&mut 512)).unwrap();
        assert_eq!(file.fetch(255, 1).unwrap(), Some(&[7][..]));
        assert_eq!(file.fetch(256, 1).unwrap(), None);
        let writer = OpenOptions::new().write(true).open(&path).unwrap();
        writer.write_all_at(&[9], 255).unwrap();
        assert_eq!(file.fetch(255, 1).unwrap(), Some(&[9][..]));
        writer.set_len(511).unwrap();
        assert_eq!(file.fetch(255, 1).unwrap(), None);
        let mut limit = -1;
        file.file_control(FileControl::MmapSize(&mut limit))
            .unwrap();
        assert_eq!(limit, 512);
    }

    struct CallbackVfs {
        names: AtomicUsize,
        seeds: AtomicUsize,
    }

    impl Vfs for CallbackVfs {
        fn name(&self) -> &[u8] {
            assert_eq!(self.names.fetch_add(1, Ordering::Relaxed), 0);
            assert!(vfs_find(None).unwrap().is_some());
            b"callback-vfs"
        }

        fn max_pathname(&self) -> usize {
            UNIX_MAX_PATHNAME
        }

        fn open(
            &self,
            _path: Option<&FileName>,
            _flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            panic!("the callback VFS is not the opening VFS");
        }

        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            UnixVfs::default().access(path, mode)
        }

        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            DbPath::resolve(path, capacity)
        }

        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.seeds.fetch_add(1, Ordering::Relaxed);
            assert!(vfs_find(Some(b"callback-vfs")).unwrap().is_some());
            output.fill(0x17);
            Ok(output.len())
        }

        fn sleep(&self, duration: Duration) -> Duration {
            UnixVfs::default().sleep(duration)
        }

        fn current_time(&self) -> DbResult<f64> {
            UnixVfs::default().current_time()
        }
    }

    #[test]
    fn registry_names_and_cold_temp_entropy_can_reenter_lookup() {
        // Isolate the process PRNG and default VFS from concurrent tests.
        const CHILD: &str = "SQLITE_VFS_TEST_COLD_PRNG";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("registry_names_and_cold_temp_entropy_can_reenter_lookup")
                    .env(CHILD, "1"),
            );
            return;
        }

        let callback = Arc::new(CallbackVfs {
            names: AtomicUsize::new(0),
            seeds: AtomicUsize::new(0),
        });
        let vfs: Arc<dyn Vfs> = callback.clone();
        vfs_register(Arc::clone(&vfs), true).unwrap();
        assert_eq!(callback.names.load(Ordering::Relaxed), 1);
        assert!(Arc::ptr_eq(
            &vfs_find(Some(b"callback-vfs")).unwrap().unwrap(),
            &vfs
        ));
        let dir = Scratch::new();
        let opener = UnixVfs::default().with_temp_dir(dir.0.clone());
        let flags = OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::EXCLUSIVE
            | OpenFlags::DELETE_ON_CLOSE
            | OpenFlags::TEMP_DB;
        for _ in 0..2 {
            os_open(&opener, None, flags).unwrap().0.close_free();
        }
        assert_eq!(callback.seeds.load(Ordering::Relaxed), 1);
        assert_eq!(callback.names.load(Ordering::Relaxed), 1);
        vfs_unregister(&vfs).unwrap();
    }

    #[test]
    fn named_delete_on_close_preserves_read_only_retry() {
        let dir = Scratch::new();
        let path = dir.0.join("named-temp");
        fs::write(&path, b"data").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
        let writable = OpenOptions::new().write(true).open(&path).is_ok();
        let flags = OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::DELETE_ON_CLOSE
            | OpenFlags::TEMP_DB;
        let (mut file, actual) =
            os_open(&UnixVfs::default(), Some(&filename(&path)), flags).unwrap();
        assert_eq!(actual, if writable { flags } else { flags.read_only() });
        assert!(!path.exists());
        let mut bytes = [0; 4];
        file.read(0, &mut bytes).unwrap();
        assert_eq!(&bytes, b"data");
        file.close_free();
    }

    #[test]
    fn named_exclusive_delete_on_close_collision_preserves_existing_file() {
        let dir = Scratch::new();
        let path = dir.0.join("named-temp");
        fs::write(&path, b"existing content").unwrap();
        let flags = OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::EXCLUSIVE
            | OpenFlags::DELETE_ON_CLOSE
            | OpenFlags::TEMP_DB;
        let error = UnixVfs::default()
            .open(Some(&filename(&path)), flags)
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::CANTOPEN);
        assert_eq!(fs::read(&path).unwrap(), b"existing content");
        let error =
            robust_open(&path, OpenFlags::READ_ONLY | OpenFlags::EXCLUSIVE, None).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }

    #[test]
    fn registered_vfs_temp_directory_setting_precedes_environment_and_can_be_cleared() {
        const CHILD_DIR: &str = "SQLITE_VFS_TEST_BUILTIN_TEMP_DIRECTORY";
        static OPENED: Mutex<Option<PathBuf>> = Mutex::new(None);
        fn capture_open(path: &Path, options: &OpenOptions) -> io::Result<File> {
            let file = options.open(path)?;
            if path
                .file_name()
                .unwrap_or_default()
                .as_encoded_bytes()
                .starts_with(SQLITE_TEMP_FILE_PREFIX.as_bytes())
            {
                *OPENED.lock().unwrap() = path.parent().map(Path::to_path_buf);
            }
            Ok(file)
        }
        if let Some(dir) = env::var_os(CHILD_DIR) {
            let dir = PathBuf::from(dir);
            let chosen = dir.join("configured");
            let fallback = dir.join("environment");
            let vfs = vfs_find(Some(b"unix")).unwrap().unwrap();
            let mut handle = vfs
                .open(
                    Some(&filename(&dir.join("db"))),
                    OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB,
                )
                .unwrap()
                .0;
            unix_set_system_call(Some("open"), Some(UnixSyscall::Open(capture_open))).unwrap();
            for (setting, expected) in [(Some(chosen.clone()), &chosen), (None, &fallback)] {
                set_builtin_temp_directory(setting);
                assert!(Arc::ptr_eq(
                    &vfs,
                    &vfs_find(Some(b"unix")).unwrap().unwrap()
                ));
                let mut output: Option<PathBuf> = None;
                handle
                    .file_control(FileControl::Custom {
                        opcode: TEMP_FILENAME,
                        argument: &mut output,
                    })
                    .unwrap();
                assert_eq!(
                    output.as_deref().and_then(Path::parent),
                    Some(expected.as_path())
                );
                vfs.open(
                    None,
                    OpenFlags::READ_WRITE
                        | OpenFlags::CREATE
                        | OpenFlags::EXCLUSIVE
                        | OpenFlags::DELETE_ON_CLOSE
                        | OpenFlags::TEMP_DB,
                )
                .unwrap()
                .0
                .close()
                .unwrap();
                assert_eq!(OPENED.lock().unwrap().take().as_ref(), Some(expected));
            }
            return;
        }
        let dir = Scratch::new();
        fs::create_dir(dir.0.join("configured")).unwrap();
        fs::create_dir(dir.0.join("environment")).unwrap();
        run_test_child(
            test_child(
                "registered_vfs_temp_directory_setting_precedes_environment_and_can_be_cleared",
            )
            .env(CHILD_DIR, &dir.0)
            .env("SQLITE_TMPDIR", dir.0.join("environment")),
        );
    }

    #[test]
    fn successful_full_pathname_leaves_errno_from_a_missing_component() {
        let dir = Scratch::new();
        let path = dir.0.join("missing");
        let missing = fs::symlink_metadata(&path)
            .unwrap_err()
            .raw_os_error()
            .unwrap();
        assert_ne!(
            fs::read_link(&dir.0).unwrap_err().raw_os_error(),
            Some(missing)
        );
        let vfs = UnixVfs::default();
        let resolved = vfs.full_pathname(&path, UNIX_MAX_PATHNAME).unwrap();
        let errno = os_get_last_error(&vfs);
        assert_eq!(resolved.path, path);
        assert_eq!(errno, missing);
    }

    #[test]
    fn positional_short_read_zero_fills_and_close_releases_once() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let faults = Arc::new(Faults::default());
        let vfs = UnixVfs::new(b"none", LockingStyle::None).with_faults(Arc::clone(&faults));
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let (mut file, actual) = os_open(
            &vfs,
            Some(&filename(&path)),
            flags | OpenFlags::from_bits(0x10000),
        )
        .unwrap();
        assert_eq!(actual, flags);
        assert_eq!(faults.snapshot().open_files, 1);
        assert!(!os_access(&vfs, &path, Access::Exists).unwrap());
        file.write(4, b"abc").unwrap();
        file.write(0, b"xyz").unwrap();
        assert!(os_access(&vfs, &path, Access::Exists).unwrap());
        assert_eq!(file.file_size().unwrap(), 7);
        let mut bytes = [0xff; 6];
        assert_eq!(file.read(3, &mut bytes).unwrap_err().code, IOERR_SHORT_READ);
        assert_eq!(bytes, *b"\0abc\0\0");
        file.truncate(4).unwrap();
        file.sync(SyncFlags::DATA_ONLY).unwrap();
        file.close();
        file.close();
        assert_eq!(faults.snapshot().open_files, 0);
        assert_eq!(file.file_size().unwrap_err().code, ResultCode::MISUSE);
        os_delete(&vfs, &path, true).unwrap();
        assert_eq!(
            os_delete(&vfs, &path, false).unwrap_err().code,
            IOERR_DELETE_NOENT
        );
    }

    #[test]
    fn unnamed_temp_file_is_private_and_unlinked() {
        let dir = Scratch::new();
        let vfs = UnixVfs::default().with_temp_dir(dir.0.clone());
        let flags = OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::EXCLUSIVE
            | OpenFlags::DELETE_ON_CLOSE
            | OpenFlags::TEMP_DB;
        let (mut file, actual) = os_open_malloc(&vfs, None, flags).unwrap();
        assert_eq!(actual, flags);
        assert!(fs::read_dir(&dir.0).unwrap().next().is_none());
        file.lock(LockLevel::Shared).unwrap();
        file.write(0, b"temp").unwrap();
        let mut bytes = [0; 4];
        file.read(0, &mut bytes).unwrap();
        assert_eq!(bytes, *b"temp");
        file.close_free();
    }

    #[test]
    fn native_file_access_follows_symlinks_without_modifying_the_file() {
        let dir = Scratch::new();
        let db = dir.0.join("db");
        let alias = dir.0.join("alias");
        fs::write(&db, b"data").unwrap();
        fs::set_permissions(&db, fs::Permissions::from_mode(0o600)).unwrap();
        symlink(&db, &alias).unwrap();

        let vfs = UnixVfs::default();
        assert!(os_access(&vfs, &alias, Access::ReadWrite).unwrap());
        assert_eq!(fs::read(&db).unwrap(), b"data");
        if StdUnix.effective_uid().unwrap() != 0 {
            fs::set_permissions(&db, fs::Permissions::from_mode(0o400)).unwrap();
            assert!(os_access(&vfs, &alias, Access::ReadOnly).unwrap());
            assert!(!os_access(&vfs, &alias, Access::ReadWrite).unwrap());
        }
        fs::remove_file(&db).unwrap();
        assert!(!os_access(&vfs, &alias, Access::ReadOnly).unwrap());
    }

    #[test]
    fn native_directory_access_checks_caller_permissions() {
        let dir = Scratch::new();
        let writable = dir.0.join("writable 'directory;$");
        fs::create_dir(&writable).unwrap();
        let vfs = UnixVfs::default();
        assert!(os_access(&vfs, &writable, Access::ReadWrite).unwrap());
        assert!(!os_access(&vfs, &dir.0.join("absent"), Access::ReadWrite).unwrap());

        let uid = StdUnix.effective_uid().unwrap();
        if uid != 0 {
            let system_dir = Path::new("/");
            let metadata = fs::metadata(system_dir).unwrap();
            assert_ne!(metadata.uid(), uid);
            assert_eq!(metadata.mode() & 0o666, 0o644);
            assert!(os_access(&vfs, system_dir, Access::ReadOnly).unwrap());
            assert!(!os_access(&vfs, system_dir, Access::ReadWrite).unwrap());
        }
    }

    #[test]
    fn native_directory_access_ignores_unavailable_tmpdir() {
        const CHILD_DIR: &str = "SQLITE_VFS_TEST_ACCESS_CHILD_DIR";
        const NON_OWNER: &str = "SQLITE_VFS_TEST_ACCESS_NON_OWNER";
        if let Some(path) = env::var_os(CHILD_DIR) {
            let path = Path::new(&path);
            let metadata = fs::metadata(path).unwrap();
            assert_eq!(metadata.mode() & 0o777, 0o757);
            if env::var_os(NON_OWNER).is_some() {
                let (uid, gid) = unix_file_credentials().unwrap();
                assert_ne!(metadata.uid(), uid);
                assert_ne!(metadata.gid(), gid);
            }
            assert!(!Path::new(&env::var_os("TMPDIR").unwrap()).exists());
            assert!(os_access(&UnixVfs::default(), path, Access::ReadWrite).unwrap());
            assert!(fs::read_dir(path).unwrap().next().is_none());
            return;
        }

        let root = StdUnix.effective_uid() == Some(0);
        let dir = if root {
            Scratch::in_dir(Path::new("/tmp"))
        } else {
            Scratch::new()
        };
        let writable = dir.0.join("writable directory");
        fs::create_dir(&writable).unwrap();
        fs::set_permissions(&writable, fs::Permissions::from_mode(0o757)).unwrap();
        let mut child = test_child("native_directory_access_ignores_unavailable_tmpdir");
        if root {
            fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o711)).unwrap();
            fchown(File::open(&writable).unwrap(), None, Some(0)).unwrap();
            child.gid(65534).uid(65534).env(NON_OWNER, "1");
        }
        run_test_child(
            child
                .env(CHILD_DIR, &writable)
                .env("TMPDIR", dir.0.join("missing")),
        );
    }

    #[test]
    fn native_access_uses_effective_user_id() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_ACCESS_EFFECTIVE_UID";
        const UNPRIVILEGED_UID: u32 = 65534;
        if let Some(db) = env::var_os(CHILD_DB) {
            assert_eq!(StdUnix.effective_uid(), Some(UNPRIVILEGED_UID));
            let db = Path::new(&db);
            let vfs = UnixVfs::default();
            // Unlike access(2), the std-only check uses the effective user.
            // The real user (root) could access the file.
            assert_eq!(
                File::open(db).unwrap_err().kind(),
                io::ErrorKind::PermissionDenied
            );
            assert!(!os_access(&vfs, db, Access::ReadWrite).unwrap());
            assert!(!os_access(&vfs, db.parent().unwrap(), Access::ReadWrite).unwrap());
            return;
        }
        if StdUnix.effective_uid() != Some(0) {
            return;
        }

        let dir = Scratch::new();
        let db = dir.0.join("db");
        fs::write(&db, b"private").unwrap();
        fs::set_permissions(&db, fs::Permissions::from_mode(0o600)).unwrap();
        let executable = dir.0.join("access-child");
        fs::copy(env::current_exe().unwrap(), &executable).unwrap();
        let file = File::open(&executable).unwrap();
        fchown(&file, Some(UNPRIVILEGED_UID), None).unwrap();
        file.set_permissions(fs::Permissions::from_mode(0o4700))
            .unwrap();
        run_test_child(
            Command::new(executable)
                .args(test_child("native_access_uses_effective_user_id").get_args())
                .env(CHILD_DB, db),
        );
    }

    #[test]
    fn native_access_and_ownership_do_not_require_waitable_children() {
        const CHILD: &str = "SQLITE_VFS_TEST_NO_WAIT_CHILD";
        if env::var_os(CHILD).is_none() {
            let test = test_child("native_access_and_ownership_do_not_require_waitable_children");
            let mut command = if cfg!(target_os = "macos") {
                // Darwin does not inherit auto-reaping across exec. Deny
                // process creation instead, without changing the test runner.
                let mut shell = Command::new("/bin/sh");
                shell.args(["-c", "ulimit -u 0 && exec \"$@\"", "sqlite-vfs-test"]);
                shell
            } else {
                let mut launcher = Command::new("/usr/bin/env");
                launcher.arg("--ignore-signal=CHLD");
                launcher
            };
            run_test_child(
                command
                    .arg(test.get_program())
                    .args(test.get_args())
                    .env(CHILD, "1"),
            );
            return;
        }

        let dir = Scratch::new();
        let db = dir.0.join("db");
        fs::write(&db, b"db").unwrap();
        let owner = fs::metadata(&db).unwrap().uid();
        let wait = Command::new("/usr/bin/true").status();
        if cfg!(target_os = "linux") {
            assert_eq!(wait.unwrap_err().raw_os_error(), Some(10)); // ECHILD
        } else if owner != 0 {
            assert_eq!(wait.unwrap_err().kind(), io::ErrorKind::WouldBlock);
        }
        let vfs = UnixVfs::default();
        for path in [&db, &dir.0] {
            assert!(os_access(&vfs, path, Access::ReadOnly).unwrap());
            assert!(os_access(&vfs, path, Access::ReadWrite).unwrap());
        }
        assert_eq!(StdUnix.effective_uid(), Some(owner));
        if owner == 0 {
            fchown(File::open(&db).unwrap(), Some(12345), Some(23456)).unwrap();
            for (suffix, kind) in [
                ("-wal", OpenFlags::WAL),
                ("-journal", OpenFlags::MAIN_JOURNAL),
            ] {
                let path = path_with_suffix(&db, suffix);
                let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | kind;
                let (file, _) = os_open(&vfs, Some(&filename(&path)), flags).unwrap();
                let metadata = fs::metadata(&path).unwrap();
                assert_eq!((metadata.uid(), metadata.gid()), (12345, 23456));
                file.close_free();
            }
        }
        let tmp = dir.0.join("temp");
        fs::create_dir(&tmp).unwrap();
        let flags = OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::EXCLUSIVE
            | OpenFlags::DELETE_ON_CLOSE
            | OpenFlags::TEMP_DB;
        let (file, _) =
            os_open(&UnixVfs::default().with_temp_dir(tmp.clone()), None, flags).unwrap();
        file.close_free();
        assert!(fs::read_dir(tmp).unwrap().next().is_none());
    }

    #[test]
    fn wal_and_coordination_backing_can_be_reopened_by_database_owner() {
        const CHILD_DB: &str = "SQLITE_VFS_TEST_WAL_OWNERSHIP";
        const OWNER: u32 = 65534;
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let vfs = UnixVfs::default();
        if let Some(path) = env::var_os(CHILD_DB) {
            let mut reader = os_open(&vfs, Some(&filename(Path::new(&path))), flags)
                .unwrap()
                .0;
            reader.lock(LockLevel::Shared).unwrap();
            assert!(reader.check_reserved_lock().unwrap());
            let ShmMapping::ReadWrite(region) = reader.shm_map(0, 32_768, false).unwrap() else {
                panic!("database owner must be able to open the existing WAL backing");
            };
            let mut bytes = [0; 5];
            region.read(8, &mut bytes).unwrap();
            assert_eq!(&bytes, b"owner");
            reader.shm_lock(5, 1, ShmLock::LockExclusive).unwrap();
            return;
        }
        let root = StdUnix.effective_uid() == Some(0);
        let dir = if root {
            Scratch::in_dir(Path::new("/tmp"))
        } else {
            Scratch::new()
        };
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
        let descriptor = File::open(&path).unwrap();
        if root {
            fchown(&descriptor, Some(OWNER), Some(OWNER)).unwrap();
            fs::set_permissions(&dir.0, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let db_stat = descriptor.metadata().unwrap();
        let inode = StdInode::get(&path, &descriptor).unwrap();
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        writer.lock(LockLevel::Reserved).unwrap();
        let ShmMapping::ReadWrite(region) = writer.shm_map(0, 32_768, true).unwrap() else {
            panic!("expected to initialize a writable WAL index");
        };
        region.write(8, b"owner").unwrap();
        let mut backings = vec![fs::metadata(path_with_suffix(&path, "-shm")).unwrap()];
        for role in ["pending", "reserved", "shm-gate", "shm-live", "shm-slot-5"] {
            backings.push(inode.coordination(role, false).unwrap().metadata().unwrap());
        }
        for metadata in backings {
            assert_eq!(
                (metadata.uid(), metadata.gid()),
                (db_stat.uid(), db_stat.gid())
            );
            assert_eq!(metadata.mode() & 0o777, 0o600);
        }
        let mut child =
            test_child("wal_and_coordination_backing_can_be_reopened_by_database_owner");
        if root {
            let child_exe = dir.0.join("owner-test");
            fs::copy(child.get_program(), &child_exe).unwrap();
            let mut unprivileged = Command::new(child_exe);
            unprivileged.args(child.get_args()).gid(OWNER).uid(OWNER);
            child = unprivileged;
        }
        run_test_child(child.env(CHILD_DB, &path));
    }

    #[test]
    fn failed_wal_coordination_ownership_does_not_publish_a_gate() {
        const CHILD: &str = "SQLITE_VFS_TEST_WAL_GATE_CHOWN";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("failed_wal_coordination_ownership_does_not_publish_a_gate")
                    .env(CHILD, "1"),
            );
            return;
        }

        let dir = Scratch::new();
        let path = dir.0.join("db");
        fs::write(&path, b"db").unwrap();
        let native = StdInode::get(&path, &File::open(&path).unwrap()).unwrap();
        let mut inode = Arc::try_unwrap(native).ok().unwrap();
        let owner = inode.owner;
        inode.owner.0 = owner.0.wrapping_add(1);
        unix_set_system_call(Some("geteuid"), Some(UnixSyscall::Geteuid(|| Ok(0)))).unwrap();
        unix_set_system_call(
            Some("fchown"),
            Some(UnixSyscall::Fchown(|_, _, _| {
                Err(io::Error::from_raw_os_error(EIO))
            })),
        )
        .unwrap();

        assert_eq!(
            inode
                .coordination("shm-gate", true)
                .unwrap_err()
                .raw_os_error(),
            Some(EIO)
        );
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
        assert!(!inode.coordination_path("shm-gate").exists());
        inode.owner = owner;
        assert!(inode
            .coordination("shm-gate", true)
            .unwrap()
            .metadata()
            .unwrap()
            .is_file());
    }

    #[test]
    fn wal_index_owner_adjustment_is_best_effort_on_either_open_mode() {
        const CHILD: &str = "SQLITE_VFS_TEST_WAL_CHOWN";
        if env::var_os(CHILD).is_none() {
            run_test_child(
                test_child("wal_index_owner_adjustment_is_best_effort_on_either_open_mode")
                    .env(CHILD, "1"),
            );
            return;
        }

        static SHM_INODE: Mutex<Option<InodeId>> = Mutex::new(None);
        static CHOWNS: AtomicUsize = AtomicUsize::new(0);
        fn fail_shm_chown(file: &File, uid: u32, gid: u32) -> io::Result<()> {
            let metadata = file.metadata()?;
            if *SHM_INODE.lock().unwrap() == Some((metadata.dev(), metadata.ino())) {
                CHOWNS.fetch_add(1, Ordering::Relaxed);
                return Err(io::Error::from_raw_os_error(EIO));
            }
            fchown(file, Some(uid), Some(gid))
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let shm = path_with_suffix(&path, "-shm");
        fs::write(&path, b"db").unwrap();
        fs::write(&shm, b"stale index").unwrap();
        let metadata = fs::metadata(&shm).unwrap();
        *SHM_INODE.lock().unwrap() = Some((metadata.dev(), metadata.ino()));
        unix_set_system_call(Some("geteuid"), Some(UnixSyscall::Geteuid(|| Ok(0)))).unwrap();
        unix_set_system_call(Some("fchown"), Some(UnixSyscall::Fchown(fail_shm_chown))).unwrap();
        let vfs = UnixVfs::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::MAIN_DB;
        let mut writer = os_open(&vfs, Some(&filename(&path)), flags).unwrap().0;
        writer.lock(LockLevel::Shared).unwrap();
        assert!(matches!(
            writer.shm_map(0, 32_768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        assert_eq!(CHOWNS.load(Ordering::Relaxed), 1);
        writer.shm_unmap(false).unwrap();

        let mut reader = open_readonly_shm(&vfs, &path);
        assert_eq!(
            reader.shm_map(0, 32_768, false).err().unwrap().code,
            READONLY_CANTINIT
        );
        assert_eq!(CHOWNS.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn privileged_forced_read_only_open_restores_wal_index_owner() {
        if StdUnix.effective_uid() != Some(0) {
            return;
        }
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let shm = path_with_suffix(&path, "-shm");
        fs::write(&path, b"db").unwrap();
        fs::write(&shm, b"stale index").unwrap();
        fs::set_permissions(&shm, fs::Permissions::from_mode(0o600)).unwrap();
        let owner = (65534, 65534);
        fchown(File::open(&path).unwrap(), Some(owner.0), Some(owner.1)).unwrap();
        assert_ne!(fs::metadata(&shm).unwrap().uid(), owner.0);

        let mut reader = open_readonly_shm(&UnixVfs::default(), &path);
        assert_eq!(
            reader.shm_map(0, 32_768, false).err().unwrap().code,
            READONLY_CANTINIT
        );
        let metadata = fs::metadata(&shm).unwrap();
        assert_eq!((metadata.uid(), metadata.gid()), owner);
    }

    #[test]
    fn wal_mode_comes_from_database_and_readonly_write_keeps_ioerr() {
        let dir = Scratch::new();
        let db = dir.0.join("db");
        let wal = dir.0.join("db-wal02");
        let vfs = UnixVfs::default();
        let wal_flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::WAL;
        let err = os_open(&vfs, Some(&filename(&wal)), wal_flags)
            .err()
            .unwrap();
        assert_eq!(err.code, IOERR_FSTAT);
        fs::write(&db, b"db").unwrap();
        fs::set_permissions(&db, fs::Permissions::from_mode(0o640)).unwrap();
        let (file, _) = os_open(&vfs, Some(&filename(&wal)), wal_flags).unwrap();
        assert_eq!(fs::metadata(&wal).unwrap().mode() & 0o777, 0o640);
        file.close_free();
        let owner = fs::metadata(&db).unwrap().uid();
        assert_eq!(StdUnix.effective_uid(), Some(owner));
        if owner == 0 {
            let database = File::open(&db).unwrap();
            fchown(&database, Some(12345), Some(23456)).unwrap();
            assert_eq!(fs::metadata(&wal).unwrap().uid(), 0);
            let (file, _) = os_open(&vfs, Some(&filename(&wal)), wal_flags).unwrap();
            let metadata = fs::metadata(&wal).unwrap();
            assert_eq!((metadata.uid(), metadata.gid()), (12345, 23456));
            file.close_free();
        }
        let vfs = UnixVfs::new(b"test", LockingStyle::None);
        let (mut file, actual) = os_open(
            &vfs,
            Some(&filename(&db)),
            OpenFlags::MAIN_DB | OpenFlags::READ_ONLY,
        )
        .unwrap();
        assert!(actual.contains(OpenFlags::READ_ONLY));
        assert_eq!(file.write(0, b"x").unwrap_err().code, IOERR_WRITE);
    }

    #[test]
    fn pathname_expands_components_and_retains_non_utf8_bytes() {
        let dir = Scratch::new();
        fs::create_dir(dir.0.join("target")).unwrap();
        symlink("target", dir.0.join("alias")).unwrap();
        symlink("loop", dir.0.join("loop")).unwrap();
        let leaf = OsStr::from_bytes(b"db-\xff");
        let result =
            DbPath::resolve(&dir.0.join("alias/../alias").join(leaf), UNIX_MAX_PATHNAME).unwrap();
        assert!(result.resolved_symlink);
        assert_eq!(result.path, dir.0.join("target").join(leaf));
        let capacity = result.path.as_os_str().as_bytes().len() + 1;
        assert_eq!(
            DbPath::resolve(&result.path, capacity).unwrap_err().code,
            ResultCode::CANTOPEN
        );
        assert_eq!(
            DbPath::resolve(&result.path, capacity + 1).unwrap().path,
            result.path
        );
        assert_eq!(
            DbPath::resolve(&dir.0.join("loop/db"), UNIX_MAX_PATHNAME)
                .unwrap_err()
                .code,
            ResultCode::CANTOPEN
        );
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let err = os_open(
            &UnixVfs::new(b"test", LockingStyle::None),
            Some(&filename(&dir.0.join("alias"))),
            flags,
        )
        .err()
        .unwrap();
        assert_eq!(err.code, ResultCode::CANTOPEN);
    }

    #[test]
    fn explicit_dotfile_and_flock_strategies_contend_and_release() {
        let dir = Scratch::new();
        let path = filename(&dir.0.join("db"));
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        for style in [LockingStyle::DotFile, LockingStyle::Flock] {
            let vfs = UnixVfs::new(b"test", style);
            let (mut first, _) = os_open(&vfs, Some(&path), flags).unwrap();
            let (mut second, _) = os_open(&vfs, Some(&path), flags).unwrap();
            first.lock(LockLevel::Shared).unwrap();
            assert!(!first.check_reserved_lock().unwrap());
            assert_eq!(
                second.check_reserved_lock().unwrap(),
                style == LockingStyle::DotFile
            );
            assert_eq!(
                second.lock(LockLevel::Shared).unwrap_err().code,
                ResultCode::BUSY
            );
            first.lock(LockLevel::Exclusive).unwrap();
            first.unlock(LockLevel::Shared).unwrap();
            assert_eq!(
                second.lock(LockLevel::Shared).unwrap_err().code,
                ResultCode::BUSY
            );
            first.close();
            second.lock(LockLevel::Shared).unwrap();
            second.unlock(LockLevel::None).unwrap();
        }
    }

    #[test]
    fn os_malloc_failure_is_distinct_from_disk_full() {
        let dir = Scratch::new();
        let faults = Arc::new(Faults::new(FaultState {
            malloc_pending: 2,
            disk_full_pending: 1,
            ..FaultState::default()
        }));
        let vfs = UnixVfs::new(b"none", LockingStyle::None).with_faults(Arc::clone(&faults));
        let (mut file, _) = os_open(
            &vfs,
            Some(&filename(&dir.0.join("db"))),
            OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB,
        )
        .unwrap();
        let mut checkpoint_arg = ();
        let control = FileControl::Custom {
            opcode: 37,
            argument: &mut checkpoint_arg,
        };
        assert_eq!(
            file.file_control(control).unwrap_err().code,
            ResultCode::NOTFOUND
        );
        assert_eq!(
            file.write(0, b"x").unwrap_err().code,
            ResultCode::IOERR_NOMEM
        );
        assert!(!faults.snapshot().disk_full);
        assert_eq!(file.write(0, b"x").unwrap_err().code, ResultCode::FULL);
        assert_eq!(file.file_size().unwrap(), 0);
    }

    #[test]
    fn julian_milliseconds_use_floor_on_both_sides_of_unix_epoch() {
        assert_eq!(julian_millis(UNIX_EPOCH).unwrap(), JULIAN_UNIX_EPOCH_MS);
        assert_eq!(
            julian_millis(UNIX_EPOCH - Duration::from_nanos(1)).unwrap(),
            JULIAN_UNIX_EPOCH_MS - 1
        );
        assert_eq!(
            julian_millis(UNIX_EPOCH + Duration::from_micros(1_999)).unwrap(),
            JULIAN_UNIX_EPOCH_MS + 1
        );
    }

    struct TestPlatform {
        proxy_dir: PathBuf,
        styles: Mutex<Vec<LockingStyle>>,
        fail_mapping: AtomicBool,
        deny_temp_search: bool,
        powersafe_overwrite: bool,
        shm: Option<TestShm>,
    }

    impl TestPlatform {
        fn new(proxy_dir: PathBuf) -> Self {
            Self {
                proxy_dir,
                styles: Mutex::default(),
                fail_mapping: AtomicBool::new(false),
                deny_temp_search: false,
                powersafe_overwrite: false,
                shm: None,
            }
        }
    }

    #[derive(Clone)]
    struct TestShm {
        node: Arc<UnixShmNode>,
        region: TestRegion,
    }

    #[derive(Clone)]
    struct TestRegion(Arc<RecordingShm>);

    #[derive(Debug, PartialEq, Eq)]
    enum ShmEvent {
        Lock(u64, usize, ShmLock),
        Purge(bool),
    }

    #[derive(Default)]
    struct RecordingShm {
        events: Mutex<Vec<ShmEvent>>,
        bytes: Mutex<[u8; 32]>,
        block_next: AtomicBool,
        fail_unlock: AtomicBool,
    }

    impl UnixShmBacking for Arc<RecordingShm> {
        fn system_lock(&self, offset: u64, count: usize, lock: ShmLock) -> DbResult<()> {
            self.events
                .lock()
                .unwrap()
                .push(ShmEvent::Lock(offset, count, lock));
            if self.block_next.swap(false, Ordering::Relaxed) {
                return Err(busy());
            }
            if matches!(lock, ShmLock::UnlockShared | ShmLock::UnlockExclusive)
                && self.fail_unlock.load(Ordering::Relaxed)
            {
                return Err(DbError::new(IOERR_SHMLOCK, "injected WAL unlock failure"));
            }
            Ok(())
        }

        fn purge(&self, delete: bool) -> DbResult<()> {
            self.events.lock().unwrap().push(ShmEvent::Purge(delete));
            Ok(())
        }
    }

    impl ShmRegion for TestRegion {
        fn len(&self) -> usize {
            32
        }

        fn read(&self, offset: usize, output: &mut [u8]) -> DbResult<()> {
            output.copy_from_slice(&self.0.bytes.lock().unwrap()[offset..offset + output.len()]);
            Ok(())
        }

        fn write(&mut self, offset: usize, input: &[u8]) -> DbResult<()> {
            self.0.bytes.lock().unwrap()[offset..offset + input.len()].copy_from_slice(input);
            Ok(())
        }
    }

    struct TestLocking {
        level: LockLevel,
        shm: Option<TestShm>,
        attachment: Option<UnixShmAttachment>,
    }

    impl UnixLocking for TestLocking {
        fn io_methods(&self) -> IoMethods {
            IoMethods {
                version: 3,
                shared_memory: self.shm.is_some(),
            }
        }

        fn lock(&mut self, _: &File, level: LockLevel) -> DbResult<()> {
            self.level = self.level.max(level);
            Ok(())
        }

        fn unlock(&mut self, _: &File, level: LockLevel) -> DbResult<()> {
            self.level = self.level.min(level);
            Ok(())
        }

        fn check_reserved_lock(&mut self, _: &File) -> DbResult<bool> {
            Ok(self.level >= LockLevel::Reserved)
        }

        fn level(&self) -> LockLevel {
            self.level
        }

        fn shm_map(&mut self, page: u32, size: usize, _: bool) -> DbResult<ShmMapping<'_>> {
            let shm = self.shm.as_mut().unwrap();
            assert_eq!((page, size), (0, shm.region.len()));
            if self.attachment.is_none() {
                self.attachment = shm.node.attach();
            }
            assert!(self.attachment.as_ref().unwrap().is_attached());
            Ok(ShmMapping::ReadWrite(&mut shm.region))
        }

        fn shm_attachment(&mut self) -> Option<&mut UnixShmAttachment> {
            self.attachment.as_mut()
        }

        fn close(self: Box<Self>, _: File) -> DbResult<()> {
            assert_eq!(self.level(), LockLevel::None);
            Ok(())
        }
    }

    struct TestMapping(Vec<u8>);

    impl FileMapping for TestMapping {
        fn bytes(&self) -> &[u8] {
            &self.0
        }
    }

    impl UnixPlatform for TestPlatform {
        fn database_locking(
            &self,
            _: &Path,
            _: &File,
            style: LockingStyle,
            _: bool,
        ) -> DbResult<Box<dyn UnixLocking>> {
            self.styles.lock().unwrap().push(style);
            Ok(Box::new(TestLocking {
                level: LockLevel::None,
                shm: self.shm.clone(),
                attachment: None,
            }))
        }

        fn access(
            &self,
            path: &Path,
            read: bool,
            write: bool,
            execute: bool,
        ) -> Option<io::Result<bool>> {
            if execute && self.deny_temp_search {
                return Some(Ok(false));
            }
            let mode = (u32::from(read) << 8) | (u32::from(write) << 7) | (u32::from(execute) << 6);
            Some(fs::metadata(path).map(|metadata| metadata.mode() & mode == mode))
        }

        fn map_readonly(
            &self,
            file: &File,
            length: usize,
        ) -> io::Result<Option<Box<dyn FileMapping>>> {
            if self.fail_mapping.load(Ordering::Relaxed) {
                return Err(io::Error::from_raw_os_error(12));
            }
            let mut bytes = vec![0; length];
            file.read_exact_at(&mut bytes, 0)?;
            Ok(Some(Box::new(TestMapping(bytes))))
        }

        fn supports_powersafe_overwrite(&self, _: &File) -> bool {
            self.powersafe_overwrite
        }

        fn proxy_host_id(&self) -> io::Result<[u8; PROXY_HOSTIDLEN]> {
            Ok([0x23; PROXY_HOSTIDLEN])
        }

        fn filesystem(&self, _: &File) -> Option<io::Result<UnixFilesystem>> {
            Some(Ok(UnixFilesystem {
                name: b"hfs".to_vec(),
                local: true,
                read_only: false,
            }))
        }

        fn proxy_lock_directory(&self) -> io::Result<PathBuf> {
            Ok(self.proxy_dir.clone())
        }
    }

    #[test]
    fn temp_filename_file_control_returns_empty_buffer_when_no_directory_is_usable() {
        let dir = Scratch::new();
        let platform = TestPlatform {
            deny_temp_search: true,
            ..TestPlatform::new(dir.0.clone())
        };
        let vfs = UnixVfs::default()
            .with_platform(Arc::new(platform))
            .with_temp_dir(dir.0.clone());
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE;
        let mut file = vfs
            .open(
                Some(&filename(&dir.0.join("db"))),
                flags | OpenFlags::MAIN_DB,
            )
            .unwrap()
            .0;
        let mut output = Some(dir.0.join("unchanged"));
        file.file_control(FileControl::Custom {
            opcode: TEMP_FILENAME,
            argument: &mut output,
        })
        .unwrap();
        assert_eq!(output, Some(PathBuf::new()));
        let flags = flags | OpenFlags::EXCLUSIVE | OpenFlags::DELETE_ON_CLOSE | OpenFlags::TEMP_DB;
        assert_eq!(vfs.open(None, flags).err().unwrap().code, IOERR_GETTEMPPATH);
    }

    #[test]
    fn powersafe_overwrite_requires_backend_support_and_requested_mode() {
        let dir = Scratch::new();
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB | OpenFlags::URI;
        let mut name = filename(&dir.0.join("db"));
        name.parameters
            .push((b"psow"[..].into(), b"off"[..].into()));
        for powersafe_overwrite in [false, true] {
            let vfs = UnixVfs::default().with_platform(Arc::new(TestPlatform {
                powersafe_overwrite,
                ..TestPlatform::new(dir.0.clone())
            }));
            let mut file = vfs.open(Some(&name), flags).unwrap().0;
            assert_eq!(file.device_characteristics() & IOCAP_POWERSAFE_OVERWRITE, 0);
            file.file_control(FileControl::Custom {
                opcode: POWERSAFE_OVERWRITE,
                argument: &mut 1_i32,
            })
            .unwrap();
            assert_eq!(
                file.device_characteristics() & IOCAP_POWERSAFE_OVERWRITE != 0,
                powersafe_overwrite
            );
            file.file_control(FileControl::Custom {
                opcode: POWERSAFE_OVERWRITE,
                argument: &mut 0_i32,
            })
            .unwrap();
            assert_eq!(file.device_characteristics() & IOCAP_POWERSAFE_OVERWRITE, 0);
        }
    }

    #[test]
    fn registered_vfs_dispatches_injected_platform_without_replacing_its_identity() {
        let dir = Scratch::new();
        let name = filename(&dir.0.join("db"));
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let unix = vfs_find(Some(b"unix")).unwrap().unwrap();
        let unix_excl = vfs_find(Some(b"unix-excl")).unwrap().unwrap();
        let backing = Arc::new(RecordingShm::default());
        let node = Arc::new(UnixShmNode::new(Box::new(backing.clone())));
        let platform = Arc::new(TestPlatform {
            shm: Some(TestShm {
                node: node.clone(),
                region: TestRegion(backing.clone()),
            }),
            ..TestPlatform::new(dir.0.join("proxy"))
        });
        install_builtin_unix_platform(platform.clone()).unwrap();
        assert!(Arc::ptr_eq(
            &unix,
            &vfs_find(Some(b"unix")).unwrap().unwrap()
        ));

        assert!(os_access(unix.as_ref(), &dir.0, Access::ReadWrite).unwrap());
        let denied = dir.0.join("denied");
        fs::create_dir(&denied).unwrap();
        fs::set_permissions(&denied, fs::Permissions::from_mode(0o500)).unwrap();
        assert!(!os_access(unix.as_ref(), &denied, Access::ReadWrite).unwrap());
        assert!(!os_access(unix.as_ref(), &dir.0.join("absent"), Access::ReadWrite).unwrap());

        let (mut file, _) = os_open(unix.as_ref(), Some(&name), flags).unwrap();
        file.lock(LockLevel::Shared).unwrap();
        assert_eq!(file.io_methods().unwrap().version, 3);
        file.write(0, &[7; 512]).unwrap();
        let mut limit = 512;
        file.file_control(FileControl::MmapSize(&mut limit))
            .unwrap();
        assert_eq!(file.fetch(0, 3).unwrap(), Some(&[7, 7, 7][..]));
        assert_eq!(file.fetch(255, 1).unwrap(), Some(&[7][..]));
        assert!(file.fetch(256, 1).unwrap().is_none());
        file.write(0, &[9]).unwrap();
        let mut bytes = [0; 3];
        file.read(0, &mut bytes).unwrap();
        assert_eq!(bytes, [9, 7, 7]);
        assert_eq!(file.fetch(0, 3).unwrap(), Some(&[9, 7, 7][..]));
        let (mut peer, _) = os_open(unix.as_ref(), Some(&name), flags).unwrap();
        file.unlock(LockLevel::None).unwrap();
        peer.lock(LockLevel::Shared).unwrap();
        peer.lock(LockLevel::Exclusive).unwrap();
        peer.write(1, &[8]).unwrap();
        peer.unlock(LockLevel::None).unwrap();
        file.lock(LockLevel::Shared).unwrap();
        file.read(0, &mut bytes).unwrap();
        assert_eq!(bytes, [9, 8, 7]);
        assert_eq!(file.fetch(0, 3).unwrap(), Some(&[9, 8, 7][..]));
        file.unfetch().unwrap();

        platform.fail_mapping.store(true, Ordering::Relaxed);
        assert!(file.fetch(0, 1).unwrap().is_none());
        let mut limit = -1;
        file.file_control(FileControl::MmapSize(&mut limit))
            .unwrap();
        assert_eq!(limit, 0);
        let mut byte = [0];
        file.read(0, &mut byte).unwrap();
        assert_eq!(byte, [9]);

        let ShmMapping::ReadWrite(region) = file.shm_map(0, 32, true).unwrap() else {
            panic!("expected a WAL-index page");
        };
        region.write(8, b"index").unwrap();
        file.shm_barrier().unwrap();
        let ShmMapping::ReadWrite(region) = peer.shm_map(0, 32, false).unwrap() else {
            panic!("expected the existing WAL-index page");
        };
        let mut bytes = [0; 5];
        region.read(8, &mut bytes).unwrap();
        assert_eq!(&bytes, b"index");

        file.shm_lock(2, 1, ShmLock::LockShared).unwrap();
        peer.shm_lock(2, 1, ShmLock::LockShared).unwrap();
        file.shm_lock(2, 1, ShmLock::UnlockShared).unwrap();
        assert_eq!(
            file.shm_lock(2, 1, ShmLock::LockExclusive)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        peer.shm_lock(2, 1, ShmLock::UnlockShared).unwrap();

        backing.block_next.store(true, Ordering::Relaxed);
        assert_eq!(
            file.shm_lock(6, 2, ShmLock::LockExclusive)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        file.shm_lock(6, 2, ShmLock::LockExclusive).unwrap();
        assert_eq!(
            peer.shm_lock(7, 1, ShmLock::LockShared).unwrap_err().code,
            ResultCode::BUSY
        );
        file.shm_lock(6, 2, ShmLock::UnlockExclusive).unwrap();

        file.shm_unmap(true).unwrap();
        assert_eq!(backing.events.lock().unwrap().len(), 5);
        peer.shm_unmap(true).unwrap();
        assert_eq!(
            *backing.events.lock().unwrap(),
            [
                ShmEvent::Lock(122, 1, ShmLock::LockShared),
                ShmEvent::Lock(122, 1, ShmLock::UnlockShared),
                ShmEvent::Lock(126, 2, ShmLock::LockExclusive),
                ShmEvent::Lock(126, 2, ShmLock::LockExclusive),
                ShmEvent::Lock(126, 2, ShmLock::UnlockExclusive),
                ShmEvent::Purge(true),
            ],
        );
        assert!(node.attach().is_none());
        peer.close_free();
        file.close_free();

        let (mut file, _) = os_open(unix_excl.as_ref(), Some(&name), flags).unwrap();
        file.lock(LockLevel::Shared).unwrap();
        file.close_free();
        assert_eq!(
            *platform.styles.lock().unwrap(),
            [
                LockingStyle::Posix,
                LockingStyle::Posix,
                LockingStyle::Exclusive
            ],
        );
    }

    #[test]
    fn only_the_last_wal_attachment_can_request_backing_deletion() {
        let backing = Arc::new(RecordingShm::default());
        let node = Arc::new(UnixShmNode::new(Box::new(backing.clone())));
        let mut first = node.attach().unwrap();
        let mut last = node.attach().unwrap();
        first.detach(true).unwrap();
        assert!(backing.events.lock().unwrap().is_empty());
        last.detach(false).unwrap();
        assert_eq!(*backing.events.lock().unwrap(), [ShmEvent::Purge(false)]);
    }

    #[test]
    fn wal_detach_retires_last_user_and_purges_despite_persistent_unlock_failure() {
        let backing = Arc::new(RecordingShm::default());
        let node = Arc::new(UnixShmNode::new(Box::new(backing.clone())));
        let mut first = node.attach().unwrap();
        let mut last = node.attach().unwrap();
        first.lock(2, 1, ShmLock::LockShared).unwrap();
        last.lock(2, 1, ShmLock::LockShared).unwrap();
        first.lock(5, 1, ShmLock::LockExclusive).unwrap();
        backing.fail_unlock.store(true, Ordering::Relaxed);
        assert_eq!(
            first.lock(5, 1, ShmLock::UnlockExclusive).unwrap_err().code,
            IOERR_SHMLOCK
        );
        assert_eq!(first.detach(false).unwrap_err().code, IOERR_SHMLOCK);
        assert!(!first.is_attached());
        assert_eq!(
            last.lock(5, 1, ShmLock::LockExclusive).unwrap_err().code,
            IOERR_SHMLOCK
        );
        backing.fail_unlock.store(false, Ordering::Relaxed);
        last.lock(5, 1, ShmLock::LockExclusive).unwrap();
        backing.fail_unlock.store(true, Ordering::Relaxed);
        assert_eq!(last.detach(true).unwrap_err().code, IOERR_SHMLOCK);
        assert!(!last.is_attached());
        assert!(node.attach().is_none());
        drop(first);
        drop(last);
        let events = backing.events.lock().unwrap();
        assert!(events.contains(&ShmEvent::Lock(122, 1, ShmLock::UnlockShared)));
        assert!(events.contains(&ShmEvent::Lock(125, 1, ShmLock::UnlockExclusive)));
        assert_eq!(
            events
                .iter()
                .filter(|event| matches!(event, ShmEvent::Purge(_)))
                .collect::<Vec<_>>(),
            [&ShmEvent::Purge(true)]
        );
    }

    #[test]
    fn version_one_locking_styles_cannot_expose_provider_wal() {
        let dir = Scratch::new();
        let name = filename(&dir.0.join("db"));
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let backing = Arc::new(RecordingShm::default());
        let platform = Arc::new(TestPlatform {
            shm: Some(TestShm {
                node: Arc::new(UnixShmNode::new(Box::new(backing.clone()))),
                region: TestRegion(backing.clone()),
            }),
            ..TestPlatform::new(dir.0.join("proxy"))
        });
        for style in [LockingStyle::Afp, LockingStyle::Nfs, LockingStyle::Proxy] {
            let vfs = UnixVfs::new(b"test", style).with_platform(platform.clone());
            let (mut file, _) = os_open(&vfs, Some(&name), flags).unwrap();
            assert_eq!(file.io_methods(), Some(IoMethods::V1));
            assert_eq!(file.shm_map(0, 32, true).err().unwrap().code, IOERR_SHMMAP);
            assert_eq!(
                file.shm_lock(0, 1, ShmLock::LockExclusive)
                    .unwrap_err()
                    .code,
                IOERR_SHMLOCK
            );
            file.shm_unmap(true).unwrap();
        }
        assert!(backing.events.lock().unwrap().is_empty());
    }

    #[test]
    fn registered_vfs_dispatches_extension_loader_after_registration() {
        struct Loader(Arc<AtomicBool>);
        struct Library(Arc<AtomicBool>);

        impl ExtensionLoader for Loader {
            fn open(&self, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
                if path == Path::new("test-extension") {
                    Ok(Box::new(Library(Arc::clone(&self.0))))
                } else {
                    Err(DbError::new(ResultCode::ERROR, "loader: missing"))
                }
            }
        }

        impl ExtensionLibrary for Library {
            fn symbol(&self, name: &[u8]) -> DbResult<Box<dyn Any + Send>> {
                if name == b"test_entry" {
                    Ok(Box::new(17_u32))
                } else {
                    Err(DbError::new(ResultCode::ERROR, "loader: unknown symbol"))
                }
            }

            fn close(self: Box<Self>) {
                self.0.store(true, Ordering::Relaxed);
            }
        }

        let vfs = vfs_find(Some(b"unix")).unwrap().unwrap();
        let closed = Arc::new(AtomicBool::new(false));
        install_builtin_extension_loader(Arc::new(Loader(Arc::clone(&closed)))).unwrap();
        let error = os_dl_open(vfs.as_ref(), Path::new("missing"))
            .err()
            .unwrap();
        let mut message = [0_u8; 16];
        os_dl_error(Some(&error), &mut message);
        assert_eq!(&message, b"loader: missing\0");
        let library = os_dl_open(vfs.as_ref(), Path::new("test-extension")).unwrap();
        let symbol = os_dl_sym(library.as_ref(), b"test_entry").unwrap();
        assert_eq!(symbol.downcast_ref::<u32>(), Some(&17));
        assert!(os_dl_sym(library.as_ref(), b"unknown").is_err());
        os_dl_close(library);
        assert!(closed.load(Ordering::Relaxed));
    }

    #[test]
    fn proxy_conch_lifecycle_persists_path_and_rejects_switch_while_locked() {
        let dir = Scratch::new();
        let path = dir.0.join("db");
        let vfs = UnixVfs::new(b"proxy-test", LockingStyle::Posix)
            .with_platform(Arc::new(TestPlatform::new(dir.0.join("proxy"))));
        let name = filename(&path);
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let (mut file, _) = os_open(&vfs, Some(&name), flags).unwrap();
        let mut lock_path = None;
        file.file_control(FileControl::GetLockProxyFile(&mut lock_path))
            .unwrap();
        assert!(lock_path.is_none());

        file.file_control(FileControl::SetLockProxyFile(Some(Path::new(":auto:"))))
            .unwrap();
        assert_eq!(file.io_methods(), Some(IoMethods::V1));
        file.lock(LockLevel::Shared).unwrap();
        file.lock(LockLevel::Reserved).unwrap();
        assert!(file.check_reserved_lock().unwrap());
        let other = dir.0.join("replacement/lock");
        let switch = |file: &mut crate::os::OsFile| {
            file.file_control(FileControl::SetLockProxyFile(Some(&other)))
        };
        assert_eq!(switch(&mut file).unwrap_err().code, ResultCode::BUSY);
        assert_eq!(
            file.file_control(FileControl::SetLockProxyFile(None))
                .unwrap_err()
                .code,
            ResultCode::ERROR,
        );
        file.unlock(LockLevel::None).unwrap();
        switch(&mut file).unwrap();
        file.file_control(FileControl::GetLockProxyFile(&mut lock_path))
            .unwrap();
        assert_eq!(lock_path.as_deref(), Some(other.as_path()));
        assert!(other.is_file());
        file.close_free();

        let data = fs::read(proxy_conch_path(&path).unwrap()).unwrap();
        let record = ConchRecord::parse(&data).unwrap();
        assert_eq!(record.host_id, [0x23; PROXY_HOSTIDLEN]);
        assert_eq!(record.lock_path, other);

        let (mut file, _) = os_open(&vfs, Some(&name), flags).unwrap();
        file.file_control(FileControl::SetLockProxyFile(Some(Path::new(":auto:"))))
            .unwrap();
        file.file_control(FileControl::GetLockProxyFile(&mut lock_path))
            .unwrap();
        assert_eq!(lock_path.as_deref(), Some(other.as_path()));
    }

    #[test]
    fn proxy_helpers_keep_the_version_host_and_non_utf8_path_bytes() {
        let db = Path::new(OsStr::from_bytes(b"/var/db-\xff"));
        assert_eq!(
            proxy_conch_path(db).unwrap().as_os_str().as_bytes(),
            b"/var/.db-\xff-conch"
        );
        let lock_path = proxy_auto_lock_path(Path::new("/tmp"), db, 20).unwrap();
        assert_eq!(lock_path.as_os_str().as_bytes(), b"/tmp/_var_db-:auto:");
        let record = ConchRecord {
            host_id: [0x12; PROXY_HOSTIDLEN],
            lock_path: db,
        };
        let mut bytes = record.encode().unwrap();
        assert_eq!(bytes[0], PROXY_CONCHVERSION);
        assert_eq!(&bytes[PROXY_PATHINDEX..], db.as_os_str().as_bytes());
        assert_eq!(ConchRecord::parse(&bytes), Some(record));
        bytes[0] = 1;
        assert_eq!(ConchRecord::parse(&bytes), None);
        let mut longest = vec![b'x'; SQLITE_MAX_PATHLEN];
        assert!(ConchRecord {
            host_id: [0; PROXY_HOSTIDLEN],
            lock_path: Path::new(OsStr::from_bytes(&longest)),
        }
        .encode()
        .is_err());
        longest.pop();
        assert_eq!(
            ConchRecord {
                host_id: [0; PROXY_HOSTIDLEN],
                lock_path: Path::new(OsStr::from_bytes(&longest)),
            }
            .encode()
            .unwrap()
            .len(),
            PROXY_MAXCONCHLEN - 1
        );
    }
}
