//! Unix file I/O and file controls. The platform layer owns inode and WAL locks.

#![forbid(unsafe_code)]

use super::part_02::{
    busy, checked_offset, coord_error, report, std_access, std_temp_dir_access,
    unix_file_credentials, Locking, StdShmLocks, UnixFile, UnixVfs, EIO, O_NOFOLLOW, UNIX_SHM_BASE,
};
use crate::os::{
    Access, FileControl, IoMethods, LockLevel, OpenFlags, ShmLock, ShmMapping, SyncFlags, VfsFile,
    IOERR_FSTAT, IOERR_FSYNC, IOERR_LOCK, IOERR_READ, IOERR_SHORT_READ, IOERR_TRUNCATE,
    IOERR_UNLOCK, IOERR_WRITE, SQLITE_DEFAULT_SECTOR_SIZE, WAL_LOCK_COUNT,
};
use core::global::SQLITE3_CONFIG;
use core::sqliteint::{DbError, DbResult, FileName, ResultCode, SQLITE_POWERSAFE_OVERWRITE};
use std::any::Any;
use std::env;
use std::fs::{self, DirBuilder, File, FileTimes, Metadata, OpenOptions, TryLockError};
use std::io::{self, Read};
use std::os::unix::fs::{
    fchown, DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt, PermissionsExt,
};
use std::path::{Path, PathBuf};
#[cfg(target_os = "macos")]
use std::sync::OnceLock;
use std::sync::RwLock;
use std::time::SystemTime;

const SIZE_HINT: i32 = 5;
const CHUNK_SIZE: i32 = 6;
const PERSIST_WAL: i32 = 10;
const VFS_NAME: i32 = 12;
pub(super) const POWERSAFE_OVERWRITE: i32 = 13;
pub(super) const TEMP_FILENAME: i32 = 16;
const HAS_MOVED: i32 = 20;
const EXTERNAL_READER: i32 = 40;
pub(super) const NULL_IO: i32 = 43;

pub(super) const IOCAP_POWERSAFE_OVERWRITE: u32 = 0x1000;
const IOCAP_SUBPAGE_READ: u32 = 0x8000;
pub(super) const DOTLOCK_SUFFIX: &str = ".lock";
const EBADF: i32 = 9;
const ENXIO: i32 = 6;
const ENOSPC: i32 = 28;
const EPERM: i32 = 1;
const EBUSY: i32 = 16;
const ERANGE: i32 = 34;
#[cfg(target_os = "macos")]
const EDEVERR: i32 = 83;
// These are not available as distinct stable io::ErrorKind variants.
#[cfg(target_os = "macos")]
const ENOLCK: i32 = 77;
#[cfg(target_os = "linux")]
const ENOLCK: i32 = 37;

pub const UNIX_SHM_DMS: u64 = UNIX_SHM_BASE + WAL_LOCK_COUNT as u64;
const IOERR_CORRUPTFS: ResultCode = ResultCode(ResultCode::IOERR.0 | (33 << 8));
pub(super) const FIRST_WAL_READER_SLOT: usize = 3;
const DEFAULT_FILE_MODE: u32 = 0o644;

#[cfg(target_os = "macos")]
type FileSync = fn(&File, bool) -> io::Result<()>;
#[cfg(target_os = "macos")]
static BUILTIN_FILE_SYNC: OnceLock<FileSync> = OnceLock::new();

/// Install a Darwin sync adapter that distinguishes fsync from F_FULLFSYNC.
#[cfg(target_os = "macos")]
pub fn install_builtin_unix_file_sync(sync: FileSync) -> DbResult<()> {
    BUILTIN_FILE_SYNC.set(sync).map_err(|_| {
        DbError::new(
            ResultCode::MISUSE,
            "built-in Unix file sync already installed",
        )
    })
}

fn sync_file(file: &File, _full: bool) -> io::Result<()> {
    #[cfg(target_os = "macos")]
    {
        if let Some(sync) = BUILTIN_FILE_SYNC.get() {
            return sync(file, _full);
        }
        file.sync_all()
    }
    #[cfg(not(target_os = "macos"))]
    file.sync_data()
}

pub(super) fn sync_directory(file: &File) -> io::Result<()> {
    #[cfg(target_os = "macos")]
    {
        sync_file(file, false)
    }
    #[cfg(not(target_os = "macos"))]
    file.sync_all()
}

/// Typed counterparts to the overridable system calls used by the Unix VFS.
/// Raw descriptor operations, mmap, and fcntl are not exposed as callbacks.
#[derive(Clone, Copy)]
pub enum UnixSyscall {
    Open(fn(&Path, &OpenOptions) -> io::Result<File>),
    Access(fn(&Path, Access) -> bool),
    Getcwd(fn() -> io::Result<PathBuf>),
    Stat(fn(&Path) -> io::Result<Metadata>),
    Fstat(fn(&File) -> io::Result<Metadata>),
    Ftruncate(fn(&File, u64) -> io::Result<()>),
    Read(fn(&mut File, &mut [u8]) -> io::Result<usize>),
    Pread(fn(&File, &mut [u8], u64) -> io::Result<usize>),
    Pwrite(fn(&File, &[u8], u64) -> io::Result<usize>),
    Fchmod(fn(&File, u32) -> io::Result<()>),
    Unlink(fn(&Path) -> io::Result<()>),
    /// `Ok(None)` opts out of syncing the parent directory.
    OpenDirectory(fn(&Path) -> io::Result<Option<File>>),
    Mkdir(fn(&Path) -> io::Result<()>),
    Rmdir(fn(&Path) -> io::Result<()>),
    Fchown(fn(&File, u32, u32) -> io::Result<()>),
    Geteuid(fn() -> io::Result<u32>),
    Readlink(fn(&Path) -> io::Result<PathBuf>),
    Lstat(fn(&Path) -> io::Result<Metadata>),
}

impl UnixSyscall {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Open(_) => "open",
            Self::Access(_) => "access",
            Self::Getcwd(_) => "getcwd",
            Self::Stat(_) => "stat",
            Self::Fstat(_) => "fstat",
            Self::Ftruncate(_) => "ftruncate",
            Self::Read(_) => "read",
            Self::Pread(_) => "pread",
            Self::Pwrite(_) => "pwrite",
            Self::Fchmod(_) => "fchmod",
            Self::Unlink(_) => "unlink",
            Self::OpenDirectory(_) => "openDirectory",
            Self::Mkdir(_) => "mkdir",
            Self::Rmdir(_) => "rmdir",
            Self::Fchown(_) => "fchown",
            Self::Geteuid(_) => "geteuid",
            Self::Readlink(_) => "readlink",
            Self::Lstat(_) => "lstat",
        }
    }
}

const DEFAULT_SYSCALLS: [UnixSyscall; 18] = [
    UnixSyscall::Open(|path, options| options.open(path)),
    UnixSyscall::Access(|path, mode| match mode {
        Access::Exists => retry(|| fs::metadata(path)).is_ok(),
        Access::ReadOnly | Access::ReadWrite => std_access(path, mode == Access::ReadWrite),
    }),
    UnixSyscall::Getcwd(env::current_dir),
    UnixSyscall::Stat(|path| fs::metadata(path)),
    UnixSyscall::Fstat(File::metadata),
    UnixSyscall::Ftruncate(File::set_len),
    UnixSyscall::Read(File::read),
    UnixSyscall::Pread(FileExt::read_at),
    UnixSyscall::Pwrite(FileExt::write_at),
    UnixSyscall::Fchmod(|file, mode| file.set_permissions(fs::Permissions::from_mode(mode))),
    UnixSyscall::Unlink(|path| fs::remove_file(path)),
    UnixSyscall::OpenDirectory(open_directory),
    UnixSyscall::Mkdir(|path| DirBuilder::new().mode(0o777).create(path)),
    UnixSyscall::Rmdir(|path| fs::remove_dir(path)),
    UnixSyscall::Fchown(|file, uid, gid| fchown(file, Some(uid), Some(gid))),
    UnixSyscall::Geteuid(|| unix_file_credentials().map(|(uid, _)| uid)),
    UnixSyscall::Readlink(|path| fs::read_link(path)),
    UnixSyscall::Lstat(|path| fs::symlink_metadata(path)),
];

static SYSCALLS: RwLock<[UnixSyscall; DEFAULT_SYSCALLS.len()]> = RwLock::new(DEFAULT_SYSCALLS);

fn syscall_index(name: &str) -> Option<usize> {
    DEFAULT_SYSCALLS.iter().position(|call| call.name() == name)
}

pub fn unix_set_system_call(name: Option<&str>, replacement: Option<UnixSyscall>) -> DbResult<()> {
    let mut calls = SYSCALLS.write().expect("Unix I/O syscall table");
    let Some(name) = name else {
        *calls = DEFAULT_SYSCALLS;
        return Ok(());
    };
    let index = syscall_index(name)
        .ok_or_else(|| DbError::new(ResultCode::NOTFOUND, "unknown Unix I/O system call"))?;
    if replacement.is_some_and(|call| call.name() != name) {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "Unix I/O system call replacement has the wrong signature",
        ));
    }
    calls[index] = replacement.unwrap_or(DEFAULT_SYSCALLS[index]);
    Ok(())
}

pub fn unix_get_system_call(name: &str) -> Option<UnixSyscall> {
    let index = syscall_index(name)?;
    Some(SYSCALLS.read().expect("Unix I/O syscall table")[index])
}

pub fn unix_next_system_call(name: Option<&str>) -> Option<&'static str> {
    let next = match name {
        None => 0,
        Some(name) => syscall_index(name)? + 1,
    };
    DEFAULT_SYSCALLS.get(next).map(|call| call.name())
}

fn open_directory(path: &Path) -> io::Result<Option<File>> {
    let directory = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    system_open(directory, OpenOptions::new().read(true))
        .inspect_err(|error| {
            report(
                ResultCode::CANTOPEN,
                "openDirectory",
                Some(directory),
                error,
            );
        })
        .map(Some)
}

pub(super) fn retry<T>(mut op: impl FnMut() -> io::Result<T>) -> io::Result<T> {
    loop {
        match op() {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            result => return result,
        }
    }
}

pub(super) fn system_open(path: &Path, options: &OpenOptions) -> io::Result<File> {
    let Some(UnixSyscall::Open(open)) = unix_get_system_call("open") else {
        unreachable!("typed open entry")
    };
    retry(|| open(path, options))
}

pub(super) fn robust_open(path: &Path, flags: OpenFlags, mode: Option<u32>) -> io::Result<File> {
    let write = flags.contains(OpenFlags::READ_WRITE);
    let create = flags.contains(OpenFlags::CREATE);
    let exclusive = flags.contains(OpenFlags::EXCLUSIVE);
    if exclusive && !create {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let mode = mode.filter(|&mode| mode != 0);
    let file = system_open(
        path,
        OpenOptions::new()
            .read(true)
            .write(write)
            .create(create && !exclusive)
            .create_new(exclusive)
            .mode(mode.unwrap_or(DEFAULT_FILE_MODE))
            .custom_flags(O_NOFOLLOW),
    )?;
    if retry(|| file.metadata())?.is_dir() {
        return Err(io::Error::from(io::ErrorKind::IsADirectory));
    }
    if let Some(mode) = mode.filter(|&mode| {
        retry_fstat(&file).is_ok_and(|stat| stat.len() == 0 && stat.mode() & 0o777 != mode)
    }) {
        let Some(UnixSyscall::Fchmod(chmod)) = unix_get_system_call("fchmod") else {
            unreachable!("typed fchmod entry")
        };
        // SQLite treats mode correction as best effort, including under the SHM gate.
        let _ = chmod(&file, mode);
    }
    Ok(file)
}

pub(super) fn system_access(path: &Path, mode: Access) -> bool {
    let Some(UnixSyscall::Access(access)) = unix_get_system_call("access") else {
        unreachable!("typed access entry")
    };
    access(path, mode)
}

pub(super) fn system_current_dir() -> io::Result<PathBuf> {
    let Some(UnixSyscall::Getcwd(getcwd)) = unix_get_system_call("getcwd") else {
        unreachable!("typed getcwd entry")
    };
    retry(getcwd)
}

pub(super) fn system_stat(path: &Path) -> io::Result<Metadata> {
    let Some(UnixSyscall::Stat(stat)) = unix_get_system_call("stat") else {
        unreachable!("typed stat entry")
    };
    retry(|| stat(path))
}

pub(super) fn retry_fstat(file: &File) -> io::Result<Metadata> {
    let Some(UnixSyscall::Fstat(fstat)) = unix_get_system_call("fstat") else {
        unreachable!("typed fstat entry")
    };
    retry(|| fstat(file))
}

pub(super) fn robust_ftruncate(file: &File, size: u64) -> io::Result<()> {
    let Some(UnixSyscall::Ftruncate(truncate)) = unix_get_system_call("ftruncate") else {
        unreachable!("typed ftruncate entry")
    };
    retry(|| truncate(file, size))
}

pub(super) fn system_read(file: &mut File, output: &mut [u8]) -> io::Result<usize> {
    let Some(UnixSyscall::Read(read)) = unix_get_system_call("read") else {
        unreachable!("typed read entry")
    };
    retry(|| read(file, output))
}

pub(super) fn system_pwrite(file: &File, input: &[u8], offset: u64) -> io::Result<usize> {
    let Some(UnixSyscall::Pwrite(write)) = unix_get_system_call("pwrite") else {
        unreachable!("typed pwrite entry")
    };
    retry(|| write(file, input, offset))
}

pub(super) fn system_unlink(path: &Path) -> io::Result<()> {
    let Some(UnixSyscall::Unlink(unlink)) = unix_get_system_call("unlink") else {
        unreachable!("typed unlink entry")
    };
    retry(|| unlink(path))
}

pub(super) fn system_open_directory(path: &Path) -> io::Result<Option<File>> {
    let Some(UnixSyscall::OpenDirectory(open)) = unix_get_system_call("openDirectory") else {
        unreachable!("typed openDirectory entry")
    };
    retry(|| open(path))
}

pub(super) fn robust_fchown(file: &File, uid: u32, gid: u32, effective_uid: Option<u32>) {
    if effective_uid == Some(0) {
        if let Err(error) = system_fchown(file, uid, gid) {
            report(ResultCode::OK, "fchown", None, &error);
        }
    }
}

pub(super) fn system_fchown(file: &File, uid: u32, gid: u32) -> io::Result<()> {
    let Some(UnixSyscall::Fchown(chown)) = unix_get_system_call("fchown") else {
        unreachable!("typed fchown entry")
    };
    retry(|| chown(file, uid, gid))
}

pub(super) fn system_effective_uid() -> io::Result<u32> {
    let Some(UnixSyscall::Geteuid(geteuid)) = unix_get_system_call("geteuid") else {
        unreachable!("typed geteuid entry")
    };
    geteuid()
}

pub(super) fn system_readlink(path: &Path) -> io::Result<PathBuf> {
    let Some(UnixSyscall::Readlink(readlink)) = unix_get_system_call("readlink") else {
        unreachable!("typed readlink entry")
    };
    retry(|| readlink(path))
}

pub(super) fn system_lstat(path: &Path) -> io::Result<Metadata> {
    let Some(UnixSyscall::Lstat(lstat)) = unix_get_system_call("lstat") else {
        unreachable!("typed lstat entry")
    };
    retry(|| lstat(path))
}

fn file_has_moved(path: &Path, opened_inode: u64) -> bool {
    !system_stat(path).is_ok_and(|found| found.ino() == opened_inode)
}

fn verify_db_file(path: &Path, file: Option<&File>, opened_inode: Option<u64>) {
    let issue = match file.and_then(|file| retry_fstat(file).ok()) {
        None => "cannot fstat db file",
        Some(stat) if stat.nlink() == 0 => "file unlinked while open",
        Some(stat) if stat.nlink() > 1 => "multiple links to file",
        Some(_) if opened_inode.is_some_and(|inode| file_has_moved(path, inode)) => {
            "file renamed while open"
        }
        Some(_) => return,
    };
    let sink = SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration")
        .log
        .clone();
    if let Some(sink) = sink {
        let mut message = format!("{issue}: ").into_bytes();
        message.extend_from_slice(path.as_os_str().as_encoded_bytes());
        sink(ResultCode::WARNING, &message);
    }
}

pub(super) fn sqlite_error_from_posix_error(error: &io::Error, extended: ResultCode) -> ResultCode {
    match error.raw_os_error() {
        Some(EPERM) => ResultCode::PERM,
        Some(EBUSY | ENOLCK) => ResultCode::BUSY,
        _ => match error.kind() {
            io::ErrorKind::Interrupted
            | io::ErrorKind::PermissionDenied
            | io::ErrorKind::TimedOut
            | io::ErrorKind::WouldBlock => ResultCode::BUSY,
            _ => extended,
        },
    }
}

fn read_error_code(error: &io::Error) -> ResultCode {
    match error.raw_os_error() {
        Some(EIO | ENXIO | ERANGE) => IOERR_CORRUPTFS,
        #[cfg(target_os = "macos")]
        Some(EDEVERR) => IOERR_CORRUPTFS,
        _ => IOERR_READ,
    }
}

pub(super) fn robust_flock(
    mut op: impl FnMut() -> Result<(), TryLockError>,
) -> Result<(), TryLockError> {
    loop {
        match op() {
            Err(TryLockError::Error(error)) if error.kind() == io::ErrorKind::Interrupted => {}
            result => return result,
        }
    }
}

fn mode_bit(flag: &mut bool, value: &mut i32) {
    if *value < 0 {
        *value = i32::from(*flag);
    } else {
        *flag = *value != 0;
    }
}

fn argument<T: Any>(argument: &mut dyn Any) -> DbResult<&mut T> {
    argument
        .downcast_mut()
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid argument for Unix file control"))
}

fn rounded_size(size: u64, chunk: u64, code: ResultCode) -> DbResult<u64> {
    let padding = if chunk == 0 {
        0
    } else {
        (chunk - size % chunk) % chunk
    };
    size.checked_add(padding)
        .filter(|&size| size <= i64::MAX as u64)
        .ok_or_else(|| DbError::new(code, "Unix file size exceeds the file offset range"))
}

/// The file handle exposed by the Unix VFS. The platform's open handle keeps
/// ownership of the descriptor, scoped mappings, locks and close ordering.
pub(super) struct UnixIoFile {
    file: UnixFile,
    vfs_name: &'static [u8],
    temp_dir: Option<PathBuf>,
    builtin: bool,
    platform_overridden: bool,
    chunk: u64,
    persist_wal: bool,
    powersafe_overwrite: bool,
}

impl UnixIoFile {
    pub(super) fn new(file: UnixFile, vfs: &UnixVfs, name: Option<&FileName>) -> Self {
        let powersafe_overwrite = name
            .filter(|_| file.open_flags.contains(OpenFlags::URI))
            .and_then(|name| {
                name.parameters
                    .iter()
                    .find(|(key, _)| key.as_ref() == b"psow")
            })
            .and_then(|(_, value)| parse_boolean(value))
            .unwrap_or(SQLITE_POWERSAFE_OVERWRITE);
        if file.open_flags.file_type() == OpenFlags::MAIN_DB
            && !matches!(file.locking, Locking::None)
        {
            verify_db_file(&file.path, file.file.as_ref(), file.opened_inode);
        }
        Self {
            file,
            vfs_name: vfs.name,
            temp_dir: vfs.temp_dir.clone(),
            builtin: vfs.builtin,
            platform_overridden: vfs.platform_override().is_some(),
            chunk: 0,
            persist_wal: false,
            powersafe_overwrite,
        }
    }

    fn release(&mut self) -> DbResult<()> {
        if matches!(self.file.locking, Locking::Platform(_)) {
            verify_db_file(
                &self.file.path,
                self.file.file.as_ref(),
                self.file.opened_inode,
            );
        }
        self.file.release()
    }

    fn seek_and_write(&self, offset: u64, input: &[u8]) -> io::Result<usize> {
        system_pwrite(self.file.descriptor(), input, offset).and_then(|count| {
            if count <= input.len() {
                Ok(count)
            } else {
                Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid pwrite byte count",
                ))
            }
        })
    }

    fn size_hint(&mut self, requested: i64) -> DbResult<()> {
        if requested <= 0 || (self.chunk == 0 && self.file.mmap_limit == 0) {
            return Ok(());
        }
        self.file.require_descriptor(IOERR_FSTAT, "fstat")?;
        let metadata = retry_fstat(self.file.descriptor())
            .map_err(|error| self.file.quiet_io_error(IOERR_FSTAT, "fstat", &error))?;
        let requested = requested as u64;
        if self.chunk == 0 {
            if requested > metadata.len() {
                robust_ftruncate(self.file.descriptor(), requested)
                    .map_err(|error| self.file.io_error(IOERR_TRUNCATE, "ftruncate", &error))?;
            }
        } else {
            let size = rounded_size(requested, self.chunk, IOERR_WRITE)?;
            if size > metadata.len() {
                let block = metadata.blksize().max(1);
                let mut last = metadata.len() / block * block;
                // Touch each new block without changing any pre-existing bytes.
                loop {
                    last = last.saturating_add(block).min(size);
                    match self.seek_and_write(last - 1, &[0]) {
                        Ok(1) => {}
                        Ok(_) => {
                            let error = io::Error::from(io::ErrorKind::WriteZero);
                            return Err(self.file.quiet_io_error(
                                IOERR_WRITE,
                                "pwrite size hint",
                                &error,
                            ));
                        }
                        Err(error) => {
                            return Err(self.file.quiet_io_error(IOERR_WRITE, "pwrite", &error))
                        }
                    }
                    if last == size {
                        break;
                    }
                }
            }
        }
        if self.file.mmap_limit != 0 {
            self.file.mapping = None;
            self.file.unix_mapfile()?;
        }
        Ok(())
    }

    fn temp_filename(&self, output: &mut PathBuf) -> DbResult<()> {
        output.clear();
        let dir = UnixVfs::temp_directories(self.temp_dir.clone(), self.builtin).find(|dir| {
            let Ok(stat) = system_stat(dir) else {
                return false;
            };
            stat.is_dir()
                && self
                    .platform_overridden
                    .then(|| self.file.platform.access(dir, false, true, true))
                    .flatten()
                    .map_or_else(
                        || std_temp_dir_access(dir, &stat),
                        |access| access.is_ok_and(|access| access),
                    )
        });
        let dir = dir.ok_or_else(|| {
            DbError::new(
                crate::os::IOERR_GETTEMPPATH,
                "no writable SQLite temporary directory",
            )
        })?;
        let vfs = UnixVfs::new(self.vfs_name, self.file.style);
        for attempt in 0..=11 {
            let candidate = vfs.temp_candidate(&dir)?;
            let bytes = candidate.as_os_str().as_encoded_bytes();
            let limit = crate::os_unix::part_02::UNIX_MAX_PATHNAME;
            if bytes.len() + 2 > limit {
                use std::os::unix::ffi::OsStrExt;
                output.push(std::ffi::OsStr::from_bytes(
                    &bytes[..bytes.len().min(limit - 1)],
                ));
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "temporary filename is too long",
                ));
            }
            *output = candidate;
            if attempt != 11 && !system_access(output, Access::Exists) {
                return Ok(());
            }
        }
        Err(DbError::new(
            ResultCode::ERROR,
            "temporary filename collision limit",
        ))
    }

    fn external_reader(&mut self) -> DbResult<bool> {
        let Locking::Platform(locking) = &mut self.file.locking else {
            return Ok(false);
        };
        let Some(attachment) = locking.shm_attachment() else {
            return Ok(false);
        };
        if !attachment.is_attached() {
            return Ok(false);
        }
        let node = &attachment.node;
        let state = node.state.lock().expect("Unix WAL shared-memory node");
        let mut local_shared = 0;
        let mut local_exclusive = 0;
        for slot in FIRST_WAL_READER_SLOT..WAL_LOCK_COUNT {
            if state.holders[slot] > 0 || state.orphaned[slot] == Some(ShmLock::UnlockShared) {
                local_shared |= 1 << slot;
            } else if state.holders[slot] < 0
                || state.orphaned[slot] == Some(ShmLock::UnlockExclusive)
            {
                local_exclusive |= 1 << slot;
            }
        }
        node.backing
            .has_external_reader(local_shared, local_exclusive)
    }
}

impl UnixFile {
    pub(super) fn require_descriptor(&mut self, code: ResultCode, operation: &str) -> DbResult<()> {
        if self.file.is_some() {
            return Ok(());
        }
        let error = io::Error::from_raw_os_error(EBADF);
        Err(match code {
            IOERR_FSYNC | IOERR_TRUNCATE => self.io_error(code, operation, &error),
            _ => self.quiet_io_error(code, operation, &error),
        })
    }

    fn quiet_io_error(&mut self, code: ResultCode, operation: &str, error: &io::Error) -> DbError {
        self.last_errno = error.raw_os_error().unwrap_or(0);
        coord_error(code, operation, &self.path, error)
    }

    fn lock_error(&mut self, operation: &str, error: io::Error) -> DbError {
        let code = sqlite_error_from_posix_error(&error, IOERR_LOCK);
        if code == ResultCode::BUSY {
            busy()
        } else {
            self.io_error(code, operation, &error)
        }
    }

    fn checked_lock_level(request: LockLevel, valid: bool) -> DbResult<()> {
        if valid {
            Ok(())
        } else {
            Err(DbError::new(
                ResultCode::MISUSE,
                format!("invalid Unix lock level {request:?}"),
            ))
        }
    }

    pub(super) fn lock(&mut self, level: LockLevel) -> DbResult<()> {
        Self::checked_lock_level(
            level,
            !matches!(level, LockLevel::None | LockLevel::Pending),
        )?;
        if self.proxy.is_some() {
            return self.with_proxy(|lock| lock.map_or(Ok(()), |lock| lock.lock(level)));
        }
        if self.lock_level() >= level {
            return Ok(());
        }
        if matches!(
            self.locking,
            Locking::Platform(_) | Locking::Flock(LockLevel::None)
        ) {
            self.require_descriptor(IOERR_LOCK, "lock")?;
        }
        match &mut self.locking {
            Locking::None => Ok(()),
            Locking::Platform(locking) => {
                let result = locking.lock(self.file.as_ref().expect("open Unix descriptor"), level);
                record_lock_errno(&mut self.last_errno, locking.as_mut(), &result);
                result
            }
            Locking::DotFile(path, held) if *held == LockLevel::None => {
                let Some(UnixSyscall::Mkdir(mkdir)) = unix_get_system_call("mkdir") else {
                    unreachable!("typed mkdir entry")
                };
                match mkdir(path) {
                    Ok(()) => *held = level,
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                        return Err(busy());
                    }
                    Err(error) => return Err(self.lock_error("mkdir lock", error)),
                }
                Ok(())
            }
            Locking::DotFile(path, held) => {
                *held = level;
                let now = SystemTime::now();
                // The touch is advisory and has no effect on ownership.
                let _ = File::open(path).and_then(|dir| {
                    dir.set_times(FileTimes::new().set_accessed(now).set_modified(now))
                });
                Ok(())
            }
            Locking::Flock(held) => {
                if *held == LockLevel::None {
                    let file = self.file.as_ref().expect("open Unix descriptor");
                    match robust_flock(|| file.try_lock()) {
                        Ok(()) => {}
                        Err(TryLockError::WouldBlock) => return Err(busy()),
                        Err(TryLockError::Error(error)) => {
                            return Err(self.lock_error("flock", error));
                        }
                    }
                }
                *held = level;
                Ok(())
            }
        }
    }

    pub(super) fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
        Self::checked_lock_level(level, level <= LockLevel::Shared)?;
        if self.proxy.is_some() {
            return self.with_proxy(|lock| lock.map_or(Ok(()), |lock| lock.unlock(level)));
        }
        if self.lock_level() <= level {
            return Ok(());
        }
        if matches!(self.locking, Locking::Platform(_))
            || (matches!(self.locking, Locking::Flock(_)) && level == LockLevel::None)
        {
            self.require_descriptor(IOERR_UNLOCK, "unlock")?;
        }
        match &mut self.locking {
            Locking::None => Ok(()),
            Locking::Platform(locking) => {
                let result =
                    locking.unlock(self.file.as_ref().expect("open Unix descriptor"), level);
                record_lock_errno(&mut self.last_errno, locking.as_mut(), &result);
                result
            }
            Locking::DotFile(path, held) => {
                if level == LockLevel::None {
                    let Some(UnixSyscall::Rmdir(rmdir)) = unix_get_system_call("rmdir") else {
                        unreachable!("typed rmdir entry")
                    };
                    match rmdir(path) {
                        Ok(()) => {}
                        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                        Err(error) => {
                            return Err(self.io_error(IOERR_UNLOCK, "rmdir lock", &error))
                        }
                    }
                }
                *held = level;
                Ok(())
            }
            Locking::Flock(held) => {
                if level == LockLevel::None {
                    let file = self.file.as_ref().expect("open Unix descriptor");
                    if let Err(error) = retry(|| file.unlock()) {
                        return Err(self.io_error(IOERR_UNLOCK, "flock unlock", &error));
                    }
                }
                *held = level;
                Ok(())
            }
        }
    }
}

pub(super) fn record_lock_errno<T>(
    last_errno: &mut i32,
    locking: &mut dyn super::part_02::UnixLocking,
    result: &DbResult<T>,
) {
    let errno = locking.take_lock_errno();
    if result
        .as_ref()
        .is_err_and(|error| error.code.primary() != ResultCode::BUSY)
    {
        if let Some(errno) = errno {
            *last_errno = errno;
        }
    }
}

impl StdShmLocks {
    pub(super) fn probe_external_reader(
        &self,
        local_shared: u16,
        local_exclusive: u16,
    ) -> DbResult<bool> {
        let _gate = self.inode.lock_shm_gate(IOERR_LOCK)?;
        let slots = self.slots.lock().expect("Unix WAL slots");
        let error = |e: io::Error| {
            coord_error(
                IOERR_LOCK,
                "probe external WAL reader",
                &self.inode.path,
                &e,
            )
        };
        for (slot, held) in slots.iter().enumerate().skip(FIRST_WAL_READER_SLOT) {
            if local_exclusive & (1 << slot) != 0 {
                continue;
            }
            let shared = local_shared & (1 << slot) != 0;
            let probe = |file: &File| match robust_flock(|| file.try_lock()) {
                Ok(()) => retry(|| file.unlock()).map(|()| false).map_err(error),
                Err(TryLockError::WouldBlock) => Ok(true),
                Err(TryLockError::Error(e)) => Err(error(e)),
            };
            let found = if shared {
                // All native slot transitions take the gate. It keeps the logical
                // shared lock in effect while we exclude our flock from the probe.
                let file = held
                    .as_ref()
                    .ok_or_else(|| DbError::new(IOERR_LOCK, "missing local WAL reader lock"))?
                    .file();
                retry(|| file.unlock()).map_err(error)?;
                let found = probe(file);
                match robust_flock(|| file.try_lock_shared()) {
                    Ok(()) => {}
                    Err(TryLockError::WouldBlock) => {
                        return Err(DbError::new(
                            IOERR_LOCK,
                            "cannot restore local WAL reader lock",
                        ));
                    }
                    Err(TryLockError::Error(e)) => return Err(error(e)),
                }
                found?
            } else {
                match self.slot_file(slot, false, IOERR_LOCK)? {
                    Some(file) => probe(&file)?,
                    None => false,
                }
            };
            if found {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

impl Drop for UnixIoFile {
    fn drop(&mut self) {
        let _ = self.release();
    }
}

impl VfsFile for UnixIoFile {
    fn close(mut self: Box<Self>) -> DbResult<()> {
        self.release()
    }

    fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
        self.file.require_descriptor(IOERR_READ, "pread")?;
        if output.is_empty() {
            return Ok(());
        }
        self.file.fault(IOERR_READ)?;
        let Some(UnixSyscall::Pread(read)) = unix_get_system_call("pread") else {
            unreachable!("typed pread entry")
        };
        let mut filled = 0;
        while filled < output.len() {
            let offset = checked_offset(offset, filled, IOERR_READ)?;
            let remaining = &mut output[filled..];
            match retry(|| read(self.file.descriptor(), remaining, offset)) {
                Ok(0) => {
                    remaining.fill(0);
                    self.file.last_errno = 0;
                    return Err(DbError::new(IOERR_SHORT_READ, "short Unix file read"));
                }
                Ok(count) if count <= remaining.len() => filled += count,
                Ok(_) => {
                    let error =
                        io::Error::new(io::ErrorKind::InvalidData, "invalid pread byte count");
                    return Err(self.file.quiet_io_error(IOERR_READ, "pread", &error));
                }
                Err(error) => {
                    return Err(self
                        .file
                        .quiet_io_error(read_error_code(&error), "pread", &error))
                }
            }
        }
        Ok(())
    }

    fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
        self.file.fault(IOERR_WRITE)?;
        if let Some(faults) = &self.file.faults {
            if let Err(error) = faults.disk_full() {
                self.file.last_errno = 0;
                return Err(error);
            }
        }
        self.file.require_descriptor(IOERR_WRITE, "pwrite")?;
        let mut written = 0;
        while written < input.len() {
            let offset = checked_offset(offset, written, IOERR_WRITE)?;
            match self.seek_and_write(offset, &input[written..]) {
                Ok(0) => break,
                Ok(count) => written += count,
                Err(error) if error.raw_os_error() == Some(ENOSPC) => break,
                Err(error) => return Err(self.file.quiet_io_error(IOERR_WRITE, "pwrite", &error)),
            }
        }
        if written != input.len() {
            self.file.last_errno = 0;
            return Err(DbError::new(ResultCode::FULL, "short Unix file write"));
        }
        Ok(())
    }

    fn truncate(&mut self, size: u64) -> DbResult<()> {
        self.file.fault(IOERR_TRUNCATE)?;
        self.file.require_descriptor(IOERR_TRUNCATE, "ftruncate")?;
        let size = rounded_size(size, self.chunk, IOERR_TRUNCATE)?;
        robust_ftruncate(self.file.descriptor(), size)
            .map_err(|error| self.file.io_error(IOERR_TRUNCATE, "ftruncate", &error))?;
        self.file.mapping = None;
        Ok(())
    }

    fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
        if let Some(faults) = &self.file.faults {
            if let Err(error) = faults.disk_full() {
                self.file.last_errno = 0;
                return Err(error);
            }
        }
        self.file.require_descriptor(IOERR_FSYNC, "full_fsync")?;
        let full = flags.bits() & 0x0f == SyncFlags::FULL.bits();
        let file = self.file.descriptor();
        let synced = retry(|| {
            if full {
                match self.file.platform.full_sync(file) {
                    Some(Ok(())) => return Ok(()),
                    Some(Err(_)) => {}
                    None => return sync_file(file, true),
                }
            }
            sync_file(file, false)
        });
        let injected = self.file.fault(IOERR_FSYNC);
        synced
            .and(injected.map_err(|_| io::Error::from_raw_os_error(EIO)))
            .map_err(|error| self.file.io_error(IOERR_FSYNC, "full_fsync", &error))?;
        if std::mem::take(&mut self.file.dirsync) {
            // SQLite treats the journal's directory sync as best effort.
            if let Ok(Some(directory)) = system_open_directory(&self.file.path) {
                let _ = retry(|| sync_directory(&directory));
            }
        }
        Ok(())
    }

    fn file_size(&mut self) -> DbResult<u64> {
        self.file.fault(IOERR_FSTAT)?;
        self.file.require_descriptor(IOERR_FSTAT, "fstat")?;
        retry_fstat(self.file.descriptor())
            .map(|stat| if stat.len() == 1 { 0 } else { stat.len() })
            .map_err(|error| self.file.quiet_io_error(IOERR_FSTAT, "fstat", &error))
    }

    fn lock(&mut self, level: LockLevel) -> DbResult<()> {
        self.file.lock(level)
    }

    fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
        self.file.unlock(level)
    }

    fn check_reserved_lock(&mut self) -> DbResult<bool> {
        self.file.check_reserved_lock()
    }

    fn io_methods(&self) -> IoMethods {
        self.file.io_methods()
    }

    fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
        let FileControl::Custom {
            opcode,
            argument: value,
        } = control
        else {
            return self.file.file_control(control);
        };
        match opcode {
            CHUNK_SIZE => self.chunk = u64::try_from(*argument::<i32>(value)?).unwrap_or(0),
            SIZE_HINT => self.size_hint(*argument::<i64>(value)?)?,
            PERSIST_WAL => mode_bit(&mut self.persist_wal, argument::<i32>(value)?),
            POWERSAFE_OVERWRITE => mode_bit(&mut self.powersafe_overwrite, argument::<i32>(value)?),
            VFS_NAME => *argument::<Vec<u8>>(value)? = self.vfs_name.to_vec(),
            TEMP_FILENAME => {
                let output = argument::<Option<PathBuf>>(value)?;
                let mut name = PathBuf::new();
                // This file control returns its buffer even when generation fails.
                let _ = self.temp_filename(&mut name);
                *output = Some(name);
            }
            HAS_MOVED => {
                let out = argument::<i32>(value)?;
                *out = i32::from(
                    self.file
                        .opened_inode
                        .is_some_and(|inode| file_has_moved(&self.file.path, inode)),
                );
            }
            EXTERNAL_READER => {
                let out = argument::<i32>(value)?;
                *out = 0;
                *out = i32::from(self.external_reader()?);
            }
            NULL_IO => drop(self.file.file.take()),
            _ => {
                return self.file.file_control(FileControl::Custom {
                    opcode,
                    argument: value,
                })
            }
        }
        Ok(())
    }

    fn sector_size(&self) -> u32 {
        SQLITE_DEFAULT_SECTOR_SIZE
    }

    fn device_characteristics(&self) -> u32 {
        IOCAP_SUBPAGE_READ
            | if self.powersafe_overwrite
                && self
                    .file
                    .file
                    .as_ref()
                    .is_some_and(|file| self.file.platform.supports_powersafe_overwrite(file))
            {
                IOCAP_POWERSAFE_OVERWRITE
            } else {
                0
            }
    }

    fn shm_map(&mut self, page: u32, page_size: usize, extend: bool) -> DbResult<ShmMapping<'_>> {
        self.file.shm_map(page, page_size, extend)
    }

    fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        self.file.shm_lock(slot, count, lock)
    }

    fn shm_barrier(&self) {
        self.file.shm_barrier();
    }

    fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
        self.file.shm_unmap(delete)
    }

    fn fetch(&mut self, offset: u64, len: usize) -> DbResult<Option<&[u8]>> {
        self.file.require_descriptor(IOERR_READ, "fetch")?;
        self.file.fetch(offset, len)
    }

    fn unfetch(&mut self) -> DbResult<()> {
        self.file.unfetch()
    }
}

fn parse_boolean(value: &[u8]) -> Option<bool> {
    if [b"yes".as_slice(), b"true", b"on"]
        .iter()
        .any(|word| value.eq_ignore_ascii_case(word))
    {
        Some(true)
    } else if [b"no".as_slice(), b"false", b"off"]
        .iter()
        .any(|word| value.eq_ignore_ascii_case(word))
    {
        Some(false)
    } else if value.first().is_some_and(u8::is_ascii_digit) {
        Some(core::util::atoi(value) != 0)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::os::{Vfs, IOERR_CHECKRESERVEDLOCK};
    use crate::os_common::{FaultState, Faults};
    use crate::os_unix::part_02::{self, path_with_suffix, LockingStyle, StdInode};
    use core::sqliteint::LogSink;
    use std::os::fd::OwnedFd;
    use std::os::unix::fs::symlink;
    use std::os::unix::net::UnixDatagram;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex, MutexGuard};

    static OVERRIDES: Mutex<()> = Mutex::new(());
    static FSTAT_INODE: AtomicU64 = AtomicU64::new(0);
    static FSTAT_FAILURES: AtomicUsize = AtomicUsize::new(0);

    struct RestoreOverrides {
        _guard: MutexGuard<'static, ()>,
        log: Option<LogSink>,
    }

    impl RestoreOverrides {
        fn new() -> Self {
            let guard = OVERRIDES.lock().unwrap();
            Self {
                _guard: guard,
                log: SQLITE3_CONFIG.read().unwrap().log.clone(),
            }
        }
    }

    impl Drop for RestoreOverrides {
        fn drop(&mut self) {
            unix_set_system_call(None, None).unwrap();
            SQLITE3_CONFIG.write().unwrap().log = self.log.take();
        }
    }

    fn fail_fstat(file: &File) -> io::Result<Metadata> {
        let stat = file.metadata()?;
        if stat.ino() == FSTAT_INODE.load(Ordering::Relaxed) {
            FSTAT_FAILURES.fetch_add(1, Ordering::Relaxed);
            return Err(io::Error::from_raw_os_error(EIO));
        }
        Ok(stat)
    }

    fn override_fstat(file: &File) {
        FSTAT_FAILURES.store(0, Ordering::Relaxed);
        FSTAT_INODE.store(file.metadata().unwrap().ino(), Ordering::Relaxed);
        unix_set_system_call(Some("fstat"), Some(UnixSyscall::Fstat(fail_fstat))).unwrap();
    }

    fn filename(path: &Path) -> FileName {
        FileName {
            path: path.as_os_str().as_encoded_bytes().into(),
            parameters: Vec::new(),
        }
    }

    fn last_errno(file: &mut dyn VfsFile) -> i32 {
        let mut errno = -1;
        file.file_control(FileControl::LastErrno(&mut errno))
            .unwrap();
        errno
    }

    struct TestDb(PathBuf);

    impl TestDb {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            loop {
                let dir = std::env::temp_dir().join(format!(
                    "sqlite-vfs-io-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                match fs::create_dir(&dir) {
                    Ok(()) => return Self(dir),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("create test directory: {error}"),
                }
            }
        }

        fn path(&self) -> PathBuf {
            self.0.join("db")
        }

        fn open(&self, parameters: &[(&'static [u8], &'static [u8])]) -> Box<dyn VfsFile> {
            self.open_with(UnixVfs::default(), parameters)
        }

        fn open_with(
            &self,
            vfs: UnixVfs,
            parameters: &[(&'static [u8], &'static [u8])],
        ) -> Box<dyn VfsFile> {
            let name = FileName {
                path: self.path().as_os_str().as_encoded_bytes().into(),
                parameters: parameters
                    .iter()
                    .map(|&(key, value)| (key.into(), value.into()))
                    .collect(),
            };
            vfs.with_temp_dir(self.0.clone())
                .open(
                    Some(&name),
                    OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::URI,
                )
                .unwrap()
                .0
        }
    }

    impl Drop for TestDb {
        fn drop(&mut self) {
            part_02::clean_test_database_gates(&self.0);
            if let Err(error) = fs::remove_dir_all(&self.0) {
                assert!(std::thread::panicking(), "clean up Unix VFS test: {error}");
            }
        }
    }

    fn custom(file: &mut dyn VfsFile, opcode: i32, value: &mut dyn Any) -> DbResult<()> {
        file.file_control(FileControl::Custom {
            opcode,
            argument: value,
        })
    }

    #[test]
    fn chunk_size_hint_preserves_data_and_truncate_checks_overflow() {
        let db = TestDb::new();
        let mut file = db.open(&[]);
        file.write(0, b"header").unwrap();
        custom(file.as_mut(), SIZE_HINT, &mut 15_000_i64).unwrap();
        assert_eq!(file.file_size().unwrap(), 6);
        custom(file.as_mut(), CHUNK_SIZE, &mut 4096_i32).unwrap();
        custom(file.as_mut(), SIZE_HINT, &mut 9100_i64).unwrap();
        assert_eq!(file.file_size().unwrap(), 12_288);
        let mut data = [42; 8];
        file.read(0, &mut data).unwrap();
        assert_eq!(&data, b"header\0\0");
        custom(file.as_mut(), SIZE_HINT, &mut 1_i64).unwrap();
        assert_eq!(file.file_size().unwrap(), 12_288);
        file.truncate(4097).unwrap();
        assert_eq!(file.file_size().unwrap(), 8192);
        assert_eq!(
            file.truncate(i64::MAX as u64).unwrap_err().code,
            IOERR_TRUNCATE
        );
        assert_eq!(file.file_size().unwrap(), 8192);
        custom(file.as_mut(), CHUNK_SIZE, &mut -1_i32).unwrap();
        file.truncate(1).unwrap();
        assert_eq!(fs::metadata(db.path()).unwrap().len(), 1);
        assert_eq!(file.file_size().unwrap(), 0);
    }

    #[test]
    fn mode_controls_track_per_handle_state_and_uri() {
        let db = TestDb::new();
        let mut file = db.open(&[(b"psow", b"off")]);
        let mut other = db.open(&[]);
        let mut query = -1_i32;
        custom(file.as_mut(), POWERSAFE_OVERWRITE, &mut query).unwrap();
        assert_eq!(query, 0);
        assert_eq!(file.device_characteristics(), IOCAP_SUBPAGE_READ);
        assert_eq!(
            other.device_characteristics(),
            IOCAP_SUBPAGE_READ | IOCAP_POWERSAFE_OVERWRITE
        );
        custom(file.as_mut(), POWERSAFE_OVERWRITE, &mut 1_i32).unwrap();
        query = -1;
        custom(file.as_mut(), POWERSAFE_OVERWRITE, &mut query).unwrap();
        assert_eq!(query, 1);
        assert_eq!(
            file.device_characteristics(),
            IOCAP_SUBPAGE_READ | IOCAP_POWERSAFE_OVERWRITE
        );

        custom(file.as_mut(), PERSIST_WAL, &mut 1_i32).unwrap();
        query = -1;
        custom(file.as_mut(), PERSIST_WAL, &mut query).unwrap();
        assert_eq!(query, 1);
        query = -1;
        custom(other.as_mut(), PERSIST_WAL, &mut query).unwrap();
        assert_eq!(query, 0);
        assert_eq!(
            custom(file.as_mut(), PERSIST_WAL, &mut true)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn handle_identity_survives_path_replacement_and_temp_name_does_not_create_a_file() {
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        let mut file = db.open(&[]);
        let mut name = Vec::<u8>::new();
        custom(file.as_mut(), VFS_NAME, &mut name).unwrap();
        assert_eq!(name, b"unix");
        let mut temp: Option<PathBuf> = None;
        custom(file.as_mut(), TEMP_FILENAME, &mut temp).unwrap();
        let temp = temp.unwrap();
        assert_eq!(temp.parent(), Some(db.0.as_path()));
        assert!(!temp.exists());

        let mut moved = -1_i32;
        custom(file.as_mut(), HAS_MOVED, &mut moved).unwrap();
        assert_eq!(moved, 0);
        override_fstat(&File::open(db.path()).unwrap());
        fs::rename(db.path(), db.0.join("old")).unwrap();
        File::create(db.path()).unwrap();
        custom(file.as_mut(), HAS_MOVED, &mut moved).unwrap();
        assert_eq!(moved, 1);
        assert_eq!(FSTAT_FAILURES.load(Ordering::Relaxed), 0);
        file.close().unwrap();
    }

    #[test]
    fn open_uses_overridden_fstat_only_for_best_effort_mode_correction() {
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        let path = db.path();
        override_fstat(&File::create(&path).unwrap());
        let file = db.open_with(UnixVfs::new(b"unix-none", LockingStyle::None), &[]);
        assert_eq!(FSTAT_FAILURES.load(Ordering::Relaxed), 0);
        assert!(robust_open(&path, OpenFlags::READ_WRITE, Some(0)).is_ok());
        assert_eq!(FSTAT_FAILURES.load(Ordering::Relaxed), 0);
        assert!(robust_open(&path, OpenFlags::READ_WRITE, Some(0o600)).is_ok());
        assert_eq!(FSTAT_FAILURES.load(Ordering::Relaxed), 1);
        assert_eq!(
            robust_open(&db.0, OpenFlags::READ_ONLY, None)
                .unwrap_err()
                .kind(),
            io::ErrorKind::IsADirectory
        );
        file.close().unwrap();
    }

    #[test]
    fn temp_filename_retries_collisions_and_checks_write_and_search() {
        static PROBES: AtomicUsize = AtomicUsize::new(0);
        static LAST_PROBE: Mutex<Option<PathBuf>> = Mutex::new(None);
        fn access(path: &Path, mode: Access) -> bool {
            if mode == Access::Exists
                && path
                    .parent()
                    .is_some_and(|dir| dir.ends_with("temp-filename-collision"))
            {
                *LAST_PROBE.lock().unwrap() = Some(path.to_path_buf());
                return PROBES.fetch_add(1, Ordering::Relaxed) != 1;
            }
            match mode {
                Access::Exists => fs::metadata(path).is_ok(),
                Access::ReadOnly | Access::ReadWrite => std_access(path, mode == Access::ReadWrite),
            }
        }
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        let dir = db.0.join("temp-filename-collision");
        fs::create_dir(&dir).unwrap();
        let vfs = UnixVfs::default().with_temp_dir(dir.clone());
        let (mut file, _) = vfs
            .open(
                Some(&filename(&db.path())),
                OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap();
        let mut name: Option<PathBuf> = None;
        unix_set_system_call(Some("access"), Some(UnixSyscall::Access(access))).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o300)).unwrap();
        custom(file.as_mut(), TEMP_FILENAME, &mut name).unwrap();
        assert_eq!(PROBES.load(Ordering::Relaxed), 2);
        let candidate = name.take().unwrap();
        assert_eq!(candidate.parent(), Some(dir.as_path()));
        assert!(!candidate.exists());
        name = Some(db.path());
        custom(file.as_mut(), TEMP_FILENAME, &mut name).unwrap();
        assert_eq!(PROBES.load(Ordering::Relaxed), 13);
        let last_candidate = name.unwrap();
        assert_eq!(last_candidate.parent(), Some(dir.as_path()));
        assert_ne!(last_candidate, candidate);
        assert_ne!(Some(last_candidate), LAST_PROBE.lock().unwrap().take());
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o600)).unwrap();
        let root = unix_file_credentials().unwrap().0 == 0;
        let searchable = std_temp_dir_access(&dir, &fs::metadata(&dir).unwrap());
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(searchable, root);
        assert_eq!(fs::read_dir(dir).unwrap().count(), 0);
    }

    #[test]
    fn wal_map_reports_page_allocation_failure_before_exposing_region() {
        static SHM_INODE: AtomicU64 = AtomicU64::new(0);
        fn pwrite(file: &File, input: &[u8], offset: u64) -> io::Result<usize> {
            if file.metadata()?.ino() == SHM_INODE.load(Ordering::Relaxed) && offset == 40_959 {
                return Err(io::Error::from_raw_os_error(ENOSPC));
            }
            file.write_at(input, offset)
        }
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        let mut file = db.open(&[]);
        file.lock(LockLevel::Shared).unwrap();
        let ShmMapping::ReadWrite(region) = file.shm_map(0, 32_768, true).unwrap() else {
            panic!("expected an initial writable WAL region");
        };
        region.write(32_765, b"old").unwrap();
        let path = path_with_suffix(&db.path(), "-shm");
        SHM_INODE.store(fs::metadata(&path).unwrap().ino(), Ordering::Relaxed);
        unix_set_system_call(Some("pwrite"), Some(UnixSyscall::Pwrite(pwrite))).unwrap();
        assert_eq!(
            file.shm_map(1, 32_768, true).err().unwrap().code,
            crate::os::IOERR_SHMSIZE
        );
        assert_eq!(fs::metadata(&path).unwrap().len(), 36_864);
        assert!(matches!(
            file.shm_map(1, 32_768, false).unwrap(),
            ShmMapping::Unmapped
        ));
        let ShmMapping::ReadWrite(region) = file.shm_map(0, 32_768, false).unwrap() else {
            panic!("existing WAL region must remain mapped");
        };
        let mut bytes = [0; 3];
        region.read(32_765, &mut bytes).unwrap();
        assert_eq!(&bytes, b"old");
        unix_set_system_call(Some("pwrite"), None).unwrap();
        assert!(matches!(
            file.shm_map(1, 32_768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
    }

    #[test]
    fn syscall_overrides_retry_interruption_and_preserve_error_codes() {
        static INODE: AtomicU64 = AtomicU64::new(0);
        static OPENS: AtomicUsize = AtomicUsize::new(0);
        static READS: AtomicUsize = AtomicUsize::new(0);
        fn open(path: &Path, options: &OpenOptions) -> io::Result<File> {
            if path.ends_with("retry-open.db") && OPENS.fetch_add(1, Ordering::Relaxed) == 0 {
                return Err(io::ErrorKind::Interrupted.into());
            }
            options.open(path)
        }
        fn read(file: &File, buf: &mut [u8], offset: u64) -> io::Result<usize> {
            if file.metadata()?.ino() == INODE.load(Ordering::Relaxed) {
                match READS.fetch_add(1, Ordering::Relaxed) {
                    0 => return Err(io::Error::from(io::ErrorKind::Interrupted)),
                    1 => return file.read_at(&mut buf[..1], offset),
                    4 => return Err(io::Error::from_raw_os_error(EBADF)),
                    5 => return Err(io::Error::from_raw_os_error(EIO)),
                    _ => {}
                }
            }
            file.read_at(buf, offset)
        }
        fn write(file: &File, buf: &[u8], offset: u64) -> io::Result<usize> {
            if file.metadata()?.ino() == INODE.load(Ordering::Relaxed) {
                return Err(io::Error::from_raw_os_error(ENOSPC));
            }
            file.write_at(buf, offset)
        }
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        assert_eq!(unix_next_system_call(Some("ftruncate")), Some("read"));
        assert_eq!(unix_next_system_call(Some("not a syscall")), None);
        part_02::unix_set_system_call(Some("open"), Some(UnixSyscall::Open(open))).unwrap();
        let path = db.0.join("retry-open.db");
        let name = FileName {
            path: path.as_os_str().as_encoded_bytes().into(),
            parameters: Vec::new(),
        };
        let (mut file, flags) = UnixVfs::default()
            .open(
                Some(&name),
                OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap();
        assert_eq!(OPENS.load(Ordering::Relaxed), 2);
        assert!(flags.contains(OpenFlags::READ_WRITE));
        file.write(4, b"xyz").unwrap();
        INODE.store(fs::metadata(path).unwrap().ino(), Ordering::Relaxed);
        assert_eq!(
            unix_set_system_call(Some("pread"), Some(UnixSyscall::Pwrite(write)))
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        unix_set_system_call(Some("pread"), Some(UnixSyscall::Pread(read))).unwrap();
        unix_set_system_call(Some("pwrite"), Some(UnixSyscall::Pwrite(write))).unwrap();
        let mut data = [42; 5];
        assert_eq!(file.read(4, &mut data).unwrap_err().code, IOERR_SHORT_READ);
        assert_eq!(&data, b"xyz\0\0");
        assert_eq!(file.read(4, &mut data).unwrap_err().code, IOERR_READ);
        let mut errno = -1;
        file.file_control(FileControl::LastErrno(&mut errno))
            .unwrap();
        assert_eq!(errno, EBADF);
        assert_eq!(file.read(4, &mut data).unwrap_err().code, IOERR_CORRUPTFS);
        file.file_control(FileControl::LastErrno(&mut errno))
            .unwrap();
        assert_eq!(errno, EIO);
        assert_eq!(file.write(4, b"bad").unwrap_err().code, ResultCode::FULL);
        file.file_control(FileControl::LastErrno(&mut errno))
            .unwrap();
        assert_eq!(errno, 0);
        part_02::part_01::unix_set_system_call(Some("pwrite"), None).unwrap();
        file.write(4, b"ok").unwrap();
    }

    #[test]
    fn wal_reader_control_probes_other_lock_descriptions_without_disturbing_slots() {
        let db = TestDb::new();
        let mut file = db.open(&[]);
        let mut external = -1_i32;
        custom(file.as_mut(), EXTERNAL_READER, &mut external).unwrap();
        assert_eq!(external, 0);
        file.lock(LockLevel::Shared).unwrap();
        assert!(matches!(
            file.shm_map(0, 32_768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        file.shm_lock(3, 1, ShmLock::LockShared).unwrap();
        custom(file.as_mut(), EXTERNAL_READER, &mut external).unwrap();
        assert_eq!(external, 0);

        let remote = File::open(path_with_suffix(&db.path(), "-shm")).unwrap();
        remote.try_lock_shared().unwrap();
        custom(file.as_mut(), EXTERNAL_READER, &mut external).unwrap();
        assert_eq!(external, 1);
        remote.unlock().unwrap();
        assert!(matches!(remote.try_lock(), Err(TryLockError::WouldBlock)));
        file.shm_lock(3, 1, ShmLock::UnlockShared).unwrap();
        remote.try_lock().unwrap();
        remote.unlock().unwrap();
        custom(file.as_mut(), EXTERNAL_READER, &mut external).unwrap();
        assert_eq!(external, 0);
    }

    #[test]
    fn dotfile_lock_contention_and_close_use_the_same_lock_state() {
        let db = TestDb::new();
        let open = || db.open_with(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile), &[]);
        let mut owner = open();
        let mut peer = open();
        let lock_path = path_with_suffix(&db.path(), DOTLOCK_SUFFIX);
        assert!(!peer.check_reserved_lock().unwrap());
        peer.unlock(LockLevel::Shared).unwrap();
        owner.lock(LockLevel::Shared).unwrap();
        owner.lock(LockLevel::Exclusive).unwrap();
        owner.lock(LockLevel::Shared).unwrap();
        let mut level = LockLevel::None;
        owner
            .file_control(FileControl::LockState(&mut level))
            .unwrap();
        assert_eq!(level, LockLevel::Exclusive);
        assert!(!owner.check_reserved_lock().unwrap());
        assert!(peer.check_reserved_lock().unwrap());
        assert_eq!(
            peer.lock(LockLevel::Shared).unwrap_err().code,
            ResultCode::BUSY
        );
        owner.unlock(LockLevel::Shared).unwrap();
        assert!(lock_path.is_dir());
        owner.close().unwrap();
        assert!(!lock_path.exists());
        peer.lock(LockLevel::Shared).unwrap();
    }

    #[test]
    fn hard_native_lock_failures_record_errno_but_busy_preserves_it() {
        let db = TestDb::new();
        let mut file = db.open(&[]);
        file.lock(LockLevel::Shared).unwrap();
        let descriptor = File::open(db.path()).unwrap();
        let inode = StdInode::get(&db.path(), &descriptor).unwrap();
        let reserved = inode.coordination_path("reserved");
        symlink(db.path(), &reserved).unwrap();
        let errno = inode
            .coordination("reserved", false)
            .unwrap_err()
            .raw_os_error()
            .unwrap();
        assert_eq!(
            file.check_reserved_lock().unwrap_err().code,
            IOERR_CHECKRESERVEDLOCK
        );
        assert_eq!(last_errno(file.as_mut()), errno);
        assert_eq!(file.read(0, &mut [0]).unwrap_err().code, IOERR_SHORT_READ);
        assert_eq!(last_errno(file.as_mut()), 0);
        assert_eq!(file.lock(LockLevel::Reserved).unwrap_err().code, IOERR_LOCK);
        assert_eq!(last_errno(file.as_mut()), errno);

        fs::remove_file(reserved).unwrap();
        let competing = inode.coordination("reserved", true).unwrap();
        competing.try_lock().unwrap();
        assert_eq!(
            file.lock(LockLevel::Reserved).unwrap_err().code,
            ResultCode::BUSY
        );
        assert!(file.check_reserved_lock().unwrap());
        assert_eq!(last_errno(file.as_mut()), errno);
    }

    #[test]
    fn null_io_invalidates_only_the_descriptor_until_close() {
        let db = TestDb::new();
        let faults = Arc::new(Faults::default());
        let mut file = db.open_with(UnixVfs::default().with_faults(Arc::clone(&faults)), &[]);
        let mut peer = db.open(&[]);
        file.lock(LockLevel::Shared).unwrap();
        file.lock(LockLevel::Reserved).unwrap();
        assert!(matches!(
            file.shm_map(0, 32768, true).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        assert!(matches!(
            peer.shm_map(0, 32768, false).unwrap(),
            ShmMapping::ReadWrite(_)
        ));
        let methods = file.io_methods();
        custom(file.as_mut(), NULL_IO, &mut ()).unwrap();
        custom(file.as_mut(), NULL_IO, &mut ()).unwrap();
        assert_eq!(faults.snapshot().open_files, 1);
        assert_eq!(file.io_methods(), methods);
        let mut level = LockLevel::None;
        file.file_control(FileControl::LockState(&mut level))
            .unwrap();
        assert_eq!(level, LockLevel::Reserved);
        assert!(peer.check_reserved_lock().unwrap());
        file.shm_lock(3, 1, ShmLock::LockShared).unwrap();
        assert_eq!(
            peer.shm_lock(3, 1, ShmLock::LockExclusive)
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        let mut output = [0; 1];
        assert_eq!(file.read(0, &mut output).unwrap_err().code, IOERR_READ);
        assert_eq!(last_errno(file.as_mut()), EBADF);
        assert_eq!(file.write(0, b"x").unwrap_err().code, IOERR_WRITE);
        assert_eq!(file.file_size().unwrap_err().code, IOERR_FSTAT);
        assert_eq!(file.truncate(0).unwrap_err().code, IOERR_TRUNCATE);
        assert_eq!(file.sync(SyncFlags::NORMAL).unwrap_err().code, IOERR_FSYNC);
        file.close().unwrap();
        assert_eq!(faults.snapshot().open_files, 0);
        assert!(!peer.check_reserved_lock().unwrap());
        peer.shm_lock(3, 1, ShmLock::LockExclusive).unwrap();
        peer.lock(LockLevel::Shared).unwrap();
        peer.lock(LockLevel::Exclusive).unwrap();
    }

    #[test]
    fn journal_sync_retries_dirsync_once_and_supports_opting_out() {
        static DIR_OPENS: AtomicUsize = AtomicUsize::new(0);
        fn skip_directory(path: &Path) -> io::Result<Option<File>> {
            if path.ends_with("dirsync-retry-journal") {
                DIR_OPENS.fetch_add(1, Ordering::Relaxed);
                Ok(None)
            } else {
                open_directory(path)
            }
        }
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        let path = db.0.join("dirsync-retry-journal");
        File::create(db.0.join("dirsync-retry")).unwrap();
        let faults = Arc::new(Faults::new(FaultState {
            io_pending: 1,
            ..FaultState::default()
        }));
        let vfs = UnixVfs::default().with_faults(Arc::clone(&faults));
        let (mut journal, _) = vfs
            .open(
                Some(&filename(&path)),
                OpenFlags::MAIN_JOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap();
        unix_set_system_call(
            Some("openDirectory"),
            Some(UnixSyscall::OpenDirectory(skip_directory)),
        )
        .unwrap();
        let logs = capture_logs(&path);
        assert_eq!(
            journal.sync(SyncFlags::NORMAL).unwrap_err().code,
            IOERR_FSYNC
        );
        assert_eq!(DIR_OPENS.load(Ordering::Relaxed), 0);
        journal.sync(SyncFlags::NORMAL).unwrap();
        assert_eq!(DIR_OPENS.load(Ordering::Relaxed), 1);
        journal.sync(SyncFlags::NORMAL).unwrap();
        assert_eq!(DIR_OPENS.load(Ordering::Relaxed), 1);
        journal.close().unwrap();
        vfs.delete(&path, true).unwrap();
        assert_eq!(DIR_OPENS.load(Ordering::Relaxed), 2);
        assert!(!path.exists());
        assert_eq!(*logs.lock().unwrap(), [IOERR_FSYNC]);
    }

    fn capture_logs(path: &Path) -> Arc<Mutex<Vec<ResultCode>>> {
        let events = Arc::new(Mutex::new(Vec::new()));
        let captured = Arc::clone(&events);
        let pattern = path.as_os_str().as_encoded_bytes().to_vec();
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, message| {
            if message
                .windows(pattern.len())
                .any(|window| window == pattern)
            {
                captured.lock().unwrap().push(code);
            }
        }));
        events
    }

    #[test]
    fn positional_and_directory_sync_failures_are_quiet_but_file_sync_is_logged() {
        fn pread(file: &File, buf: &mut [u8], offset: u64) -> io::Result<usize> {
            fail_fstat(file)?;
            file.read_at(buf, offset)
        }
        fn pwrite(file: &File, buf: &[u8], offset: u64) -> io::Result<usize> {
            fail_fstat(file)?;
            file.write_at(buf, offset)
        }
        fn unsyncable_directory(path: &Path) -> io::Result<Option<File>> {
            if path.ends_with("quiet-sync-journal") {
                let socket = File::from(OwnedFd::from(UnixDatagram::unbound()?));
                assert!(socket.sync_all().is_err());
                Ok(Some(socket))
            } else {
                open_directory(path)
            }
        }
        let db = TestDb::new();
        let _restore = RestoreOverrides::new();
        let path = db.0.join("quiet-sync-journal");
        File::create(db.0.join("quiet-sync")).unwrap();
        let (mut file, _) = UnixVfs::default()
            .open(
                Some(&filename(&path)),
                OpenFlags::MAIN_JOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap();
        let logs = capture_logs(&path);
        override_fstat(&File::open(&path).unwrap());
        unix_set_system_call(Some("pread"), Some(UnixSyscall::Pread(pread))).unwrap();
        unix_set_system_call(Some("pwrite"), Some(UnixSyscall::Pwrite(pwrite))).unwrap();
        unix_set_system_call(
            Some("openDirectory"),
            Some(UnixSyscall::OpenDirectory(unsyncable_directory)),
        )
        .unwrap();
        assert_eq!(file.read(0, &mut [0]).unwrap_err().code, IOERR_CORRUPTFS);
        assert_eq!(last_errno(file.as_mut()), EIO);
        assert_eq!(file.write(0, b"x").unwrap_err().code, IOERR_WRITE);
        assert_eq!(last_errno(file.as_mut()), EIO);
        assert_eq!(file.file_size().unwrap_err().code, IOERR_FSTAT);
        assert_eq!(last_errno(file.as_mut()), EIO);
        file.sync(SyncFlags::NORMAL).unwrap();
        assert!(logs.lock().unwrap().is_empty());
        custom(file.as_mut(), NULL_IO, &mut ()).unwrap();
        assert_eq!(file.sync(SyncFlags::NORMAL).unwrap_err().code, IOERR_FSYNC);
        assert_eq!(last_errno(file.as_mut()), EBADF);
        assert_eq!(*logs.lock().unwrap(), [IOERR_FSYNC]);
    }
}
