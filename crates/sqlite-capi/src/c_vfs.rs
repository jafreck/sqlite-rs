//! C VFS records and their adapters to the process-wide native registry.

use super::filename;
use crate::library::{
    alloc_string, c_bytes, code, initialize_platform, log, misuse, sqlite3_free, terminated,
    CallbackArg,
};
use crate::sqlite3::{
    sqlite3_file, sqlite3_filename, sqlite3_io_methods, sqlite3_syscall_ptr, sqlite3_vfs,
};
use core::sqliteint::{DbError, DbResult, FileName, ResultCode};
use engine::main::{
    part_01,
    part_02::{self, CreatedFilename},
};
use engine::PragmaFileControl;
use std::alloc::{alloc_zeroed, dealloc, Layout};
use std::cell::{Cell, UnsafeCell};
use std::ffi::{c_char, c_int, c_void, OsStr};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::time::Duration;
use storage::pager::VfsBusyHandler;
use vfs::os::{
    self, Access, ExtensionLibrary, FileControl, FullPath, IoMethods, LockLevel, OpenFlags,
    PagerFileKind, PagerOpenNames, ShmLock, ShmMapping, ShmRegion, SyncFlags, Vfs, VfsFile,
};

const OK_SYMLINK: c_int = 512;
const READONLY_CANTINIT: c_int = 1288;

fn error(rc: c_int) -> DbError {
    let rc = ResultCode(rc);
    DbError::new(rc, part_01::sqlite3_errstr(rc))
}

fn result(rc: c_int) -> DbResult<()> {
    if rc == 0 {
        Ok(())
    } else {
        Err(error(rc))
    }
}

fn required<T>(method: Option<T>) -> DbResult<T> {
    method.ok_or_else(|| DbError::new(ResultCode::IOERR, "missing required C VFS method"))
}

fn lock_level(level: c_int) -> DbResult<LockLevel> {
    match level {
        0 => Ok(LockLevel::None),
        1 => Ok(LockLevel::Shared),
        2 => Ok(LockLevel::Reserved),
        3 => Ok(LockLevel::Pending),
        4 => Ok(LockLevel::Exclusive),
        _ => Err(error(ResultCode::MISUSE.0)),
    }
}

fn dims(amount: c_int, offset: i64) -> DbResult<(usize, u64)> {
    Ok((
        usize::try_from(amount).map_err(|_| error(ResultCode::MISUSE.0))?,
        u64::try_from(offset).map_err(|_| error(ResultCode::MISUSE.0))?,
    ))
}

fn offset(value: u64) -> DbResult<i64> {
    i64::try_from(value).map_err(|_| error(ResultCode::IOERR.0))
}

fn amount(value: usize) -> DbResult<c_int> {
    c_int::try_from(value).map_err(|_| error(ResultCode::IOERR.0))
}

fn path_bytes(path: &Path) -> &[u8] {
    path.as_os_str().as_bytes()
}

fn path_from(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes))
}

#[derive(Default)]
struct Records {
    native: Vec<Arc<NativeVfs>>,
    foreign: Vec<(CallbackArg, Weak<dyn Vfs>)>,
}

static RECORDS: Mutex<Records> = Mutex::new(Records {
    native: Vec::new(),
    foreign: Vec::new(),
});

pub(super) fn c_record(vfs: Arc<dyn Vfs>) -> DbResult<*mut sqlite3_vfs> {
    let mut records = RECORDS.lock().expect("C VFS records");
    if let Some((address, _)) = records.foreign.iter().find(|(_, entry)| {
        entry
            .upgrade()
            .is_some_and(|entry| Arc::ptr_eq(&entry, &vfs))
    }) {
        return Ok(address.get().cast());
    }
    if let Some(record) = records
        .native
        .iter()
        .find(|record| Arc::ptr_eq(&record.vfs, &vfs))
    {
        return Ok(record.base.get());
    }
    records.native.try_reserve(1)?;
    let name = terminated(vfs.name())?;
    let record = Arc::new(NativeVfs::new(vfs, name));
    let pointer = record.base.get();
    unsafe { (*pointer).pAppData = Arc::as_ptr(&record).cast_mut().cast() };
    records.native.push(record);
    Ok(pointer)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vfs_find(name: *const c_char) -> *mut sqlite3_vfs {
    let result = initialize_platform()
        .and_then(|()| part_01::sqlite3_initialize())
        .and_then(|()| os::vfs_find(unsafe { c_bytes(name) }))
        .and_then(|vfs| vfs.map_or(Ok(ptr::null_mut()), c_record));
    result.unwrap_or_else(|error| {
        log(error.code, error.message_bytes());
        ptr::null_mut()
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vfs_register(vfs: *mut sqlite3_vfs, default: c_int) -> c_int {
    if vfs.is_null() {
        return misuse("vfs_register requires a VFS record");
    }
    code((|| {
        initialize_platform()?;
        part_01::sqlite3_initialize()?;
        let mut records = RECORDS.lock().expect("C VFS records");
        if let Some(native) = records
            .native
            .iter()
            .find(|entry| ptr::eq(entry.base.get(), vfs))
        {
            return os::vfs_register(Arc::clone(&native.vfs), default != 0);
        }
        records
            .foreign
            .retain(|(_, entry)| entry.strong_count() != 0);
        if let Some(existing) = records.foreign.iter().find_map(|(address, entry)| {
            (address.get() == vfs.cast())
                .then(|| entry.upgrade())
                .flatten()
        }) {
            return os::vfs_register(existing, default != 0);
        }
        let Some(name) = (unsafe { c_bytes((*vfs).zName) }) else {
            return Err(error(misuse("vfs_register requires a VFS name")));
        };
        let sz = unsafe { (*vfs).szOsFile };
        let mx = unsafe { (*vfs).mxPathname };
        if sz < size_of::<sqlite3_file>() as c_int || mx <= 0 || unsafe { (*vfs).iVersion } < 1 {
            return Err(error(misuse("invalid C VFS dimensions or version")));
        }
        let mut owned = Vec::new();
        owned.try_reserve_exact(name.len())?;
        owned.extend_from_slice(name);
        let address = CallbackArg(vfs.cast());
        let adapter: Arc<dyn Vfs> = Arc::new(ForeignVfs {
            address,
            name: owned,
            file_size: sz as usize,
            max_pathname: mx as usize,
        });
        records.foreign.try_reserve(1)?;
        os::vfs_register(Arc::clone(&adapter), default != 0)?;
        records.foreign.push((address, Arc::downgrade(&adapter)));
        Ok(())
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vfs_unregister(vfs: *mut sqlite3_vfs) -> c_int {
    if let Err(error) = initialize_platform().and_then(|()| part_01::sqlite3_initialize()) {
        return code(Err(error));
    }
    let records = RECORDS.lock().expect("C VFS records");
    let record = records
        .native
        .iter()
        .find(|entry| ptr::eq(entry.base.get(), vfs))
        .map(|record| Arc::clone(&record.vfs))
        .or_else(|| {
            records.foreign.iter().find_map(|(address, record)| {
                (address.get() == vfs.cast())
                    .then(|| record.upgrade())
                    .flatten()
            })
        });
    code(record.map_or(Ok(()), |record| os::vfs_unregister(&record)))
}

struct ForeignVfs {
    address: CallbackArg,
    name: Vec<u8>,
    file_size: usize,
    max_pathname: usize,
}

thread_local! {
    static FORWARD_OPEN: Cell<*const ForwardOpen> = const { Cell::new(ptr::null()) };
}

struct ForwardOpen {
    output: *mut sqlite3_file,
    native: Cell<bool>,
    previous: *const Self,
}

impl Drop for ForwardOpen {
    fn drop(&mut self) {
        FORWARD_OPEN.set(self.previous);
    }
}

fn mark_native_open(output: *mut sqlite3_file, open: bool) {
    let mut current = FORWARD_OPEN.get();
    while let Some(scope) = unsafe { current.as_ref() } {
        if scope.output == output {
            scope.native.set(open);
            return;
        }
        current = scope.previous;
    }
}

impl ForeignVfs {
    fn pointer(&self) -> *mut sqlite3_vfs {
        self.address.get().cast()
    }

    fn open_file(
        &self,
        name: Option<(CreatedFilename, PagerFileKind)>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        let open = required(unsafe { (*self.pointer()).xOpen })?;
        let layout = Layout::from_size_align(self.file_size, align_of::<u128>())
            .map_err(|_| error(ResultCode::NOMEM.0))?;
        let pointer = NonNull::new(unsafe { alloc_zeroed(layout) }.cast::<sqlite3_file>())
            .ok_or_else(|| error(ResultCode::NOMEM.0))?;
        let mut file = ForeignFile {
            address: CallbackArg(pointer.as_ptr().cast()),
            layout,
            name,
            native_origin: false,
            region: None,
            busy: None,
            fetched: None,
        };
        let name = file
            .name
            .as_ref()
            .map_or(ptr::null(), |(name, kind)| unsafe {
                let database = filename::database_pointer(name);
                match kind {
                    PagerFileKind::Database => database,
                    PagerFileKind::Journal => filename::sqlite3_filename_journal(database),
                    PagerFileKind::Wal => filename::sqlite3_filename_wal(database),
                }
            });
        let mut out = flags.bits() as c_int;
        {
            let scope = ForwardOpen {
                output: pointer.as_ptr(),
                native: Cell::new(false),
                previous: FORWARD_OPEN.get(),
            };
            FORWARD_OPEN.set(&scope);
            result(unsafe {
                open(
                    self.pointer(),
                    name,
                    pointer.as_ptr(),
                    flags.bits() as c_int,
                    &mut out,
                )
            })?;
            file.native_origin = scope.native.get();
        }
        if file.methods().is_null() {
            return Err(DbError::new(
                ResultCode::IOERR,
                "C VFS returned a file without methods",
            ));
        }
        Ok((Box::new(file), OpenFlags::from_bits(out as u32)))
    }
}

fn packed_name(
    db: &[u8],
    journal: &[u8],
    wal: &[u8],
    params: &[core::sqliteint::UriParameter],
) -> DbResult<CreatedFilename> {
    let mut pairs = Vec::new();
    pairs.try_reserve_exact(params.len())?;
    pairs.extend(
        params
            .iter()
            .map(|(key, value)| (key.as_ref(), value.as_ref())),
    );
    part_02::sqlite3_create_filename(db, journal, wal, &pairs)
}

impl Vfs for ForeignVfs {
    fn name(&self) -> &[u8] {
        &self.name
    }
    fn max_pathname(&self) -> usize {
        self.max_pathname
    }

    fn open(
        &self,
        path: Option<&FileName>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        let name = path
            .map(|path| {
                packed_name(&path.path, b"", b"", &path.parameters)
                    .map(|name| (name, PagerFileKind::Database))
            })
            .transpose()?;
        self.open_file(name, flags)
    }

    fn open_with_pager_names(
        &self,
        names: PagerOpenNames<'_>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        let name = packed_name(
            &names.database.path,
            &names.journal.path,
            &names.wal.path,
            names.uri_parameters(),
        )?;
        self.open_file(Some((name, names.kind)), flags)
    }

    fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
        let vfs = self.pointer();
        let access = required(unsafe { (*vfs).xAccess })?;
        let path = terminated(path_bytes(path))?;
        let mode = match mode {
            Access::Exists => 0,
            Access::ReadWrite => 1,
            Access::ReadOnly => 2,
        };
        let mut out = 0;
        result(unsafe { access(vfs, path.as_ptr().cast(), mode, &mut out) })?;
        Ok(out != 0)
    }

    fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
        let vfs = self.pointer();
        let full = required(unsafe { (*vfs).xFullPathname })?;
        let path = terminated(path_bytes(path))?;
        let len = amount(capacity)?;
        let mut out = Vec::new();
        out.try_reserve_exact(capacity)?;
        out.resize(capacity, 0u8);
        let rc = unsafe { full(vfs, path.as_ptr().cast(), len, out.as_mut_ptr().cast()) };
        if rc != OK_SYMLINK {
            result(rc)?;
        }
        let end = out.iter().position(|&byte| byte == 0).ok_or_else(|| {
            DbError::new(ResultCode::CANTOPEN, "C VFS pathname has no terminator")
        })?;
        out.truncate(end);
        Ok(FullPath {
            path: PathBuf::from(std::ffi::OsString::from_vec(out)),
            resolved_symlink: rc == OK_SYMLINK,
        })
    }

    fn delete(&self, path: &Path, sync: bool) -> DbResult<()> {
        let vfs = self.pointer();
        let delete = required(unsafe { (*vfs).xDelete })?;
        let path = terminated(path_bytes(path))?;
        result(unsafe { delete(vfs, path.as_ptr().cast(), c_int::from(sync)) })
    }

    fn randomness(&self, out: &mut [u8]) -> DbResult<usize> {
        let vfs = self.pointer();
        let random = required(unsafe { (*vfs).xRandomness })?;
        let n = unsafe { random(vfs, amount(out.len())?, out.as_mut_ptr().cast()) };
        usize::try_from(n)
            .ok()
            .filter(|&n| n <= out.len())
            .ok_or_else(|| DbError::new(ResultCode::IOERR, "invalid C VFS randomness length"))
    }

    fn sleep(&self, duration: Duration) -> Duration {
        let vfs = self.pointer();
        let Some(sleep) = (unsafe { (*vfs).xSleep }) else {
            log(ResultCode::IOERR, b"missing C VFS xSleep");
            return Duration::ZERO;
        };
        let micros = duration.as_micros().min(c_int::MAX as u128) as c_int;
        Duration::from_micros(unsafe { sleep(vfs, micros) }.max(0) as u64)
    }

    fn current_time(&self) -> DbResult<f64> {
        let vfs = self.pointer();
        let time = required(unsafe { (*vfs).xCurrentTime })?;
        let mut day = 0.;
        result(unsafe { time(vfs, &mut day) })?;
        Ok(day)
    }

    fn current_time_int64(&self) -> Option<DbResult<i64>> {
        let vfs = self.pointer();
        if unsafe { (*vfs).iVersion } < 2 {
            return None;
        }
        let time = unsafe { (*vfs).xCurrentTimeInt64 }?;
        let mut out = 0;
        Some(result(unsafe { time(vfs, &mut out) }).map(|()| out))
    }

    fn version(&self) -> u8 {
        unsafe { (*self.pointer()).iVersion.clamp(1, 3) as u8 }
    }

    fn last_error(&self) -> i32 {
        let vfs = self.pointer();
        unsafe { (*vfs).xGetLastError }.map_or(0, |get| unsafe { get(vfs, 0, ptr::null_mut()) })
    }

    fn dl_open(&self, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
        let vfs = self.pointer();
        let open = required(unsafe { (*vfs).xDlOpen })?;
        let close = required(unsafe { (*vfs).xDlClose })?;
        let symbol = required(unsafe { (*vfs).xDlSym })?;
        let path = terminated(path_bytes(path))?;
        let handle = unsafe { open(vfs, path.as_ptr().cast()) };
        if handle.is_null() {
            if let Some(last_error) = unsafe { (*vfs).xDlError } {
                let mut message = [0u8; 512];
                unsafe {
                    last_error(
                        vfs,
                        (message.len() - 1) as c_int,
                        message.as_mut_ptr().cast(),
                    );
                }
                let text = unsafe { c_bytes(message.as_ptr().cast()) }.expect("stack buffer");
                if !text.is_empty() {
                    let mut owned = Vec::new();
                    owned.try_reserve_exact(text.len())?;
                    owned.extend_from_slice(text);
                    return Err(DbError::from_bytes(ResultCode::ERROR, owned));
                }
            }
            return Err(DbError::new(
                ResultCode::ERROR,
                "C VFS could not load extension",
            ));
        }
        Ok(Box::new(ForeignLibrary {
            vfs: self.address,
            handle: CallbackArg(handle),
            close,
            symbol,
        }))
    }
}

struct ForeignLibrary {
    vfs: CallbackArg,
    handle: CallbackArg,
    close: unsafe extern "C" fn(*mut sqlite3_vfs, *mut c_void),
    symbol:
        unsafe extern "C" fn(*mut sqlite3_vfs, *mut c_void, *const c_char) -> sqlite3_syscall_ptr,
}

impl Drop for ForeignLibrary {
    fn drop(&mut self) {
        unsafe { (self.close)(self.vfs.get().cast(), self.handle.get()) };
    }
}

impl ExtensionLibrary for ForeignLibrary {
    fn symbol(&self, name: &[u8]) -> DbResult<Box<dyn std::any::Any + Send>> {
        let name = terminated(name)?;
        let entry = unsafe {
            (self.symbol)(
                self.vfs.get().cast(),
                self.handle.get(),
                name.as_ptr().cast(),
            )
        }
        .ok_or_else(|| error(ResultCode::NOTFOUND.0))?;
        Ok(Box::new(unsafe {
            crate::extensions::native_extension_entry(entry)
        }))
    }

    fn close(self: Box<Self>) {
        drop(self);
    }
}

struct ForeignFile {
    address: CallbackArg,
    layout: Layout,
    name: Option<(CreatedFilename, PagerFileKind)>,
    native_origin: bool,
    region: Option<ForeignRegion>,
    busy: Option<Box<VfsBusyHandler>>,
    fetched: Option<(i64, CallbackArg)>,
}

unsafe extern "C" fn invoke_busy(handler: *mut c_void) -> c_int {
    c_int::from(unsafe { &*handler.cast::<VfsBusyHandler>() }.invoke())
}

unsafe fn take_string(text: *mut c_char) -> DbResult<Option<Vec<u8>>> {
    let result = (|| {
        let Some(bytes) = (unsafe { c_bytes(text) }) else {
            return Ok(None);
        };
        let mut out = Vec::new();
        out.try_reserve_exact(bytes.len())?;
        out.extend_from_slice(bytes);
        Ok(Some(out))
    })();
    unsafe { sqlite3_free(text.cast()) };
    result
}

impl ForeignFile {
    fn pointer(&self) -> *mut sqlite3_file {
        self.address.get().cast()
    }
    fn methods(&self) -> *const sqlite3_io_methods {
        unsafe { (*self.pointer()).pMethods }
    }
    fn native(&self) -> bool {
        self.native_origin
            && (ptr::eq(self.methods(), &NATIVE_IO) || ptr::eq(self.methods(), &NATIVE_SHM_IO))
    }
    fn native_shm(&self) -> bool {
        if !self.native_origin {
            return false;
        }
        let methods = self.methods();
        // A forwarding VFS can opt out by clearing xShmMap, even if it keeps
        // the other version-2 fields. Only the native mapper uses typed SHM.
        unsafe {
            (*methods).iVersion >= 2
                && (*methods).xShmMap.is_some_and(|map| {
                    let native: unsafe extern "C" fn(_, _, _, _, _) -> _ = native_shm_map;
                    std::ptr::fn_addr_eq(map, native)
                })
        }
    }
    fn native_file(&mut self) -> &mut dyn VfsFile {
        // The original method table or the forwarding-open scope identifies
        // the record initialized by native xOpen.
        unsafe { &mut **(*self.pointer().cast::<NativeFile>()).file }
    }

    fn close_file(&mut self) -> DbResult<()> {
        let methods = self.methods();
        if methods.is_null() {
            return Ok(());
        }
        let release = match self.fetched.take() {
            Some((at, data)) => required(unsafe { (*methods).xUnfetch })
                .and_then(|unfetch| result(unsafe { unfetch(self.pointer(), at, data.get()) })),
            None => Ok(()),
        };
        let rc = unsafe { (*methods).xClose }.map_or(ResultCode::IOERR.0, |close| unsafe {
            close(self.pointer())
        });
        unsafe { (*self.pointer()).pMethods = ptr::null() };
        release.and(result(rc))
    }
}

impl Drop for ForeignFile {
    fn drop(&mut self) {
        if let Err(error) = self.close_file() {
            log(error.code, error.message_bytes());
        }
        unsafe { dealloc(self.address.get().cast(), self.layout) };
    }
}

impl VfsFile for ForeignFile {
    fn close(mut self: Box<Self>) -> DbResult<()> {
        self.close_file()
    }
    fn read(&mut self, at: u64, out: &mut [u8]) -> DbResult<()> {
        let method = required(unsafe { (*self.methods()).xRead })?;
        result(unsafe {
            method(
                self.pointer(),
                out.as_mut_ptr().cast(),
                amount(out.len())?,
                offset(at)?,
            )
        })
    }
    fn write(&mut self, at: u64, input: &[u8]) -> DbResult<()> {
        let method = required(unsafe { (*self.methods()).xWrite })?;
        result(unsafe {
            method(
                self.pointer(),
                input.as_ptr().cast(),
                amount(input.len())?,
                offset(at)?,
            )
        })
    }
    fn truncate(&mut self, size: u64) -> DbResult<()> {
        let method = required(unsafe { (*self.methods()).xTruncate })?;
        result(unsafe { method(self.pointer(), offset(size)?) })
    }
    fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
        let method = required(unsafe { (*self.methods()).xSync })?;
        result(unsafe { method(self.pointer(), flags.bits() as c_int) })
    }
    fn file_size(&mut self) -> DbResult<u64> {
        let method = required(unsafe { (*self.methods()).xFileSize })?;
        let mut size = 0;
        result(unsafe { method(self.pointer(), &mut size) })?;
        u64::try_from(size).map_err(|_| error(os::IOERR_FSTAT.0))
    }
    fn lock(&mut self, level: LockLevel) -> DbResult<()> {
        let method = required(unsafe { (*self.methods()).xLock })?;
        result(unsafe { method(self.pointer(), level as c_int) })
    }
    fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
        let method = required(unsafe { (*self.methods()).xUnlock })?;
        result(unsafe { method(self.pointer(), level as c_int) })
    }
    fn check_reserved_lock(&mut self) -> DbResult<bool> {
        let method = required(unsafe { (*self.methods()).xCheckReservedLock })?;
        let mut locked = 0;
        result(unsafe { method(self.pointer(), &mut locked) })?;
        Ok(locked != 0)
    }
    fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
        if self.native() {
            return self.native_file().file_control(control);
        }
        let method = unsafe { (*self.methods()).xFileControl }
            .ok_or_else(|| error(ResultCode::NOTFOUND.0))?;
        let op = control.opcode();
        let file = self.pointer();
        let call = |arg| result(unsafe { method(file, op, arg) });
        match control {
            FileControl::LockState(out) => {
                let mut level = 0;
                call(ptr::from_mut(&mut level).cast())?;
                *out = lock_level(level)?;
                Ok(())
            }
            FileControl::GetLockProxyFile(out) => {
                let mut path: *const c_char = ptr::null();
                call(ptr::from_mut(&mut path).cast())?;
                *out = unsafe { c_bytes(path) }.map(|path| path_from(path).to_owned());
                Ok(())
            }
            FileControl::SetLockProxyFile(path) => {
                let path = path.map(|path| terminated(path_bytes(path))).transpose()?;
                call(
                    path.as_ref()
                        .map_or(ptr::null_mut(), |p| p.as_ptr().cast_mut().cast()),
                )
            }
            FileControl::LastErrno(out) => call(ptr::from_mut(out).cast()),
            FileControl::MmapSize(out) => call(ptr::from_mut(out).cast()),
            FileControl::DbUnchanged => call(ptr::null_mut()),
            FileControl::Custom { argument, .. } => {
                if let Some(raw) = argument.downcast_mut::<CallbackArg>() {
                    call(raw.get())
                } else if let Some(value) = argument.downcast_mut::<c_int>() {
                    call(ptr::from_mut(value).cast())
                } else if let Some(value) = argument.downcast_mut::<i64>() {
                    call(ptr::from_mut(value).cast())
                } else if let Some(handler) = argument.downcast_ref::<VfsBusyHandler>() {
                    let slot = self.busy.get_or_insert_with(|| Box::new(handler.clone()));
                    **slot = handler.clone();
                    let mut args = [
                        invoke_busy as *const () as *mut c_void,
                        ptr::from_mut(&mut **slot).cast(),
                    ];
                    call(args.as_mut_ptr().cast())
                } else if let Some(pragma) = argument.downcast_mut::<PragmaFileControl>() {
                    let name = terminated(&pragma.name)?;
                    let arg = pragma.argument.as_deref().map(terminated).transpose()?;
                    let mut args: [*mut c_char; 4] = [
                        ptr::null_mut(),
                        name.as_ptr().cast_mut().cast(),
                        arg.as_ref()
                            .map_or(ptr::null_mut(), |arg| arg.as_ptr().cast_mut().cast()),
                        ptr::null_mut(),
                    ];
                    let rc = call(args.as_mut_ptr().cast());
                    pragma.result = unsafe { take_string(args[0]) }?.map(Vec::into_boxed_slice);
                    rc
                } else if let Some(name) = argument.downcast_mut::<Vec<u8>>() {
                    let mut out = ptr::null_mut::<c_char>();
                    let rc = call(ptr::from_mut(&mut out).cast());
                    if let Some(bytes) = unsafe { take_string(out) }? {
                        *name = bytes;
                    }
                    rc
                } else if let Some(path) = argument.downcast_mut::<Option<PathBuf>>() {
                    let mut out = ptr::null_mut::<c_char>();
                    let rc = call(ptr::from_mut(&mut out).cast());
                    *path = unsafe { take_string(out) }?
                        .map(std::ffi::OsString::from_vec)
                        .map(PathBuf::from);
                    rc
                } else if argument.is::<()>() {
                    call(ptr::null_mut())
                } else {
                    Err(error(ResultCode::NOTFOUND.0))
                }
            }
        }
    }
    fn sector_size(&self) -> u32 {
        unsafe { (*self.methods()).xSectorSize }
            .map_or(os::SQLITE_DEFAULT_SECTOR_SIZE, |call| unsafe {
                call(self.pointer()).max(0) as u32
            })
    }
    fn device_characteristics(&self) -> u32 {
        unsafe { (*self.methods()).xDeviceCharacteristics }
            .map_or(0, |call| unsafe { call(self.pointer()) as u32 })
    }
    fn io_methods(&self) -> IoMethods {
        if self.native() {
            return unsafe { (**(*self.pointer().cast::<NativeFile>()).file).io_methods() };
        }
        let methods = self.methods();
        let version = unsafe { (*methods).iVersion }.clamp(1, 3) as u8;
        let shared_memory = if self.native_shm() {
            unsafe {
                (**(*self.pointer().cast::<NativeFile>()).file)
                    .io_methods()
                    .shared_memory
            }
        } else {
            version >= 2
                && unsafe {
                    (*methods).xShmMap.is_some()
                        && (*methods).xShmLock.is_some()
                        && (*methods).xShmUnmap.is_some()
                }
        };
        IoMethods {
            version: if shared_memory {
                version.max(2)
            } else {
                version
            },
            shared_memory,
        }
    }
    fn shm_map(&mut self, page: u32, len: usize, extend: bool) -> DbResult<ShmMapping<'_>> {
        if self.native_shm() {
            return self.native_file().shm_map(page, len, extend);
        }
        if !self.io_methods().shared_memory {
            return Err(error(os::IOERR_SHMMAP.0));
        }
        let call = required(unsafe { (*self.methods()).xShmMap })?;
        let mut out = ptr::null_mut();
        let rc = unsafe {
            call(
                self.pointer(),
                amount(page as usize)?,
                amount(len)?,
                c_int::from(extend),
                &mut out,
            )
        };
        if rc == READONLY_CANTINIT {
            return Ok(ShmMapping::ReadOnlyUnmapped);
        }
        let readonly = rc == ResultCode::READONLY.0;
        if !readonly {
            result(rc)?;
        }
        if out.is_null() {
            return Ok(if readonly {
                ShmMapping::ReadOnlyUnmapped
            } else {
                ShmMapping::Unmapped
            });
        }
        let region = self.region.insert(ForeignRegion {
            address: CallbackArg(out),
            len,
        });
        Ok(if readonly {
            ShmMapping::ReadOnly(region)
        } else {
            ShmMapping::ReadWrite(region)
        })
    }
    fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        if !self.io_methods().shared_memory {
            return Err(error(os::IOERR_SHMLOCK.0));
        }
        let Some(call) = (unsafe { (*self.methods()).xShmLock }) else {
            return if self.native_shm() {
                self.native_file().shm_lock(slot, count, lock)
            } else {
                Err(error(os::IOERR_SHMLOCK.0))
            };
        };
        let flags = match lock {
            ShmLock::UnlockShared => 1 | 4,
            ShmLock::LockShared => 2 | 4,
            ShmLock::UnlockExclusive => 1 | 8,
            ShmLock::LockExclusive => 2 | 8,
        };
        result(unsafe { call(self.pointer(), amount(slot)?, amount(count)?, flags) })
    }
    fn shm_barrier(&self) {
        if self.io_methods().shared_memory {
            if let Some(call) = unsafe { (*self.methods()).xShmBarrier } {
                unsafe { call(self.pointer()) };
            } else if self.native_shm() {
                unsafe { native_shm_barrier(self.pointer()) };
            } else {
                std::sync::atomic::fence(Ordering::SeqCst);
            }
        }
    }
    fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
        self.region = None;
        if !self.io_methods().shared_memory {
            return Ok(());
        }
        match unsafe { (*self.methods()).xShmUnmap } {
            Some(call) => result(unsafe { call(self.pointer(), c_int::from(delete)) }),
            None if self.native_shm() => self.native_file().shm_unmap(delete),
            None => Err(error(ResultCode::IOERR.0)),
        }
    }

    fn fetch(&mut self, at: u64, len: usize) -> DbResult<Option<&[u8]>> {
        if self.native() {
            return self.native_file().fetch(at, len);
        }
        if self.io_methods().version < 3 {
            return Ok(None);
        }
        let methods = self.methods();
        let Some(fetch) = (unsafe { (*methods).xFetch }) else {
            return Ok(None);
        };
        let Some(unfetch) = (unsafe { (*methods).xUnfetch }) else {
            return Err(error(os::IOERR_MMAP.0));
        };
        let file = self.pointer();
        if let Some((previous, data)) = self.fetched.take() {
            result(unsafe { unfetch(file, previous, data.get()) })?;
        }
        let at = offset(at)?;
        let mut out = ptr::null_mut();
        result(unsafe { fetch(file, at, amount(len)?, &mut out) })?;
        if out.is_null() {
            return Ok(None);
        }
        self.fetched = Some((at, CallbackArg(out)));
        // The returned page stays pinned until the matching xUnfetch.
        Ok(Some(unsafe { slice::from_raw_parts(out.cast(), len) }))
    }

    fn unfetch(&mut self) -> DbResult<()> {
        if self.native() {
            return self.native_file().unfetch();
        }
        if self.io_methods().version >= 3 {
            if let Some(unfetch) = unsafe { (*self.methods()).xUnfetch } {
                let file = self.pointer();
                if let Some((at, data)) = self.fetched.take() {
                    result(unsafe { unfetch(file, at, data.get()) })?;
                }
                return result(unsafe { unfetch(file, 0, ptr::null_mut()) });
            }
        }
        Ok(())
    }
}

struct ForeignRegion {
    address: CallbackArg,
    len: usize,
}

impl ForeignRegion {
    fn bytes(&self, offset: usize, len: usize) -> DbResult<&[AtomicU8]> {
        if offset > self.len || len > self.len - offset {
            return Err(error(os::IOERR_SHMMAP.0));
        }
        // xShmMap keeps every region alive until xShmUnmap/xClose. Byte
        // atomics also avoid Rust data races with other engine WAL readers.
        Ok(
            unsafe {
                slice::from_raw_parts(self.address.get().cast::<AtomicU8>().add(offset), len)
            },
        )
    }
}

impl ShmRegion for ForeignRegion {
    fn len(&self) -> usize {
        self.len
    }
    fn read(&self, offset: usize, output: &mut [u8]) -> DbResult<()> {
        let bytes = self.bytes(offset, output.len())?;
        for (out, byte) in output.iter_mut().zip(bytes) {
            *out = byte.load(Ordering::Relaxed);
        }
        Ok(())
    }
    fn write(&mut self, offset: usize, input: &[u8]) -> DbResult<()> {
        for (byte, &input) in self.bytes(offset, input.len())?.iter().zip(input) {
            byte.store(input, Ordering::Relaxed);
        }
        Ok(())
    }
}

struct NativeVfs {
    base: UnsafeCell<sqlite3_vfs>,
    vfs: Arc<dyn Vfs>,
    _name: Vec<u8>,
}

// Records are stable. Only the C caller may mutate its own record, not ours.
unsafe impl Send for NativeVfs {}
unsafe impl Sync for NativeVfs {}

impl NativeVfs {
    fn new(vfs: Arc<dyn Vfs>, name: Vec<u8>) -> Self {
        let base = sqlite3_vfs {
            iVersion: 2,
            szOsFile: size_of::<NativeFile>() as c_int,
            mxPathname: vfs.max_pathname().min(c_int::MAX as usize) as c_int,
            pNext: ptr::null_mut(),
            zName: name.as_ptr().cast(),
            pAppData: ptr::null_mut(),
            xOpen: Some(native_open),
            xDelete: Some(native_delete),
            xAccess: Some(native_access),
            xFullPathname: Some(native_full_pathname),
            xDlOpen: Some(crate::extensions::vfs_dl_open),
            xDlError: Some(crate::extensions::vfs_dl_error),
            xDlSym: Some(crate::extensions::vfs_dl_sym),
            xDlClose: Some(crate::extensions::vfs_dl_close),
            xRandomness: Some(native_randomness),
            xSleep: Some(native_sleep),
            xCurrentTime: Some(native_time),
            xGetLastError: Some(native_last_error),
            xCurrentTimeInt64: Some(native_time64),
            xSetSystemCall: None,
            xGetSystemCall: None,
            xNextSystemCall: None,
        };
        Self {
            base: UnsafeCell::new(base),
            vfs,
            _name: name,
        }
    }
}

unsafe fn native(vfs: *mut sqlite3_vfs) -> &'static dyn Vfs {
    unsafe { &*(*(*vfs).pAppData.cast::<NativeVfs>()).vfs }
}

#[repr(C)]
struct NativeFile {
    base: sqlite3_file,
    file: std::mem::ManuallyDrop<Box<dyn VfsFile>>,
}

unsafe fn native_file<'a>(file: *mut sqlite3_file) -> &'a mut dyn VfsFile {
    unsafe { &mut **(*file.cast::<NativeFile>()).file }
}

unsafe extern "C" fn native_open(
    vfs: *mut sqlite3_vfs,
    name: sqlite3_filename,
    output: *mut sqlite3_file,
    flags: c_int,
    out_flags: *mut c_int,
) -> c_int {
    if output.is_null() {
        return misuse("VFS xOpen requires a file output");
    }
    unsafe { (*output).pMethods = ptr::null() };
    code((|| {
        let flags = OpenFlags::from_bits(flags as u32);
        let path = unsafe { c_bytes(name) }
            .map(|path| -> DbResult<FileName> {
                let mut parameters = Vec::new();
                if flags.contains(OpenFlags::URI) {
                    for (key, value) in unsafe { filename::parameters(name) } {
                        parameters.try_reserve(1)?;
                        let key = unsafe { c_bytes(key) }.expect("packed URI key");
                        let value = unsafe { c_bytes(value) }.expect("packed URI value");
                        parameters.push((key.into(), value.into()));
                    }
                }
                Ok(FileName {
                    path: path.into(),
                    parameters,
                })
            })
            .transpose()?;
        let (file, flags) = unsafe { native(vfs) }.open(path.as_ref(), flags)?;
        let methods = if file.io_methods().shared_memory {
            &NATIVE_SHM_IO
        } else {
            &NATIVE_IO
        };
        unsafe {
            output.cast::<NativeFile>().write(NativeFile {
                base: sqlite3_file { pMethods: methods },
                file: std::mem::ManuallyDrop::new(file),
            });
            if !out_flags.is_null() {
                out_flags.write(flags.bits() as c_int);
            }
        }
        mark_native_open(output, true);
        Ok(())
    })())
}

unsafe extern "C" fn native_delete(
    vfs: *mut sqlite3_vfs,
    path: *const c_char,
    sync: c_int,
) -> c_int {
    let Some(path) = (unsafe { c_bytes(path) }) else {
        return misuse("VFS xDelete requires a path");
    };
    code(unsafe { native(vfs) }.delete(path_from(path), sync != 0))
}

unsafe extern "C" fn native_access(
    vfs: *mut sqlite3_vfs,
    path: *const c_char,
    mode: c_int,
    out: *mut c_int,
) -> c_int {
    let Some(path) = (unsafe { c_bytes(path) }) else {
        return misuse("VFS xAccess requires a path");
    };
    let mode = match mode {
        0 => Access::Exists,
        1 => Access::ReadWrite,
        2 => Access::ReadOnly,
        _ => return misuse("invalid VFS xAccess mode"),
    };
    code(
        unsafe { native(vfs) }
            .access(path_from(path), mode)
            .map(|exists| unsafe { out.write(exists.into()) }),
    )
}

unsafe extern "C" fn native_full_pathname(
    vfs: *mut sqlite3_vfs,
    path: *const c_char,
    len: c_int,
    out: *mut c_char,
) -> c_int {
    let Some(path) = (unsafe { c_bytes(path) }) else {
        return misuse("VFS xFullPathname requires a path");
    };
    if len <= 0 || out.is_null() {
        return misuse("VFS xFullPathname requires an output buffer");
    }
    let len = len as usize;
    match unsafe { native(vfs) }.full_pathname(path_from(path), len) {
        Ok(full) if path_bytes(&full.path).len() < len => {
            let bytes = path_bytes(&full.path);
            unsafe {
                ptr::copy_nonoverlapping(bytes.as_ptr(), out.cast(), bytes.len());
                out.add(bytes.len()).write(0);
            }
            if full.resolved_symlink {
                OK_SYMLINK
            } else {
                0
            }
        }
        Ok(_) => ResultCode::CANTOPEN.0,
        Err(error) => error.code.0,
    }
}

unsafe extern "C" fn native_randomness(
    vfs: *mut sqlite3_vfs,
    len: c_int,
    out: *mut c_char,
) -> c_int {
    if len <= 0 || out.is_null() {
        return 0;
    }
    let out = unsafe { slice::from_raw_parts_mut(out.cast(), len as usize) };
    unsafe { native(vfs) }.randomness(out).map_or_else(
        |error| {
            log(error.code, error.message_bytes());
            0
        },
        |len| len as c_int,
    )
}
unsafe extern "C" fn native_sleep(vfs: *mut sqlite3_vfs, micros: c_int) -> c_int {
    unsafe { native(vfs) }
        .sleep(Duration::from_micros(micros.max(0) as u64))
        .as_micros()
        .min(c_int::MAX as u128) as c_int
}
unsafe extern "C" fn native_time(vfs: *mut sqlite3_vfs, out: *mut f64) -> c_int {
    code(
        unsafe { native(vfs) }
            .current_time()
            .map(|value| unsafe { out.write(value) }),
    )
}
unsafe extern "C" fn native_time64(vfs: *mut sqlite3_vfs, out: *mut i64) -> c_int {
    code(os::os_current_time_int64(unsafe { native(vfs) }).map(|value| unsafe { out.write(value) }))
}
unsafe extern "C" fn native_last_error(
    vfs: *mut sqlite3_vfs,
    len: c_int,
    out: *mut c_char,
) -> c_int {
    if len > 0 && !out.is_null() {
        unsafe { out.write(0) };
    }
    unsafe { native(vfs) }.last_error()
}

unsafe extern "C" fn native_close(file: *mut sqlite3_file) -> c_int {
    mark_native_open(file, false);
    let file = unsafe { &mut *file.cast::<NativeFile>() };
    file.base.pMethods = ptr::null();
    code(unsafe { std::mem::ManuallyDrop::take(&mut file.file) }.close())
}
unsafe extern "C" fn native_read(
    file: *mut sqlite3_file,
    out: *mut c_void,
    n: c_int,
    at: i64,
) -> c_int {
    code(dims(n, at).and_then(|(n, at)| {
        let out = if n == 0 {
            &mut []
        } else {
            unsafe { slice::from_raw_parts_mut(out.cast(), n) }
        };
        unsafe { native_file(file) }.read(at, out)
    }))
}
unsafe extern "C" fn native_write(
    file: *mut sqlite3_file,
    data: *const c_void,
    n: c_int,
    at: i64,
) -> c_int {
    code(dims(n, at).and_then(|(n, at)| {
        let data = if n == 0 {
            &[]
        } else {
            unsafe { slice::from_raw_parts(data.cast(), n) }
        };
        unsafe { native_file(file) }.write(at, data)
    }))
}
unsafe extern "C" fn native_truncate(file: *mut sqlite3_file, size: i64) -> c_int {
    code(dims(0, size).and_then(|(_, size)| unsafe { native_file(file) }.truncate(size)))
}
unsafe extern "C" fn native_sync(file: *mut sqlite3_file, flags: c_int) -> c_int {
    code(unsafe { native_file(file) }.sync(SyncFlags::from_bits(flags as u32)))
}
unsafe extern "C" fn native_file_size(file: *mut sqlite3_file, out: *mut i64) -> c_int {
    code(
        unsafe { native_file(file) }
            .file_size()
            .and_then(offset)
            .map(|size| unsafe { out.write(size) }),
    )
}
unsafe extern "C" fn native_lock(file: *mut sqlite3_file, level: c_int) -> c_int {
    code(lock_level(level).and_then(|level| unsafe { native_file(file) }.lock(level)))
}
unsafe extern "C" fn native_unlock(file: *mut sqlite3_file, level: c_int) -> c_int {
    code(lock_level(level).and_then(|level| unsafe { native_file(file) }.unlock(level)))
}
unsafe extern "C" fn native_reserved(file: *mut sqlite3_file, out: *mut c_int) -> c_int {
    code(
        unsafe { native_file(file) }
            .check_reserved_lock()
            .map(|locked| unsafe { out.write(locked.into()) }),
    )
}
unsafe extern "C" fn native_control(file: *mut sqlite3_file, op: c_int, arg: *mut c_void) -> c_int {
    use crate::sqlite3::*;
    let file = unsafe { native_file(file) };
    if matches!(op, SQLITE_FCNTL_VFSNAME | SQLITE_FCNTL_TEMPFILENAME) && !arg.is_null() {
        let mut name = Vec::new();
        let mut path: Option<PathBuf> = None;
        let argument: &mut dyn std::any::Any = if op == SQLITE_FCNTL_VFSNAME {
            &mut name
        } else {
            &mut path
        };
        return code(
            file.file_control(FileControl::Custom {
                opcode: op,
                argument,
            })
            .and_then(|()| {
                let text = alloc_string(path.as_deref().map_or(name.as_slice(), path_bytes));
                if text.is_null() {
                    return Err(error(ResultCode::NOMEM.0));
                }
                unsafe { arg.cast::<*mut c_char>().write(text) };
                Ok(())
            }),
        );
    }
    if op == SQLITE_FCNTL_PRAGMA && !arg.is_null() {
        let args = arg.cast::<*mut c_char>();
        let Some(name) = (unsafe { c_bytes(args.add(1).read()) }) else {
            return misuse("VFS PRAGMA file control requires a name");
        };
        let mut pragma = PragmaFileControl {
            name: name.into(),
            argument: unsafe { c_bytes(args.add(2).read()) }.map(Into::into),
            result: None,
        };
        let result = file.file_control(FileControl::Custom {
            opcode: op,
            argument: &mut pragma,
        });
        if let Some(text) = pragma.result {
            let text = alloc_string(&text);
            unsafe { args.write(text) };
            if text.is_null() {
                return ResultCode::NOMEM.0;
            }
        }
        return code(result);
    }
    if op == SQLITE_FCNTL_BUSYHANDLER {
        // The native pager supplies its own typed busy handler to native I/O.
        return ResultCode::NOTFOUND.0;
    }
    let mut raw = CallbackArg(arg);
    let mut level = LockLevel::None;
    let control = match op {
        SQLITE_FCNTL_LOCKSTATE if !arg.is_null() => FileControl::LockState(&mut level),
        SQLITE_FCNTL_LAST_ERRNO if !arg.is_null() => {
            FileControl::LastErrno(unsafe { &mut *arg.cast() })
        }
        SQLITE_FCNTL_MMAP_SIZE if !arg.is_null() => {
            FileControl::MmapSize(unsafe { &mut *arg.cast() })
        }
        SQLITE_FCNTL_CHUNK_SIZE
        | SQLITE_FCNTL_PERSIST_WAL
        | SQLITE_FCNTL_POWERSAFE_OVERWRITE
        | SQLITE_FCNTL_HAS_MOVED
        | SQLITE_FCNTL_EXTERNAL_READER
            if !arg.is_null() =>
        {
            FileControl::Custom {
                opcode: op,
                argument: unsafe { &mut *arg.cast::<c_int>() },
            }
        }
        SQLITE_FCNTL_SIZE_HINT | SQLITE_FCNTL_SIZE_LIMIT if !arg.is_null() => FileControl::Custom {
            opcode: op,
            argument: unsafe { &mut *arg.cast::<i64>() },
        },
        os::SQLITE_FCNTL_DB_UNCHANGED => FileControl::DbUnchanged,
        _ => FileControl::Custom {
            opcode: op,
            argument: &mut raw,
        },
    };
    code(file.file_control(control).map(|()| {
        if op == SQLITE_FCNTL_LOCKSTATE && !arg.is_null() {
            unsafe { arg.cast::<c_int>().write(level as c_int) };
        }
    }))
}
unsafe extern "C" fn native_sector(file: *mut sqlite3_file) -> c_int {
    unsafe { native_file(file) }.sector_size() as c_int
}
unsafe extern "C" fn native_device(file: *mut sqlite3_file) -> c_int {
    unsafe { native_file(file) }.device_characteristics() as c_int
}

unsafe extern "C" fn native_shm_barrier(file: *mut sqlite3_file) {
    unsafe { (**(*file.cast::<NativeFile>()).file).shm_barrier() };
}

unsafe extern "C" fn native_shm_map(
    file: *mut sqlite3_file,
    page: c_int,
    len: c_int,
    extend: c_int,
    out: *mut *mut c_void,
) -> c_int {
    if out.is_null() {
        return os::IOERR_SHMMAP.0;
    }
    unsafe { out.write(ptr::null_mut()) };
    // The native VFS lends a scoped, file-backed view, not a raw mapping.
    // Only the typed bridge can consume a mapped region.
    if page < 0 || len <= 0 || extend != 0 {
        return os::IOERR_SHMMAP.0;
    }
    match unsafe { native_file(file) }.shm_map(page as u32, len as usize, false) {
        Ok(ShmMapping::Unmapped) => ResultCode::OK.0,
        Ok(ShmMapping::ReadOnlyUnmapped) => READONLY_CANTINIT,
        Ok(ShmMapping::ReadOnly(_) | ShmMapping::ReadWrite(_)) => os::IOERR_SHMMAP.0,
        Err(error) => error.code.0,
    }
}

static NATIVE_SHM_IO: sqlite3_io_methods = sqlite3_io_methods {
    iVersion: 2,
    xShmMap: Some(native_shm_map),
    xShmBarrier: Some(native_shm_barrier),
    ..NATIVE_IO
};

static NATIVE_IO: sqlite3_io_methods = sqlite3_io_methods {
    iVersion: 1,
    xClose: Some(native_close),
    xRead: Some(native_read),
    xWrite: Some(native_write),
    xTruncate: Some(native_truncate),
    xSync: Some(native_sync),
    xFileSize: Some(native_file_size),
    xLock: Some(native_lock),
    xUnlock: Some(native_unlock),
    xCheckReservedLock: Some(native_reserved),
    xFileControl: Some(native_control),
    xSectorSize: Some(native_sector),
    xDeviceCharacteristics: Some(native_device),
    xShmMap: None,
    xShmLock: None,
    xShmBarrier: None,
    xShmUnmap: None,
    xFetch: None,
    xUnfetch: None,
};
