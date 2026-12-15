//! Connection-owned C filenames, including the pager's URI parameters.

use super::Handle;
use crate::library::{c_bytes, log, misuse, CallbackArg};
use crate::sqlite3::{sqlite3, sqlite3_file, sqlite3_filename};
use core::sqliteint::{DbError, DbResult, IntegerParse, ResultCode};
use core::util::{atoi, dec_or_hex_to_i64};
use engine::main::part_02::{self, CreatedFilename, Filename};
use std::collections::HashMap;
use std::ffi::{c_char, c_int};
use std::{ptr, slice};
use std::sync::{Arc, LazyLock, Mutex, Weak};
use storage::pager::PagerFilenames;

#[derive(Default)]
pub(super) struct Cache(Vec<(Weak<PagerFilenames>, CreatedFilename)>);

impl Cache {
    fn get(&mut self, names: &Arc<PagerFilenames>) -> DbResult<sqlite3_filename> {
        self.0.retain(|(owner, _)| owner.strong_count() != 0);
        let owner = Arc::downgrade(names);
        let file = if let Some(index) = self.0.iter().position(|(key, _)| key.ptr_eq(&owner)) {
            &self.0[index].1
        } else {
            let filename = Some(Filename::Pager(names));
            let db = part_02::sqlite3_filename_database(filename).unwrap_or_default();
            let journal = part_02::sqlite3_filename_journal(filename).unwrap_or_default();
            let wal = part_02::sqlite3_filename_wal(filename).unwrap_or_default();
            let mut params = Vec::new();
            if let Some(db) = names.database() {
                params.try_reserve_exact(db.parameters.len())?;
                params.extend(db.parameters.iter().map(|(key, value)| (&**key, &**value)));
            }
            self.0.try_reserve(1)?;
            let file = part_02::sqlite3_create_filename(db, journal, wal, &params)?;
            self.0.push((owner, file));
            &self.0.last().expect("inserted filename").1
        };
        Ok(database_pointer(file))
    }
}

pub(super) fn database_pointer(file: &CreatedFilename) -> sqlite3_filename {
    file.packed_bytes()[CreatedFilename::DATABASE_OFFSET..].as_ptr().cast()
}

static CREATED_FILENAMES: LazyLock<Mutex<HashMap<usize, CreatedFilename>>> =
    LazyLock::new(Mutex::default);

static COMPANION_FILES: LazyLock<Mutex<HashMap<usize, Weak<CallbackArg>>>> =
    LazyLock::new(Mutex::default);

pub(super) struct CompanionFile(usize);

impl CompanionFile {
    pub(super) fn register(name: sqlite3_filename, main: Weak<CallbackArg>) -> DbResult<Self> {
        let mut files = COMPANION_FILES.lock().expect("C companion filenames");
        files.try_reserve(1)?;
        files.insert(name.addr(), main);
        Ok(Self(name.addr()))
    }
}

impl Drop for CompanionFile {
    fn drop(&mut self) {
        COMPANION_FILES.lock().expect("C companion filenames").remove(&self.0);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_database_file_object(name: sqlite3_filename) -> *mut sqlite3_file {
    COMPANION_FILES
        .lock()
        .expect("C companion filenames")
        .get(&name.addr())
        .and_then(Weak::upgrade)
        .map_or(ptr::null_mut(), |file| file.get().cast())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_filename(
    db: *const c_char,
    journal: *const c_char,
    wal: *const c_char,
    count: c_int,
    params: *mut *const c_char,
) -> sqlite3_filename {
    let result = (|| {
        let invalid = || DbError::new(ResultCode::MISUSE, "invalid filename or URI parameters");
        let db = unsafe { c_bytes(db) }.ok_or_else(invalid)?;
        let journal = unsafe { c_bytes(journal) }.ok_or_else(invalid)?;
        let wal = unsafe { c_bytes(wal) }.ok_or_else(invalid)?;
        let count = usize::try_from(count).map_err(|_| invalid())?;
        let mut pairs = Vec::new();
        if count != 0 {
            if params.is_null() {
                return Err(invalid());
            }
            let params = unsafe { slice::from_raw_parts(params.cast::<[*const c_char; 2]>(), count) };
            pairs.try_reserve_exact(count)?;
            for &[key, value] in params {
                let key = unsafe { c_bytes(key) }.ok_or_else(invalid)?;
                let value = unsafe { c_bytes(value) }.ok_or_else(invalid)?;
                pairs.push((key, value));
            }
        }
        engine::main::part_01::sqlite3_initialize()?;
        let file = part_02::sqlite3_create_filename(db, journal, wal, &pairs)?;
        let database = database_pointer(&file);
        let mut filenames = CREATED_FILENAMES.lock().expect("C filename registry");
        filenames.try_reserve(1)?;
        filenames.insert(database.addr(), file);
        Ok(database)
    })();
    result.unwrap_or_else(|error: DbError| {
        log(error.code, error.message_bytes());
        ptr::null()
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_free_filename(filename: sqlite3_filename) {
    if filename.is_null() {
        return;
    }
    let file = CREATED_FILENAMES.lock().expect("C filename registry").remove(&filename.addr());
    if file.is_none() {
        misuse("free_filename requires a filename from sqlite3_create_filename");
    }
    part_02::sqlite3_free_filename(file);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_filename(
    db: *mut sqlite3,
    schema: *const c_char,
) -> sqlite3_filename {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("db_filename requires a connection");
        return ptr::null();
    };
    let schema = unsafe { c_bytes(schema) };
    let lookup = |names: Option<Arc<PagerFilenames>>| {
        names.map_or(Ok(ptr::null()), |names| {
            handle.filenames.lock().expect("C pager filenames").get(&names)
        })
    };
    let state;
    let (result, connection) = if let Some(names) = handle.file_control_filenames(schema) {
        (names.and_then(lookup), None)
    } else {
        state = handle.lock();
        let connection = state.runtime.connection();
        (
            part_02::sqlite3_db_filename(connection, schema).and_then(lookup),
            Some(connection),
        )
    };
    result.unwrap_or_else(|error| {
        if let Some(connection) = connection.filter(|_| error.code == ResultCode::NOMEM) {
            connection.memory().memory().oom_fault();
        }
        log(error.code, error.message_bytes());
        ptr::null()
    })
}

/// The public filename helpers require a pointer to a core-created filename.
unsafe fn database_start(mut name: sqlite3_filename) -> sqlite3_filename {
    if !name.is_null() {
        while unsafe { name.sub(4).cast::<u32>().read_unaligned() } != 0 {
            name = unsafe { name.sub(1) };
        }
    }
    name
}

unsafe fn after_field(field: *const c_char) -> *const c_char {
    let bytes = unsafe { c_bytes(field) }.expect("packed filename field");
    unsafe { field.add(bytes.len() + 1) }
}

pub(super) unsafe fn parameters(
    name: sqlite3_filename,
) -> impl Iterator<Item = (*const c_char, *const c_char)> {
    let db = unsafe { database_start(name) };
    let mut key = if db.is_null() {
        ptr::null()
    } else {
        unsafe { after_field(db) }
    };
    std::iter::from_fn(move || {
        if key.is_null() || unsafe { *key } == 0 {
            return None;
        }
        let value = unsafe { after_field(key) };
        let pair = (key, value);
        key = unsafe { after_field(value) };
        Some(pair)
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_uri_parameter(
    name: sqlite3_filename,
    key: *const c_char,
) -> *const c_char {
    let Some(key) = (unsafe { c_bytes(key) }) else {
        return ptr::null();
    };
    unsafe { parameters(name) }
        .find_map(|(name, value)| (unsafe { c_bytes(name) } == Some(key)).then_some(value))
        .unwrap_or(ptr::null())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_uri_boolean(
    name: sqlite3_filename,
    key: *const c_char,
    default: c_int,
) -> c_int {
    let value = unsafe { c_bytes(sqlite3_uri_parameter(name, key)) };
    let enabled = match value {
        Some(value) if value.first().is_some_and(u8::is_ascii_digit) => atoi(value) != 0,
        Some(value)
            if [b"yes".as_slice(), b"on", b"true"]
                .iter()
                .any(|word| value.eq_ignore_ascii_case(word)) =>
        {
            true
        }
        Some(value)
            if [b"no".as_slice(), b"off", b"false"]
                .iter()
                .any(|word| value.eq_ignore_ascii_case(word)) =>
        {
            false
        }
        _ => default != 0,
    };
    c_int::from(enabled)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_uri_int64(
    name: sqlite3_filename,
    key: *const c_char,
    default: i64,
) -> i64 {
    match unsafe { c_bytes(sqlite3_uri_parameter(name, key)) }.map(dec_or_hex_to_i64) {
        Some(IntegerParse::Exact(value)) => value,
        _ => default,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_uri_key(name: sqlite3_filename, index: c_int) -> *const c_char {
    usize::try_from(index)
        .ok()
        .and_then(|index| unsafe { parameters(name) }.nth(index))
        .map_or(ptr::null(), |(name, _)| name)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_filename_database(name: sqlite3_filename) -> sqlite3_filename {
    unsafe { database_start(name) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_filename_journal(name: sqlite3_filename) -> sqlite3_filename {
    let db = unsafe { database_start(name) };
    if db.is_null() {
        return db;
    }
    let end = unsafe { parameters(db) }.last().map_or_else(
        || unsafe { after_field(db) },
        |(_, value)| unsafe { after_field(value) },
    );
    unsafe { end.add(1) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_filename_wal(name: sqlite3_filename) -> sqlite3_filename {
    let journal = unsafe { sqlite3_filename_journal(name) };
    if journal.is_null() {
        journal
    } else {
        unsafe { after_field(journal) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{sqlite3_close, sqlite3_open_v2};
    use crate::sqlite3::{SQLITE_OK, SQLITE_OPEN_CREATE, SQLITE_OPEN_READWRITE, SQLITE_OPEN_URI};
    use crate::sqlite3ext::SQLITE3_APIS;
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;

    #[test]
    fn created_filename_carries_uri_parameters_through_its_interior_names() {
        let mut params = [c"mode".as_ptr(), c"ro".as_ptr(), c"empty".as_ptr(), c"".as_ptr()];
        unsafe {
            let file = SQLITE3_APIS.create_filename.unwrap()(
                c"db".as_ptr(), c"journal".as_ptr(), c"wal".as_ptr(), 2, params.as_mut_ptr(),
            );
            assert_eq!(c_bytes(file), Some(b"db".as_slice()));
            let journal = sqlite3_filename_journal(file);
            let wal = sqlite3_filename_wal(file);
            assert_eq!(c_bytes(journal), Some(b"journal".as_slice()));
            assert_eq!(c_bytes(wal), Some(b"wal".as_slice()));
            assert_eq!(sqlite3_filename_database(wal), file);
            assert_eq!(c_bytes(sqlite3_uri_parameter(journal, c"mode".as_ptr())), Some(b"ro".as_slice()));
            assert_eq!(c_bytes(sqlite3_uri_parameter(wal, c"empty".as_ptr())), Some(b"".as_slice()));
            SQLITE3_APIS.free_filename.unwrap()(file);
            SQLITE3_APIS.free_filename.unwrap()(ptr::null());
        }
    }

    #[test]
    fn db_filename_preserves_pager_names_and_uri_parameters() {
        let path = std::env::temp_dir().join(format!("capi-filename-{}.db", std::process::id()));
        let mut uri = b"file:".to_vec();
        uri.extend_from_slice(path.as_os_str().as_bytes());
        uri.extend_from_slice(b"?one=&two=value");
        let uri = CString::new(uri).unwrap();
        let lookup = SQLITE3_APIS.db_filename.unwrap();
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(
                sqlite3_open_v2(
                    uri.as_ptr(),
                    &mut db,
                    SQLITE_OPEN_CREATE | SQLITE_OPEN_READWRITE | SQLITE_OPEN_URI,
                    ptr::null(),
                ),
                SQLITE_OK
            );
            let file = lookup(db, ptr::null());
            assert_eq!(lookup(db, c"MAIN".as_ptr()), file);
            assert!(lookup(db, c"missing".as_ptr()).is_null());
            assert!(c_bytes(file)
                .unwrap()
                .ends_with(path.file_name().unwrap().as_bytes()));
            let wal = sqlite3_filename_wal(file);
            assert!(c_bytes(wal).unwrap().ends_with(b".db-wal"));
            assert_eq!(sqlite3_filename_database(wal), file);
            assert_eq!(c_bytes(sqlite3_uri_key(wal, 0)), Some(b"one".as_slice()));
            assert_eq!(
                c_bytes(sqlite3_uri_parameter(wal, c"one".as_ptr())),
                Some(b"".as_slice())
            );
            assert_eq!(
                c_bytes(sqlite3_uri_parameter(wal, c"two".as_ptr())),
                Some(b"value".as_slice())
            );
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
        std::fs::remove_file(path).unwrap();
    }
}
