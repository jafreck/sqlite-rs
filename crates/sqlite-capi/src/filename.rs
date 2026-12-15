//! Connection-owned C filenames, including the pager's URI parameters.

use super::Handle;
use crate::library::{c_bytes, log, misuse};
use crate::sqlite3::{sqlite3, sqlite3_filename};
use core::sqliteint::{DbResult, ResultCode};
use engine::main::part_02::{self, CreatedFilename, Filename};
use std::ffi::{c_char, c_int};
use std::ptr;
use std::sync::{Arc, Weak};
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
        Ok(file.packed_bytes()[CreatedFilename::DATABASE_OFFSET..]
            .as_ptr()
            .cast())
    }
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
    let mut state = handle.lock();
    let result =
        part_02::sqlite3_db_filename(state.runtime.connection(), unsafe { c_bytes(schema) })
            .and_then(|names| {
                names.map_or(Ok(ptr::null()), |names| {
                    handle
                        .filenames
                        .lock()
                        .expect("C pager filenames")
                        .get(&names)
                })
            });
    result.unwrap_or_else(|error| {
        if error.code == ResultCode::NOMEM {
            state.runtime.connection_mut().memory().memory().oom_fault();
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

unsafe fn parameters(
    name: sqlite3_filename,
) -> impl Iterator<Item = (*const c_char, *const c_char)> {
    let db = unsafe { database_start(name) };
    let mut key = if db.is_null() || unsafe { *db } == 0 {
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
    if db.is_null() || unsafe { *db } == 0 {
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
    if journal.is_null() || unsafe { *journal } == 0 {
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
