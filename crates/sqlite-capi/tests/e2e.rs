//! Whole-system tests against the migrated library's public SQLite ABI.

#![deny(dead_code)]

use sqlite3_capi::sqlite3::*;
use std::ffi::{c_void, CStr};
use std::ptr;

#[path = "e2e/replication.rs"]
mod replication;
#[path = "e2e/sql_workflow.rs"]
mod sql_workflow;
#[path = "e2e/storage_workflow.rs"]
mod storage_workflow;
#[path = "e2e/transaction_hooks.rs"]
mod transaction_hooks;
#[path = "e2e/virtual_indexes.rs"]
mod virtual_indexes;

struct Db(*mut sqlite3);

impl Db {
    fn open(filename: &CStr) -> Self {
        let mut raw = ptr::null_mut();
        let rc = unsafe { sqlite3_open(filename.as_ptr(), &mut raw) };
        let db = Self(raw);
        db.expect_code(rc, SQLITE_OK);
        assert!(!db.0.is_null());
        db
    }

    fn memory() -> Self {
        Self::open(c":memory:")
    }

    #[track_caller]
    fn expect_code(&self, actual: i32, expected: i32) {
        if actual != expected {
            let message = unsafe { CStr::from_ptr(sqlite3_errmsg(self.0)) };
            assert_eq!(actual, expected, "{message:?}");
        }
    }

    fn exec_code(&self, sql: &CStr) -> i32 {
        unsafe { sqlite3_exec(self.0, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut()) }
    }

    #[track_caller]
    fn exec(&self, sql: &CStr) {
        let rc = self.exec_code(sql);
        if rc != SQLITE_OK {
            let message = unsafe { CStr::from_ptr(sqlite3_errmsg(self.0)) };
            panic!("{sql:?}: SQLite returned {rc}: {message:?}");
        }
    }

    fn prepare(&self, sql: &CStr) -> Stmt<'_> {
        self.prepare_with_tail(sql).0
    }

    fn prepare_with_tail<'sql>(&self, sql: &'sql CStr) -> (Stmt<'_>, &'sql CStr) {
        let (mut raw, mut tail) = (ptr::null_mut(), ptr::null());
        let rc = unsafe { sqlite3_prepare_v2(self.0, sql.as_ptr(), -1, &mut raw, &mut tail) };
        self.expect_code(rc, SQLITE_OK);
        assert!(!raw.is_null());
        let stmt = Stmt { raw, db: self };
        let offset = tail.addr().checked_sub(sql.as_ptr().addr()).unwrap();
        let remaining = CStr::from_bytes_with_nul(&sql.to_bytes_with_nul()[offset..]).unwrap();
        (stmt, remaining)
    }

    fn ints(&self, sql: &CStr) -> Vec<i64> {
        let stmt = self.prepare(sql);
        let mut values = Vec::new();
        while stmt.next() {
            values.push(stmt.int(0));
        }
        values
    }

    fn text(&self, sql: &CStr) -> Vec<u8> {
        let stmt = self.prepare(sql);
        assert!(stmt.next(), "{sql:?} returned no row");
        let text = stmt.text(0);
        assert!(!stmt.next(), "{sql:?} returned more than one row");
        text
    }

    fn close(mut self) {
        self.expect_code(unsafe { sqlite3_close(self.0) }, SQLITE_OK);
        self.0 = ptr::null_mut();
    }
}

impl Drop for Db {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { sqlite3_close_v2(self.0) };
        }
    }
}

struct Stmt<'db> {
    raw: *mut sqlite3_stmt,
    db: &'db Db,
}

impl Stmt<'_> {
    #[track_caller]
    fn next(&self) -> bool {
        let rc = unsafe { sqlite3_step(self.raw) };
        match rc {
            SQLITE_ROW => true,
            SQLITE_DONE => false,
            _ => {
                self.db.expect_code(rc, SQLITE_ROW);
                unreachable!()
            }
        }
    }

    fn int(&self, column: i32) -> i64 {
        assert_eq!(
            unsafe { sqlite3_column_type(self.raw, column) },
            SQLITE_INTEGER
        );
        unsafe { sqlite3_column_int64(self.raw, column) }
    }

    fn text(&self, column: i32) -> Vec<u8> {
        assert_eq!(
            unsafe { sqlite3_column_type(self.raw, column) },
            SQLITE_TEXT
        );
        let data = unsafe { sqlite3_column_text(self.raw, column) };
        let size = usize::try_from(unsafe { sqlite3_column_bytes(self.raw, column) }).unwrap();
        assert!(!data.is_null());
        unsafe { std::slice::from_raw_parts(data, size) }.to_vec()
    }
}

impl Drop for Stmt<'_> {
    fn drop(&mut self) {
        unsafe { sqlite3_finalize(self.raw) };
    }
}

struct SqliteBuffer(*mut c_void);

impl Drop for SqliteBuffer {
    fn drop(&mut self) {
        unsafe { sqlite3_free(self.0) };
    }
}
