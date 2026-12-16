use super::*;
use std::ffi::CString;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::process::{self, Command};
use std::sync::atomic::{AtomicU64, Ordering};

// Unlike the test harness's normal status, this proves the selected child ran.
const CHILD_DONE: i32 = 83;

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("sqlite-capi-e2e-{}-{id}", process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("creating {path:?}: {error}"),
            }
        }
    }

    fn db_path(&self) -> PathBuf {
        self.0.join("data.db")
    }

    fn open(&self) -> Db {
        Db::open(&CString::new(self.db_path().as_os_str().as_bytes()).unwrap())
    }

    fn run_child(&self, test: &str, action: &str) {
        let output = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SQLITE_CAPI_E2E_DB", self.db_path())
            .env("SQLITE_CAPI_E2E_ACTION", action)
            .output()
            .unwrap();
        assert!(
            output.status.code() == Some(CHILD_DONE),
            "child {action}: {}\n{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if let Err(error) = fs::remove_dir_all(&self.0) {
            eprintln!("removing {:?}: {error}", self.0);
        }
    }
}

fn child_db() -> Option<(Db, String)> {
    let action = std::env::var_os("SQLITE_CAPI_E2E_ACTION")?;
    let filename = std::env::var_os("SQLITE_CAPI_E2E_DB").expect("child database path");
    Some((
        Db::open(&CString::new(filename.as_bytes()).unwrap()),
        action.into_string().expect("invalid child action"),
    ))
}

struct Blob<'db>(*mut sqlite3_blob, &'db Db);

impl Blob<'_> {
    fn close(mut self) {
        let rc = unsafe { sqlite3_blob_close(std::mem::replace(&mut self.0, ptr::null_mut())) };
        self.1.expect_code(rc, SQLITE_OK);
    }
}

impl Drop for Blob<'_> {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { sqlite3_blob_close(self.0) };
        }
    }
}

struct Backup(*mut sqlite3_backup);

impl Drop for Backup {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { sqlite3_backup_finish(self.0) };
        }
    }
}

#[test]
fn incremental_blob_survives_backup_and_readonly_image_round_trip() {
    let dir = TempDir::new();
    let source = dir.open();
    source.exec(
        c"PRAGMA page_size=1024;
                  CREATE TABLE asset(id INTEGER PRIMARY KEY, data BLOB);
                  INSERT INTO asset VALUES(1,zeroblob(3600)),(2,x'000102');",
    );
    let mut blob = Blob(ptr::null_mut(), &source);
    let marker: Vec<u8> = (0..1600).map(|i| (i % 251) as u8).collect();
    unsafe {
        source.expect_code(
            sqlite3_blob_open(
                source.0,
                c"main".as_ptr(),
                c"asset".as_ptr(),
                c"data".as_ptr(),
                1,
                1,
                &mut blob.0,
            ),
            SQLITE_OK,
        );
        assert!(!blob.0.is_null());
        assert_eq!(sqlite3_blob_bytes(blob.0), 3600);
        source.expect_code(
            sqlite3_blob_write(blob.0, marker.as_ptr().cast(), 1600, 800),
            SQLITE_OK,
        );
        source.expect_code(
            sqlite3_blob_write(blob.0, marker.as_ptr().cast(), 2, 3599),
            SQLITE_ERROR,
        );
        source.expect_code(sqlite3_blob_reopen(blob.0, 2), SQLITE_OK);
        assert_eq!(sqlite3_blob_bytes(blob.0), 3);
        let mut bytes = [0xffu8; 3];
        source.expect_code(
            sqlite3_blob_read(blob.0, bytes.as_mut_ptr().cast(), 3, 0),
            SQLITE_OK,
        );
        assert_eq!(bytes, [0, 1, 2]);
    }
    blob.close();

    let copy = Db::memory();
    copy.exec(c"PRAGMA page_size=1024; CREATE TABLE obsolete(id);");
    let mut backup = Backup(unsafe {
        sqlite3_backup_init(copy.0, c"main".as_ptr(), source.0, c"main".as_ptr())
    });
    assert!(!backup.0.is_null());
    copy.expect_code(unsafe { sqlite3_backup_step(backup.0, 1) }, SQLITE_OK);
    let pages = unsafe { sqlite3_backup_pagecount(backup.0) };
    assert!(pages >= 4);
    assert_eq!(unsafe { sqlite3_backup_remaining(backup.0) }, pages - 1);
    copy.expect_code(unsafe { sqlite3_backup_step(backup.0, -1) }, SQLITE_DONE);
    assert_eq!(unsafe { sqlite3_backup_remaining(backup.0) }, 0);
    copy.expect_code(
        unsafe { sqlite3_backup_finish(std::mem::replace(&mut backup.0, ptr::null_mut())) },
        SQLITE_OK,
    );
    assert_eq!(
        copy.text(c"SELECT name FROM sqlite_schema WHERE type='table'"),
        b"asset"
    );
    source.close();

    let mut size = -1;
    let image =
        SqliteBuffer(unsafe { sqlite3_serialize(copy.0, c"main".as_ptr(), &mut size, 0) }.cast());
    assert!(!image.0.is_null());
    assert_eq!(size, i64::from(pages) * 1024);
    let bytes = unsafe { std::slice::from_raw_parts(image.0.cast::<u8>(), size as usize) };
    assert_eq!(&bytes[..18], b"SQLite format 3\0\x04\0");

    let restored = Db::memory();
    restored.expect_code(
        unsafe {
            sqlite3_deserialize(
                restored.0,
                c"main".as_ptr(),
                image.0.cast(),
                size,
                size,
                SQLITE_DESERIALIZE_READONLY as u32,
            )
        },
        SQLITE_OK,
    );
    assert_eq!(
        restored.ints(c"SELECT length(data) FROM asset ORDER BY id"),
        [3600, 3]
    );
    let stmt = restored.prepare(c"SELECT data FROM asset WHERE id=1");
    assert!(stmt.next());
    assert_eq!(unsafe { sqlite3_column_type(stmt.raw, 0) }, SQLITE_BLOB);
    let data = unsafe { sqlite3_column_blob(stmt.raw, 0) };
    assert!(!data.is_null());
    assert_eq!(unsafe { sqlite3_column_bytes(stmt.raw, 0) }, 3600);
    let stored = unsafe { std::slice::from_raw_parts(data.cast::<u8>(), 3600) };
    let mut expected = vec![0; 3600];
    expected[800..2400].copy_from_slice(&marker);
    assert_eq!(stored, expected);
    assert!(!stmt.next());
    assert_eq!(
        restored.text(c"SELECT hex(data) FROM asset WHERE id=2"),
        b"000102"
    );
    restored.expect_code(restored.exec_code(c"DELETE FROM asset"), SQLITE_READONLY);
    assert_eq!(restored.ints(c"SELECT id FROM asset ORDER BY id"), [1, 2]);
}

#[test]
fn rollback_journal_reader_blocks_another_process_commit_until_release() {
    if let Some((db, action)) = child_db() {
        db.exec(c"BEGIN IMMEDIATE; INSERT INTO ledger VALUES(2);");
        if action == "blocked" {
            db.expect_code(db.exec_code(c"COMMIT"), SQLITE_BUSY);
            assert_eq!(
                unsafe { sqlite3_get_autocommit(db.0) },
                0,
                "COMMIT returning SQLITE_BUSY must leave the transaction active"
            );
            assert_eq!(db.ints(c"SELECT id FROM ledger ORDER BY id"), [1, 2]);
            db.exec(c"ROLLBACK");
        } else {
            assert_eq!(action, "commit");
            db.exec(c"COMMIT");
        }
        assert_eq!(unsafe { sqlite3_get_autocommit(db.0) }, 1);
        db.close();
        process::exit(CHILD_DONE);
    }

    let dir = TempDir::new();
    let reader = dir.open();
    assert_eq!(reader.text(c"PRAGMA journal_mode=delete"), b"delete");
    reader
        .exec(c"CREATE TABLE ledger(id INTEGER PRIMARY KEY); INSERT INTO ledger VALUES(1); BEGIN;");
    assert_eq!(reader.ints(c"SELECT id FROM ledger"), [1]);

    let test =
        "storage_workflow::rollback_journal_reader_blocks_another_process_commit_until_release";
    dir.run_child(test, "blocked");
    assert_eq!(reader.ints(c"SELECT id FROM ledger"), [1]);
    reader.exec(c"COMMIT");
    dir.run_child(test, "commit");
    assert_eq!(reader.ints(c"SELECT id FROM ledger ORDER BY id"), [1, 2]);
}

#[test]
fn wal_preserves_a_read_snapshot_and_rejects_upgrading_it_after_another_process_commits() {
    if let Some((db, action)) = child_db() {
        assert_eq!(action, "commit");
        db.exec(c"INSERT INTO ledger VALUES(2);");
        assert_eq!(db.ints(c"SELECT id FROM ledger ORDER BY id"), [1, 2]);
        db.close();
        process::exit(CHILD_DONE);
    }

    let dir = TempDir::new();
    let reader = dir.open();
    assert_eq!(reader.text(c"PRAGMA journal_mode=wal"), b"wal");
    reader
        .exec(c"CREATE TABLE ledger(id INTEGER PRIMARY KEY); INSERT INTO ledger VALUES(1); BEGIN;");
    assert_eq!(reader.ints(c"SELECT id FROM ledger"), [1]);

    dir.run_child(
        "storage_workflow::wal_preserves_a_read_snapshot_and_rejects_upgrading_it_after_another_process_commits",
        "commit",
    );
    assert_eq!(reader.ints(c"SELECT id FROM ledger"), [1]);
    reader.expect_code(
        reader.exec_code(c"INSERT INTO ledger VALUES(3)"),
        SQLITE_BUSY,
    );
    assert_eq!(
        unsafe { sqlite3_extended_errcode(reader.0) },
        SQLITE_BUSY_SNAPSHOT
    );
    reader.exec(c"ROLLBACK");
    assert_eq!(reader.ints(c"SELECT id FROM ledger ORDER BY id"), [1, 2]);
}

#[test]
fn wal_recovers_committed_frames_after_process_exits_without_closing() {
    if let Some((db, action)) = child_db() {
        assert_eq!(action, "exit");
        assert_eq!(db.text(c"PRAGMA journal_mode=wal"), b"wal");
        db.exec(
            c"PRAGMA wal_autocheckpoint=0;
                  CREATE TABLE ledger(id INTEGER PRIMARY KEY, amount INTEGER);
                  INSERT INTO ledger VALUES(1,40);
                  BEGIN IMMEDIATE;
                  INSERT INTO ledger VALUES(2,2);
                  COMMIT;
                  BEGIN IMMEDIATE;
                  INSERT INTO ledger VALUES(3,9000);",
        );
        process::exit(CHILD_DONE);
    }

    let dir = TempDir::new();
    dir.run_child(
        "storage_workflow::wal_recovers_committed_frames_after_process_exits_without_closing",
        "exit",
    );
    let wal = dir.db_path().with_extension("db-wal");
    assert!(fs::metadata(&wal).unwrap().len() > 32);
    let db = dir.open();
    assert_eq!(db.ints(c"SELECT id FROM ledger ORDER BY id"), [1, 2]);
    assert_eq!(db.ints(c"SELECT sum(amount) FROM ledger"), [42]);
    let status = db.prepare(c"PRAGMA wal_checkpoint(TRUNCATE)");
    assert!(status.next());
    assert_eq!([status.int(0), status.int(1), status.int(2)], [0, 0, 0]);
    assert!(!status.next());
    assert_eq!(fs::metadata(wal).unwrap().len(), 0);
    drop(status);
    db.close();
    assert_eq!(dir.open().ints(c"SELECT sum(amount) FROM ledger"), [42]);
}

#[test]
fn hot_rollback_journal_restores_spilled_pages_after_process_exit() {
    if let Some((db, action)) = child_db() {
        assert_eq!(action, "spill");
        db.exec(
            c"PRAGMA synchronous=FULL;
              PRAGMA cache_size=5;
              PRAGMA cache_spill=ON;
              BEGIN IMMEDIATE;
              UPDATE ledger SET amount=amount+10000;",
        );
        assert_eq!(db.ints(c"SELECT sum(amount) FROM ledger"), [964656]);
        process::exit(CHILD_DONE);
    }

    let dir = TempDir::new();
    let db = dir.open();
    assert_eq!(db.text(c"PRAGMA journal_mode=delete"), b"delete");
    db.exec(
        c"PRAGMA page_size=1024;
          CREATE TABLE ledger(id INTEGER PRIMARY KEY, amount INTEGER, padding BLOB);
          WITH RECURSIVE seq(n) AS (VALUES(1) UNION ALL SELECT n+1 FROM seq WHERE n<96)
          INSERT INTO ledger SELECT n,n,zeroblob(800) FROM seq;",
    );
    db.close();

    let path = dir.db_path();
    let journal = path.with_extension("db-journal");
    let committed = fs::read(&path).unwrap();
    dir.run_child(
        "storage_workflow::hot_rollback_journal_restores_spilled_pages_after_process_exit",
        "spill",
    );
    assert!(fs::read(&path).unwrap() != committed, "no pages spilled");
    assert!(
        fs::read(&journal)
            .unwrap()
            .starts_with(b"\xd9\xd5\x05\xf9\x20\xa1\x63\xd7"),
        "missing hot rollback journal header"
    );

    let db = dir.open();
    assert_eq!(
        db.ints(c"SELECT amount FROM ledger ORDER BY id"),
        (1..=96).collect::<Vec<_>>()
    );
    assert_eq!(db.text(c"PRAGMA integrity_check"), b"ok");
    assert!(!journal.try_exists().unwrap());
    db.exec(c"UPDATE ledger SET amount=42 WHERE id=1;");
    db.close();
    let reopened = dir.open();
    assert_eq!(reopened.ints(c"SELECT amount FROM ledger WHERE id=1"), [42]);
    reopened.close();
}

#[test]
fn invalid_database_header_is_reported_without_rewriting_the_file() {
    let dir = TempDir::new();
    let db = dir.open();
    db.exec(c"CREATE TABLE evidence(id INTEGER PRIMARY KEY); INSERT INTO evidence VALUES(42);");
    db.close();

    let path = dir.db_path();
    let mut image = fs::read(&path).unwrap();
    assert_eq!(&image[..16], b"SQLite format 3\0");
    image[0] = b'X';
    fs::write(&path, &image).unwrap();

    let db = dir.open();
    let rc = db.exec_code(c"SELECT id FROM evidence;");
    db.expect_code(rc, SQLITE_NOTADB);
    assert_eq!(unsafe { sqlite3_extended_errcode(db.0) }, SQLITE_NOTADB);
    db.close();
    assert_eq!(fs::read(path).unwrap(), image);
}
