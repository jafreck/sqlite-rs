use super::*;

struct Capture<'db>(*mut sqlite3_session, &'db Db);

impl Drop for Capture<'_> {
    fn drop(&mut self) {
        unsafe { sqlite3session_delete(self.0) };
    }
}

#[derive(Default)]
struct ApplyContext {
    decision: i32,
    count: usize,
    kind: i32,
    current: Option<i64>,
}

unsafe extern "C" fn on_conflict(
    arg: *mut c_void,
    kind: i32,
    iter: *mut sqlite3_changeset_iter,
) -> i32 {
    let context = unsafe { &mut *arg.cast::<ApplyContext>() };
    context.count += 1;
    context.kind = kind;
    if kind == SQLITE_CHANGESET_DATA {
        let mut value = ptr::null_mut();
        if unsafe { sqlite3changeset_conflict(iter, 1, &mut value) } == SQLITE_OK
            && !value.is_null()
            && unsafe { sqlite3_value_type(value) } == SQLITE_INTEGER
        {
            context.current = Some(unsafe { sqlite3_value_int64(value) });
        }
    }
    context.decision
}

fn apply(db: &Db, size: i32, changeset: &SqliteBuffer, context: &mut ApplyContext) -> i32 {
    unsafe {
        sqlite3changeset_apply(
            db.0,
            size,
            changeset.0,
            None,
            Some(on_conflict),
            ptr::from_mut(context).cast(),
        )
    }
}

#[test]
fn live_changeset_abort_is_atomic_then_clean_replay_and_inversion_restore_the_baseline() {
    let source = Db::memory();
    let replica = Db::memory();
    let schema = c"CREATE TABLE item(id INTEGER PRIMARY KEY, stock INTEGER);
                   CREATE TABLE quota(id INTEGER PRIMARY KEY, units INTEGER);
                   CREATE TABLE local(note TEXT);
                   INSERT INTO item VALUES(1,10);
                   INSERT INTO quota VALUES(1,20);";
    source.exec(schema);
    replica.exec(schema);
    let mut capture = Capture(ptr::null_mut(), &source);
    capture.1.expect_code(
        unsafe { sqlite3session_create(source.0, c"main".as_ptr(), &mut capture.0) },
        SQLITE_OK,
    );
    assert!(!capture.0.is_null());
    // The attachment order puts the item insert before the quota conflict.
    for table in [c"item", c"quota"] {
        source.expect_code(
            unsafe { sqlite3session_attach(capture.0, table.as_ptr()) },
            SQLITE_OK,
        );
    }
    source.exec(
        c"BEGIN;
                  INSERT INTO item VALUES(2,30);
                  SAVEPOINT edit;
                  INSERT INTO item VALUES(3,40);
                  ROLLBACK TO edit;
                  RELEASE edit;
                  UPDATE quota SET units=21;
                  INSERT INTO local VALUES('source only');
                  COMMIT;",
    );
    let mut size = 0;
    let mut changeset = SqliteBuffer(ptr::null_mut());
    source.expect_code(
        unsafe { sqlite3session_changeset(capture.0, &mut size, &mut changeset.0) },
        SQLITE_OK,
    );
    assert!(size > 0 && !changeset.0.is_null());
    drop(capture);

    replica.exec(c"BEGIN; INSERT INTO local VALUES('replica only'); UPDATE quota SET units=99;");
    let mut conflict = ApplyContext {
        decision: SQLITE_CHANGESET_ABORT,
        ..Default::default()
    };
    replica.expect_code(
        apply(&replica, size, &changeset, &mut conflict),
        SQLITE_ABORT,
    );
    assert_eq!(
        (conflict.count, conflict.kind, conflict.current),
        (1, SQLITE_CHANGESET_DATA, Some(99))
    );
    assert_eq!(unsafe { sqlite3_get_autocommit(replica.0) }, 0);
    assert_eq!(replica.ints(c"SELECT stock FROM item ORDER BY id"), [10]);
    assert_eq!(replica.ints(c"SELECT units FROM quota"), [99]);
    assert_eq!(replica.text(c"SELECT note FROM local"), b"replica only");
    replica.exec(c"UPDATE quota SET units=20; COMMIT;");

    conflict.count = 0;
    replica.expect_code(apply(&replica, size, &changeset, &mut conflict), SQLITE_OK);
    assert_eq!(conflict.count, 0);
    assert_eq!(replica.ints(c"SELECT id FROM item ORDER BY id"), [1, 2]);
    assert_eq!(
        replica.ints(c"SELECT stock FROM item ORDER BY id"),
        [10, 30]
    );
    assert_eq!(replica.ints(c"SELECT units FROM quota"), [21]);
    assert_eq!(replica.text(c"SELECT note FROM local"), b"replica only");

    let mut inverse_size = 0;
    let mut inverse = SqliteBuffer(ptr::null_mut());
    replica.expect_code(
        unsafe { sqlite3changeset_invert(size, changeset.0, &mut inverse_size, &mut inverse.0) },
        SQLITE_OK,
    );
    assert!(inverse_size > 0 && !inverse.0.is_null());
    replica.expect_code(
        apply(&replica, inverse_size, &inverse, &mut conflict),
        SQLITE_OK,
    );
    assert_eq!(conflict.count, 0);
    assert_eq!(replica.ints(c"SELECT id FROM item ORDER BY id"), [1]);
    assert_eq!(replica.ints(c"SELECT stock FROM item"), [10]);
    assert_eq!(replica.ints(c"SELECT units FROM quota"), [20]);
    assert_eq!(replica.text(c"SELECT note FROM local"), b"replica only");
}
