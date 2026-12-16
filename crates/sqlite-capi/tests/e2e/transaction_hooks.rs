use super::*;
use std::cell::{Cell, RefCell};
use std::ffi::{c_char, c_int};

#[derive(Debug, PartialEq, Eq)]
enum Event {
    Preupdate {
        database: Vec<u8>,
        table: Vec<u8>,
        depth: c_int,
        columns: c_int,
        op: c_int,
        rowid: i64,
        old: Option<Result<i64, c_int>>,
        new: Result<i64, c_int>,
    },
    Commit,
    Rollback,
}

#[derive(Default)]
struct Hooks {
    events: RefCell<Vec<Event>>,
    veto: Cell<bool>,
}

unsafe extern "C" fn preupdate(
    context: *mut c_void,
    db: *mut sqlite3,
    op: c_int,
    database: *const c_char,
    table: *const c_char,
    _old_rowid: i64,
    rowid: i64,
) {
    let hooks = unsafe { &*context.cast::<Hooks>() };
    let name = |value: *const c_char| {
        if value.is_null() {
            Vec::new()
        } else {
            unsafe { CStr::from_ptr(value) }.to_bytes().to_vec()
        }
    };
    let value = |old| {
        let mut raw = ptr::null_mut();
        let rc = unsafe {
            if old {
                sqlite3_preupdate_old(db, 1, &mut raw)
            } else {
                sqlite3_preupdate_new(db, 1, &mut raw)
            }
        };
        match rc {
            SQLITE_OK if !raw.is_null() && unsafe { sqlite3_value_type(raw) } == SQLITE_INTEGER => {
                Ok(unsafe { sqlite3_value_int64(raw) })
            }
            SQLITE_OK => Err(SQLITE_MISMATCH),
            error => Err(error),
        }
    };
    hooks.events.borrow_mut().push(Event::Preupdate {
        database: name(database),
        table: name(table),
        depth: unsafe { sqlite3_preupdate_depth(db) },
        columns: sqlite3_preupdate_count(db),
        op,
        rowid,
        old: (op == SQLITE_UPDATE).then(|| value(true)),
        new: value(false),
    });
}

unsafe extern "C" fn commit(context: *mut c_void) -> c_int {
    let hooks = unsafe { &*context.cast::<Hooks>() };
    hooks.events.borrow_mut().push(Event::Commit);
    c_int::from(hooks.veto.get())
}

unsafe extern "C" fn rollback(context: *mut c_void) {
    let hooks = unsafe { &*context.cast::<Hooks>() };
    hooks.events.borrow_mut().push(Event::Rollback);
}

fn expected_preupdates(amount: i64) -> [Event; 2] {
    [
        Event::Preupdate {
            database: b"main".to_vec(),
            table: b"account".to_vec(),
            depth: 0,
            columns: 2,
            op: SQLITE_UPDATE,
            rowid: 1,
            old: Some(Ok(10)),
            new: Ok(amount),
        },
        Event::Preupdate {
            database: b"main".to_vec(),
            table: b"audit".to_vec(),
            depth: 1,
            columns: 2,
            op: SQLITE_INSERT,
            rowid: 1,
            old: None,
            new: Ok(amount),
        },
    ]
}

#[test]
fn commit_veto_rolls_back_trigger_writes_and_reports_hooks_in_order() {
    let hooks = Hooks::default();
    let db = Db::memory();
    db.exec(
        c"CREATE TABLE account(id INTEGER PRIMARY KEY, balance INTEGER);
          CREATE TABLE audit(id INTEGER PRIMARY KEY, balance INTEGER);
          INSERT INTO account VALUES(1,10);
          CREATE TRIGGER record_balance AFTER UPDATE ON account
          BEGIN INSERT INTO audit VALUES(new.id,new.balance); END;",
    );
    let context = ptr::from_ref(&hooks).cast_mut().cast();
    unsafe {
        sqlite3_preupdate_hook(db.0, Some(preupdate), context);
        sqlite3_commit_hook(db.0, Some(commit), context);
        sqlite3_rollback_hook(db.0, Some(rollback), context);
    }

    hooks.veto.set(true);
    db.exec(c"BEGIN; UPDATE account SET balance=20 WHERE id=1;");
    assert_eq!(db.ints(c"SELECT balance FROM audit"), [20]);
    let rc = db.exec_code(c"COMMIT");
    db.expect_code(rc, SQLITE_CONSTRAINT);
    assert_eq!(
        unsafe { sqlite3_extended_errcode(db.0) },
        SQLITE_CONSTRAINT_COMMITHOOK
    );
    assert_eq!(unsafe { sqlite3_get_autocommit(db.0) }, 1);
    assert_eq!(db.ints(c"SELECT balance FROM account"), [10]);
    assert!(db.ints(c"SELECT balance FROM audit").is_empty());
    let [account, audit] = expected_preupdates(20);
    assert_eq!(
        hooks.events.take(),
        [account, audit, Event::Commit, Event::Rollback]
    );

    hooks.veto.set(false);
    db.exec(c"UPDATE account SET balance=30 WHERE id=1;");
    assert_eq!(db.ints(c"SELECT balance FROM account"), [30]);
    assert_eq!(db.ints(c"SELECT balance FROM audit"), [30]);
    let [account, audit] = expected_preupdates(30);
    assert_eq!(hooks.events.take(), [account, audit, Event::Commit]);
    db.close();
}
