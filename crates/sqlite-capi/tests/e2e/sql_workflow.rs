use super::*;

#[test]
fn prepared_query_keeps_its_binding_and_refreshes_columns_after_schema_change() {
    let db = Db::memory();
    db.exec(
        c"CREATE TABLE product(id INTEGER PRIMARY KEY, label TEXT COLLATE NOCASE);
              CREATE INDEX by_label ON product(label);
              INSERT INTO product VALUES (1,'alpha'),(2,'BETA'),(3,'beta');",
    );

    let (stmt, tail) = db.prepare_with_tail(
        c"SELECT * FROM product WHERE label = :label ORDER BY id; /* tail */ SELECT 19;",
    );
    assert_eq!(tail, c" /* tail */ SELECT 19;");
    unsafe {
        assert_eq!(sqlite3_bind_parameter_count(stmt.raw), 1);
        assert_eq!(
            sqlite3_bind_parameter_index(stmt.raw, c":label".as_ptr()),
            1
        );
        // A string literal lives long enough for SQLITE_STATIC, including reprepare.
        db.expect_code(
            sqlite3_bind_text(stmt.raw, 1, c"BeTa".as_ptr(), -1, SQLITE_STATIC),
            SQLITE_OK,
        );
        assert_eq!(sqlite3_column_count(stmt.raw), 2);
    }
    for (id, label) in [(2, b"BETA"), (3, b"beta")] {
        assert!(stmt.next());
        assert_eq!(stmt.int(0), id);
        assert_eq!(stmt.text(1), label);
    }
    assert!(!stmt.next());
    db.expect_code(unsafe { sqlite3_reset(stmt.raw) }, SQLITE_OK);

    db.exec(
        c"ALTER TABLE product ADD COLUMN stock INTEGER NOT NULL DEFAULT 7;
              UPDATE product SET stock=11 WHERE id=3;",
    );
    for (id, label, stock) in [(2, b"BETA", 7), (3, b"beta", 11)] {
        assert!(stmt.next());
        unsafe {
            assert_eq!(sqlite3_column_count(stmt.raw), 3);
            let name = sqlite3_column_name(stmt.raw, 2);
            let decltype = sqlite3_column_decltype(stmt.raw, 2);
            assert!(!name.is_null() && !decltype.is_null());
            assert_eq!(CStr::from_ptr(name), c"stock");
            assert_eq!(CStr::from_ptr(decltype), c"INTEGER");
        }
        assert_eq!(
            (stmt.int(0), stmt.text(1), stmt.int(2)),
            (id, label.to_vec(), stock)
        );
    }
    assert!(!stmt.next());
    assert_eq!(db.ints(tail), [19]);
}

#[test]
fn constraint_aborts_the_whole_statement_without_ending_the_outer_transaction() {
    let db = Db::memory();
    db.exec(
        c"PRAGMA foreign_keys=ON;
              CREATE TABLE account(id INTEGER PRIMARY KEY);
              CREATE TABLE entry(id INTEGER PRIMARY KEY, owner REFERENCES account(id), label TEXT);
              CREATE TABLE audit(entry_id INTEGER);
              CREATE TRIGGER record_entry AFTER INSERT ON entry BEGIN
                  INSERT INTO audit VALUES(new.id);
              END;
              INSERT INTO account VALUES(1);
              BEGIN;
              INSERT INTO entry VALUES(1,1,'retained');
              SAVEPOINT edit;",
    );

    let sql = c"INSERT INTO entry VALUES(2,1,'undo this too'),(3,999,'no owner');";
    db.expect_code(db.exec_code(sql), SQLITE_CONSTRAINT);
    assert_eq!(
        unsafe { sqlite3_extended_errcode(db.0) },
        SQLITE_CONSTRAINT_FOREIGNKEY
    );
    assert_eq!(unsafe { sqlite3_get_autocommit(db.0) }, 0);
    assert_eq!(db.ints(c"SELECT id FROM entry ORDER BY id"), [1]);
    assert_eq!(
        db.ints(c"SELECT entry_id FROM audit ORDER BY entry_id"),
        [1]
    );

    db.exec(
        c"INSERT INTO entry VALUES(4,1,'rolled back');
              ROLLBACK TO edit;
              INSERT INTO entry VALUES(5,1,'committed');
              RELEASE edit;
              COMMIT;",
    );
    assert_eq!(unsafe { sqlite3_get_autocommit(db.0) }, 1);
    assert_eq!(db.ints(c"SELECT id FROM entry ORDER BY id"), [1, 5]);
    assert_eq!(
        db.ints(c"SELECT entry_id FROM audit ORDER BY entry_id"),
        [1, 5]
    );
}
