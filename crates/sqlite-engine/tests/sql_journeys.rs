//! SQL workflows through the native connection and statement API.

#![forbid(unsafe_code)]
#![deny(dead_code)]

use core::sqliteint::{ResultCode, StepOutcome};
use engine::ConnectionRuntime;
use vm::vdbeapi::ValueType;

fn memory() -> ConnectionRuntime {
    let opened = ConnectionRuntime::open(Some(b":memory:"));
    assert_eq!(opened.code, ResultCode::OK);
    opened.connection.unwrap()
}

#[test]
fn prepared_analytics_expand_stored_jsonb_and_reset_across_partitions() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE report(tenant INTEGER PRIMARY KEY, payload BLOB);
              INSERT INTO report VALUES(1,jsonb('[10,null,5]')),(2,jsonb('[8,2]'));",
        ),
        None,
    )
    .unwrap();
    let sql = b"SELECT report.tenant, item.key, item.atom,
                       count(item.atom) OVER running, sum(item.atom) OVER running
                FROM report, json_each(report.payload) AS item
                WHERE report.tenant >= ?1
                WINDOW running AS (PARTITION BY report.tenant ORDER BY item.key
                                   ROWS UNBOUNDED PRECEDING)
                ORDER BY report.tenant, item.key; /* next statement */ SELECT 1;";
    let prepared = db.prepare_v2(Some(sql), sql.len() as i32).unwrap();
    assert_eq!(&sql[prepared.tail..], b" /* next statement */ SELECT 1;");
    let id = prepared.statement.unwrap();
    assert_eq!(db.statement(id).unwrap().column_count(), 5);

    for (first_tenant, expected) in [
        (
            1,
            &[
                (1, 0, Some(10), 1, 10),
                (1, 1, None, 1, 10),
                (1, 2, Some(5), 2, 15),
                (2, 0, Some(8), 1, 8),
                (2, 1, Some(2), 2, 10),
            ][..],
        ),
        (2, &[(2, 0, Some(8), 1, 8), (2, 1, Some(2), 2, 10)][..]),
        (3, &[][..]),
    ] {
        db.with_statement(id, |stmt, host| stmt.bind_int(host, 1, first_tenant))
            .unwrap();
        let mut rows = Vec::new();
        while db.step(id).unwrap() == StepOutcome::Row {
            rows.push(
                db.with_statement(id, |stmt, host| {
                    let atom = match stmt.column_type(host, 2)? {
                        ValueType::Null => None,
                        ValueType::Integer => Some(stmt.column_int64(host, 2)?),
                        other => panic!("unexpected JSON atom type {other:?}"),
                    };
                    Ok((
                        stmt.column_int64(host, 0)?,
                        stmt.column_int64(host, 1)?,
                        atom,
                        stmt.column_int64(host, 3)?,
                        stmt.column_int64(host, 4)?,
                    ))
                })
                .unwrap(),
            );
        }
        assert_eq!(rows, expected, "first tenant {first_tenant}");
        db.reset(id).unwrap();
    }

    db.finalize(id).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn failed_deferred_constraint_keeps_outer_savepoint_available_for_repair() {
    let mut db = memory();
    db.exec(
        Some(
            b"PRAGMA foreign_keys=ON;
              CREATE TABLE parent(id INTEGER PRIMARY KEY);
              CREATE TABLE child(id INTEGER PRIMARY KEY,
                  parent_id INTEGER REFERENCES parent(id) DEFERRABLE INITIALLY DEFERRED);
              SAVEPOINT batch;
              SAVEPOINT item;
              INSERT INTO child VALUES(41,7);
              INSERT INTO child VALUES(42,8);
              RELEASE item;",
        ),
        None,
    )
    .unwrap();

    let release = b"RELEASE batch";
    let error = db.exec(Some(release), None).unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
    db.exec(
        Some(b"INSERT INTO parent VALUES(7); DELETE FROM child WHERE id=42;"),
        None,
    )
    .unwrap();
    db.exec(Some(release), None).unwrap();

    let mut rows = Vec::new();
    db.exec(
        Some(
            b"SELECT child.id, parent.id FROM child LEFT JOIN parent ON parent.id=child.parent_id",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [vec![Some(b"41".to_vec()), Some(b"7".to_vec())]]);
    let error = db.exec(Some(release), None).unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(error.message_bytes(), b"no such savepoint: batch");
    assert_eq!(db.close(), ResultCode::OK);
}
