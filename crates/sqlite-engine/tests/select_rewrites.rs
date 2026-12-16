use core::sqliteint::ResultCode;
use engine::ConnectionRuntime;

fn memory() -> ConnectionRuntime {
    let opened = ConnectionRuntime::open(Some(b":memory:"));
    assert_eq!(opened.code, ResultCode::OK);
    opened.connection.unwrap()
}

fn integer_rows(db: &mut ConnectionRuntime, sql: &[u8]) -> Vec<i64> {
    let mut rows = Vec::new();
    db.exec(
        Some(sql),
        Some(&mut |_, _, row| {
            let value = row.unwrap()[0].as_deref().unwrap();
            rows.push(std::str::from_utf8(value).unwrap().parse().unwrap());
            false
        }),
    )
    .unwrap();
    rows
}

#[test]
fn flattened_order_by_is_ignored_by_exists_discard_and_recursive_destinations() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE unsorted(x, y);
              INSERT INTO unsorted VALUES (2,20), (1,10);
              CREATE TABLE fire(x);
              CREATE TRIGGER tr AFTER INSERT ON fire
              BEGIN SELECT x FROM (SELECT x FROM unsorted ORDER BY y); END;",
        ),
        None,
    )
    .unwrap();
    assert_eq!(
        integer_rows(
            &mut db,
            b"SELECT EXISTS(SELECT x FROM (SELECT x FROM unsorted ORDER BY y))"
        ),
        [1]
    );
    assert_eq!(
        integer_rows(
            &mut db,
            b"SELECT EXISTS(SELECT x FROM (SELECT x FROM unsorted ORDER BY y) WHERE x=99)"
        ),
        [0]
    );
    db.exec(Some(b"INSERT INTO fire VALUES (1)"), None).unwrap();
    assert_eq!(integer_rows(&mut db, b"SELECT x FROM fire"), [1]);

    for union in ["UNION ALL", "UNION"] {
        for (order, expected) in [("", [2, 1, 4, 3]), ("ORDER BY 1", [1, 2, 3, 4])] {
            let sql = format!(
                "WITH RECURSIVE q(n) AS (
                     SELECT x FROM (SELECT x FROM unsorted ORDER BY y)
                     {union} SELECT n+2 FROM q WHERE n<3 {order}
                 ) SELECT n FROM q"
            );
            assert_eq!(integer_rows(&mut db, sql.as_bytes()), expected, "{sql}");
        }
    }
}

#[test]
fn lifted_exists_auto_index_covers_virtual_generated_column_inputs() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE outer_keys(x INTEGER);
              INSERT INTO outer_keys VALUES (1), (2), (3);
              CREATE TABLE generated_keys(k INTEGER, base INTEGER,
                     g INTEGER AS (base+1) VIRTUAL);
              INSERT INTO generated_keys(k,base) VALUES (1,0), (2,9), (3,2);",
        ),
        None,
    )
    .unwrap();
    let sql = "SELECT x FROM outer_keys WHERE EXISTS(
                   SELECT 1 FROM generated_keys WHERE k=x AND g+0=x
               ) ORDER BY x";
    let mut plan = Vec::new();
    db.exec(
        Some(format!("EXPLAIN QUERY PLAN {sql}").as_bytes()),
        Some(&mut |_, _, row| {
            plan.push(String::from_utf8(row.unwrap()[3].clone().unwrap()).unwrap());
            false
        }),
    )
    .unwrap();
    assert!(
        plan.iter()
            .any(|detail| detail.contains("EXISTS USING AUTOMATIC PARTIAL COVERING INDEX")),
        "{plan:?}"
    );
    assert_eq!(integer_rows(&mut db, sql.as_bytes()), [1, 3]);
}
