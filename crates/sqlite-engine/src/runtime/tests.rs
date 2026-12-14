use super::*;
use crate::main::part_01::{sqlite3_errcode, sqlite3_errmsg};
use vfs::os::OpenFlags;

fn memory() -> ConnectionRuntime {
    let result = ConnectionRuntime::open(Some(b":memory:"));
    assert_eq!(result.code, ResultCode::OK);
    result.connection.unwrap()
}

#[test]
fn failed_open_preserves_the_allocated_sick_handle_and_diagnostic() {
    let result = ConnectionRuntime::open_v2(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits(),
        Some(b"missing-runtime-test-vfs"),
    );
    assert_eq!(result.code, ResultCode::ERROR);
    let mut runtime = result.connection.unwrap();
    assert_eq!(sqlite3_errcode(Some(runtime.connection())), result.code);
    assert!(sqlite3_errmsg(Some(runtime.connection())).ends_with(b"missing-runtime-test-vfs"));
    assert_eq!(
        runtime
            .prepare_v2(Some(b"SELECT 1"), -1)
            .err()
            .unwrap()
            .error
            .code,
        ResultCode::MISUSE
    );
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(runtime.is_closed());
}

#[test]
fn close_waits_for_the_last_statement_without_invalidating_a_yielded_row() {
    let mut runtime = memory();
    let sql = b"SELECT ?1 AS value; SELECT 99";
    let prepared = runtime.prepare_v2(Some(sql), -1).unwrap();
    assert_eq!(&sql[prepared.tail..], b" SELECT 99");
    let first = prepared.statement.unwrap();
    let second = runtime
        .prepare_v2(Some(b"SELECT 2"), -1)
        .unwrap()
        .statement
        .unwrap();
    runtime
        .with_statement(first, |stmt, host| stmt.bind_int(host, 1, 41))
        .unwrap();
    assert_eq!(runtime.step(first).unwrap(), StepOutcome::Row);
    assert_eq!(runtime.close(), ResultCode::BUSY);
    assert_eq!(runtime.connection().view().open_state, OpenState::Open);
    assert_eq!(runtime.close_v2(), ResultCode::OK);
    assert_eq!(runtime.connection().view().open_state, OpenState::Zombie);
    assert!(!runtime.is_closed());
    assert_eq!(
        runtime.exec(Some(b"SELECT 0"), None).unwrap_err().code,
        ResultCode::MISUSE
    );
    let value = runtime
        .with_statement(first, |stmt, host| stmt.column_int(host, 0))
        .unwrap();
    assert_eq!(value, 41);
    runtime.finalize(first).unwrap();
    assert!(!runtime.is_closed());
    assert_eq!(runtime.step(second).unwrap(), StepOutcome::Row);
    runtime.finalize(second).unwrap();
    assert!(runtime.is_closed());
}

#[test]
fn exec_uses_native_sql_and_supports_nested_statements() {
    let mut runtime = memory();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"; SELECT 6*7 AS n, NULL AS missing; SELECT upper('abc'), 'x';"),
            Some(&mut |host, names, row| {
                let nested = host
                    .prepare_v2(Some(b"SELECT 2"), -1)
                    .unwrap()
                    .statement
                    .unwrap();
                assert_eq!(host.step(nested).unwrap(), StepOutcome::Row);
                host.finalize(nested).unwrap();
                rows.push((names.to_vec(), row.unwrap().to_vec()));
                false
            }),
        )
        .unwrap();
    assert_eq!(
        rows[0],
        (
            vec![b"n".to_vec(), b"missing".to_vec()],
            vec![Some(b"42".to_vec()), None]
        )
    );
    assert_eq!(rows[1].1, vec![Some(b"ABC".to_vec()), Some(b"x".to_vec())]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn exec_reads_and_writes_the_native_btree() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(x); INSERT INTO t VALUES ('z'), ('b'), ('A');"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT x FROM t ORDER BY x COLLATE NOCASE DESC;"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone());
                false
            }),
        )
        .unwrap();
    assert_eq!(
        rows,
        vec![
            Some(b"z".to_vec()),
            Some(b"b".to_vec()),
            Some(b"A".to_vec())
        ]
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn schema_change_reprepares_the_registered_statement_with_its_binding() {
    let mut runtime = memory();
    runtime
        .exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES (3);"), None)
        .unwrap();
    let id = runtime
        .prepare_v2(Some(b"SELECT x + ?1 FROM t"), -1)
        .unwrap()
        .statement
        .unwrap();
    runtime
        .with_statement(id, |stmt, host| stmt.bind_int(host, 1, 10))
        .unwrap();
    runtime
        .exec(Some(b"CREATE TABLE unrelated(y)"), None)
        .unwrap();
    assert_eq!(runtime.step(id).unwrap(), StepOutcome::Row);
    assert_eq!(runtime.statement(id).unwrap().code.reprepare_count(), 1);
    assert_eq!(
        runtime
            .with_statement(id, |stmt, host| stmt.column_int(host, 0))
            .unwrap(),
        13
    );
    assert_eq!(runtime.step(id).unwrap(), StepOutcome::Done);
    runtime.finalize(id).unwrap();
    assert_eq!(runtime.close(), ResultCode::OK);
}
