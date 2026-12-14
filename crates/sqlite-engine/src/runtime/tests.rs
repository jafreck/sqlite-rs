use super::*;
use crate::main::part_01::{sqlite3_errcode, sqlite3_errmsg};
use core::sqliteint::{
    AuthorizerDecision, AuthorizerRequest, ChangeOp, DbId, FunctionContext, FunctionValue,
    PreUpdate,
};
use fts3_fts4::fts3_tokenizer::TokenizerModuleRef;
use fts5::types::{Fts5Context, Fts5Registration};
use std::sync::Mutex;
use vfs::os::OpenFlags;

fn memory() -> ConnectionRuntime {
    let result = ConnectionRuntime::open(Some(b":memory:"));
    assert_eq!(result.code, ResultCode::OK);
    result.connection.unwrap()
}

#[test]
fn live_view_columns_are_derived_again_after_a_schema_change() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(41); CREATE VIEW v AS SELECT * FROM t;"),
        None,
    )
    .unwrap();
    let query = |db: &mut ConnectionRuntime| {
        let mut rows = Vec::new();
        db.exec(
            Some(b"SELECT * FROM v"),
            Some(&mut |_, names, row| {
                rows.push((names[0].to_vec(), row.unwrap()[0].clone().unwrap()));
                false
            }),
        )
        .unwrap();
        rows
    };
    assert_eq!(query(&mut db), [(b"x".to_vec(), b"41".to_vec())]);
    db.exec(
        Some(b"DROP TABLE t; CREATE TABLE t(y); INSERT INTO t VALUES(42);"),
        None,
    )
    .unwrap();
    assert_eq!(query(&mut db), [(b"y".to_vec(), b"42".to_vec())]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn authorizer_reprepare_counts_the_new_program_as_an_active_reader() {
    const SQLITE_SELECT: i32 = 21;
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(41);"), None)
        .unwrap();
    db.set_authorizer(Some(Arc::new(|request: AuthorizerRequest<'_>| {
        Ok(if request.action == SQLITE_SELECT {
            AuthorizerDecision::Ignore
        } else {
            AuthorizerDecision::Allow
        })
    })))
    .unwrap();
    let id = db
        .prepare_v2(Some(b"SELECT x FROM t"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert!(!db.statement(id).unwrap().code.vm.program().is_reader());
    db.set_authorizer(None).unwrap();
    assert_eq!(db.step(id).unwrap(), StepOutcome::Row);
    assert_eq!(
        db.with_statement(id, |stmt, host| stmt.column_int64(host, 0))
            .unwrap(),
        41
    );
    let active_readers = db.db.read_statements;
    db.finalize(id).unwrap();
    assert_eq!(active_readers, 1);
    assert_eq!(db.db.read_statements, 0);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn cache_spill_uses_each_pager_threshold_and_the_connection_toggle() {
    let mut db = memory();
    let spill_sizes = |db: &mut ConnectionRuntime| {
        let mut rows = Vec::new();
        db.exec(
            Some(b"PRAGMA main.cache_spill; PRAGMA aux.cache_spill;"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
        rows
    };
    db.exec(
        Some(
            b"ATTACH ':memory:' AS aux; PRAGMA main.cache_size=2048;\
               PRAGMA aux.cache_size=256; PRAGMA aux.cache_spill=512;",
        ),
        None,
    )
    .unwrap();
    assert_eq!(spill_sizes(&mut db), [b"2048".to_vec(), b"512".to_vec()]);
    db.exec(Some(b"PRAGMA aux.cache_spill=OFF"), None).unwrap();
    assert_eq!(spill_sizes(&mut db), [b"0".to_vec(), b"0".to_vec()]);
    db.exec(Some(b"PRAGMA cache_spill=ON"), None).unwrap();
    assert_eq!(spill_sizes(&mut db), [b"2048".to_vec(), b"512".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn incremental_vacuum_uses_the_live_database_mode_and_freelist() {
    let mut db = memory();
    db.exec(
        Some(
            b"PRAGMA auto_vacuum=INCREMENTAL;\
              CREATE TABLE t(x);\
              INSERT INTO t VALUES(zeroblob(30000));\
              DELETE FROM t;",
        ),
        None,
    )
    .unwrap();
    let pragma_int = |db: &mut ConnectionRuntime, pragma: &[u8]| {
        let mut value = None;
        db.exec(
            Some(pragma),
            Some(&mut |_, _, row| {
                let bytes = row.unwrap()[0].as_deref().unwrap();
                value = Some(std::str::from_utf8(bytes).unwrap().parse::<i32>().unwrap());
                false
            }),
        )
        .unwrap();
        value.unwrap()
    };
    assert_eq!(pragma_int(&mut db, b"PRAGMA auto_vacuum"), 2);
    let before = pragma_int(&mut db, b"PRAGMA freelist_count");
    assert!(before > 1);
    db.exec(Some(b"PRAGMA incremental_vacuum(1)"), None).unwrap();
    assert_eq!(pragma_int(&mut db, b"PRAGMA freelist_count"), before - 1);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn attach_and_detach_keep_live_catalogs_aligned() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(value); INSERT INTO t VALUES(1);\
              ATTACH ':memory:' AS first;\
              CREATE TABLE first.t(value); INSERT INTO first.t VALUES(2);\
              ATTACH ':memory:' AS second;\
              CREATE TABLE second.t(value); INSERT INTO second.t VALUES(3);",
        ),
        None,
    )
    .unwrap();
    assert_eq!(
        db.exec(Some(b"ATTACH ':memory:' AS SECOND"), None)
            .unwrap_err()
            .message_bytes(),
        b"database SECOND is already in use",
    );
    let saved = db
        .prepare_v2(Some(b"SELECT value FROM second.t"), -1)
        .unwrap()
        .statement
        .unwrap();
    db.exec(Some(b"BEGIN; INSERT INTO first.t VALUES(4)"), None)
        .unwrap();
    assert_eq!(
        db.exec(Some(b"DETACH first"), None)
            .unwrap_err()
            .message_bytes(),
        b"database first is locked",
    );
    db.exec(Some(b"ROLLBACK; DETACH first"), None).unwrap();
    assert_eq!(db.step(saved).unwrap(), StepOutcome::Row);
    assert_eq!(
        db.with_statement(saved, |stmt, host| stmt.column_int64(host, 0))
            .unwrap(),
        3,
    );
    db.finalize(saved).unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT value FROM main.t UNION ALL SELECT value FROM second.t"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"1".to_vec(), b"3".to_vec()]);
    assert_eq!(
        db.exec(Some(b"SELECT * FROM first.t"), None)
            .unwrap_err()
            .message_bytes(),
        b"no such table: first.t",
    );
    db.exec(Some(b"DETACH second"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn replacing_an_attached_image_keeps_its_catalog_slot_live() {
    use storage::memdb::{DeserializeFlags, MemImage, SerializeMode, SerializedBytes};

    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(value); INSERT INTO t VALUES(42);\
              ATTACH ':memory:' AS aux;",
        ),
        None,
    )
    .unwrap();
    let mut size = -1;
    let Some(SerializedBytes::Owned(bytes)) =
        db.serialize(None, SerializeMode::Copy, &mut size).unwrap()
    else {
        panic!("expected serialized database image");
    };
    let image = MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap();
    db.deserialize(Some(b"aux"), image).unwrap();
    db.exec(Some(b"ATTACH ':memory:' AS other; DETACH other;"), None)
        .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT value FROM aux.t"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"42".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn deleting_from_a_read_only_database_reports_the_standard_diagnostic() {
    use storage::memdb::{DeserializeFlags, MemImage, SerializeMode, SerializedBytes};

    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(a); INSERT INTO t VALUES(123);"),
        None,
    )
    .unwrap();
    let mut size = -1;
    let Some(SerializedBytes::Owned(bytes)) =
        db.serialize(None, SerializeMode::Copy, &mut size).unwrap()
    else {
        panic!("expected serialized database image");
    };
    db.deserialize(
        None,
        MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap(),
    )
    .unwrap();
    for sql in [
        b"DELETE FROM t".as_slice(),
        b"DELETE FROM t WHERE 1",
        b"DELETE FROM t WHERE a<100",
    ] {
        let error = db.exec(Some(sql), None).unwrap_err();
        assert_eq!(error.code, ResultCode::READONLY);
        assert_eq!(error.message_bytes(), b"attempt to write a readonly database");
    }
    let mut values = Vec::new();
    db.exec(
        Some(b"SELECT a FROM t"),
        Some(&mut |_, _, row| {
            values.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(values, [b"123".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn set_not_null_reports_corrupt_truncated_schema() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(a, b, c); PRAGMA writable_schema=ON;\
              UPDATE sqlite_schema SET sql='CREATE TABLE t(a, b' WHERE name='t';",
        ),
        None,
    )
    .unwrap();
    let error = db
        .exec(Some(b"ALTER TABLE t ALTER c SET NOT NULL"), None)
        .unwrap_err();
    assert_eq!(error.code, ResultCode::CORRUPT);
    assert_eq!(error.message_bytes(), b"database disk image is malformed");
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn nested_coroutine_can_resolve_a_rowid_from_an_outer_table() {
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(a); INSERT INTO t VALUES(9);"), None)
        .unwrap();
    let mut values = Vec::new();
    db.exec(
        Some(
            b"SELECT (SELECT a FROM t GROUP BY (
                SELECT b FROM (SELECT c AS b FROM (SELECT 1 AS c) WHERE rowid IS NOT 1)
                WHERE b=1
            ));",
        ),
        Some(&mut |_, _, row| {
            values.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(values, [b"9".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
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
fn live_blob_write_reports_preupdate_and_the_blob_pins_a_zombie_connection() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(id INTEGER PRIMARY KEY, b BLOB);
                   INSERT INTO t VALUES(1, x'616263');"),
            None,
        )
        .unwrap();
    let events = Arc::new(Mutex::new(Vec::new()));
    let observed = events.clone();
    runtime
        .with_session_scope(|scope| {
            scope.replace_preupdate_hook(Some(Arc::new(move |event: PreUpdate<'_>| {
                assert_eq!(event.op, ChangeOp::Delete);
                assert_eq!(event.table, b"t");
                assert_eq!(vm::vdbeapi::preupdate_blobwrite(Some(&event)), 1);
                let old = vm::vdbeapi::preupdate_old(Some(&event), 1).unwrap();
                observed.lock().unwrap().push(old.clone());
            })));
            Ok(())
        })
        .unwrap();
    let blob = runtime
        .blob_open(b"main", b"t", b"b", 1, BlobMode::ReadWrite)
        .unwrap();
    runtime.blob_write(blob, 1, b"X").unwrap();
    assert_eq!(*events.lock().unwrap(), [Value::Blob(b"abc".to_vec())]);
    assert_eq!(runtime.close(), ResultCode::BUSY);
    assert_eq!(runtime.close_v2(), ResultCode::OK);
    assert!(!runtime.is_closed());
    let mut data = [0; 3];
    runtime.blob_read(blob, 0, &mut data).unwrap();
    assert_eq!(&data, b"aXc");
    runtime.blob_close(blob).unwrap();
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
fn analyze_reports_missing_targets_from_the_live_catalog() {
    let mut runtime = memory();
    for (sql, message) in [
        (
            b"ANALYZE no_such_table".as_slice(),
            "no such table: no_such_table",
        ),
        (b"ANALYZE no_such_db.t", "unknown database no_such_db"),
    ] {
        let error = runtime.exec(Some(sql), None).unwrap_err();
        assert_eq!(error, DbError::new(ResultCode::ERROR, message));
    }
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn indexed_aggregate_query_marks_its_live_table_for_reanalysis() {
    use compiler::CompileHost;
    use core::sqliteint::TableFlags;

    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(a TEXT,b INT,c INT);
                  INSERT INTO t VALUES ('second',1,2), ('first',1,1), ('skip',2,0);
                  CREATE INDEX by_b ON t(b);",
            ),
            None,
        )
        .unwrap();
    let table = *runtime
        .schema(DbId::MAIN)
        .unwrap()
        .schema
        .tables
        .find(b"t")
        .unwrap();
    assert!(!runtime
        .catalog
        .table(table)
        .unwrap()
        .flags
        .contains(TableFlags::MAYBE_REANALYZE));

    let stmt = runtime
        .prepare_v2(
            Some(b"SELECT group_concat(a ORDER BY c) FROM t WHERE b=1"),
            -1,
        )
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(
        runtime.column_text(stmt, 0).unwrap(),
        Some(b"first,second".as_slice())
    );
    assert_eq!(runtime.step(stmt).unwrap(), StepOutcome::Done);
    runtime.finalize(stmt).unwrap();
    assert!(runtime
        .catalog
        .table(table)
        .unwrap()
        .flags
        .contains(TableFlags::MAYBE_REANALYZE));
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn analyze_populates_stat1_and_reloads_planner_estimates() {
    use compiler::CompileHost;
    use storage::memdb::{DeserializeFlags, MemImage, SerializeMode, SerializedBytes};

    let assert_estimates = |runtime: &ConnectionRuntime, rows| {
        let schema = runtime.schema(DbId::MAIN).unwrap().schema;
        let index = runtime
            .index(*schema.indexes.find(b"by_x").unwrap())
            .unwrap();
        assert!(index.has_stat1);
        assert_eq!(
            &index.row_estimates[..2],
            &[util::log_est(rows), util::log_est(2)]
        );
    };
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x);
                   INSERT INTO t VALUES (2), (1), (1);
                   CREATE INDEX by_x ON t(x);
                   ANALYZE main.t;",
            ),
            None,
        )
        .unwrap();
    let stat = runtime
        .prepare_v2(Some(b"SELECT tbl, idx, stat FROM sqlite_stat1"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(stat).unwrap(), StepOutcome::Row);
    for (col, value) in [b"t".as_slice(), b"by_x", b"3 2"].into_iter().enumerate() {
        assert_eq!(runtime.column_text(stat, col).unwrap(), Some(value));
    }
    assert_eq!(runtime.step(stat).unwrap(), StepOutcome::Done);
    runtime.finalize(stat).unwrap();
    assert_estimates(&runtime, 3);

    runtime
        .exec(
            Some(b"INSERT INTO t VALUES (2), (3); ANALYZE main.t;"),
            None,
        )
        .unwrap();
    assert_estimates(&runtime, 5);

    let mut size = 0;
    let Some(SerializedBytes::Owned(bytes)) = runtime
        .serialize(None, SerializeMode::Copy, &mut size)
        .unwrap()
    else {
        panic!("serialization should return the database image");
    };
    assert_eq!(runtime.close(), ResultCode::OK);
    let mut reopened = memory();
    reopened
        .deserialize(
            None,
            MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap(),
        )
        .unwrap();
    reopened.exec(Some(b"SELECT * FROM t"), None).unwrap();
    assert_estimates(&reopened, 5);
    assert_eq!(reopened.close(), ResultCode::OK);
}

#[test]
fn optimize_restores_the_connections_analysis_limit_after_nested_analysis() {
    let mut runtime = memory();
    let mut results = Vec::new();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x);
                   CREATE INDEX by_x ON t(x);
                   INSERT INTO t VALUES (1), (2);
                   CREATE TABLE u(y);
                   CREATE INDEX by_y ON u(y);
                   INSERT INTO u VALUES (3), (3), (3);
                   PRAGMA analysis_limit = 100000;
                   PRAGMA optimize;
                   SELECT stat FROM sqlite_stat1 ORDER BY idx;
                   PRAGMA analysis_limit;",
            ),
            Some(&mut |_, _, row| {
                results.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(
        results,
        [
            b"100000".to_vec(),
            b"2 1".to_vec(),
            b"3 3".to_vec(),
            b"100000".to_vec(),
        ]
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn stored_generated_columns_survive_schema_loading_for_multi_row_insert() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE rects(w CHECK (w > 0), h, area AS (w * h) STORED);
                   INSERT INTO rects(w, h) VALUES (3, 4), (5, 6);"),
            None,
        )
        .unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO rects(w, h) VALUES (0, 7)"), None)
        .unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert_eq!(error.message_bytes(), b"CHECK constraint failed: w > 0");
    let result = crate::table::sqlite3_get_table(
        &mut runtime,
        Some(b"SELECT area FROM rects ORDER BY area"),
    )
    .unwrap();
    let crate::table::GetTableOutcome::Table(table) = result else {
        panic!("expected generated column result rows");
    };
    assert_eq!((table.rows, table.columns), (2, 1));
    assert_eq!(
        table.cells,
        [Some(b"area".to_vec()), Some(b"12".to_vec()), Some(b"30".to_vec())],
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn stored_triggers_fire_in_creation_order_from_newest_to_oldest() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(x); CREATE TABLE audit(msg);
                   CREATE TRIGGER first AFTER INSERT ON t BEGIN
                     INSERT INTO audit VALUES ('first:' || new.x);
                   END;
                   CREATE TRIGGER second AFTER INSERT ON t BEGIN
                     INSERT INTO audit VALUES ('second:' || new.x);
                   END;
                   INSERT INTO t VALUES ('z');
                   DROP TRIGGER second;
                   INSERT INTO t VALUES ('y');"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT msg FROM audit ORDER BY rowid"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"second:z".as_slice(), b"first:z", b"first:y"]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn alter_table_renames_update_from_sources_in_stored_triggers() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t1(x); CREATE TABLE t2(y); CREATE TABLE t3(z);
                   CREATE TEMP TABLE tmp(x);
                   CREATE TRIGGER r1 INSERT ON t1 BEGIN UPDATE t1 SET d='xyz' FROM t2, t3; END;"),
            None,
        )
        .unwrap();
    let independent = runtime
        .prepare(Some(b"SELECT 1 UNION ALL SELECT 2"), -1)
        .unwrap()
        .statement
        .unwrap();
    let dependent = runtime
        .prepare(Some(b"SELECT z FROM t3"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(independent).unwrap(), StepOutcome::Row);
    runtime.exec(Some(b"ALTER TABLE t3 RENAME TO t5"), None).unwrap();
    assert_eq!(runtime.step(independent).unwrap(), StepOutcome::Row);
    runtime.finalize(independent).unwrap();
    assert_eq!(runtime.step(dependent).unwrap_err().code, ResultCode::ERROR);
    assert_eq!(runtime.finalize(dependent).unwrap_err().code, ResultCode::SCHEMA);
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT sql FROM sqlite_schema WHERE name='r1'"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    let expected = b"CREATE TRIGGER r1 INSERT ON t1 BEGIN UPDATE t1 SET d='xyz' FROM t2, \"t5\"; END";
    assert_eq!(rows, [expected.as_slice()]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn foreign_keys_enforce_and_cascade_through_the_live_catalog() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"PRAGMA foreign_keys = ON;
                   CREATE TABLE parent(id INTEGER PRIMARY KEY);
                   CREATE TABLE child(id INTEGER PRIMARY KEY, pid REFERENCES parent(id) ON DELETE CASCADE);
                   CREATE TABLE other(pid REFERENCES parent(id));
                   INSERT INTO parent VALUES (1), (2);
                   INSERT INTO child VALUES (10, 1), (11, 1), (20, 2);
                   INSERT INTO other VALUES (1);"),
            None,
        )
        .unwrap();
    for sql in [
        b"INSERT INTO child VALUES (30, 3)".as_slice(),
        b"DELETE FROM parent WHERE id=1",
    ] {
        let error = runtime.exec(Some(sql), None).unwrap_err();
        assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
        assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
    }
    runtime
        .exec(
            Some(b"DROP TABLE other;
                   DELETE FROM parent WHERE id=1"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT id FROM child ORDER BY id"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"20"]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn deferred_foreign_keys_survive_steps_and_restore_on_savepoint_rollback() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"PRAGMA foreign_keys = ON;
                   CREATE TABLE p(id INTEGER PRIMARY KEY);
                   CREATE TABLE c(pid UNIQUE REFERENCES p DEFERRABLE INITIALLY DEFERRED);
                   CREATE TABLE immediate(pid REFERENCES p);"),
            None,
        )
        .unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO c VALUES (7)"), None)
        .unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);

    let error = runtime
        .exec(Some(b"BEGIN; INSERT INTO c VALUES (7), (7)"), None)
        .unwrap_err();
    assert_eq!(error.message_bytes(), b"UNIQUE constraint failed: c.pid");
    runtime.exec(Some(b"COMMIT"), None).unwrap();

    runtime
        .exec(
            Some(b"BEGIN; INSERT INTO c VALUES (1);
                   SAVEPOINT s; INSERT INTO p VALUES (1); ROLLBACK TO s; RELEASE s;"),
            None,
        )
        .unwrap();
    let error = runtime.exec(Some(b"COMMIT"), None).unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert!(!runtime.connection().view().in_autocommit);
    runtime
        .exec(Some(b"INSERT INTO p VALUES (1); COMMIT"), None)
        .unwrap();
    assert!(runtime.connection().view().in_autocommit);

    runtime
        .exec(
            Some(b"PRAGMA defer_foreign_keys = ON; BEGIN; INSERT INTO immediate VALUES (8)"),
            None,
        )
        .unwrap();
    let error = runtime.exec(Some(b"COMMIT"), None).unwrap_err();
    assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
    runtime.exec(Some(b"ROLLBACK"), None).unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO immediate VALUES (8)"), None)
        .unwrap_err();
    assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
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

#[test]
fn adapter_open_can_run_sql_before_completion_and_retains_auto_extension_errors() {
    let mut opening = ConnectionRuntime::begin_open_v2(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits(),
        None,
        None,
    );
    opening
        .connection_mut()
        .unwrap()
        .exec(
            Some(b"CREATE TABLE initialized(x); INSERT INTO initialized VALUES (19)"),
            None,
        )
        .unwrap();
    let opened = opening.complete(Ok(()));
    assert_eq!(opened.code, ResultCode::OK);
    let mut runtime = opened.connection.unwrap();
    runtime
        .exec(
            Some(b"SELECT x FROM initialized"),
            Some(&mut |_, _, row| {
                assert_eq!(row.unwrap()[0].as_deref(), Some(b"19".as_slice()));
                false
            }),
        )
        .unwrap();

    let filename: Vec<_> = ":memory:"
        .encode_utf16()
        .flat_map(u16::to_ne_bytes)
        .collect();
    let mut opening = ConnectionRuntime::begin_open16(Some(&filename), None);
    assert!(opening.connection_mut().is_some());
    let failed = opening.complete(Err(DbError::new(
        ResultCode::ERROR,
        "adapter rejected open",
    )));
    assert_eq!(failed.code, ResultCode::ERROR);
    let mut sick = failed.connection.unwrap();
    assert_eq!(sick.connection().view().open_state, OpenState::Sick);
    assert_eq!(
        sqlite3_errmsg(Some(sick.connection())),
        b"automatic extension loading failed: adapter rejected open"
    );
    assert_eq!(sick.close(), ResultCode::OK);
}

#[test]
fn adapter_tokenizer_uses_the_registered_fts3_module() {
    struct TokenizerAdapter;
    impl TokenizerSqlHost for TokenizerAdapter {
        fn tokenizer_enabled(&self) -> bool {
            true
        }
        fn pointer_blob_size(&self) -> usize {
            3
        }
        fn decode_pointer_blob(&self, _: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
            Err(DbError::new(
                ResultCode::ERROR,
                "unknown test tokenizer token",
            ))
        }
        fn encode_pointer_blob(&self, module: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
            assert!(module.is_some());
            Ok(b"fts".to_vec())
        }
    }

    let opening = ConnectionRuntime::begin_open_v2(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits(),
        None,
        Some(Arc::new(TokenizerAdapter)),
    );
    let mut runtime = opening.complete(Ok(())).connection.unwrap();
    let registry = runtime.fts3_tokenizers().unwrap();
    registry
        .replace(b"adapter", Some(registry.query(b"simple").unwrap()))
        .unwrap();
    let id = runtime
        .prepare_v2(Some(b"SELECT fts3_tokenizer('adapter')"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(id).unwrap(), StepOutcome::Row);
    runtime
        .with_statement(id, |statement, host| {
            assert_eq!(statement.column_blob(host, 0)?, Some(b"fts".as_slice()));
            Ok(())
        })
        .unwrap();
    runtime.finalize(id).unwrap();
}

#[test]
fn fts5_registration_installs_the_sql_overload_with_a_stable_auxiliary_identity() {
    struct Auxiliary;
    impl<'cursor> fts5::Fts5Auxiliary<Fts5Context<'cursor>> for Auxiliary {
        fn call(
            &self,
            _: &mut Fts5Context<'cursor>,
            context: &mut dyn FunctionContext,
            _: &[FunctionValue<'_>],
        ) {
            context.set_result(Value::Integer(7));
        }
    }

    let mut runtime = memory();
    let install = |runtime: &mut ConnectionRuntime| {
        runtime
            .with_fts5_registration(|api| {
                api.create_function(
                    b"adapter_aux",
                    Fts5Registration {
                        implementation: Box::new(Auxiliary),
                        user_data: None,
                    },
                )
            })
            .unwrap()
            .unwrap()
    };
    assert!(runtime.fts5_auxiliary(b"adapter_aux").unwrap().is_none());
    install(&mut runtime);
    let first = runtime.fts5_auxiliary(b"adapter_aux").unwrap().unwrap();
    install(&mut runtime);
    assert_ne!(
        runtime.fts5_auxiliary(b"adapter_aux").unwrap().unwrap(),
        first
    );
    let error = runtime
        .exec(Some(b"SELECT adapter_aux()"), None)
        .unwrap_err();
    assert_eq!(
        error.message_bytes(),
        b"unable to use function adapter_aux in the requested context"
    );
}

#[test]
fn rtree_query_registration_returns_a_typed_match_argument() {
    let mut runtime = memory();
    let destroyed = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let marker = Arc::clone(&destroyed);
    runtime
        .register_rtree_query(
            b"adapter_query",
            Arc::new(|_, _, _| panic!("the SQL function only builds MATCH arguments")),
            Some(core::sqliteint::FuncDestructor::new(move || {
                marker.store(true, std::sync::atomic::Ordering::Relaxed);
            })),
        )
        .unwrap();
    let statement = runtime
        .prepare_v2(Some(b"SELECT adapter_query(2.5, 'x')"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(statement).unwrap(), StepOutcome::Row);
    runtime
        .with_statement(statement, |stmt, host| {
            assert_eq!(
                stmt.column_value(host, 0)?
                    .with_pointer::<rtree::RtreeMatchArg, _>(rtree::RTREE_MATCH_ARG_TAG, |_| true),
                Some(true),
            );
            Ok(())
        })
        .unwrap();
    runtime.finalize(statement).unwrap();
    assert!(!destroyed.load(std::sync::atomic::Ordering::Relaxed));
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(destroyed.load(std::sync::atomic::Ordering::Relaxed));
}

#[test]
fn rtree_query_callback_filters_native_sql_and_preserves_its_error() {
    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE boxes USING rtree_i32(id, lo, hi)"), None).unwrap();
    runtime.exec(Some(b"INSERT INTO boxes VALUES(1, 0, 3), (2, 5, 7)"), None).unwrap();
    runtime.register_rtree_query(
        b"after_coord",
        Arc::new(|input, _, output| {
            let threshold = input.geometry.parameters[0];
            if threshold < 0.0 {
                return Err(DbError::new(ResultCode::ABORT, "adapter rejected threshold"));
            }
            assert_eq!(input.geometry.sql_parameters[0].value, Value::Integer(threshold as i64));
            output.within = if input.geometry.coords[1] >= threshold {
                rtree::Within::Partly
            } else {
                rtree::Within::Not
            };
            Ok(())
        }),
        None,
    ).unwrap();
    let query = b"SELECT id FROM boxes WHERE id MATCH after_coord(?1)";
    let id = SqlHost::prepare(&mut runtime, query, PrepareFlags::default()).unwrap().unwrap();
    SqlHost::bind(&mut runtime, id, 1, &Value::Integer(-1)).unwrap();
    let error = SqlHost::step(&mut runtime, id).unwrap_err();
    assert_eq!(error.code, ResultCode::ABORT);
    assert_eq!(error.message_bytes(), b"adapter rejected threshold");
    assert_eq!(SqlHost::reset(&mut runtime, id).unwrap_err().code, ResultCode::ABORT);
    SqlHost::bind(&mut runtime, id, 1, &Value::Integer(4)).unwrap();
    assert_eq!(SqlHost::step(&mut runtime, id).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, id, 0).unwrap(), &Value::Integer(2));
    assert_eq!(runtime.close(), ResultCode::BUSY);
    assert_eq!(runtime.close_v2(), ResultCode::OK);
    assert_eq!(SqlHost::step(&mut runtime, id).unwrap(), StepOutcome::Done);
    runtime.finalize(id).unwrap();
    assert!(runtime.is_closed());
}

#[test]
fn fts5_indexes_and_reconnects_native_sql_documents() {
    use crate::prepare::PrepareHost;

    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE docs USING fts5(title, body)"), None).unwrap();
    runtime.exec(Some(b"INSERT INTO docs VALUES ('rust', 'safe systems programming language'), \
                         ('sqlite', 'embedded sql database engine')"), None).unwrap();
    runtime.reset_schema(None).unwrap();
    let query = b"SELECT title FROM docs WHERE docs MATCH 'embedded AND engine'";
    let seen = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let captured = Arc::clone(&seen);
    super::super::sqlite3_trace_v2(
        &mut runtime.db,
        1, // SQLITE_TRACE_STMT
        Some(Arc::new(move |event| {
            if matches!(event, TraceEvent::Statement { text, .. } if text == query) {
                captured.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        })),
    );
    let mut titles = Vec::new();
    runtime
        .exec(Some(query), Some(&mut |_, _, values| {
            titles.push(values.unwrap()[0].clone().unwrap());
            false
        }))
        .unwrap();
    assert_eq!(titles, [b"sqlite".to_vec()]);
    assert!(seen.load(std::sync::atomic::Ordering::Relaxed));
    runtime.exec(Some(b"DROP TABLE docs"), None).unwrap();
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(runtime.is_closed());
}

#[test]
fn fts5_rolls_back_indexed_terms_and_orders_ranked_matches() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
                   INSERT INTO docs VALUES ('target target'), ('target other');
                   BEGIN;
                   SAVEPOINT edit;
                   UPDATE docs SET body='different' WHERE rowid=1;
                   ROLLBACK TO edit;
                   RELEASE edit;
                   COMMIT;"),
            None,
        )
        .unwrap();
    let mut rowids = Vec::new();
    runtime
        .exec(
            Some(b"SELECT rowid FROM docs WHERE docs MATCH 'target' ORDER BY rank"),
            Some(&mut |_, _, values| {
                rowids.push(values.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rowids, [b"1".to_vec(), b"2".to_vec()]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn rtree_reconnects_from_the_catalog_and_drops_its_shadows() {
    use crate::prepare::PrepareHost;
    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE boxes USING rtree(id,lo,hi); \
                         INSERT INTO boxes VALUES(7,3.5,4)"), None).unwrap();
    runtime.reset_schema(None).unwrap();
    let stmt = SqlHost::prepare(&mut runtime, b"SELECT rowid, lo FROM boxes WHERE id=7", PrepareFlags::default()).unwrap().unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(7));
    assert_eq!(SqlHost::column(&runtime, stmt, 1).unwrap(), &Value::Real(3.5));
    runtime.finalize(stmt).unwrap();
    runtime.exec(Some(b"DROP TABLE boxes"), None).unwrap();
    for sql in [b"SELECT * FROM boxes_node".as_slice(), b"SELECT * FROM boxes_parent", b"SELECT * FROM boxes_rowid"] {
        let error = SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).unwrap_err();
        assert!(error.message_bytes().starts_with(b"no such table:"));
    }
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn adapter_module_resolves_a_hidden_argument_and_runs_reentrant_sql() {
    use crate::virtual_tables::{RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
    use crate::vtab::{Constructor, VtabCall, VtabMethods, VtabRegistration};
    use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
    use core::sqliteint::VirtualTableId;
    use std::num::NonZeroU32;

    struct Adapter(Arc<Mutex<Vec<&'static str>>>);
    struct Cursor {
        events: Arc<Mutex<Vec<&'static str>>>,
        row: Option<i64>,
    }

    impl RuntimeVtabModule for Adapter {
        fn construct(
            &self,
            host: &mut ConnectionRuntime,
            _: VirtualTableId,
            create: bool,
            args: &[&[u8]],
        ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
            assert!(!create);
            assert_eq!(args, [b"adapter".as_slice(), b"main", b"adapter"]);
            host.declare_virtual_table(b"CREATE TABLE x(result, input HIDDEN)")?;
            self.0.lock().unwrap().push("connect");
            Ok(Arc::new(Adapter(Arc::clone(&self.0))))
        }
    }

    impl RuntimeVtabTable for Adapter {
        fn best_index(
            &self,
            _: &mut ConnectionRuntime,
            request: &VtabPlanRequest<'_>,
        ) -> DbResult<VtabPlan> {
            let mut usage = vec![VtabConstraintUse::default(); request.constraints.len()];
            let input = request.constraints.iter().position(|term| {
                term.column == 1 && term.usable && term.op == 2
            }).ok_or_else(|| DbError::new(ResultCode::CONSTRAINT, "missing input"))?;
            usage[input].argument = NonZeroU32::new(1);
            usage[input].omit = true;
            Ok(VtabPlan {
                usage,
                index_number: 1,
                index_string: None,
                order_consumed: false,
                estimated_cost: 1.0,
                estimated_rows: 1,
                unique: true,
                explain_index_hex: false,
            })
        }

        fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
            self.0.lock().unwrap().push("open");
            Ok(Box::new(Cursor { events: Arc::clone(&self.0), row: None }))
        }

        fn lifecycle(&self, _: &mut ConnectionRuntime, event: VtabCall) -> DbResult<()> {
            assert_eq!(event, VtabCall::Disconnect);
            self.0.lock().unwrap().push("disconnect");
            Ok(())
        }
    }

    impl RuntimeVtabCursor for Cursor {
        fn filter(
            &mut self,
            host: &mut ConnectionRuntime,
            index: i32,
            _: Option<&[u8]>,
            args: &mut [Mem<'static>],
        ) -> DbResult<()> {
            assert_eq!(index, 1);
            let [input] = args else { panic!("expected one argument") };
            let stmt = SqlHost::prepare(host, b"SELECT ?1 * 2", PrepareFlags::default())?.unwrap();
            SqlHost::bind(host, stmt, 1, &Value::Integer(input.int_value()))?;
            assert_eq!(SqlHost::step(host, stmt)?, StepOutcome::Row);
            let Value::Integer(row) = *SqlHost::column(host, stmt, 0)? else { panic!("expected integer") };
            SqlHost::finalize(host, stmt)?;
            self.row = Some(row);
            Ok(())
        }
        fn next(&mut self, _: &mut ConnectionRuntime) -> DbResult<()> {
            self.row = None;
            Ok(())
        }
        fn eof(&self) -> bool {
            self.row.is_none()
        }
        fn column(&mut self, _: &mut ConnectionRuntime, column: i32, _: bool, out: &mut Mem<'static>) -> DbResult<()> {
            assert_eq!(column, 0);
            out.set_value(Value::Integer(self.row.unwrap()));
            Ok(())
        }
        fn rowid(&mut self, _: &mut ConnectionRuntime) -> DbResult<i64> {
            Ok(self.row.unwrap())
        }
        fn close(self: Box<Self>, _: &mut ConnectionRuntime) -> DbResult<()> {
            self.events.lock().unwrap().push("close");
            Ok(())
        }
    }

    let mut runtime = memory();
    let events = Arc::new(Mutex::new(Vec::new()));
    runtime.register_virtual_table_module(
        b"adapter",
        Some(VtabRegistration {
            callbacks: Arc::new(Adapter(Arc::clone(&events))),
            methods: VtabMethods {
                version: 1, constructor: Constructor::ConnectOnly,
                update: false, destroy: false, begin: false, sync: false,
                commit: false, rollback: false, savepoint: false, release: false, rollback_to: false,
            },
            destructor: None,
        }),
    ).unwrap();
    let sql = b"SELECT result FROM adapter(?1)";
    let denied = SqlHost::prepare(&mut runtime, sql, PrepareFlags::NO_VTAB).unwrap_err();
    assert_eq!(denied.code, ResultCode::ERROR);
    let stmt = SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).unwrap().unwrap();
    SqlHost::bind(&mut runtime, stmt, 1, &Value::Integer(6)).unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(12));
    runtime.finalize(stmt).unwrap();
    runtime.register_virtual_table_module(b"ADAPTER", None).unwrap();
    assert!(SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).is_err());
    assert_eq!(*events.lock().unwrap(), ["connect", "open", "close", "disconnect"]);
}

#[test]
fn session_scope_observes_insert_update_and_delete_with_their_row_values() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE capture(id INTEGER PRIMARY KEY, v REAL)"),
            None,
        )
        .unwrap();
    let changes = Arc::new(Mutex::new(Vec::new()));
    let events = Arc::clone(&changes);
    runtime
        .with_session_scope(|scope| {
            assert!(scope.table_exists(b"main", b"capture")?);
            assert!(!scope.table_exists(b"main", b"missing")?);
            assert!(scope
                .replace_preupdate_hook(Some(Arc::new(move |event: PreUpdate<'_>| {
                    assert_eq!(event.table, b"capture");
                    let old = (event.op != ChangeOp::Insert)
                        .then(|| vm::vdbeapi::preupdate_old(Some(&event), 1).unwrap().clone());
                    let new = (event.op != ChangeOp::Delete).then(|| {
                        let mut cell = vm::vdbeapi::preupdate_new(Some(&event), 1).unwrap();
                        assert_eq!(
                            vm::vdbeapi::value_type(&cell).unwrap(),
                            vm::vdbeapi::ValueType::Float
                        );
                        Value::Real(vm::vdbeapi::value_double(&mut cell).unwrap())
                    });
                    events.lock().unwrap().push((
                        event.op,
                        event.old_rowid,
                        event.new_rowid,
                        old,
                        new,
                    ));
                })))
                .is_none());
            Ok(())
        })
        .unwrap();
    runtime.exec(
        Some(b"INSERT INTO capture VALUES(4, 17); UPDATE capture SET id=5, v=20 WHERE id=4; DELETE FROM capture WHERE id=5"),
        None,
    ).unwrap();
    assert_eq!(
        *changes.lock().unwrap(),
        [
            (
                ChangeOp::Insert,
                Some(4),
                Some(4),
                None,
                Some(Value::Real(17.0))
            ),
            (
                ChangeOp::Update,
                Some(4),
                Some(5),
                Some(Value::Real(17.0)),
                Some(Value::Real(20.0))
            ),
            (
                ChangeOp::Delete,
                Some(5),
                Some(5),
                Some(Value::Real(20.0)),
                None
            ),
        ]
    );
}
