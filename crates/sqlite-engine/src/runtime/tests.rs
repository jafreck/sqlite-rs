use super::*;
use crate::main::part_01::{sqlite3_errcode, sqlite3_errmsg};
use core::sqliteint::{ChangeOp, FunctionContext, FunctionValue, PreUpdate};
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
