use super::*;
use crate::select::resolve_aggregate::tests::run_ephemeral_rows;
use storage::btree::{BTREE_BLOBKEY, BTREE_INTKEY};

fn replay_object(host: &mut Host, kind: &'static [u8], name: &'static [u8], root: u32, ddl: &[u8]) {
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    host.init.new_root_page = root;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(kind),
        name: Some(name),
        table_name: Some(name),
    });
    replay_schema(ddl, host);
    host.init = SchemaInitInfo::default();
}

fn count_function() -> (FuncDef, DbResult<FunctionId>) {
    (
        FuncDef {
            name: Arc::from(b"count".as_slice()),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: core::sqliteint::SQLITE_FUNC_COUNT,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|ctx, _| {
                    let state = ctx.aggregate_state().get_or_insert_with(|| Box::new(0i64));
                    *state.downcast_mut::<i64>().unwrap() += 1;
                }),
                finalize: Arc::new(|ctx| {
                    let count = ctx
                        .aggregate_state()
                        .take()
                        .map_or(0, |state| *state.downcast::<i64>().unwrap());
                    ctx.set_result(Value::Integer(count));
                }),
                window: None,
            },
            destructor: None,
        },
        Ok(FunctionId(1)),
    )
}

fn integer_rows(code: PreparedCode) -> Vec<Vec<i64>> {
    run_ephemeral_rows(code.program, false)
        .into_iter()
        .map(|row| {
            row.into_iter()
                .map(|value| match value {
                    Value::Integer(value) => value,
                    other => panic!("expected an integer, got {other:?}"),
                })
                .collect()
        })
        .collect()
}

fn explain_details(code: &PreparedCode) -> Vec<&[u8]> {
    code.program
        .instructions()
        .iter()
        .filter_map(|op| match (&op.opcode, &op.p4) {
            (Opcode::Explain, P4::Bytes(detail)) => Some(detail.as_ref()),
            _ => None,
        })
        .collect()
}

#[test]
fn unreferenced_sources_continue_after_malformed_authorizer_return() {
    let mut host = with_attached_schemas(subquery_host(false));
    replay_object(&mut host, b"table", b"a", 2, b"CREATE TABLE a(x);");
    replay_object(&mut host, b"table", b"b", 3, b"CREATE TABLE b(x);");
    host.function = Some(count_function());
    host.empty_read_responses = vec![
        (
            b"a",
            Err(DbError::new(ResultCode::ERROR, "authorizer malfunction")),
        ),
        (b"b", Ok(AuthorizerDecision::Deny)),
    ];
    let output = prepare_first(b"SELECT count(*) FROM a,b;", &mut host, options());
    let error = output.result.err().expect("expected authorization failure");
    assert_eq!(error.error.code, ResultCode::AUTH);
    assert_eq!(error.error.message_bytes(), b"not authorized");
    assert!(host
        .empty_reads
        .iter()
        .map(Box::as_ref)
        .eq([b"a".as_slice(), b"b"]));
}

#[test]
fn explain_subquery_details_match_scan_names() {
    let mut host = subquery_host(false);
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    let code = program(prepare_first(
        b"EXPLAIN QUERY PLAN SELECT * FROM (VALUES (CAST(7 AS INTEGER)),(8)) \
          CROSS JOIN (SELECT DISTINCT 9 LIMIT 1);",
        &mut host,
        options(),
    ));
    let details = explain_details(&code);
    assert!(
        details.contains(&b"CO-ROUTINE 2-ROW VALUES CLAUSE".as_slice()),
        "{details:?}"
    );
    assert!(details.contains(&b"SCAN 2-ROW VALUES CLAUSE".as_slice()));
    let materialized = details
        .iter()
        .find_map(|text| text.strip_prefix(b"MATERIALIZE "))
        .expect("expected materialized subquery");
    let id = materialized
        .strip_prefix(b"(subquery-")
        .and_then(|name| name.strip_suffix(b")"));
    assert!(id.is_some_and(|id| !id.is_empty() && id.iter().all(u8::is_ascii_digit)));
    assert!(details
        .iter()
        .any(|text| text.strip_prefix(b"SCAN ") == Some(materialized)));
}

#[test]
fn explain_materialized_cte_uses_the_source_name_but_scan_uses_the_alias() {
    let mut host = subquery_host(false);
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    let code = program(prepare_first(
        b"EXPLAIN QUERY PLAN WITH q(x) AS MATERIALIZED (SELECT 1) SELECT a.x FROM q AS a;",
        &mut host,
        options(),
    ));
    let details = explain_details(&code);
    assert!(details.contains(&b"MATERIALIZE q".as_slice()), "{details:?}");
    assert!(details.contains(&b"SCAN a".as_slice()), "{details:?}");
}

#[test]
fn grouped_select_finalizes_each_group_and_emits_no_group_on_empty_input() {
    let mut host = subquery_host(false);
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host.function = Some(count_function());
    let rows = integer_rows(program(prepare_first(
        b"SELECT column1, count(*) FROM (VALUES (2),(1),(2),(3),(1),(2)) GROUP BY column1;",
        &mut host,
        options(),
    )));
    assert_eq!(rows, [vec![1, 2], vec![2, 3], vec![3, 1]]);
    let empty = integer_rows(program(prepare_first(
        b"SELECT column1, count(*) FROM (VALUES (2),(1)) WHERE column1 = 0 GROUP BY column1;",
        &mut host,
        options(),
    )));
    assert!(empty.is_empty());
}

#[test]
fn aggregate_scalar_subquery_keeps_a_single_use_cte_lazy() {
    use std::sync::atomic::AtomicUsize;

    let mut host = subquery_host(false);
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    let (mut count, count_id) = count_function();
    count.arity = 1;
    count.flags = 0;
    host.fixed_arity_overload = Some((count, count_id.unwrap()));
    let calls = Arc::new(AtomicUsize::new(0));
    let callback_calls = Arc::clone(&calls);
    host.function = Some((
        FuncDef {
            name: Arc::from(b"tick".as_slice()),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Scalar(Arc::new(move |ctx, _| {
                let next = callback_calls.fetch_add(1, Ordering::Relaxed) + 1;
                ctx.set_result(Value::Integer(next as i64));
            })),
            destructor: None,
        },
        Ok(FunctionId(2)),
    ));
    for sql in [
        b"WITH q AS (SELECT DISTINCT tick() AS x FROM (VALUES (1),(2))) \
          SELECT count(DISTINCT (SELECT x FROM q)) FROM (VALUES (1),(2));".as_slice(),
        b"WITH q AS (SELECT DISTINCT tick() AS x FROM (VALUES (1),(2))) \
          SELECT count(DISTINCT 5) FILTER (WHERE (SELECT x FROM q)) FROM (VALUES (1),(2));",
    ] {
        let code = program(prepare_first(sql, &mut host, options()));
        assert_eq!(integer_rows(code), [vec![1]]);
        assert_eq!(calls.swap(0, Ordering::Relaxed), 1);
    }
}

#[test]
fn from_access_denials_do_not_skip_later_sources() {
    let mut host = catalog_virtual_table();
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    replay_object(
        &mut host,
        b"view",
        b"blocked",
        0,
        b"CREATE VIEW blocked AS SELECT 1 AS x;",
    );
    host.vtab_risk = Some(Ok(VtabRisk::High));
    host.eponymous_name = Some(b"missing");
    host.eponymous_lookup = Some(Ok(None));
    let opts = || {
        let mut opts = options();
        opts.parser.prep_flags |= core::sqliteint::PrepareFlags::FROM_DDL.0 as u8;
        opts
    };
    let error = prepare_first(b"SELECT * FROM blocked, v, missing;", &mut host, opts())
        .result
        .err()
        .unwrap();
    assert_eq!(error.error.message_bytes(), b"no such table: missing");
    assert_eq!(host.vtab_calls, [VtabCall::Connect(TABLE)]);

    let error = prepare_first(b"SELECT * FROM blocked, v;", &mut host, opts())
        .result
        .err()
        .unwrap();
    assert_eq!(
        error.error.message_bytes(),
        b"unsafe use of virtual table \"v\""
    );
}

#[test]
fn cached_view_index_error_does_not_skip_later_sources() {
    let mut host = insert_check_host(b"CREATE TABLE t(x);");
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    host.init.new_root_page = 3;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"index"),
        name: Some(b"ix"),
        table_name: Some(b"t"),
    });
    replay_schema(b"CREATE INDEX ix ON t(x);", &mut host);
    replay_object(
        &mut host,
        b"view",
        b"v",
        0,
        b"CREATE VIEW v AS SELECT x FROM t INDEXED BY ix;",
    );
    host.flags.insert(ConnectionFlags::ENABLE_VIEW);
    program(prepare_first(b"PRAGMA table_info(v);", &mut host, options()));
    let view = *host.schema.tables.find(b"v").unwrap();
    assert_eq!(host.table(view).unwrap().columns.len(), 1);

    // Apply the catalog removal that executing DROP INDEX would perform.
    let index = host
        .schema
        .indexes
        .insert(b"ix".as_slice().into(), None)
        .unwrap()
        .unwrap();
    host.table_mut(TABLE).indexes.retain(|id| *id != index);
    host.other_indexes.retain(|(id, _)| *id != index);
    host.flags.remove(ConnectionFlags::ENABLE_VIEW);
    host.eponymous_name = Some(b"absent");
    host.eponymous_lookup = Some(Ok(None));
    for (sql, expected) in [
        (
            b"SELECT * FROM v;".as_slice(),
            b"no such index: ix".as_slice(),
        ),
        (b"SELECT * FROM v, absent;", b"no such table: absent"),
    ] {
        let error = prepare_first(sql, &mut host, options())
            .result
            .err()
            .unwrap();
        assert_eq!(error.error.message_bytes(), expected);
    }
}

#[test]
fn wildcard_diagnostics_follow_result_order_and_column_limit() {
    let mut host = insert_check_host(b"CREATE TABLE t(x,y);");
    host.limits[2] = 1;
    for (sql, expected) in [
        (
            b"SELECT missing1.*, missing2.* FROM t;".as_slice(),
            b"no such table: missing2".as_slice(),
        ),
        (
            b"SELECT missing1.*, t.*, missing2.* FROM t;",
            b"too many columns in result set",
        ),
    ] {
        let error = prepare_first(sql, &mut host, options())
            .result
            .err()
            .unwrap();
        assert_eq!(error.error.message_bytes(), expected);
    }
}

#[test]
fn wildcard_depth_error_keeps_later_diagnostics_and_expanded_columns() {
    let mut host = insert_check_host(b"CREATE TABLE t(x);");
    replay_object(&mut host, b"table", b"u", 3, b"CREATE TABLE u(y);");
    host.limits[3] = 2;
    for (column_limit, sql, expected) in [
        (
            2,
            b"SELECT * FROM t,u;".as_slice(),
            b"Expression tree is too large (maximum depth 2)".as_slice(),
        ),
        (
            2,
            b"SELECT missing1.*, *, missing2.* FROM t,u;",
            b"no such table: missing2",
        ),
        (
            1,
            b"SELECT missing1.*, *, missing2.* FROM t,u;",
            b"too many columns in result set",
        ),
    ] {
        host.limits[2] = column_limit;
        let error = prepare_first(sql, &mut host, options())
            .result
            .err()
            .unwrap();
        assert_eq!(error.error.message_bytes(), expected);
    }
}

#[test]
fn compound_pushdown_repeats_collation_requests_for_the_right_conjunct() {
    let mut host = subquery_host(false);
    let collations = subquery_collations(false);
    let needed = Rc::clone(&collations.needed);
    host.ddl_collations = Some(Box::new(collations));
    let error = prepare_first(
        b"SELECT x FROM (SELECT 1 AS x UNION SELECT 2 COLLATE c1 UNION SELECT 3 COLLATE c2) \
          WHERE x>0 AND x<10;",
        &mut host,
        options(),
    )
    .result
    .err()
    .unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR_MISSING_COLLSEQ);
    assert_eq!(error.error.message_bytes(), b"no such collation sequence: c1");
    assert!(needed
        .borrow()
        .iter()
        .map(Box::as_ref)
        .eq([b"c2".as_slice(), b"c1", b"c2", b"c1"]));
}

#[test]
fn constant_propagation_requests_missing_collation_on_each_pass() {
    let mut host = insert_check_host(b"CREATE TABLE t(x INTEGER, y INTEGER);");
    let collations = subquery_collations(false);
    let needed = Rc::clone(&collations.needed);
    host.ddl_collations = Some(Box::new(collations));
    host.lookup_explicit_comparison_collations = true;
    host.function = Some(abs_function());
    let error = prepare_first(
        b"SELECT x FROM t WHERE x=1 AND abs(x)>0 AND y=(2 COLLATE c1);",
        &mut host,
        options(),
    )
    .result
    .err()
    .unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR_MISSING_COLLSEQ);
    assert_eq!(error.error.message_bytes(), b"no such collation sequence: c1");
    assert!(needed
        .borrow()
        .iter()
        .map(Box::as_ref)
        .eq([b"c1".as_slice(), b"c1"]));
}

#[test]
fn drop_table_cascade_lowers_the_child_audit_trigger() {
    let mut host = schema_replay_host(b"table", b"child", 2);
    host.databases[0].btree = Some(BtreeId(1));
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    replay_schema(
        b"CREATE TABLE child(parent_id INTEGER REFERENCES p(id) ON DELETE CASCADE);",
        &mut host,
    );
    replay_object(
        &mut host,
        b"table",
        b"p",
        3,
        b"CREATE TABLE p(id INTEGER PRIMARY KEY);",
    );
    replay_object(
        &mut host,
        b"table",
        b"audit",
        4,
        b"CREATE TABLE audit(id INTEGER);",
    );
    replay_object(
        &mut host,
        b"table",
        b"sqlite_master",
        1,
        b"CREATE TABLE sqlite_master(type TEXT,name TEXT,tbl_name TEXT,rootpage INT,sql TEXT);",
    );
    host.fk = Some(core::sqliteint::FKey {
        child: TABLE,
        parent_name: b"p".as_slice().into(),
        columns: vec![core::sqliteint::ForeignKeyColumn {
            child_index: 0,
            parent_name: Some(b"id".as_slice().into()),
        }],
        deferred: false,
        on_delete: ConflictAction::Cascade,
        on_update: ConflictAction::None,
        action_triggers: [None; 2],
    });
    host.schema
        .foreign_keys
        .insert(b"p".as_slice().into(), Some(vec![FK]))
        .unwrap();
    host.next_fk_trigger = 100;
    host.flags.insert(ConnectionFlags::FOREIGN_KEYS);
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    replay_trigger(
        &mut host,
        b"child",
        b"CREATE TRIGGER tr AFTER DELETE ON child BEGIN INSERT INTO audit VALUES(OLD.parent_id); END;",
    );
    let audit = *host.schema.tables.find(b"audit").unwrap();
    let code = program(prepare_first(b"DROP TABLE p;", &mut host, options()));
    assert!(code
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::DropTable));
    let action_id = code
        .program
        .instructions()
        .iter()
        .find_map(|op| match op.p4 {
            P4::SubProgram(id) if op.opcode == Opcode::Program => Some(id),
            _ => None,
        })
        .expect("implicit parent DELETE must call the CASCADE action");
    let action = code.program.subprogram(action_id).unwrap();
    let child_id = action
        .program
        .instructions()
        .iter()
        .find_map(|op| match op.p4 {
            P4::SubProgram(id) if op.opcode == Opcode::Program => Some(id),
            _ => None,
        })
        .expect("cascaded child DELETE must call the AFTER DELETE trigger");
    let child = code.program.subprogram(child_id).unwrap();
    assert_eq!(child.trigger, Some(TRIGGER));
    assert!(child
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::Insert && matches!(op.p4, P4::Table(id) if id == audit)));
}

#[test]
fn window_select_resets_partitions_before_outer_sort_and_limit() {
    let mut host = crate::delete::tests::Host::new();
    crate::window::window_functions(&mut host.window_functions).unwrap();
    let rows = integer_rows(program(prepare_first(
        b"SELECT column1, column2, row_number() OVER (PARTITION BY column1 ORDER BY column2) \
          FROM (VALUES (1,9),(2,7),(1,4),(2,2),(1,6)) ORDER BY column2 DESC LIMIT 4;",
        &mut host,
        options(),
    )));
    assert_eq!(
        rows,
        [vec![1, 9, 3], vec![2, 7, 2], vec![1, 6, 2], vec![1, 4, 1]]
    );
}

#[test]
fn window_frames_return_exact_rows_for_partitions_peers_and_empty_frames() {
    use core::sqliteint::{FunctionContext, WindowCallbacks};
    use std::sync::atomic::AtomicUsize;

    #[derive(Default)]
    struct Sum {
        total: i64,
        count: usize,
    }

    let result = |ctx: &mut dyn FunctionContext| {
        let value = match ctx.aggregate_state().as_deref() {
            Some(state) => {
                let sum = state.downcast_ref::<Sum>().unwrap();
                if sum.count == 0 {
                    Value::Null
                } else {
                    Value::Integer(sum.total)
                }
            }
            None => Value::Null,
        };
        ctx.set_result(value);
    };
    let inverses = Arc::new(AtomicUsize::new(0));
    let inverse_count = Arc::clone(&inverses);
    let mut host = subquery_host(false);
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host.function = Some((
        FuncDef {
            name: Arc::from(b"sum".as_slice()),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|ctx, args| {
                    let sum = ctx
                        .aggregate_state()
                        .get_or_insert_with(|| Box::<Sum>::default());
                    let sum = sum.downcast_mut::<Sum>().unwrap();
                    sum.total += args[0].int_value();
                    sum.count += 1;
                }),
                finalize: Arc::new(result),
                window: Some(WindowCallbacks {
                    value: Arc::new(result),
                    inverse: Arc::new(move |ctx, args| {
                        let sum = ctx.aggregate_state().as_deref_mut().unwrap();
                        let sum = sum.downcast_mut::<Sum>().unwrap();
                        sum.total -= args[0].int_value();
                        sum.count -= 1;
                        inverse_count.fetch_add(1, Ordering::Relaxed);
                    }),
                }),
            },
            destructor: None,
        },
        Ok(FunctionId(1)),
    ));

    for (frame, expected, requires_inverse) in [
        (
            ", column3 ROWS BETWEEN 1 PRECEDING AND CURRENT ROW",
            [
                Some(2),
                Some(6),
                Some(14),
                Some(30),
                Some(50),
                Some(70),
                Some(7),
                Some(87),
                Some(170),
            ],
            true,
        ),
        (
            " RANGE BETWEEN 1 PRECEDING AND CURRENT ROW EXCLUDE TIES",
            [
                Some(2),
                Some(4),
                Some(10),
                Some(20),
                Some(60),
                Some(40),
                Some(7),
                Some(80),
                Some(90),
            ],
            false,
        ),
        (
            " GROUPS BETWEEN 1 PRECEDING AND 1 PRECEDING",
            [
                None,
                None,
                Some(6),
                Some(6),
                Some(30),
                Some(30),
                None,
                Some(7),
                Some(7),
            ],
            false,
        ),
    ] {
        let sql = format!(
            "SELECT column3, sum(column3) OVER (PARTITION BY column1 ORDER BY column2{frame}) \
             FROM (VALUES (2,1,80),(1,1,10),(1,NULL,4),(1,4,40),(2,NULL,7), \
                          (1,1,20),(1,NULL,2),(1,2,30),(2,1,90)) \
             ORDER BY column1, column2, column3;"
        );
        inverses.store(0, Ordering::Relaxed);
        let code = program(prepare_first(sql.as_bytes(), &mut host, options()));
        let rows = run_ephemeral_rows(code.program, false);
        let expected = [2, 4, 10, 20, 30, 40, 7, 80, 90]
            .into_iter()
            .zip(expected)
            .map(|(row, sum)| vec![Value::Integer(row), sum.map_or(Value::Null, Value::Integer)])
            .collect::<Vec<_>>();
        assert_eq!(rows, expected, "{frame}");
        if requires_inverse {
            assert!(inverses.load(Ordering::Relaxed) > 0, "{frame}");
        }
    }
}

#[test]
fn full_join_using_coalesce_obeys_function_argument_limit() {
    let mut host = with_attached_schemas(subquery_host(false));
    for (name, root, ddl) in [
        (b"a", 2, b"CREATE TABLE a(x);"),
        (b"b", 3, b"CREATE TABLE b(x);"),
        (b"c", 4, b"CREATE TABLE c(x);"),
    ] {
        replay_object(&mut host, b"table", name, root, ddl);
    }
    host.limits[crate::expr::ast_affinity::FUNCTION_ARG_LIMIT] = 1;
    let result = prepare_first(
        b"SELECT a.x FROM a FULL JOIN b USING (x) FULL JOIN c USING (x);",
        &mut host,
        options(),
    );
    let error = result
        .result
        .err()
        .expect("synthesized coalesce exceeded the limit");
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"too many arguments on function coalesce"
    );
    for (depth, expected) in [
        (
            2,
            b"Expression tree is too large (maximum depth 2)".as_slice(),
        ),
        (3, b"too many arguments on function coalesce"),
    ] {
        host.limits[3] = depth;
        let error = prepare_first(
            b"SELECT 1 FROM a FULL JOIN b USING (x) FULL JOIN c USING (x);",
            &mut host,
            options(),
        )
        .result
        .err()
        .unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), expected);
    }
}

#[test]
fn trigger_limit_mismatch_rolls_back_only_the_failing_insert() {
    let mut host = insert_check_host(b"CREATE TABLE t(x);");
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    replay_trigger(
        &mut host,
        b"t",
        b"CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1 LIMIT NEW.x; END;",
    );
    let statements = [
        (b"INSERT INTO t VALUES (2);".as_slice(), ResultCode::OK),
        (b"INSERT INTO t VALUES ('bad');", ResultCode::MISMATCH),
        (b"SELECT rowid, x FROM t;", ResultCode::OK),
    ];
    let programs = statements
        .map(|(sql, expected)| (program(prepare_first(sql, &mut host, options())), expected));
    assert!(programs[1].0.uses_statement_journal);
    let rows = crate::delete::tests::execution::run_in_transaction(&host.schema, programs).unwrap();
    assert_eq!(rows, [vec![1, 2]]);
}

#[test]
fn view_pragma_distinguishes_empty_and_omitted_declared_types() {
    let mut host = insert_check_host(b"CREATE TABLE t(x \"\", y);");
    replay_object(
        &mut host,
        b"view",
        b"v",
        0,
        b"CREATE VIEW v AS SELECT x,y FROM t;",
    );
    let code = program(prepare_first(
        b"PRAGMA table_info(v);",
        &mut host,
        options(),
    ));
    let rows = crate::delete::tests::execution::query_values(&host.schema, code).unwrap();
    let columns: Vec<_> = rows
        .iter()
        .map(|row| match (&row[1], &row[2]) {
            (Value::Text { bytes: name, .. }, Value::Text { bytes: ty, .. }) => {
                (name.as_slice(), ty.as_slice())
            }
            other => panic!("expected two text fields, got {other:?}"),
        })
        .collect();
    assert_eq!(
        columns,
        [(b"x".as_slice(), b"".as_slice()), (b"y", b"BLOB")]
    );
}

#[test]
fn bounded_sort_replaces_worst_candidate_and_skips_offset() {
    let mut host = subquery_host(false);
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    let code = program(prepare_first(
        b"SELECT column1, column2 FROM (VALUES (8,80),(4,40),(7,70),(9,90),(2,20),(5,50)) \
          ORDER BY column1 LIMIT 2 OFFSET 1;",
        &mut host,
        options(),
    ));
    assert!(code
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::IdxLE));
    assert_eq!(integer_rows(code), [vec![4, 40], vec![5, 50]]);
}

#[test]
fn block_sort_flushes_each_index_prefix_including_the_last() {
    let mut host = insert_check_host(b"CREATE TABLE t(x INTEGER, y INTEGER);");
    add_check_index(&mut host, TABLE, 3, 0, ConflictAction::None);
    let query = b"SELECT x, y FROM t INDEXED BY i3 ORDER BY x, y DESC;";
    let code = program(prepare_first(
        b"EXPLAIN QUERY PLAN SELECT x, y FROM t INDEXED BY i3 ORDER BY x, y DESC;",
        &mut host,
        options(),
    ));
    assert!(
        explain_details(&code).contains(&b"USE TEMP B-TREE FOR LAST TERM OF ORDER BY".as_slice())
    );
    let rows = run_insert_check(
        &mut host,
        &[BTREE_INTKEY, BTREE_BLOBKEY],
        &[
            b"INSERT INTO t VALUES (2,1),(3,2),(1,4),(2,9),(3,8),(1,5);",
            query,
        ],
    )
    .unwrap();
    assert_eq!(
        rows,
        [
            vec![1, 5],
            vec![1, 4],
            vec![2, 9],
            vec![2, 1],
            vec![3, 8],
            vec![3, 2]
        ]
    );
}

#[test]
fn aggregate_overload_survives_registration_during_virtual_table_planning() {
    let mut host = catalog_virtual_table();
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host.function = Some(count_function());
    let original = &mut host.function.as_mut().unwrap().0;
    original.name = Arc::from(b"tally".as_slice());
    original.arity = -1;
    original.flags = 0;
    let step = match &original.implementation {
        FunctionImplementation::Aggregate { step, .. } => Arc::clone(step),
        _ => unreachable!(),
    };
    host.scoped_index = Some(|host, _| {
        host.fixed_arity_overload = Some((
            FuncDef {
                name: Arc::from(b"tally".as_slice()),
                arity: 1,
                encoding: Encoding::Utf8,
                flags: 0,
                implementation: FunctionImplementation::Scalar(Arc::new(|_, _| unreachable!())),
                destructor: None,
            },
            FunctionId(2),
        ));
        host.best_index(INSTANCE, empty_vtab_request())
    });
    let code = program(prepare_first(
        b"EXPLAIN QUERY PLAN SELECT tally(value), tally(value ORDER BY value DESC) FROM v;",
        &mut host,
        options(),
    ));
    assert!(host.fixed_arity_overload.is_some());
    for opcode in [Opcode::AggStep, Opcode::AggFinal] {
        let ops: Vec<_> = code
            .program
            .instructions()
            .iter()
            .filter(|op| op.opcode == opcode)
            .collect();
        assert_eq!(ops.len(), 2);
        for op in ops {
            assert!(matches!(
                &op.p4,
                P4::Function(def) if def.arity == -1 && matches!(
                    &def.implementation, FunctionImplementation::Aggregate { step: bound, .. }
                    if Arc::ptr_eq(bound, &step)
                )
            ));
        }
    }
    assert!(explain_details(&code).contains(&b"USE TEMP B-TREE FOR tally(ORDER BY)".as_slice()));
}
