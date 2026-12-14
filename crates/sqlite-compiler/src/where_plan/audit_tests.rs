use super::*;
use crate::delete::tests::execution::{run_dml, run_query_programs};
use storage::btree::{BTREE_BLOBKEY, BTREE_INTKEY};

fn first_table(name: &'static [u8], sql: &[u8]) -> Host {
    let mut host = schema_replay_host(b"table", name, 2);
    host.databases[0].btree = Some(BtreeId(1));
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    replay(&mut host, 2, name, None, sql);
    host.live_schema_cookie = Some(host.schema.cookie);
    host
}

fn replay(
    host: &mut Host,
    root: u32,
    name: &'static [u8],
    index_on: Option<&'static [u8]>,
    sql: &[u8],
) {
    host.init = SchemaInitInfo {
        db: Some(DbId::MAIN),
        busy: SchemaLoadState::Loading,
        new_root_page: root,
        ..Default::default()
    };
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(if index_on.is_some() {
            b"index"
        } else {
            b"table"
        }),
        name: Some(name),
        table_name: Some(index_on.unwrap_or(name)),
    });
    replay_schema(sql, host);
    host.init = SchemaInitInfo::default();
}

fn compile(host: &mut Host, sql: &[u8]) -> PreparedCode {
    program(prepare_first(sql, host, options()))
}

fn install_table_with_primary_index(
    host: &mut Host,
    db: DbId,
    _: TableId,
    table: Table,
    indexes: Vec<Index>,
) -> DbResult<TableId> {
    let root = table.root;
    let id = host.publish_loaded_table(db, table)?;
    for mut index in indexes {
        assert!(index.is_primary_key());
        index.table = id;
        index.root = root;
        host.publish_loaded_index(db, index)?;
    }
    Ok(id)
}

fn text(bytes: &[u8]) -> Value {
    Value::Text {
        bytes: bytes.to_vec(),
        encoding: Encoding::Utf8,
    }
}

#[test]
fn zero_root_errors_only_when_the_scan_opens_the_cursor() {
    let mut host = insert_check_host(b"CREATE TABLE t(x);");
    host.table_mut(TABLE).root = SchemaRoot::Page(0);
    let bypassed = compile(&mut host, b"SELECT x FROM t WHERE 0;");
    let executed = compile(&mut host, b"SELECT x FROM t;");
    assert!(run_dml(&host.schema, &[], [bypassed.program])
        .unwrap()
        .is_empty());
    assert_eq!(
        run_dml(&host.schema, &[], [executed.program])
            .unwrap_err()
            .code,
        ResultCode::CORRUPT,
    );
}

#[test]
fn composite_index_reverse_scan_sorts_the_remaining_order_by_term_before_limit() {
    let mut host = insert_check_host(b"CREATE TABLE t(a,b,c);");
    replay(&mut host, 3, b"i", Some(b"t"), b"CREATE INDEX i ON t(a,b);");
    let insert = compile(
        &mut host,
        b"INSERT INTO t VALUES (1,1,7),(1,3,6),(2,0,9),(2,2,4),(2,1,8),(3,2,5),(3,1,3);",
    );
    let query = compile(
        &mut host,
        b"SELECT a,b,c FROM t INDEXED BY i ORDER BY a DESC,b ASC LIMIT 4;",
    );
    let ops = query.program.instructions();
    let index = ops
        .iter()
        .find(|op| op.opcode == Opcode::OpenRead && op.p2.as_i32() == Ok(3))
        .unwrap();
    assert!(ops
        .iter()
        .any(|op| op.opcode == Opcode::Prev && op.p1 == index.p1));
    let rows = run_query_programs(
        &host.schema,
        &[BTREE_INTKEY, BTREE_BLOBKEY],
        [insert.program, query.program],
        <[u8]>::cmp,
    )
    .unwrap();
    assert_eq!(
        rows,
        [[3, 1, 3], [3, 2, 5], [2, 0, 9], [2, 1, 8]].map(|row| row.map(Value::Integer).to_vec())
    );
}

#[test]
fn indexed_in_range_scan_keeps_the_prefix_null_skip_and_end_bound_in_both_directions() {
    let mut host = insert_check_host(b"CREATE TABLE t(p INTEGER,k INTEGER,r INTEGER);");
    replay(&mut host, 3, b"i", Some(b"t"), b"CREATE INDEX i ON t(p,k,r);");
    let insert = compile(&mut host, b"INSERT INTO t VALUES \
        (1,2,2),(1,2,3),(1,2,4),(1,2,5),(1,2,6),\
        (1,4,3),(1,4,4),(1,4,5),(1,4,6),(1,3,4),(1,NULL,4),(1,2,NULL),(2,2,4);");
    for (order, step, seek, stop, expected) in [
        ("k,r", Opcode::Next, Opcode::SeekGT, Opcode::IdxGT, [[2, 4], [2, 5], [4, 4], [4, 5]]),
        ("k DESC,r DESC", Opcode::Prev, Opcode::SeekLE, Opcode::IdxLE, [[4, 5], [4, 4], [2, 5], [2, 4]]),
    ] {
        let sql = format!(
            "SELECT k,r FROM t INDEXED BY i WHERE p=1 AND k IN (2,NULL,4) AND r>3 AND r<=5 ORDER BY {order};"
        );
        let query = compile(&mut host, sql.as_bytes());
        let ops = query.program.instructions();
        let index = ops
            .iter()
            .find(|op| op.opcode == Opcode::OpenRead && op.p2.as_i32() == Ok(3))
            .unwrap();
        let index_op = |opcode| {
            ops.iter()
                .find(|op| op.opcode == opcode && op.p1 == index.p1)
                .unwrap_or_else(|| panic!("{sql}: missing {opcode:?}"))
        };
        index_op(step);
        let (seek, stop) = (index_op(seek), index_op(stop));
        assert_eq!(seek.p3, stop.p3);
        assert!(matches!(seek.p4, P4::Int32(3)) && matches!(stop.p4, P4::Int32(3)));
        let in_register = seek.p3.as_register().unwrap().0 + 1;
        let (read_pc, read_and_skip) = ops.windows(2).enumerate().find(|(_, ops)| {
            ops[0].opcode == Opcode::Column
                && ops[0].p3.as_register().is_ok_and(|reg| reg.0 == in_register)
                && ops[1].opcode == Opcode::IsNull
                && ops[1].p1 == ops[0].p3
        }).expect("IN loop must read and null-check the middle index key register");
        let next = query.program.instruction(read_and_skip[1].p2.as_address().unwrap()).unwrap();
        assert_eq!((next.opcode, next.p1), (step, read_and_skip[0].p1));
        assert_eq!(next.p2.as_address().unwrap(), Pc(read_pc as u32));
        let rows = run_query_programs(
            &host.schema,
            &[BTREE_INTKEY, BTREE_BLOBKEY],
            [Arc::clone(&insert.program), query.program],
            <[u8]>::cmp,
        )
        .unwrap();
        assert_eq!(rows, expected.map(|row| row.map(Value::Integer).to_vec()), "{sql}");
    }
}

#[test]
fn overlapping_multi_index_or_suppresses_duplicate_keys_and_rechecks_late_predicates() {
    for without_rowid in [false, true] {
        let mut host = first_table(b"gate", b"CREATE TABLE gate(min INTEGER);");
        host.schema_table_install = Some(install_table_with_primary_index);
        let ddl = if without_rowid {
            b"CREATE TABLE t(id INTEGER PRIMARY KEY,a INTEGER,b INTEGER,payload INTEGER) WITHOUT ROWID;".as_slice()
        } else {
            b"CREATE TABLE t(id INTEGER PRIMARY KEY,a INTEGER,b INTEGER,payload INTEGER);"
        };
        replay(&mut host, 3, b"t", None, ddl);
        replay(&mut host, 4, b"ia", Some(b"t"), b"CREATE INDEX ia ON t(a);");
        replay(&mut host, 5, b"ib", Some(b"t"), b"CREATE INDEX ib ON t(b);");
        let gate = compile(&mut host, b"INSERT INTO gate VALUES (5),(8);");
        let table = compile(&mut host, b"INSERT INTO t VALUES \
            (10,1,2,9),(11,1,2,3),(12,1,0,6),(13,0,2,8),(14,0,0,9),(15,0,2,4);");
        let query = compile(&mut host, b"SELECT t.id,r.min FROM t CROSS JOIN gate AS r \
            WHERE (t.a=1 AND t.payload>=r.min) OR (t.b=2 AND t.payload>r.min);");
        let ops = query.program.instructions();
        for root in [4, 5] {
            assert!(ops.iter().any(|op| {
                matches!(op.opcode, Opcode::OpenRead | Opcode::ReopenIdx) && op.p2.as_i32() == Ok(root)
            }), "OR branch did not open index root {root}");
        }
        let branches = ops.iter().filter(|op| op.opcode == Opcode::Gosub).collect::<Vec<_>>();
        assert_eq!(branches.len(), 2);
        assert_eq!(branches[0].p2, branches[1].p2);
        let duplicate_check = if without_rowid { Opcode::Found } else { Opcode::RowSetTest };
        assert!(ops.iter().any(|op| op.opcode == duplicate_check));
        let rows = run_query_programs(
            &host.schema,
            &[BTREE_INTKEY, if without_rowid { BTREE_BLOBKEY } else { BTREE_INTKEY }, BTREE_BLOBKEY, BTREE_BLOBKEY],
            [gate.program, table.program, query.program],
            <[u8]>::cmp,
        )
        .unwrap();
        let mut rows = rows.iter().map(|row| {
            let [Value::Integer(id), Value::Integer(min)] = row.as_slice() else {
                panic!("unexpected OR result: {row:?}");
            };
            [*id, *min]
        }).collect::<Vec<_>>();
        rows.sort_unstable();
        assert_eq!(rows, [[10, 5], [10, 8], [12, 5], [13, 5]], "without_rowid={without_rowid}");
    }
}

#[test]
fn partial_automatic_index_keeps_without_rowid_matches_and_left_join_nulls() {
    let mut host = first_table(b"lhs", b"CREATE TABLE lhs(k INTEGER);");
    host.flags.insert(ConnectionFlags::AUTO_INDEX);
    host.schema_table_install = Some(install_table_with_primary_index);
    replay(
        &mut host,
        3,
        b"rhs",
        None,
        b"CREATE TABLE rhs(id INTEGER PRIMARY KEY,k INTEGER,active INTEGER) WITHOUT ROWID;",
    );
    let left = compile(&mut host, b"INSERT INTO lhs VALUES(1),(2),(3);");
    let right = compile(
        &mut host,
        b"INSERT INTO rhs VALUES(10,1,1),(11,1,1),(12,1,0),(20,2,0),(30,3,1);",
    );
    let query = compile(
        &mut host,
        b"SELECT lhs.k,rhs.id FROM lhs LEFT JOIN rhs ON rhs.k=lhs.k AND rhs.active=1;",
    );
    assert!(query
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::OpenAutoindex));
    let plan = compile(&mut host,
        b"EXPLAIN QUERY PLAN SELECT lhs.k,rhs.id FROM lhs LEFT JOIN rhs ON rhs.k=lhs.k AND rhs.active=1;");
    assert!(plan.program.instructions().iter().any(|op| matches!(&op.p4, P4::Bytes(detail)
        if detail.windows(b"AUTOMATIC PARTIAL COVERING INDEX".len()).any(|part| part == b"AUTOMATIC PARTIAL COVERING INDEX"))));
    let rows = run_query_programs(
        &host.schema,
        &[BTREE_INTKEY, BTREE_BLOBKEY],
        [left.program, right.program, query.program],
        <[u8]>::cmp,
    )
    .unwrap();
    let mut keys = rows
        .iter()
        .map(|row| match row.as_slice() {
            [Value::Integer(k), Value::Integer(id)] => (*k, Some(*id)),
            [Value::Integer(k), Value::Null] => (*k, None),
            _ => panic!("unexpected join row: {row:?}"),
        })
        .collect::<Vec<_>>();
    keys.sort_unstable();
    assert_eq!(
        keys,
        [(1, Some(10)), (1, Some(11)), (2, None), (3, Some(30))]
    );
}

#[test]
fn partial_index_with_overridden_binary_returns_the_stored_text() {
    let mut host = insert_check_host(b"CREATE TABLE t(a TEXT,b INTEGER);");
    host.replace_binary = true;
    replay(
        &mut host,
        3,
        b"i",
        Some(b"t"),
        b"CREATE INDEX i ON t(b) WHERE a='a' COLLATE BINARY;",
    );
    let insert = compile(&mut host, b"INSERT INTO t VALUES ('A',7),('b',7);");
    let query = compile(
        &mut host,
        b"SELECT a FROM t INDEXED BY i WHERE a='a' COLLATE BINARY AND b=7;",
    );
    let rows = run_query_programs(
        &host.schema,
        &[BTREE_INTKEY, BTREE_BLOBKEY],
        [insert.program, query.program],
        |a, b| {
            a.iter()
                .map(u8::to_ascii_lowercase)
                .cmp(b.iter().map(u8::to_ascii_lowercase))
        },
    )
    .unwrap();
    assert_eq!(rows, [vec![text(b"A")]]);
}

#[test]
fn custom_binary_join_cannot_drive_a_transitive_nocase_seek() {
    let mut host = first_table(b"a", b"CREATE TABLE a(x TEXT COLLATE BINARY);");
    host.replace_binary = true;
    let nocase = |a: &[u8], b: &[u8]| {
        a.iter()
            .map(u8::to_ascii_lowercase)
            .cmp(b.iter().map(u8::to_ascii_lowercase))
    };
    host.collation_registry
        .register(CollSeq {
            name: b"NOCASE".as_slice().into(),
            encoding: Encoding::Utf8,
            aligned: false,
            compare: Some(Box::new(nocase)),
            destructor: None,
        })
        .unwrap();
    replay(
        &mut host,
        3,
        b"b",
        None,
        b"CREATE TABLE b(x TEXT COLLATE BINARY);",
    );
    replay(
        &mut host,
        4,
        b"ax",
        Some(b"a"),
        b"CREATE INDEX ax ON a(x COLLATE NOCASE);",
    );
    let left = compile(&mut host, b"INSERT INTO a VALUES ('x ');");
    let right = compile(&mut host, b"INSERT INTO b VALUES ('x');");
    let sql = b"SELECT a.x,b.x FROM a INDEXED BY ax CROSS JOIN b WHERE a.x=b.x AND b.x='X' COLLATE NOCASE;";
    let query = compile(&mut host, sql);
    let ops = query.program.instructions();
    let index = ops
        .iter()
        .find(|op| op.opcode == Opcode::OpenRead && op.p2.as_i32() == Ok(4))
        .unwrap();
    assert!(ops
        .iter()
        .any(|op| op.opcode == Opcode::Rewind && op.p1 == index.p1));
    assert!(!ops
        .iter()
        .any(|op| op.opcode == Opcode::SeekGE && op.p1 == index.p1));
    let rows = run_query_programs(
        &host.schema,
        &[BTREE_INTKEY, BTREE_INTKEY, BTREE_BLOBKEY],
        [left.program, right.program, query.program],
        |a, b| {
            let trim = |text: &[u8]| {
                text.iter()
                    .rposition(|&byte| byte != b' ')
                    .map_or(0, |i| i + 1)
            };
            a[..trim(a)].cmp(&b[..trim(b)])
        },
    )
    .unwrap();
    assert_eq!(rows, [vec![text(b"x "), text(b"x")]]);

    host.replace_binary = false;
    let builtin = compile(&mut host, sql);
    assert!(builtin
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::SeekGE));
}
