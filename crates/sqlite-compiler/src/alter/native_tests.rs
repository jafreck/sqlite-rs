use core::sqliteint::SchemaRoot;
use vm::{vdbeaux::part_02::record_unpack, Program};

use super::*;
use crate::delete::tests::{
    column,
    execution::{with_alter_records, AlterExecution},
    Host, ALTER_SCHEMA, INDEX, PARENT,
};
use crate::{prepare_first, CompileOptions, CompileStatement};

struct Runtime(Host);

impl AlterRuntime for Runtime {
    fn with_authorizer_suspended_schema<T>(
        &mut self,
        _: bool,
        inspect: impl FnOnce(&mut dyn CompileHost) -> DbResult<T>,
    ) -> DbResult<T> {
        inspect(&mut self.0)
    }

    fn with_authorizer_suspended_sql<T>(
        &mut self,
        _: impl FnOnce(&mut dyn SqlHost) -> DbResult<T>,
    ) -> DbResult<T> {
        unreachable!()
    }

    fn has_deferred_foreign_key_violations(&self) -> bool {
        false
    }
}

impl AlterExecution for Runtime {
    fn invoke(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        invoke_alter_scalar(self, ParseOptions::default(), function, args)
    }

    fn reload_schema(&mut self, db: DbId, flags: u16, rows: &[Vec<u8>]) -> DbResult<usize> {
        assert!(matches!(
            u32::from(flags),
            INITFLAG_ALTER_RENAME | INITFLAG_ALTER_DROP
        ));
        if db == DbId::TEMP {
            assert!(rows.is_empty());
        } else {
            let schema_key = core::sqliteint::KeyInfo::Index {
                encoding: Encoding::Utf8,
                key_fields: 4,
                fields: Vec::new(),
            };
            let mut values = Vec::new();
            for record in rows {
                record_unpack(&schema_key, record, &mut values)?;
                let [Value::Text { bytes: kind, .. }, _, _, _, Value::Text { bytes: ddl, .. }] =
                    values.as_slice()
                else {
                    panic!("expected a stored schema row: {values:?}");
                };
                let (table, indexes) = read_table(&mut self.0, ddl)?;
                if kind.as_slice() == b"table" {
                    install_parent(&mut self.0, table, indexes);
                } else {
                    assert!(table.is_view());
                }
            }
        }
        Ok(rows.len())
    }
}

fn read_table(host: &mut Host, ddl: &[u8]) -> DbResult<(Table, Vec<core::sqliteint::Index>)> {
    rename_parse_sql(
        host,
        ParseOptions::default(),
        ddl,
        DbId::MAIN,
        |context, object, _| {
            let RenameObject::Table { id, indexes, .. } = object else {
                panic!("expected a table");
            };
            Ok((context.take_transient_table(id)?, indexes))
        },
    )
}

fn install_parent(host: &mut Host, mut table: Table, indexes: Vec<core::sqliteint::Index>) {
    table.root = host.parent.root;
    if let Some(mut pk) = indexes.into_iter().find(|index| index.is_primary_key()) {
        pk.root = table.root;
        pk.table = PARENT;
        host.schema
            .indexes
            .insert(pk.name.clone(), Some(INDEX))
            .unwrap();
        host.index = Some(pk);
        table.indexes = vec![INDEX];
    }
    host.parent = table;
}

fn catalog(ddl: &[u8]) -> Host {
    let mut host = Host::new();
    host.flags.insert(ConnectionFlags::ENABLE_VIEW);
    let (table, indexes) = read_table(&mut host, ddl).unwrap();
    install_parent(&mut host, table, indexes);
    let mut schema = Host::new().parent;
    schema.name = b"sqlite_master".as_slice().into();
    schema.root = SchemaRoot::Page(1);
    schema.columns = [
        column(b"type", Affinity::Text),
        column(b"name", Affinity::Text),
        column(b"tbl_name", Affinity::Text),
        column(b"rootpage", Affinity::Integer),
        column(b"sql", Affinity::Text),
    ]
    .into();
    schema.non_virtual_columns = 5;
    host.schema
        .tables
        .insert(schema.name.clone(), Some(ALTER_SCHEMA))
        .unwrap();
    host.schema_table = Some(schema);
    host.attach_alter_temp();
    sqlite3_alter_functions(&mut host.alter_functions).unwrap();
    for arity in [2, 3] {
        let like = || FuncDef {
            name: Arc::from(b"like".as_slice()),
            arity,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new(|context, args| {
                let pattern = argument_text(args[0]).unwrap().unwrap();
                let text = argument_text(args[1]).unwrap().unwrap();
                // ALTER's catalog predicates use a literal prefix followed by '%'.
                let mut prefix = pattern.strip_suffix(b"%").unwrap().to_vec();
                if let Some(escape) = args.get(2) {
                    let escape = argument_text(*escape).unwrap().unwrap();
                    assert_eq!(escape.len(), 1);
                    let position = prefix.iter().position(|byte| *byte == escape[0]).unwrap();
                    prefix.remove(position);
                }
                context.set_result(Value::Integer(i64::from(
                    text.get(..prefix.len())
                        .is_some_and(|text| text.eq_ignore_ascii_case(&prefix)),
                )));
            })),
            destructor: None,
        };
        host.alter_functions.insert(like()).unwrap();
        host.window_functions.insert(like()).unwrap();
    }
    host
}

fn packed_schema(kind: &[u8], name: &[u8], root: u8, ddl: &[u8]) -> Vec<u8> {
    let mut header = vec![0];
    let mut varint = [0; 9];
    for serial in [
        kind.len() * 2 + 13,
        name.len() * 2 + 13,
        name.len() * 2 + 13,
        1,
        ddl.len() * 2 + 13,
    ] {
        let n = core::util::put_varint(&mut varint, serial as u64).unwrap();
        header.extend_from_slice(&varint[..usize::from(n)]);
    }
    header[0] = u8::try_from(header.len()).unwrap();
    header.extend_from_slice(kind);
    header.extend_from_slice(name);
    header.extend_from_slice(name);
    header.push(root);
    header.extend_from_slice(ddl);
    header
}

fn alter_program(host: &mut Host, sql: &[u8]) -> Arc<Program> {
    let CompileStatement::Program(code) = prepare_first(sql, host, CompileOptions::default())
        .result
        .unwrap()
    else {
        panic!("expected an ALTER program");
    };
    code.program
}

#[test]
fn native_rename_update_rewrites_the_stored_dependent_view() {
    let ddl = b"CREATE TABLE p(a)";
    let mut host = catalog(ddl);
    let program = alter_program(&mut host, b"ALTER TABLE p RENAME COLUMN a TO renamed");
    let mut runtime = Runtime(catalog(ddl));
    let schemas = [
        packed_schema(b"table", b"p", 2, ddl),
        packed_schema(b"view", b"v", 0, b"CREATE VIEW v AS SELECT a FROM p"),
    ];
    let data = [vec![2, 1, 42]];
    with_alter_records(
        &host,
        program,
        None,
        &schemas,
        &data,
        &mut runtime,
        |result, schemas, rows| {
            result.unwrap();
            assert_eq!(
                schemas,
                [
                    packed_schema(b"table", b"p", 2, b"CREATE TABLE p(renamed)"),
                    packed_schema(b"view", b"v", 0, b"CREATE VIEW v AS SELECT renamed FROM p"),
                ]
            );
            assert_eq!(rows, data);
        },
    );
}

#[test]
fn native_alter_validates_ctes_in_a_discarded_window_offset_of_a_stored_view() {
    let ddl = b"CREATE TABLE p(a)";
    for (view, diagnostic) in [
        (
            b"CREATE VIEW v AS SELECT sum(1) OVER \
                (ROWS (WITH c AS (SELECT * FROM absent) SELECT 1) PRECEDING) FROM p".as_slice(),
            "error in view v: no such table: absent",
        ),
        (
            b"CREATE VIEW v AS SELECT sum(1) OVER (ROWS \
                (WITH a AS (SELECT 1 FROM missing_one), b AS (SELECT 1 FROM missing_two) SELECT 1) \
                PRECEDING) FROM p".as_slice(),
            "error in view v: no such table: missing_two",
        ),
    ] {
        let mut host = catalog(ddl);
        assert!(matches!(
            prepare_first(view, &mut host, CompileOptions::default())
                .result
                .unwrap(),
            CompileStatement::Program(_)
        ));
        let program = alter_program(&mut host, b"ALTER TABLE p RENAME COLUMN a TO renamed");
        let schemas = [
            packed_schema(b"table", b"p", 2, ddl),
            packed_schema(b"view", b"v", 0, view),
        ];
        let data = [vec![2, 1, 42]];
        with_alter_records(
            &host,
            program,
            None,
            &schemas,
            &data,
            &mut Runtime(catalog(ddl)),
            |result, schema_after, rows| {
                assert_eq!(
                    result.unwrap_err(),
                    DbError::new(ResultCode::ERROR, diagnostic),
                );
                assert_eq!(schema_after, schemas);
                assert_eq!(rows, data);
            },
        );
    }
}

#[test]
fn discarded_window_offset_ctes_can_resolve_an_enclosing_cte_during_rename() {
    let mut host = catalog(b"CREATE TABLE p(a)");
    let view = b"CREATE VIEW v AS SELECT sum(1) OVER (ROWS \
        (WITH a AS (SELECT 1 AS x), b AS (WITH c AS (SELECT x FROM a) SELECT 1) SELECT 1) \
        PRECEDING)";
    assert!(read_table(&mut host, view).unwrap().0.is_view());
}

#[test]
fn native_alter_validation_failure_leaves_schema_and_rows_unchanged() {
    let ddl = b"CREATE TABLE p(a)";
    let mut host = catalog(ddl);
    let program = alter_program(&mut host, b"ALTER TABLE p ALTER COLUMN a SET NOT NULL");
    let schemas = [packed_schema(b"table", b"p", 2, ddl)];
    let data = [vec![2, 1, 42], vec![2, 0]];
    with_alter_records(
        &host,
        program,
        None,
        &schemas,
        &data,
        &mut Runtime(catalog(ddl)),
        |result, schema_after, rows| {
            assert_eq!(
                result.unwrap_err(),
                DbError::new(ResultCode::CONSTRAINT, "constraint failed")
            );
            assert_eq!(schema_after, schemas);
            assert_eq!(rows, data);
        },
    );
}

#[test]
fn native_drop_column_rewrites_without_rowid_records_in_primary_key_order() {
    let ddl = b"CREATE TABLE p(a, gone, k, b, PRIMARY KEY(k,a)) WITHOUT ROWID";
    let mut host = catalog(ddl);
    let key = host
        .index_key_info(&mut Parse::default(), DbId::MAIN, INDEX)
        .unwrap();
    let program = alter_program(&mut host, b"ALTER TABLE p DROP COLUMN gone");
    let schemas = [packed_schema(b"table", b"p", 2, ddl)];
    let data = [
        vec![5, 1, 1, 1, 1, 4, 9, 99, 5],
        vec![5, 1, 1, 1, 1, 5, 1, 98, 6],
    ];
    with_alter_records(
        &host,
        program,
        Some(key.clone()),
        &schemas,
        &data,
        &mut Runtime(catalog(ddl)),
        |result, schemas, rows| {
            result.unwrap();
            assert_eq!(
                schemas,
                [packed_schema(
                    b"table",
                    b"p",
                    2,
                    b"CREATE TABLE p(a, k, b, PRIMARY KEY(k,a)) WITHOUT ROWID"
                )],
            );
            let decoded: Vec<_> = rows
                .iter()
                .map(|packed| {
                    let mut values = Vec::new();
                    record_unpack(&key, packed, &mut values).unwrap();
                    values
                })
                .collect();
            assert_eq!(
                decoded,
                [
                    vec![Value::Integer(4), Value::Integer(9), Value::Integer(5)],
                    vec![Value::Integer(5), Value::Integer(1), Value::Integer(6)],
                ]
            );
        },
    );
}
