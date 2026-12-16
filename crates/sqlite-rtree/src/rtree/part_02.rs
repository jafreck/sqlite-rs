use super::part_01::{
    rtreedepth, rtreenode, CoordType, GeometryCallback, Prepare, QueryCallback, Rtree, RtreeCheck,
    RtreeGeomCallback, RtreeMatchArg, RtreeModule, SqlHost, RTREE_MAX_DEPTH,
};
use core::printf::{sqlite3_mprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    DbError, DbResult, Encoding, FuncDestructor, FunctionContext, FunctionEncoding, ResultCode,
    Value,
};
use core::vdbemem::FunctionValue;
use std::sync::Arc;

fn format(pattern: &[u8], args: &[PrintfArg<'_>]) -> DbResult<Vec<u8>> {
    let text = sqlite3_mprintf(pattern, args, &mut PrintfContext::default())?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(text.len())?;
    bytes.extend_from_slice(&text);
    Ok(bytes)
}

#[derive(Default)]
struct CellCounts {
    leaf: i64,
    interior: i64,
}

fn rtree_check_node(
    check: &mut RtreeCheck<'_, impl SqlHost>,
    dimensions: usize,
    mut depth: usize,
    parent: Option<&[u8]>,
    id: i64,
    counts: &mut CellCounts,
) {
    use PrintfArg::Integer;
    let Some(node) = check.get_node(id) else {
        return;
    };
    let Some((&[a, b, c, d], cells)) = node.split_first_chunk::<4>() else {
        check.append_message(|| {
            format(
                b"Node %lld is too small (%d bytes)",
                &[Integer(id), Integer(node.len() as i64)],
            )
        });
        return;
    };
    if parent.is_none() {
        depth = usize::from(u16::from_be_bytes([a, b]));
        if depth > RTREE_MAX_DEPTH {
            check.append_message(|| {
                format(b"Rtree depth out of range (%d)", &[Integer(depth as i64)])
            });
            return;
        }
    }

    let n_cell = usize::from(u16::from_be_bytes([c, d]));
    let width = 8 + dimensions * 8;
    let Some(cells) = cells.get(..n_cell * width) else {
        check.append_message(|| {
            format(
                b"Node %lld is too small for cell count of %d (%d bytes)",
                &[
                    Integer(id),
                    Integer(n_cell as i64),
                    Integer(node.len() as i64),
                ],
            )
        });
        return;
    };
    for (index, cell) in cells.chunks_exact(width).enumerate() {
        let (&key, coords) = cell.split_first_chunk::<8>().expect("validated cell width");
        let key = i64::from_be_bytes(key);
        check.check_cell_coord(id, index, coords, parent);
        check.check_mapping(depth == 0, key, id);
        if depth == 0 {
            counts.leaf += 1;
        } else {
            rtree_check_node(check, dimensions, depth - 1, Some(coords), key, counts);
            counts.interior += 1;
        }
    }
}

#[derive(Clone, Copy)]
struct Table<'a> {
    schema: Option<&'a [u8]>,
    name: Option<&'a [u8]>,
}

fn rtree_check_count(
    check: &mut RtreeCheck<'_, impl SqlHost>,
    table: Table<'_>,
    suffix: &[u8],
    expected: i64,
) -> DbResult<()> {
    use PrintfArg::{Integer, Text};
    let sql = format(
        b"SELECT count(*) FROM %Q.'%q%s'",
        &[Text(table.schema), Text(table.name), Text(Some(suffix))],
    )?;
    check.query_with_row(&sql, &[], |check, row| {
        let actual = row.first().map_or(0, |value| check.column_int(value));
        if actual != expected {
            check.append_message(|| {
                format(
                    b"Wrong number of entries in %%%s table - expected %lld, actual %lld",
                    &[Text(Some(suffix)), Integer(expected), Integer(actual)],
                )
            });
        }
    });
    Ok(())
}

fn rtree_check_table(host: &mut impl SqlHost, table: Table<'_>) -> DbResult<Option<Vec<u8>>> {
    use PrintfArg::Text;
    let names = [Text(table.schema), Text(table.name)];
    let aux_sql = format(b"SELECT * FROM %Q.'%q_rowid'", &names)?;
    let auxiliary = match host.prepare(&aux_sql, Prepare::Normal) {
        Ok(stmt) => {
            let count = host.column_count(&stmt);
            // The column-count statement is never stepped.
            let _ = host.finalize(stmt);
            count as i64 - 2
        }
        Err(error) if error.code == ResultCode::NOMEM => return Err(error),
        Err(_) => 0, // A missing/unusable shadow table is diagnosed by the traversal.
    };

    let table_sql = format(b"SELECT * FROM %Q.%Q", &names)?;
    let mut stmt = host.prepare(&table_sql, Prepare::Normal)?;
    let dimensions = (host.column_count(&stmt) as i64 - 1 - auxiliary) / 2;
    let (kind, step_error) = if dimensions < 1 {
        (CoordType::Real32, None)
    } else {
        match host.step(&mut stmt, &[]) {
            Ok(Some(row)) if matches!(row.get(1), Some(Value::Integer(_))) => {
                (CoordType::Int32, None)
            }
            Ok(_) => (CoordType::Real32, None),
            Err(error) => (CoordType::Real32, Some(error)),
        }
    };

    let mut check = RtreeCheck::new(
        host,
        table.schema.unwrap_or_default(),
        table.name.unwrap_or_default(),
        kind,
        dimensions.max(0) as usize,
    );
    if dimensions < 1 {
        check.append_message(|| format(b"Schema corrupt or not an rtree", &[]));
    }
    check.finalize_probe(stmt, step_error);
    if dimensions < 1 {
        return check.finish();
    }

    let mut counts = CellCounts::default();
    rtree_check_node(&mut check, dimensions as usize, 0, None, 1, &mut counts);
    let counts = rtree_check_count(&mut check, table, b"_rowid", counts.leaf)
        .and_then(|()| rtree_check_count(&mut check, table, b"_parent", counts.interior));
    let report = check.finish()?;
    counts?;
    Ok(report)
}

pub fn rtree_integrity_named<H: SqlHost>(
    host: &mut H,
    schema: &[u8],
    name: &[u8],
) -> DbResult<Option<Vec<u8>>> {
    use PrintfArg::Text;
    let table = Table {
        schema: Some(schema),
        name: Some(name),
    };
    rtree_check_table(host, table)?
        .map(|report| {
            format(
                b"In RTree %s.%s:\n%s",
                &[Text(table.schema), Text(table.name), Text(Some(&report))],
            )
        })
        .transpose()
}

pub fn rtree_integrity<H: SqlHost>(host: &mut H, tree: &Rtree<H>) -> DbResult<Option<Vec<u8>>> {
    rtree_integrity_named(host, tree.schema(), tree.name())
}

fn text_value(bytes: Vec<u8>) -> Value {
    Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    }
}

// sqlite3_result_error_code reports canonical text instead of the nested SQL diagnostic.
fn check_result_error(code: ResultCode) -> DbError {
    const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));
    let message = match code {
        ABORT_ROLLBACK => "abort due to ROLLBACK",
        ResultCode::ROW => "another row available",
        ResultCode::DONE => "no more rows available",
        _ => match code.primary() {
            ResultCode::OK => "not an error",
            ResultCode::ERROR => "SQL logic error",
            ResultCode::PERM => "access permission denied",
            ResultCode::ABORT => "query aborted",
            ResultCode::BUSY => "database is locked",
            ResultCode::LOCKED => "database table is locked",
            ResultCode::NOMEM => "out of memory",
            ResultCode::READONLY => "attempt to write a readonly database",
            ResultCode::INTERRUPT => "interrupted",
            ResultCode::IOERR => "disk I/O error",
            ResultCode::CORRUPT => "database disk image is malformed",
            ResultCode::NOTFOUND => "unknown operation",
            ResultCode::FULL => "database or disk is full",
            ResultCode::CANTOPEN => "unable to open database file",
            ResultCode::PROTOCOL => "locking protocol",
            ResultCode::SCHEMA => "database schema has changed",
            ResultCode::TOOBIG => "string or blob too big",
            ResultCode::CONSTRAINT => "constraint failed",
            ResultCode::MISMATCH => "datatype mismatch",
            ResultCode::MISUSE => "bad parameter or other API misuse",
            ResultCode::AUTH => "authorization denied",
            ResultCode::RANGE => "column index out of range",
            ResultCode::NOTADB => "file is not a database",
            ResultCode::NOTICE => "notification message",
            ResultCode::WARNING => "warning message",
            _ => "unknown error",
        },
    };
    DbError::new(code, message)
}

pub fn rtreecheck(host: &mut impl SqlHost, args: &[FunctionValue<'_>]) -> DbResult<Value> {
    let mut first;
    let mut second;
    let table = match args {
        [name] => {
            first = name.copy_cell()?;
            Table {
                schema: Some(b"main"),
                name: first.value_text(Encoding::Utf8)?,
            }
        }
        [schema, name] => {
            first = schema.copy_cell()?;
            second = name.copy_cell()?;
            Table {
                schema: first.value_text(Encoding::Utf8)?,
                name: second.value_text(Encoding::Utf8)?,
            }
        }
        _ => {
            return Err(DbError::new(
                ResultCode::ERROR,
                "wrong number of arguments to function rtreecheck()",
            ));
        }
    };
    // The source passes these names through NUL-terminated SQL formatting.
    fn c_name(bytes: &[u8]) -> &[u8] {
        &bytes[..bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len())]
    }
    match rtree_check_table(
        host,
        Table {
            schema: table.schema.map(c_name),
            name: table.name.map(c_name),
        },
    )
    .map_err(|error| check_result_error(error.code))?
    {
        Some(report) => Ok(text_value(report)),
        None => Ok(text_value(format(b"ok", &[])?)),
    }
}

pub const RTREE_MATCH_ARG_TAG: &[u8] = b"RtreeMatchArg";

fn geom_callback(
    callback: &RtreeGeomCallback,
    args: &[FunctionValue<'_>],
    ctx: &mut dyn FunctionContext,
) -> DbResult<()> {
    let arg = RtreeMatchArg::new(callback.clone(), args)?;
    // The typed pointer owns the argument snapshot; dropping it frees its SQL values.
    ctx.set_result_pointer(Box::new(arg), RTREE_MATCH_ARG_TAG, None);
    Ok(())
}

#[derive(Clone)]
pub enum RtreeScalar {
    Node,
    Depth,
    Check,
    Match(RtreeGeomCallback),
}

impl RtreeScalar {
    pub fn call(
        &self,
        host: &mut impl SqlHost,
        ctx: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) {
        let mut evaluate = || {
            let value = match (self, args) {
                (Self::Node, [dim, data]) => rtreenode(*dim, &data.copy_cell()?.into_value()?)?,
                (Self::Depth, [data]) => {
                    Value::Integer(rtreedepth(&data.copy_cell()?.into_value()?)?)
                }
                (Self::Check, _) => rtreecheck(host, args)?,
                (Self::Match(callback), _) => return geom_callback(callback, args, ctx),
                _ => return Err(DbError::new(ResultCode::ERROR, "wrong number of arguments")),
            };
            ctx.set_result(value);
            Ok(())
        };
        if let Err(error) = evaluate() {
            if error.code == ResultCode::NOMEM && !matches!(self, Self::Check) {
                ctx.set_error_nomem();
            } else {
                ctx.set_error(error);
            }
        }
    }
}

/// Connection-owned registration.
pub trait Registry {
    type Host: SqlHost;

    /// `Any` registers UTF-8, UTF-16LE, then UTF-16BE, stopping at the first
    /// failure without undoing earlier installs. Every installed overload
    /// holds a reference to the shared destructor until replacement or
    /// removal. On failure, drop the registration's reference, so destruction
    /// is immediate only if no installed overload retains it.
    fn register_scalar(
        &mut self,
        name: &[u8],
        arity: i16,
        encoding: FunctionEncoding,
        scalar: RtreeScalar,
        destructor: Option<Arc<FuncDestructor>>,
    ) -> DbResult<()>;

    fn register_module(&mut self, name: &[u8], module: RtreeModule<Self::Host>) -> DbResult<()>;
}

pub fn sqlite3_rtree_init<R: Registry>(registry: &mut R) -> DbResult<()> {
    let utf8 = FunctionEncoding::One(Encoding::Utf8);
    registry.register_scalar(b"rtreenode", 2, utf8, RtreeScalar::Node, None)?;
    registry.register_scalar(b"rtreedepth", 1, utf8, RtreeScalar::Depth, None)?;
    registry.register_scalar(b"rtreecheck", -1, utf8, RtreeScalar::Check, None)?;
    for (name, coordinate_type) in [
        (b"rtree".as_slice(), CoordType::Real32),
        (b"rtree_i32".as_slice(), CoordType::Int32),
    ] {
        registry.register_module(
            name,
            RtreeModule {
                coordinate_type,
                integrity: rtree_integrity_named::<R::Host>,
            },
        )?;
    }
    Ok(())
}

pub fn sqlite3_rtree_geometry_callback(
    registry: &mut impl Registry,
    name: &[u8],
    callback: Arc<GeometryCallback>,
) -> DbResult<()> {
    registry.register_scalar(
        name,
        -1,
        FunctionEncoding::Any,
        RtreeScalar::Match(RtreeGeomCallback::Geometry(callback)),
        None,
    )
}

pub fn sqlite3_rtree_query_callback(
    registry: &mut impl Registry,
    name: &[u8],
    callback: Arc<QueryCallback>,
    destructor: Option<FuncDestructor>,
) -> DbResult<()> {
    registry.register_scalar(
        name,
        -1,
        FunctionEncoding::Any,
        RtreeScalar::Match(RtreeGeomCallback::Query(callback)),
        // Only the registration owns this destructor, not its MATCH results.
        destructor.map(Arc::new),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FilterArg, ScanStep, SqlParam, CORRUPT_VTAB, RTREE_MAXCELLS};
    use core::malloc::{global_heap, AllocationFault};
    use core::sqliteint::{FuncDef, FuncDefHash, FunctionImplementation, FunctionRegistry};
    use core::vdbemem::{Mem, ValueSettings};
    use std::collections::BTreeMap;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Statement {
        Aux,
        Table { step_error: Option<ResultCode> },
        Node,
        Rowid,
        Parent,
        RowCount { step_error: Option<ResultCode> },
        ParentCount,
        PageSize,
        Write,
    }

    struct TestHost {
        nodes: BTreeMap<i64, Vec<u8>>,
        rowids: BTreeMap<i64, Value>,
        parents: BTreeMap<i64, i64>,
        coord: Value,
        encoding: Encoding,
        probe_failure: Option<ResultCode>,
        probe_finalize_failure: Option<ResultCode>,
        row_count_failure: Option<ResultCode>,
        latch_count_error: bool,
        extended_result_codes: bool,
        aux_failure: Option<ResultCode>,
        table_prepare_failure: Option<DbError>,
        table_columns: usize,
        aux_columns: usize,
        statements: usize,
        prepared: Vec<Vec<u8>>,
    }

    impl Default for TestHost {
        fn default() -> Self {
            Self {
                nodes: BTreeMap::new(),
                rowids: BTreeMap::new(),
                parents: BTreeMap::new(),
                coord: Value::Integer(0),
                encoding: Encoding::Utf8,
                probe_failure: None,
                probe_finalize_failure: None,
                row_count_failure: None,
                latch_count_error: true,
                extended_result_codes: false,
                aux_failure: None,
                table_prepare_failure: None,
                table_columns: 3,
                aux_columns: 2,
                statements: 0,
                prepared: Vec::new(),
            }
        }
    }

    impl SqlHost for TestHost {
        type Statement = Statement;
        type Blob = i64;

        fn token_length(&self, sql: &[u8]) -> usize {
            sql.len()
        }

        fn declare_rtree(&mut self, _: &[u8]) -> DbResult<()> {
            Ok(())
        }

        fn execute_batch(&mut self, _: &[u8]) -> DbResult<()> {
            Ok(())
        }

        fn prepare(&mut self, sql: &[u8], mode: Prepare) -> DbResult<Statement> {
            let sql = std::str::from_utf8(sql).unwrap();
            self.prepared.push(sql.as_bytes().to_vec());
            let stmt = if matches!(mode, Prepare::PersistentNoVtab) {
                Statement::Write
            } else if sql.ends_with("_rowid'") && sql.starts_with("SELECT * ") {
                if let Some(code) = self.aux_failure {
                    return Err(DbError::new(code, "rowid metadata"));
                }
                Statement::Aux
            } else if sql.starts_with("SELECT * ") {
                if let Some(error) = &self.table_prepare_failure {
                    return Err(error.clone());
                }
                Statement::Table { step_error: None }
            } else if sql.starts_with("SELECT data ") {
                Statement::Node
            } else if sql.starts_with("SELECT nodeno ") {
                Statement::Rowid
            } else if sql.starts_with("SELECT parentnode ") {
                Statement::Parent
            } else if sql.starts_with("SELECT count(") && sql.ends_with("_rowid'") {
                Statement::RowCount { step_error: None }
            } else if sql.starts_with("SELECT count(") && sql.ends_with("_parent'") {
                Statement::ParentCount
            } else if sql.starts_with("PRAGMA ") {
                Statement::PageSize
            } else {
                panic!("unexpected SQL: {sql}");
            };
            self.statements += 1;
            Ok(stmt)
        }

        fn step(
            &mut self,
            stmt: &mut Statement,
            params: &[SqlParam<'_>],
        ) -> DbResult<Option<Vec<Value>>> {
            let key = || match params {
                [SqlParam::Integer(id)] => id,
                _ => panic!("missing shadow-table key"),
            };
            let row = match stmt {
                Statement::Table { step_error } => {
                    if let Some(code) = self.probe_failure {
                        *step_error = Some(code);
                        return Err(DbError::new(code, "virtual table probe"));
                    }
                    return Ok(Some(vec![Value::Integer(1), self.coord.clone()]));
                }
                Statement::Node => self.nodes.get(key()).cloned().map(Value::Blob),
                Statement::Parent => self.parents.get(key()).copied().map(Value::Integer),
                Statement::Rowid => self.rowids.get(key()).cloned(),
                Statement::ParentCount => Some(Value::Integer(self.parents.len() as i64)),
                Statement::RowCount { step_error } => {
                    if let Some(code) = self.row_count_failure {
                        if self.latch_count_error {
                            *step_error = Some(code);
                        }
                        return Err(DbError::new(code, "rowid count"));
                    }
                    Some(Value::Integer(self.rowids.len() as i64))
                }
                Statement::PageSize => Some(Value::Integer(4096)),
                _ => panic!("unexpected step of {stmt:?}"),
            };
            Ok(row.map(|value| vec![value]))
        }

        fn reset(&mut self, _: &mut Statement) -> DbResult<()> {
            Ok(())
        }

        fn finalize(&mut self, stmt: Statement) -> DbResult<()> {
            self.statements -= 1;
            let error = match stmt {
                Statement::Table { step_error } => step_error.or(self.probe_finalize_failure),
                Statement::RowCount { step_error } => step_error,
                _ => None,
            };
            if let Some(code) = error {
                return Err(DbError::new(
                    self.mask_statement_code(code),
                    "finalized statement",
                ));
            }
            Ok(())
        }

        fn mask_statement_code(&self, code: ResultCode) -> ResultCode {
            if self.extended_result_codes {
                code
            } else {
                code.primary()
            }
        }

        fn database_encoding(&self) -> Encoding {
            self.encoding
        }

        fn column_count(&self, stmt: &Statement) -> usize {
            match stmt {
                Statement::Table { .. } => self.table_columns,
                Statement::Aux => self.aux_columns,
                _ => panic!("unexpected metadata for {stmt:?}"),
            }
        }

        fn column_name<'a>(&'a self, _: &'a Statement, _: usize) -> DbResult<Option<&'a [u8]>> {
            panic!("integrity probes must not read column names")
        }

        fn last_insert_rowid(&self) -> i64 {
            panic!("unexpected last insert rowid")
        }

        fn has_table(&mut self, _: &[u8], _: &[u8]) -> DbResult<bool> {
            Ok(false)
        }

        fn open_node_blob(&mut self, _: &[u8], _: &[u8], id: i64) -> DbResult<i64> {
            Ok(id)
        }

        fn reopen_node_blob(&mut self, blob: &mut i64, id: i64) -> DbResult<()> {
            *blob = id;
            Ok(())
        }

        fn blob_len(&self, blob: &i64) -> usize {
            self.nodes[blob].len()
        }

        fn read_blob(&mut self, blob: &mut i64, out: &mut [u8]) -> DbResult<()> {
            out.copy_from_slice(&self.nodes[blob]);
            Ok(())
        }

        fn close_blob(&mut self, _: i64) {}
    }

    fn node(depth: u16, cells: &[(i64, i32, i32)]) -> Vec<u8> {
        let mut data = depth.to_be_bytes().to_vec();
        data.extend_from_slice(&(cells.len() as u16).to_be_bytes());
        for &(id, lo, hi) in cells {
            data.extend_from_slice(&id.to_be_bytes());
            data.extend_from_slice(&lo.to_be_bytes());
            data.extend_from_slice(&hi.to_be_bytes());
        }
        data
    }

    fn mem(value: Value) -> Mem<'static> {
        Mem::from_value(value, ValueSettings::default())
    }

    fn sql_check(host: &mut TestHost) -> DbResult<Value> {
        rtreecheck(host, &[mem(text_value(b"r".to_vec())).callback_value()])
    }

    #[test]
    fn integrity_reports_bounds_mappings_and_counts_in_walk_order() {
        let mut host = TestHost {
            nodes: BTreeMap::from([(1, node(1, &[(2, -10, 2)])), (2, node(0, &[(-7, -8, 1)]))]),
            rowids: BTreeMap::from([(-7, Value::Integer(2))]),
            parents: BTreeMap::from([(2, 1)]),
            table_columns: 4,
            aux_columns: 3,
            ..TestHost::default()
        };
        assert_eq!(sql_check(&mut host).unwrap(), text_value(b"ok".to_vec()));
        assert_eq!(host.statements, 0);

        host.nodes.insert(2, node(0, &[(-7, -11, -12)]));
        host.parents.insert(2, -99);
        host.rowids.clear();
        host.parents.insert(3, 1);
        let db = mem(text_value(b"s'x".to_vec()));
        let tab = mem(text_value(b"a'b\0ignored".to_vec()));
        let report = b"Found (2 -> -99) in %_parent table, expected (2 -> 1)\n\
            Dimension 0 of cell 0 on node 2 is corrupt\n\
            Dimension 0 of cell 0 on node 2 is corrupt relative to parent\n\
            Mapping (-7 -> 2) missing from %_rowid table\n\
            Wrong number of entries in %_rowid table - expected 1, actual 0\n\
            Wrong number of entries in %_parent table - expected 1, actual 2";
        assert_eq!(
            rtreecheck(&mut host, &[db.callback_value(), tab.callback_value()]).unwrap(),
            text_value(report.to_vec()),
        );
        assert!(host
            .prepared
            .iter()
            .any(|sql| sql == b"SELECT * FROM 's''x'.'a''b'"));
        assert_eq!(host.statements, 0);

        let mut tree = Rtree::create(
            &mut host,
            CoordType::Int32,
            b"s'x",
            b"a'b",
            &[b"id", b"lo", b"hi", b"+aux"],
        )
        .unwrap();
        let expected = [b"In RTree s'x.a'b:\n", report.as_slice()].concat();
        assert_eq!(rtree_integrity(&mut host, &tree).unwrap(), Some(expected));
        host.table_prepare_failure = Some(DbError::new(ResultCode::ERROR, "no such table"));
        let error = rtree_integrity(&mut host, &tree).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"no such table");
        tree.disconnect(&mut host);
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_validates_headers_and_caps_the_corruption_report() {
        let mut host = TestHost::default();
        for (root, expected) in [
            (None, "Node 1 missing from database"),
            (Some(vec![0; 3]), "Node 1 is too small (3 bytes)"),
            (
                Some(vec![0, 0, 0, 1]),
                "Node 1 is too small for cell count of 1 (4 bytes)",
            ),
            (Some(node(41, &[])), "Rtree depth out of range (41)"),
            (Some(node(40, &[])), "ok"),
        ] {
            host.nodes.clear();
            if let Some(root) = root {
                host.nodes.insert(1, root);
            }
            assert_eq!(
                sql_check(&mut host).unwrap(),
                text_value(expected.as_bytes().to_vec())
            );
        }
        let cells: Vec<_> = (0..101).map(|id| (id, 0, 1)).collect();
        host.nodes.insert(1, node(0, &cells));
        let Value::Text { bytes, .. } = sql_check(&mut host).unwrap() else {
            panic!("expected report text");
        };
        let lines: Vec<_> = bytes.split(|&byte| byte == b'\n').collect();
        assert_eq!(lines.len(), 100);
        assert_eq!(lines[99], b"Mapping (99 -> 1) missing from %_rowid table");
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_keeps_sql_errors_distinct_from_corruption_reports() {
        let mut host = TestHost {
            table_columns: 2,
            aux_failure: Some(ResultCode::ERROR),
            ..TestHost::default()
        };
        assert_eq!(
            sql_check(&mut host).unwrap(),
            text_value(b"Schema corrupt or not an rtree".to_vec()),
        );
        host.aux_failure = Some(ResultCode::NOMEM);
        assert_eq!(sql_check(&mut host).unwrap_err().code, ResultCode::NOMEM);
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_uses_probe_widths_without_names_or_stepping_the_auxiliary_probe() {
        let mut root = node(0, &[(1, -5, 6)]);
        root.extend_from_slice(&4i32.to_be_bytes());
        root.extend_from_slice(&3i32.to_be_bytes());
        let mut host = TestHost {
            nodes: BTreeMap::from([(1, root)]),
            rowids: BTreeMap::from([(1, Value::Integer(1))]),
            table_columns: 7,
            aux_columns: 4,
            ..TestHost::default()
        };
        assert_eq!(
            sql_check(&mut host).unwrap(),
            text_value(b"Dimension 1 of cell 0 on node 1 is corrupt".to_vec())
        );
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn real32_integrity_probe_checks_negative_float_bounds() {
        let lo = (-5.0f32).to_bits() as i32;
        let hi = (-2.0f32).to_bits() as i32;
        let mut host = TestHost {
            coord: Value::Real(-5.0),
            nodes: BTreeMap::from([(1, node(0, &[(1, lo, hi)]))]),
            rowids: BTreeMap::from([(1, Value::Integer(1))]),
            ..TestHost::default()
        };
        assert_eq!(sql_check(&mut host).unwrap(), text_value(b"ok".to_vec()));
        host.nodes.insert(1, node(0, &[(1, hi, lo)]));
        assert_eq!(
            sql_check(&mut host).unwrap(),
            text_value(b"Dimension 0 of cell 0 on node 1 is corrupt".to_vec())
        );
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_coerces_utf16be_blob_mappings() {
        let mut host = TestHost {
            encoding: Encoding::Utf16Be,
            nodes: BTreeMap::from([(1, node(0, &[(7, 0, 1)]))]),
            rowids: BTreeMap::from([(7, Value::Blob(b"\x001".to_vec()))]),
            ..TestHost::default()
        };
        assert_eq!(sql_check(&mut host).unwrap(), text_value(b"ok".to_vec()));
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_probe_uses_the_effective_finalized_code() {
        let mut host = TestHost {
            probe_failure: Some(CORRUPT_VTAB),
            ..TestHost::default()
        };
        assert_eq!(
            sql_check(&mut host).unwrap(),
            text_value(b"Node 1 missing from database".to_vec()),
        );
        assert_eq!(host.statements, 0);

        host.prepared.clear();
        host.extended_result_codes = true;
        let error = sql_check(&mut host).unwrap_err();
        assert_eq!(error.code, CORRUPT_VTAB);
        assert_eq!(error.message_bytes(), b"database disk image is malformed");
        assert_eq!(host.prepared.len(), 2);
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_count_propagates_finalized_corruption() {
        let mut host = TestHost {
            nodes: BTreeMap::from([(1, node(0, &[]))]),
            row_count_failure: Some(CORRUPT_VTAB),
            ..TestHost::default()
        };
        assert_eq!(sql_check(&mut host).unwrap_err().code, ResultCode::CORRUPT);
        assert_eq!(host.statements, 0);
    }

    #[test]
    fn integrity_count_normalizes_unlatched_oom_before_applying_the_connection_mask() {
        const IOERR_READ: ResultCode = ResultCode(ResultCode::IOERR.0 | (1 << 8));
        let mut host = TestHost {
            nodes: BTreeMap::from([(1, node(0, &[]))]),
            latch_count_error: false,
            ..TestHost::default()
        };
        for (extended, io_error) in [(false, ResultCode::IOERR), (true, IOERR_READ)] {
            host.extended_result_codes = extended;
            for (step_code, expected, message) in [
                (ResultCode::IOERR_NOMEM, ResultCode::NOMEM, "out of memory"),
                (IOERR_READ, io_error, "disk I/O error"),
            ] {
                host.row_count_failure = Some(step_code);
                assert_eq!(
                    sql_check(&mut host).unwrap_err(),
                    DbError::new(expected, message)
                );
                assert_eq!(host.statements, 0);
            }
        }
    }

    #[test]
    fn integrity_finalize_overrides_report_failure_except_for_exact_corrupt_probe() {
        fn check_with_failed_report(
            host: &mut TestHost,
            message: &[u8],
        ) -> DbResult<Option<Vec<u8>>> {
            struct RestoreFault(Option<AllocationFault>);
            impl Drop for RestoreFault {
                fn drop(&mut self) {
                    global_heap().set_allocation_fault(self.0.take());
                }
            }

            let thread = std::thread::current().id();
            let allocation = message.len() + 1; // Formatted text including its terminator.
            let failures = Arc::new(AtomicUsize::new(0));
            let seen = Arc::clone(&failures);
            let restore = RestoreFault(global_heap().set_allocation_fault(Some(Arc::new(
                move |size| {
                    if std::thread::current().id() == thread && size == allocation {
                        seen.fetch_add(1, Ordering::Relaxed);
                        return true;
                    }
                    false
                },
            ))));
            let result = rtree_check_table(
                host,
                Table {
                    schema: Some(b"main"),
                    name: Some(b"report_fault"),
                },
            );
            drop(restore);
            assert_eq!(failures.load(Ordering::Relaxed), 1);
            assert_eq!(host.statements, 0);
            result
        }

        let mut host = TestHost {
            nodes: BTreeMap::from([(1, node(0, &[]))]),
            rowids: BTreeMap::from([(1, Value::Integer(1))]),
            ..TestHost::default()
        };
        assert_eq!(
            check_with_failed_report(
                &mut host,
                b"Wrong number of entries in %_rowid table - expected 0, actual 1",
            )
            .unwrap(),
            None
        );

        host.table_columns = 2;
        let schema_error = b"Schema corrupt or not an rtree";
        assert_eq!(
            check_with_failed_report(&mut host, schema_error).unwrap(),
            None
        );
        host.probe_finalize_failure = Some(ResultCode::CORRUPT);
        assert_eq!(
            check_with_failed_report(&mut host, schema_error)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
    }

    struct RegisteredScalar {
        name: Vec<u8>,
        arity: i16,
        encoding: FunctionEncoding,
        function: RtreeScalar,
    }

    impl RegisteredScalar {
        fn definition(&self, make_host: impl Fn() -> TestHost + Send + Sync + 'static) -> FuncDef {
            let function = self.function.clone();
            FuncDef {
                name: self.name.clone().into(),
                arity: self.arity,
                encoding: Encoding::Utf8,
                flags: 0,
                implementation: FunctionImplementation::Scalar(Arc::new(move |ctx, args| {
                    function.call(&mut make_host(), ctx, args);
                })),
                destructor: None,
            }
        }
    }

    #[derive(Default)]
    struct TestRegistry {
        scalars: Vec<RegisteredScalar>,
        modules: Vec<(Vec<u8>, RtreeModule<TestHost>)>,
        calls: Vec<Vec<u8>>,
        reject: Option<&'static [u8]>,
        functions: FunctionRegistry,
        builtins: FuncDefHash,
        active_statements: bool,
    }

    impl TestRegistry {
        fn register(&mut self, name: &[u8]) -> DbResult<()> {
            self.calls.push(name.to_vec());
            if self.reject == Some(name) {
                return Err(DbError::new(ResultCode::BUSY, "registry busy"));
            }
            Ok(())
        }
    }

    impl Registry for TestRegistry {
        type Host = TestHost;

        fn register_scalar(
            &mut self,
            name: &[u8],
            arity: i16,
            encoding: FunctionEncoding,
            function: RtreeScalar,
            destructor: Option<Arc<FuncDestructor>>,
        ) -> DbResult<()> {
            self.register(name)?;
            let scalar = RegisteredScalar {
                name: name.to_vec(),
                arity,
                encoding,
                function,
            };
            let mut definition = scalar.definition(TestHost::default);
            definition.destructor = destructor;
            self.functions.create_func(
                &self.builtins,
                definition,
                encoding,
                self.active_statements,
                false,
                || {},
            )?;
            self.scalars.push(scalar);
            Ok(())
        }

        fn register_module(&mut self, name: &[u8], module: RtreeModule<TestHost>) -> DbResult<()> {
            self.register(name)?;
            self.modules.push((name.to_vec(), module));
            Ok(())
        }
    }

    #[test]
    fn initialization_registers_callable_diagnostics_and_stops_on_first_error() {
        let mut registry = TestRegistry {
            reject: Some(b"rtree"),
            ..TestRegistry::default()
        };
        assert_eq!(
            sqlite3_rtree_init(&mut registry).unwrap_err().code,
            ResultCode::BUSY
        );
        let calls: [&[u8]; 4] = [b"rtreenode", b"rtreedepth", b"rtreecheck", b"rtree"];
        assert_eq!(registry.calls, calls);
        assert!(registry.modules.is_empty());
        assert_eq!(
            registry
                .scalars
                .iter()
                .map(|scalar| scalar.arity)
                .collect::<Vec<_>>(),
            [2, 1, -1],
        );
        assert!(registry
            .scalars
            .iter()
            .all(|scalar| scalar.encoding == FunctionEncoding::One(Encoding::Utf8)));
        let mut out = Mem::default();
        let data = mem(Value::Blob(node(5, &[])));
        out.call_scalar(
            &registry.scalars[1].definition(TestHost::default),
            &[data.callback_value()],
            None,
        )
        .unwrap();
        assert_eq!(out.into_value().unwrap(), Value::Integer(5));

        let mut registry = TestRegistry::default();
        sqlite3_rtree_init(&mut registry).unwrap();
        assert_eq!(registry.modules[0].0, b"rtree");
        assert_eq!(registry.modules[0].1.coordinate_type, CoordType::Real32);
        assert_eq!(registry.modules[1].0, b"rtree_i32");
        assert_eq!(registry.modules[1].1.coordinate_type, CoordType::Int32);
    }

    #[test]
    fn registered_integrity_scalar_reports_code_only_errors() {
        let mut registry = TestRegistry::default();
        sqlite3_rtree_init(&mut registry).unwrap();
        let name = mem(text_value(b"missing".to_vec()));
        let mut out = Mem::default();
        for (code, nested, expected) in [
            (
                ResultCode::ERROR,
                "no such table: main.missing",
                "SQL logic error",
            ),
            (
                ResultCode::NOMEM,
                "prepare allocation failed",
                "out of memory",
            ),
        ] {
            let check = registry.scalars[2].definition(move || TestHost {
                table_prepare_failure: Some(DbError::new(code, nested)),
                ..TestHost::default()
            });
            let error = out
                .call_scalar(&check, &[name.callback_value()], None)
                .unwrap_err();
            assert_eq!(error.code, code);
            assert_eq!(error.message_bytes(), expected.as_bytes());
        }

        let check = registry.scalars[2].definition(TestHost::default);
        let error = out.call_scalar(&check, &[], None).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"wrong number of arguments to function rtreecheck()",
        );
    }

    #[test]
    fn registered_geometry_returns_a_typed_snapshot_for_the_match_cursor() {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = calls.clone();
        let mut registry = TestRegistry::default();
        sqlite3_rtree_geometry_callback(
            &mut registry,
            b"within",
            Arc::new(move |input, _| {
                assert_eq!(input.parameters, &[42.5, 0.0]);
                assert_eq!(input.sql_parameters[0].value, text_value(b"42.5".to_vec()));
                assert_eq!(input.sql_parameters[1].value, Value::Null);
                assert_eq!(input.coords, &[-5.0, 6.0]);
                seen.fetch_add(1, Ordering::Relaxed);
                Ok(true)
            }),
        )
        .unwrap();
        let scalar = &registry.scalars[0];
        assert_eq!((scalar.arity, scalar.encoding), (-1, FunctionEncoding::Any));
        let mut out = Mem::default();
        {
            let text = mem(text_value(b"42.5".to_vec()));
            let null = Mem::default();
            out.call_scalar(
                &scalar.definition(TestHost::default),
                &[text.callback_value(), null.callback_value()],
                None,
            )
            .unwrap();
        }
        assert!(out.is_null());
        assert_eq!(calls.load(Ordering::Relaxed), 0);
        scan_match(&out);
        assert_eq!(calls.load(Ordering::Relaxed), 1);
    }

    fn scan_match(out: &Mem<'_>) {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(
            &mut host,
            CoordType::Int32,
            b"main",
            b"r",
            &[b"id", b"lo", b"hi"],
        )
        .unwrap();
        let mut root = node(0, &[(1, -5, 6)]);
        root.resize(4 + 16 * RTREE_MAXCELLS, 0);
        host.nodes.insert(1, root);
        let mut cursor = tree.open();
        out.with_pointer(RTREE_MATCH_ARG_TAG, |arg: &RtreeMatchArg| {
            let ScanStep::Callback(callback) = tree
                .filter(&mut host, &mut cursor, 2, b"F/", &[FilterArg::Match(arg)])
                .unwrap()
            else {
                panic!("expected a suspended MATCH scan");
            };
            callback.invoke();
        })
        .unwrap();
        assert!(matches!(
            tree.resume(&mut host, &mut cursor).unwrap(),
            ScanStep::Ready
        ));
        assert_eq!(tree.rowid(&mut host, &mut cursor).unwrap(), 1);
        cursor.cleanup().invoke();
        tree.close(&mut host, &mut cursor).unwrap();
        tree.disconnect(&mut host);
    }

    #[test]
    fn registered_query_observes_owned_argument_metadata() {
        let mut registry = TestRegistry::default();
        sqlite3_rtree_query_callback(
            &mut registry,
            b"score",
            Arc::new(|input, _, _| {
                let [bound, tagged, null, pointer] = input.geometry.sql_parameters else {
                    panic!("expected four MATCH arguments");
                };
                assert_eq!(input.geometry.parameters, &[42.0, 7.0, 0.0, 0.0]);
                assert_eq!(bound.value, Value::Integer(42));
                assert!(bound.from_bind);
                assert_eq!(bound.subtype, None);
                assert_eq!(
                    tagged.value,
                    Value::Text {
                        bytes: b"7\0".to_vec(),
                        encoding: Encoding::Utf16Le,
                    },
                );
                assert_eq!(tagged.encoding, Encoding::Utf16Le);
                assert!(!tagged.from_bind);
                assert_eq!(tagged.subtype, Some(b'J'));
                assert_eq!(null.value, Value::Null);
                assert!(null.from_bind);
                assert_eq!(null.subtype, None);
                assert_eq!(pointer.value, Value::Null);
                assert_eq!(pointer.subtype, None);
                Ok(())
            }),
            None,
        )
        .unwrap();
        let mut out = Mem::default();
        {
            let bound = Mem::from_bound_value(Value::Integer(42), ValueSettings::default());
            let mut tagged = mem(Value::Text {
                bytes: b"7\0".to_vec(),
                encoding: Encoding::Utf16Le,
            });
            tagged.set_subtype(Some(b'J'));
            let mut null = Mem::from_bound_value(Value::Null, ValueSettings::default());
            null.set_subtype(Some(b'N'));
            let mut pointer = Mem::default();
            pointer.set_pointer(1u8, b"test", None).unwrap();
            out.call_scalar(
                &registry.scalars[0].definition(TestHost::default),
                &[
                    bound.callback_value(),
                    tagged.callback_value(),
                    null.callback_value(),
                    pointer.callback_value(),
                ],
                None,
            )
            .unwrap();
        }
        scan_match(&out);
    }

    #[test]
    fn query_destructor_belongs_to_registration_not_match_value() {
        let dropped = Arc::new(AtomicUsize::new(0));
        let destructor = || {
            let dropped = dropped.clone();
            FuncDestructor::new(move || {
                dropped.fetch_add(1, Ordering::Relaxed);
            })
        };
        let mut registry = TestRegistry {
            reject: Some(b"score"),
            ..TestRegistry::default()
        };
        let callback: Arc<QueryCallback> =
            Arc::new(|_, _, _| panic!("registration must not score"));
        assert_eq!(
            sqlite3_rtree_query_callback(
                &mut registry,
                b"score",
                callback.clone(),
                Some(destructor())
            )
            .unwrap_err()
            .code,
            ResultCode::BUSY,
        );
        assert_eq!(dropped.load(Ordering::Relaxed), 1);

        registry.reject = None;
        sqlite3_rtree_query_callback(&mut registry, b"score", callback, Some(destructor()))
            .unwrap();
        let def = registry.scalars[0].definition(TestHost::default);
        let mut result = Mem::default();
        result.call_scalar(&def, &[], None).unwrap();
        drop(def);
        assert_eq!(dropped.load(Ordering::Relaxed), 1);
        drop(registry);
        assert_eq!(dropped.load(Ordering::Relaxed), 2);
        assert_eq!(
            result.with_pointer::<RtreeMatchArg, _>(RTREE_MATCH_ARG_TAG, |_| true),
            Some(true),
        );
        drop(result);
        assert_eq!(dropped.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn partial_any_registration_keeps_the_utf8_callback_and_its_destructor() {
        let mut registry = TestRegistry::default();
        registry
            .register_scalar(
                b"score",
                -1,
                FunctionEncoding::One(Encoding::Utf16Le),
                RtreeScalar::Depth,
                None,
            )
            .unwrap();
        registry.active_statements = true;
        let drops = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&drops);
        let error = sqlite3_rtree_query_callback(
            &mut registry,
            b"score",
            Arc::new(|_, _, _| Ok(())),
            Some(FuncDestructor::new(move || {
                seen.fetch_add(1, Ordering::Relaxed);
            })),
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        let mut result = Mem::default();
        {
            let mut functions = registry.functions.application_functions();
            let existing = functions.next().unwrap();
            assert_eq!(existing.encoding, Encoding::Utf16Le);
            let installed = functions.next().unwrap();
            assert_eq!(installed.encoding, Encoding::Utf8);
            assert!(functions.next().is_none());

            let data = mem(Value::Blob(node(5, &[])));
            result
                .call_scalar(existing, &[data.callback_value()], None)
                .unwrap();
            assert_eq!(result.int_value(), 5);
            result.call_scalar(installed, &[], None).unwrap();
        }
        assert_eq!(
            result.with_pointer::<RtreeMatchArg, _>(RTREE_MATCH_ARG_TAG, |_| true),
            Some(true)
        );
        drop(registry);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        drop(result);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }
}
