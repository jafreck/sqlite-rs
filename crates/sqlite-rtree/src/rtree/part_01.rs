#![forbid(unsafe_code)]

use core::printf::{sqlite3_mprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    ConflictAction, DbError, DbResult, Encoding, IntegerParse, ResultCode, Value,
};
use core::util::{atof, atoi64};
use core::vdbemem::{FunctionValue, Mem, ValueSettings};
use std::any::Any;
use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::Arc;

pub const RTREE_MAX_DIMENSIONS: usize = 5;
pub const RTREE_MAX_AUX_COLUMN: usize = 100;
pub const RTREE_MAX_DEPTH: usize = 40;
pub const RTREE_MAXCELLS: usize = 51;
pub const RTREE_DEFAULT_ROWEST: i64 = 1_048_576;
pub const RTREE_MIN_ROWEST: i64 = 100;
pub const RTREE_CHECK_MAX_ERROR: usize = 100;
pub const CORRUPT_VTAB: ResultCode = ResultCode(ResultCode::CORRUPT.0 | (1 << 8));
pub const LOCKED_VTAB: ResultCode = ResultCode(ResultCode::LOCKED.0 | (2 << 8));

const HEADER: usize = 4;
const MAX_COORDS: usize = RTREE_MAX_DIMENSIONS * 2;
const RTREE_CACHE_SZ: usize = 5;
const ROOT: i64 = 1;
const MIN_NODE_SIZE: usize = 512 - 64;

pub type RtreeDValue = f64;
pub type RtreeValue = f32;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum CoordType {
    Real32 = 0,
    Int32 = 1,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum RtreeCoord {
    Real(RtreeValue),
    Integer(i32),
}

impl RtreeCoord {
    fn from_bits(kind: CoordType, bits: u32) -> Self {
        match kind {
            CoordType::Real32 => Self::Real(f32::from_bits(bits)),
            CoordType::Int32 => Self::Integer(bits as i32),
        }
    }

    fn bits(self) -> u32 {
        match self {
            Self::Real(value) => value.to_bits(),
            Self::Integer(value) => value as u32,
        }
    }

    pub fn wide(self) -> RtreeDValue {
        match self {
            Self::Real(value) => f64::from(value),
            Self::Integer(value) => f64::from(value),
        }
    }

    fn value(self) -> Value {
        match self {
            Self::Real(value) if value.is_nan() => Value::Null,
            Self::Real(value) => Value::Real(f64::from(value)),
            Self::Integer(value) => Value::Integer(i64::from(value)),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct RtreeCell {
    pub id: i64,
    pub coords: [RtreeCoord; MAX_COORDS],
}

impl RtreeCell {
    fn new(kind: CoordType, id: i64) -> Self {
        Self {
            id,
            coords: [RtreeCoord::from_bits(kind, 0); MAX_COORDS],
        }
    }
}

fn corrupt() -> DbError {
    DbError::new(CORRUPT_VTAB, "database disk image is malformed")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut result = Vec::new();
    append(&mut result, bytes)?;
    Ok(result)
}

fn append(out: &mut Vec<u8>, bytes: &[u8]) -> DbResult<()> {
    out.try_reserve(bytes.len())?;
    out.extend_from_slice(bytes);
    Ok(())
}

fn zero_bytes(len: usize) -> DbResult<Vec<u8>> {
    let mut result = Vec::new();
    result.try_reserve_exact(len)?;
    result.resize(len, 0);
    Ok(result)
}

fn read_int16(input: &[u8]) -> u16 {
    u16::from_be_bytes([input[0], input[1]])
}

fn read_int64(input: &[u8]) -> i64 {
    let (bytes, _) = input.split_first_chunk().expect("validated cell id");
    i64::from_be_bytes(*bytes)
}

fn read_coord(kind: CoordType, input: &[u8]) -> RtreeCoord {
    let (bytes, _) = input.split_first_chunk().expect("validated coordinate");
    RtreeCoord::from_bits(kind, u32::from_be_bytes(*bytes))
}

fn write_int16(out: &mut [u8], value: u16) {
    out[..2].copy_from_slice(&value.to_be_bytes());
}

fn write_int64(out: &mut [u8], value: i64) {
    out[..8].copy_from_slice(&value.to_be_bytes());
}

fn write_coord(out: &mut [u8], value: RtreeCoord) {
    out[..4].copy_from_slice(&value.bits().to_be_bytes());
}

fn sql_int(value: &Value, blob_encoding: Encoding) -> i64 {
    let (bytes, encoding) = match value {
        Value::Integer(n) | Value::IntReal(n) => return *n,
        Value::Real(n) => return *n as i64,
        Value::Text { bytes, encoding } => (bytes.as_slice(), *encoding),
        Value::Blob(bytes) | Value::BlobWithZeros { prefix: bytes, .. } => {
            (bytes.as_slice(), blob_encoding)
        }
        Value::Null | Value::NoChange | Value::ZeroBlob(_) => return 0,
    };
    match atoi64(bytes, encoding) {
        IntegerParse::Exact(n)
        | IntegerParse::TrailingText(n)
        | IntegerParse::NotInteger(n)
        | IntegerParse::Overflow(n) => n,
        IntegerParse::PositiveTwoTo63 => i64::MAX,
    }
}

fn parse_real(bytes: &[u8], encoding: Encoding) -> DbResult<(f64, i32)> {
    if encoding == Encoding::Utf8 {
        return Ok(atof(bytes));
    }
    let mut ascii = Vec::new();
    let mut non_ascii = false;
    ascii.try_reserve_exact(bytes.len() / 2)?;
    let low = usize::from(encoding == Encoding::Utf16Be);
    for pair in bytes.as_chunks::<2>().0 {
        if pair[1 - low] != 0 {
            non_ascii = true;
            break;
        }
        ascii.push(pair[low]);
    }
    let (real, flags) = atof(&ascii);
    Ok((
        real,
        if non_ascii && flags > 0 {
            flags | -16
        } else {
            flags
        },
    ))
}

pub fn sql_real(value: FunctionValue<'_>) -> DbResult<f64> {
    value.copy_cell()?.real_value()
}

#[derive(Clone, Copy)]
enum Numeric {
    Integer(i64),
    Real(f64),
    Null,
    Other,
}

fn exact_real_rowid(value: f64) -> Option<i64> {
    let integer = value as i64;
    (value < 9_223_372_036_854_775_808.0 && value == integer as f64).then_some(integer)
}

fn numeric(value: &Value) -> DbResult<Numeric> {
    Ok(match value {
        Value::Integer(n) => Numeric::Integer(*n),
        Value::IntReal(n) => Numeric::Real(*n as f64),
        Value::Real(n) if !n.is_nan() => Numeric::Real(*n),
        Value::Text { bytes, encoding } => {
            let (n, flags) = parse_real(bytes, *encoding)?;
            if flags <= 0 || flags & 0x10 != 0 {
                Numeric::Other
            } else if flags & 2 == 0 {
                match exact_real_rowid(n) {
                    Some(i) if (-(1_i64 << 51)..(1_i64 << 51)).contains(&i) => Numeric::Integer(i),
                    _ => match atoi64(bytes, *encoding) {
                        IntegerParse::Exact(i) => Numeric::Integer(i),
                        _ => Numeric::Real(n),
                    },
                }
            } else {
                Numeric::Real(n)
            }
        }
        Value::Null | Value::NoChange | Value::Real(_) => Numeric::Null,
        _ => Numeric::Other,
    })
}

pub fn rtree_rowid_eq_value(value: &Value) -> DbResult<Option<i64>> {
    if let Value::IntReal(n) = value {
        return Ok(exact_real_rowid(*n as f64).filter(|integer| integer == n));
    }
    Ok(match numeric(value)? {
        Numeric::Integer(n) => Some(n),
        Numeric::Real(n) => exact_real_rowid(n),
        Numeric::Null | Numeric::Other => None,
    })
}

pub fn rtree_value_int32(value: FunctionValue<'_>) -> i32 {
    value
        .int_value()
        .clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32
}

pub fn rtree_value_down(value: RtreeDValue) -> RtreeValue {
    let nearest = value as f32;
    if f64::from(nearest) > value {
        nearest.next_down()
    } else {
        nearest
    }
}

pub fn rtree_value_up(value: RtreeDValue) -> RtreeValue {
    let nearest = value as f32;
    if f64::from(nearest) < value {
        nearest.next_up()
    } else {
        nearest
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Prepare {
    Normal,
    PersistentNoVtab,
}

#[derive(Clone, Copy)]
pub enum SqlParam<'a> {
    Null,
    Integer(i64),
    Blob(&'a [u8]),
    Text(&'a [u8]),
    Value(&'a Value),
    /// Original xUpdate operand, for binding an auxiliary column.
    Cell(FunctionValue<'a>),
}

/// Connection-owned operations used by a virtual table. Statements and BLOBs
/// are owned typed handles; each call is scoped to the invoking SQL connection.
pub trait SqlHost {
    type Statement;
    type Blob;

    fn token_length(&self, sql: &[u8]) -> usize;
    /// Declare the virtual schema with constraint support and innocuous access.
    fn declare_rtree(&mut self, sql: &[u8]) -> DbResult<()>;
    fn execute_batch(&mut self, sql: &[u8]) -> DbResult<()>;
    fn prepare(&mut self, sql: &[u8], mode: Prepare) -> DbResult<Self::Statement>;
    fn step(
        &mut self,
        stmt: &mut Self::Statement,
        params: &[SqlParam<'_>],
    ) -> DbResult<Option<Vec<Value>>>;
    fn reset(&mut self, stmt: &mut Self::Statement) -> DbResult<()>;
    /// Return the statement's final status with the connection's result-code mask applied.
    fn finalize(&mut self, stmt: Self::Statement) -> DbResult<()>;
    /// Apply the same mask to errors from `step` that SQL did not latch in the statement.
    fn mask_statement_code(&self, code: ResultCode) -> ResultCode;
    /// The encoding SQLite attaches to BLOB cells read from database columns.
    fn database_encoding(&self) -> Encoding;
    /// Result width from the prepared statement, without stepping or reading names.
    fn column_count(&self, stmt: &Self::Statement) -> usize;
    fn column_name<'a>(
        &'a self,
        stmt: &'a Self::Statement,
        column: usize,
    ) -> DbResult<Option<&'a [u8]>>;
    fn last_insert_rowid(&self) -> i64;
    fn has_table(&mut self, schema: &[u8], table: &[u8]) -> DbResult<bool>;
    fn open_node_blob(&mut self, schema: &[u8], table: &[u8], id: i64) -> DbResult<Self::Blob>;
    fn reopen_node_blob(&mut self, blob: &mut Self::Blob, id: i64) -> DbResult<()>;
    fn blob_len(&self, blob: &Self::Blob) -> usize;
    fn read_blob(&mut self, blob: &mut Self::Blob, out: &mut [u8]) -> DbResult<()>;
    fn close_blob(&mut self, blob: Self::Blob);
}

fn finish<T>(result: DbResult<T>, cleanup: DbResult<()>) -> DbResult<T> {
    result.and_then(|value| cleanup.map(|()| value))
}

fn run<H: SqlHost>(
    host: &mut H,
    stmt: &mut H::Statement,
    params: &[SqlParam<'_>],
) -> DbResult<Option<Vec<Value>>> {
    let result = host.step(stmt, params);
    finish(result, host.reset(stmt))
}

fn query<H: SqlHost>(
    host: &mut H,
    sql: &[u8],
    args: &[SqlParam<'_>],
) -> DbResult<Option<Vec<Value>>> {
    let mut stmt = host.prepare(sql, Prepare::Normal)?;
    let result = host.step(&mut stmt, args);
    finish(result, host.finalize(stmt))
}

fn quote_name(out: &mut Vec<u8>, name: &[u8], suffix: &[u8]) -> DbResult<()> {
    append(out, b"\"")?;
    for &byte in name {
        if byte == b'"' {
            append(out, b"\"")?;
        }
        append(out, &[byte])?;
    }
    append(out, suffix)?;
    append(out, b"\"")
}

fn qualified(schema: &[u8], table: &[u8], suffix: &[u8]) -> DbResult<Vec<u8>> {
    let mut out = Vec::new();
    quote_name(&mut out, schema, b"")?;
    append(&mut out, b".")?;
    quote_name(&mut out, table, suffix)?;
    Ok(out)
}

fn sql(parts: &[&[u8]]) -> DbResult<Vec<u8>> {
    let mut out = Vec::new();
    for part in parts {
        append(&mut out, part)?;
    }
    Ok(out)
}

fn integer_text(value: i64, storage: &mut [u8; 21]) -> &[u8] {
    let len = core::util::int64_to_text(value, storage).expect("space for signed 64-bit integer");
    &storage[..len]
}

fn get_int_from_stmt(host: &mut impl SqlHost, sql: &[u8]) -> DbResult<Option<i32>> {
    Ok(query(host, sql, &[])?.and_then(|row| {
        row.first()
            .map(|value| sql_int(value, host.database_encoding()) as i32)
    }))
}

fn rtree_token_length(host: &impl SqlHost, arg: &[u8]) -> DbResult<usize> {
    let len = host.token_length(arg);
    if len > arg.len() {
        return Err(misuse("invalid module argument token length"));
    }
    Ok(len)
}

fn column_token<'a>(host: &impl SqlHost, arg: &'a [u8]) -> DbResult<&'a [u8]> {
    Ok(&arg[..rtree_token_length(host, arg)?])
}

fn get_node_size(
    host: &mut impl SqlHost,
    schema: &[u8],
    name: &[u8],
    bytes_per_cell: usize,
    create: bool,
) -> DbResult<usize> {
    if create {
        let mut quoted = Vec::new();
        quote_name(&mut quoted, schema, b"")?;
        let statement = sql(&[b"PRAGMA ", &quoted, b".page_size"])?;
        let page_size = get_int_from_stmt(host, &statement)?.unwrap_or(0);
        if page_size < 512 {
            return Err(corrupt());
        }
        return Ok((page_size as usize - 64).min(HEADER + bytes_per_cell * RTREE_MAXCELLS));
    }
    let node = qualified(schema, name, b"_node")?;
    let statement = sql(&[b"SELECT length(data) FROM ", &node, b" WHERE nodeno = 1"])?;
    let size = get_int_from_stmt(host, &statement)?.unwrap_or(0);
    if size < MIN_NODE_SIZE as i32 {
        let message = sqlite3_mprintf(
            b"undersize RTree blobs in \"%q_node\"",
            &[PrintfArg::Text(Some(name))],
            &mut PrintfContext::default(),
        )?;
        return Err(DbError::from_bytes(CORRUPT_VTAB, copy_bytes(&message)?));
    }
    Ok(size as usize)
}

fn rtree_query_stat1(host: &mut impl SqlHost, schema: &[u8], name: &[u8]) -> DbResult<i64> {
    if !host.has_table(schema, b"sqlite_stat1")? {
        return Ok(RTREE_DEFAULT_ROWEST);
    }
    let mut quoted = Vec::new();
    quote_name(&mut quoted, schema, b"")?;
    let statement = sql(&[
        b"SELECT stat FROM ",
        &quoted,
        b".sqlite_stat1 WHERE tbl = ?1",
    ])?;
    let rowid_table = sql(&[name, b"_rowid"])?;
    let row = query(host, &statement, &[SqlParam::Text(&rowid_table)])?;
    Ok(row
        .and_then(|row| {
            row.first()
                .map(|value| sql_int(value, host.database_encoding()))
        })
        .unwrap_or(RTREE_MIN_ROWEST)
        .max(RTREE_MIN_ROWEST))
}

#[derive(Clone, Copy)]
enum Statement {
    WriteNode,
    DeleteNode,
    ReadRowid,
    WriteRowid,
    DeleteRowid,
    ReadParent,
    WriteParent,
    DeleteParent,
    WriteAux,
}

const N_STATEMENT: usize = Statement::WriteAux as usize;

fn rtree_sql_init<H: SqlHost>(
    host: &mut H,
    schema: &[u8],
    name: &[u8],
    n_aux: usize,
    node_size: usize,
    create: bool,
) -> DbResult<(Vec<H::Statement>, i64)> {
    let rowid = qualified(schema, name, b"_rowid")?;
    let node = qualified(schema, name, b"_node")?;
    let parent = qualified(schema, name, b"_parent")?;
    if create {
        let mut create = sql(&[
            b"CREATE TABLE ",
            &rowid,
            b"(rowid INTEGER PRIMARY KEY,nodeno",
        ])?;
        for i in 0..n_aux {
            append(&mut create, b",a")?;
            append(&mut create, integer_text(i as i64, &mut [0; 21]))?;
        }
        for part in [
            b");CREATE TABLE ",
            node.as_slice(),
            b"(nodeno INTEGER PRIMARY KEY,data);CREATE TABLE ",
            &parent,
            b"(nodeno INTEGER PRIMARY KEY,parentnode);INSERT INTO ",
            &node,
            b" VALUES(1,zeroblob(",
            integer_text(node_size as i64, &mut [0; 21]),
            b"))",
        ] {
            append(&mut create, part)?;
        }
        host.execute_batch(&create)?;
    }

    let estimate = rtree_query_stat1(host, schema, name)?;
    let (insert, mapping): (&[u8], &[u8]) = if n_aux == 0 {
        (b"INSERT OR REPLACE INTO ", b" VALUES(?1, ?2)")
    } else {
        (
            b"INSERT INTO ",
            b"(rowid,nodeno) VALUES(?1,?2) ON CONFLICT(rowid) DO UPDATE SET nodeno=excluded.nodeno",
        )
    };
    let specs: [[&[u8]; 3]; N_STATEMENT] = [
        [b"INSERT OR REPLACE INTO ", &node, b" VALUES(?1, ?2)"],
        [b"DELETE FROM ", &node, b" WHERE nodeno = ?1"],
        [b"SELECT nodeno FROM ", &rowid, b" WHERE rowid = ?1"],
        [insert, &rowid, mapping],
        [b"DELETE FROM ", &rowid, b" WHERE rowid = ?1"],
        [b"SELECT parentnode FROM ", &parent, b" WHERE nodeno = ?1"],
        [b"INSERT OR REPLACE INTO ", &parent, b" VALUES(?1, ?2)"],
        [b"DELETE FROM ", &parent, b" WHERE nodeno = ?1"],
    ];
    let mut statements = Vec::new();
    statements.try_reserve_exact(N_STATEMENT + usize::from(n_aux != 0))?;
    let result = (|| {
        for spec in specs {
            statements.push(host.prepare(&sql(&spec)?, Prepare::PersistentNoVtab)?);
        }
        if n_aux != 0 {
            let mut update = sql(&[b"UPDATE ", &rowid, b" SET "])?;
            for i in 0..n_aux {
                append(&mut update, if i == 0 { b"a" } else { b",a" })?;
                append(&mut update, integer_text(i as i64, &mut [0; 21]))?;
                append(&mut update, b"=?")?;
                append(&mut update, integer_text(i as i64 + 2, &mut [0; 21]))?;
            }
            append(&mut update, b" WHERE rowid=?1")?;
            statements.push(host.prepare(&update, Prepare::PersistentNoVtab)?);
        }
        Ok(())
    })();
    if let Err(error) = result {
        for statement in statements {
            let _ = host.finalize(statement);
        }
        return Err(error);
    }
    Ok((statements, estimate))
}

pub fn rtree_shadow_name(name: &[u8]) -> bool {
    [b"node".as_slice(), b"parent", b"rowid"]
        .iter()
        .any(|suffix| name.eq_ignore_ascii_case(suffix))
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct NodeKey(u64);

struct RtreeNode {
    id: i64,
    parent: Option<NodeKey>,
    refs: usize,
    dirty: bool,
    data: Vec<u8>,
}

impl RtreeNode {
    fn ncell(&self) -> usize {
        usize::from(read_int16(&self.data[2..]))
    }

    fn node_zero(&mut self) {
        self.data[2..].fill(0);
        self.dirty = true;
    }

    fn node_overwrite_cell(&mut self, width: usize, index: usize, cell: &RtreeCell) {
        let offset = HEADER + width * index;
        let bytes = &mut self.data[offset..offset + width];
        write_int64(bytes, cell.id);
        for (pair, &coord) in bytes[8..]
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(&cell.coords)
        {
            write_coord(pair, coord);
        }
        self.dirty = true;
    }

    fn node_insert_cell(&mut self, width: usize, cell: &RtreeCell) -> bool {
        let n = self.ncell();
        if n >= (self.data.len() - HEADER) / width {
            return false;
        }
        self.node_overwrite_cell(width, n, cell);
        write_int16(&mut self.data[2..], (n + 1) as u16);
        true
    }

    fn node_delete_cell(&mut self, width: usize, index: usize) {
        let n = self.ncell();
        let offset = HEADER + width * index;
        self.data
            .copy_within(offset + width..HEADER + width * n, offset);
        write_int16(&mut self.data[2..], (n - 1) as u16);
        self.dirty = true;
    }

    fn node_get_rowid(&self, width: usize, index: usize) -> i64 {
        read_int64(&self.data[HEADER + width * index..])
    }

    fn node_get_coord(
        &self,
        kind: CoordType,
        width: usize,
        index: usize,
        coord: usize,
    ) -> RtreeCoord {
        read_coord(kind, &self.data[HEADER + width * index + 8 + coord * 4..])
    }

    fn node_get_cell(&self, kind: CoordType, width: usize, index: usize) -> RtreeCell {
        let mut cell = RtreeCell::new(kind, self.node_get_rowid(width, index));
        for (coord, out) in cell.coords[..(width - 8) / 4].iter_mut().enumerate() {
            *out = self.node_get_coord(kind, width, index, coord);
        }
        cell
    }

    fn node_rowid_index(&self, width: usize, id: i64) -> DbResult<usize> {
        (0..self.ncell())
            .find(|&index| self.node_get_rowid(width, index) == id)
            .ok_or_else(corrupt)
    }
}

pub struct Rtree<H: SqlHost> {
    schema: Vec<u8>,
    name: Vec<u8>,
    node_name: Vec<u8>,
    kind: CoordType,
    dim: usize,
    n_aux: usize,
    width: usize,
    node_size: usize,
    row_estimate: i64,
    depth: Option<usize>,
    write_transaction: bool,
    n_cursor: usize,
    owner: Arc<()>,
    aux_sql: Option<Vec<u8>>,
    statements: Vec<H::Statement>,
    blob: Option<H::Blob>,
    next_key: u64,
    nodes: HashMap<NodeKey, RtreeNode>,
    by_id: HashMap<i64, NodeKey>,
    deleted: Vec<(NodeKey, usize)>,
}

impl<H: SqlHost> Rtree<H> {
    fn rtree_init(
        host: &mut H,
        kind: CoordType,
        schema: &[u8],
        name: &[u8],
        arguments: &[&[u8]],
        create: bool,
    ) -> DbResult<Self> {
        if arguments.len() < 3 {
            return Err(sql_error("Too few columns for an rtree table"));
        }
        if arguments.len() > RTREE_MAX_AUX_COLUMN {
            return Err(sql_error("Too many columns for an rtree table"));
        }
        let id_token = column_token(host, arguments[0])?;
        let mut declaration = sql(&[b"CREATE TABLE x(", id_token, b" INT"])?;
        let mut n_aux = 0;
        let mut n_coord = 0;
        for arg in &arguments[1..] {
            let (arg, affinity) = if let Some(aux) = arg.strip_prefix(b"+") {
                n_aux += 1;
                (aux, b"".as_slice())
            } else {
                if n_aux != 0 {
                    return Err(sql_error("Auxiliary rtree columns must be last"));
                }
                n_coord += 1;
                (
                    *arg,
                    if kind == CoordType::Int32 {
                        b" INT".as_slice()
                    } else {
                        b" REAL"
                    },
                )
            };
            let token = column_token(host, arg)?;
            append(&mut declaration, b",")?;
            append(&mut declaration, token)?;
            append(&mut declaration, affinity)?;
        }
        append(&mut declaration, b");")?;
        host.declare_rtree(&declaration)?;
        let dim = n_coord / 2;
        if dim == 0 {
            return Err(sql_error("Too few columns for an rtree table"));
        }
        if n_coord > MAX_COORDS {
            return Err(sql_error("Too many columns for an rtree table"));
        }
        if n_coord % 2 != 0 {
            return Err(sql_error("Wrong number of columns for an rtree table"));
        }
        let width = 8 + n_coord * 4;
        let node_size = get_node_size(host, schema, name, width, create)?;
        let node_name = sql(&[name, b"_node"])?;
        let aux_sql = if n_aux != 0 {
            Some(sql(&[
                b"SELECT * FROM ",
                &qualified(schema, name, b"_rowid")?,
                b" WHERE rowid=?1",
            ])?)
        } else {
            None
        };
        let schema_owned = copy_bytes(schema)?;
        let name_owned = copy_bytes(name)?;
        let (statements, row_estimate) =
            rtree_sql_init(host, schema, name, n_aux, node_size, create)?;
        Ok(Self {
            schema: schema_owned,
            name: name_owned,
            node_name,
            kind,
            dim,
            n_aux,
            width,
            node_size,
            row_estimate,
            depth: None,
            write_transaction: false,
            n_cursor: 0,
            owner: Arc::new(()),
            aux_sql,
            statements,
            blob: None,
            next_key: 0,
            nodes: HashMap::new(),
            by_id: HashMap::new(),
            deleted: Vec::new(),
        })
    }

    pub fn create(
        host: &mut H,
        kind: CoordType,
        schema: &[u8],
        name: &[u8],
        columns: &[&[u8]],
    ) -> DbResult<Self> {
        Self::rtree_init(host, kind, schema, name, columns, true)
    }

    pub fn connect(
        host: &mut H,
        kind: CoordType,
        schema: &[u8],
        name: &[u8],
        columns: &[&[u8]],
    ) -> DbResult<Self> {
        Self::rtree_init(host, kind, schema, name, columns, false)
    }

    pub fn schema(&self) -> &[u8] {
        &self.schema
    }

    pub fn name(&self) -> &[u8] {
        &self.name
    }

    pub fn coord_type(&self) -> CoordType {
        self.kind
    }

    pub fn dimensions(&self) -> usize {
        self.dim
    }

    fn run(
        &mut self,
        host: &mut H,
        which: Statement,
        args: &[SqlParam<'_>],
    ) -> DbResult<Option<Vec<Value>>> {
        run(host, &mut self.statements[which as usize], args)
    }

    fn node_blob_reset(&mut self, host: &mut H) {
        if let Some(blob) = self.blob.take() {
            host.close_blob(blob);
        }
    }

    pub fn begin_transaction(&mut self) {
        self.write_transaction = true;
    }

    pub fn end_transaction(&mut self, host: &mut H) {
        self.write_transaction = false;
        self.node_blob_reset(host);
    }

    pub fn rollback(&mut self, host: &mut H) {
        self.end_transaction(host);
    }

    pub fn savepoint(&mut self, host: &mut H, _index: i32) {
        self.node_blob_reset(host);
    }

    pub fn rename(&mut self, host: &mut H, new_name: &[u8]) -> DbResult<()> {
        let mut statement = Vec::new();
        for suffix in [b"_node".as_slice(), b"_parent", b"_rowid"] {
            append(&mut statement, b"ALTER TABLE ")?;
            append(
                &mut statement,
                &qualified(&self.schema, &self.name, suffix)?,
            )?;
            append(&mut statement, b" RENAME TO ")?;
            quote_name(&mut statement, new_name, suffix)?;
            append(&mut statement, b";")?;
        }
        self.node_blob_reset(host);
        // SQLite reconnects the virtual table after a schema rename.
        host.execute_batch(&statement)
    }

    pub fn destroy(&mut self, host: &mut H) -> DbResult<()> {
        let mut statement = Vec::new();
        for suffix in [b"_node".as_slice(), b"_rowid", b"_parent"] {
            append(&mut statement, b"DROP TABLE ")?;
            append(
                &mut statement,
                &qualified(&self.schema, &self.name, suffix)?,
            )?;
            append(&mut statement, b";")?;
        }
        self.node_blob_reset(host);
        host.execute_batch(&statement)?;
        self.disconnect(host);
        Ok(())
    }

    pub fn disconnect(&mut self, host: &mut H) {
        self.end_transaction(host);
        for stmt in self.statements.drain(..) {
            // SQLite ignores finalize errors at disconnect (already seen at step/reset).
            let _ = host.finalize(stmt);
        }
    }

    fn node_reference(&mut self, key: NodeKey) {
        self.nodes.get_mut(&key).expect("live node").refs += 1;
    }

    fn node_hash_insert(&mut self, id: i64, key: NodeKey) -> DbResult<()> {
        if id == 0 || self.by_id.contains_key(&id) {
            return Err(corrupt());
        }
        self.by_id.try_reserve(1)?;
        self.by_id.insert(id, key);
        Ok(())
    }

    fn node_hash_delete(&mut self, id: i64, key: NodeKey) {
        if self.by_id.get(&id) == Some(&key) {
            self.by_id.remove(&id);
        }
    }

    fn node_hash_lookup(&self, id: i64) -> Option<NodeKey> {
        self.by_id.get(&id).copied()
    }

    fn add_node(&mut self, node: RtreeNode) -> DbResult<NodeKey> {
        self.nodes.try_reserve(1)?;
        let key = NodeKey(self.next_key);
        self.next_key = self.next_key.checked_add(1).ok_or_else(corrupt)?;
        if node.id != 0 {
            self.node_hash_insert(node.id, key)?;
        }
        if let Some(parent) = node.parent {
            self.node_reference(parent);
        }
        self.nodes.insert(key, node);
        Ok(key)
    }

    fn node_new(&mut self, parent: Option<NodeKey>) -> DbResult<NodeKey> {
        self.add_node(RtreeNode {
            id: 0,
            parent,
            refs: 1,
            dirty: true,
            data: zero_bytes(self.node_size)?,
        })
    }

    fn node_acquire(
        &mut self,
        host: &mut H,
        id: i64,
        parent: Option<NodeKey>,
    ) -> DbResult<NodeKey> {
        if let Some(key) = self.node_hash_lookup(id) {
            if parent.is_some() && self.nodes[&key].parent != parent {
                return Err(corrupt());
            }
            self.node_reference(key);
            return Ok(key);
        }
        if let Some(mut blob) = self.blob.take() {
            match host.reopen_node_blob(&mut blob, id) {
                Ok(()) => self.blob = Some(blob),
                Err(error) => {
                    host.close_blob(blob);
                    if error.code == ResultCode::NOMEM {
                        return Err(error);
                    }
                }
            }
        }
        if self.blob.is_none() {
            self.blob = Some(
                host.open_node_blob(&self.schema, &self.node_name, id)
                    .map_err(|error| {
                        if error.code == ResultCode::ERROR {
                            corrupt()
                        } else {
                            error
                        }
                    })?,
            );
        }
        if id <= 0 {
            self.node_blob_reset(host);
            return Err(corrupt());
        }
        if self.node_size != host.blob_len(self.blob.as_ref().expect("opened node blob")) {
            return Err(corrupt());
        }
        let result = (|| {
            let mut data = zero_bytes(self.node_size)?;
            host.read_blob(self.blob.as_mut().expect("opened node blob"), &mut data)?;
            let root_depth = usize::from(read_int16(&data));
            if (id == ROOT && root_depth >= RTREE_MAX_DEPTH)
                || usize::from(read_int16(&data[2..])) > (self.node_size - HEADER) / self.width
            {
                return Err(corrupt());
            }
            let key = self.add_node(RtreeNode {
                id,
                parent,
                refs: 1,
                dirty: false,
                data,
            })?;
            if id == ROOT {
                self.depth = Some(root_depth);
            }
            Ok(key)
        })();
        if result.is_err() {
            self.node_blob_reset(host);
        }
        result
    }

    fn write_node_data(
        host: &mut H,
        stmt: &mut H::Statement,
        node: &mut RtreeNode,
    ) -> DbResult<()> {
        if node.dirty {
            let key = if node.id == 0 {
                SqlParam::Null
            } else {
                SqlParam::Integer(node.id)
            };
            let result = run(host, stmt, &[key, SqlParam::Blob(&node.data)]);
            node.dirty = false;
            result?;
        }
        Ok(())
    }

    fn node_write(&mut self, host: &mut H, key: NodeKey) -> DbResult<()> {
        let node = self.nodes.get_mut(&key).expect("live node");
        Self::write_node_data(
            host,
            &mut self.statements[Statement::WriteNode as usize],
            node,
        )?;
        if node.id == 0 {
            let id = host.last_insert_rowid();
            self.node_hash_insert(id, key)?;
            self.nodes.get_mut(&key).expect("live node").id = id;
        }
        Ok(())
    }

    fn node_release(&mut self, host: &mut H, key: NodeKey) -> DbResult<()> {
        let node = self.nodes.get_mut(&key).expect("live node");
        node.refs -= 1;
        if node.refs != 0 {
            return Ok(());
        }
        let mut node = self.nodes.remove(&key).expect("live node");
        self.node_hash_delete(node.id, key);
        if node.id == ROOT {
            self.depth = None;
        }
        // Parent writeback precedes child writeback on the last reference.
        if let Some(parent) = node.parent {
            self.node_release(host, parent)?;
        }
        let is_new = node.id == 0 && node.dirty;
        Self::write_node_data(
            host,
            &mut self.statements[Statement::WriteNode as usize],
            &mut node,
        )?;
        if is_new && host.last_insert_rowid() == 0 {
            return Err(corrupt());
        }
        Ok(())
    }

    fn read_mapping(
        &mut self,
        host: &mut H,
        statement: Statement,
        id: i64,
    ) -> DbResult<Option<i64>> {
        self.run(host, statement, &[SqlParam::Integer(id)])?
            .map(|row| {
                row.first()
                    .map(|value| sql_int(value, host.database_encoding()))
                    .ok_or_else(corrupt)
            })
            .transpose()
    }

    fn find_leaf_node(&mut self, host: &mut H, rowid: i64) -> DbResult<Option<NodeKey>> {
        match self.read_mapping(host, Statement::ReadRowid, rowid)? {
            Some(id) => self.node_acquire(host, id, None).map(Some),
            None => Ok(None),
        }
    }

    fn node_parent_index(&self, key: NodeKey) -> DbResult<Option<(NodeKey, usize)>> {
        let node = &self.nodes[&key];
        node.parent
            .map(|parent| {
                self.nodes[&parent]
                    .node_rowid_index(self.width, node.id)
                    .map(|i| (parent, i))
            })
            .transpose()
    }
}

fn cell_area(dim: usize, cell: &RtreeCell) -> RtreeDValue {
    let mut area = 1.0;
    for pair in cell.coords[..dim * 2].as_chunks::<2>().0.iter().rev() {
        let length = match (pair[0], pair[1]) {
            (RtreeCoord::Real(lo), RtreeCoord::Real(hi)) => f64::from(hi - lo),
            (lo, hi) => hi.wide() - lo.wide(),
        };
        area *= length;
    }
    area
}

fn cell_margin(dim: usize, cell: &RtreeCell) -> RtreeDValue {
    cell.coords[..dim * 2]
        .as_chunks::<2>()
        .0
        .iter()
        .rev()
        .fold(0.0, |sum, pair| sum + (pair[1].wide() - pair[0].wide()))
}

fn cell_union(dim: usize, cell: &mut RtreeCell, other: &RtreeCell) {
    for i in (0..dim * 2).step_by(2) {
        // SQLite's MIN/MAX select the right operand on ties (including signed zero).
        cell.coords[i] = if cell.coords[i].wide() < other.coords[i].wide() {
            cell.coords[i]
        } else {
            other.coords[i]
        };
        cell.coords[i + 1] = if cell.coords[i + 1].wide() > other.coords[i + 1].wide() {
            cell.coords[i + 1]
        } else {
            other.coords[i + 1]
        };
    }
}

fn cell_contains(dim: usize, cell: &RtreeCell, other: &RtreeCell) -> bool {
    !(0..dim * 2).step_by(2).any(|i| {
        other.coords[i].wide() < cell.coords[i].wide()
            || other.coords[i + 1].wide() > cell.coords[i + 1].wide()
    })
}

fn cell_overlap(dim: usize, cell: &RtreeCell, others: &[RtreeCell]) -> RtreeDValue {
    let mut total = 0.0;
    for other in others {
        let mut overlap = 1.0;
        for i in (0..dim * 2).step_by(2) {
            let (mut lo, mut hi) = (cell.coords[i].wide(), cell.coords[i + 1].wide());
            if lo < other.coords[i].wide() {
                lo = other.coords[i].wide();
            }
            if hi > other.coords[i + 1].wide() {
                hi = other.coords[i + 1].wide();
            }
            if hi < lo {
                overlap = 0.0;
                break;
            }
            overlap *= hi - lo;
        }
        total += overlap;
    }
    total
}

fn sort_by_dimension(order: &mut [usize], dim: usize, cells: &[RtreeCell], spare: &mut [usize]) {
    if order.len() < 2 {
        return;
    }
    let mid = order.len() / 2;
    let (left, right) = order.split_at_mut(mid);
    sort_by_dimension(left, dim, cells, spare);
    sort_by_dimension(right, dim, cells, spare);
    spare[..mid].copy_from_slice(left);
    let mut l = 0;
    let mut r = mid;
    for i in 0..order.len() {
        let take_left = l < mid
            && (r == order.len() || {
                let a = &cells[spare[l]].coords[dim * 2..];
                let b = &cells[order[r]].coords[dim * 2..];
                let (a0, b0) = (a[0].wide(), b[0].wide());
                a0 < b0 || (a0 == b0 && a[1].wide() < b[1].wide())
            });
        if take_left {
            order[i] = spare[l];
            l += 1;
        } else {
            order[i] = order[r];
            r += 1;
        }
    }
}

fn split_node_startree(
    dim: usize,
    min_cells: usize,
    cells: &[RtreeCell],
    sorted: &mut [[usize; RTREE_MAXCELLS + 1]; RTREE_MAX_DIMENSIONS],
) -> (usize, usize) {
    let count = cells.len();
    let mut best = (0, 0);
    let mut best_margin = 0.0;
    let mut spare = [0; RTREE_MAXCELLS + 1];
    for (axis, sorted) in sorted[..dim].iter_mut().enumerate() {
        let order = &mut sorted[..count];
        for (i, index) in order.iter_mut().enumerate() {
            *index = i;
        }
        sort_by_dimension(order, axis, cells, &mut spare);
        let mut margin = 0.0;
        let (mut best_left, mut best_overlap, mut best_area) = (0, 0.0, 0.0);
        for n_left in min_cells..=count - min_cells {
            let mut left = cells[order[0]];
            let mut right = cells[order[count - 1]];
            for (i, &index) in order.iter().enumerate().take(count - 1).skip(1) {
                cell_union(
                    dim,
                    if i < n_left { &mut left } else { &mut right },
                    &cells[index],
                );
            }
            margin += cell_margin(dim, &left);
            margin += cell_margin(dim, &right);
            let overlap = cell_overlap(dim, &left, &[right]);
            let area = cell_area(dim, &left) + cell_area(dim, &right);
            if n_left == min_cells
                || overlap < best_overlap
                || (overlap == best_overlap && area < best_area)
            {
                (best_left, best_overlap, best_area) = (n_left, overlap, area);
            }
        }
        if axis == 0 || margin < best_margin {
            best_margin = margin;
            best = (axis, best_left);
        }
    }
    best
}

impl<H: SqlHost> Rtree<H> {
    fn min_cells(&self) -> usize {
        (self.node_size - HEADER) / self.width / 3
    }

    fn cell(&self, key: NodeKey, index: usize) -> RtreeCell {
        self.nodes[&key].node_get_cell(self.kind, self.width, index)
    }

    fn choose_leaf(&mut self, host: &mut H, cell: &RtreeCell, height: usize) -> DbResult<NodeKey> {
        let mut key = self.node_acquire(host, ROOT, None)?;
        let depth = self.depth.expect("root acquired");
        for _ in height..depth {
            let mut best = None;
            for i in 0..self.nodes[&key].ncell() {
                let entry = self.cell(key, i);
                if cell_contains(self.dim, &entry, cell) {
                    let area = cell_area(self.dim, &entry);
                    if best.is_none_or(|(_, _, min_area)| area < min_area) {
                        best = Some((entry.id, 0.0, area));
                    }
                }
            }
            if best.is_none() {
                for i in 0..self.nodes[&key].ncell() {
                    let mut entry = self.cell(key, i);
                    let area = cell_area(self.dim, &entry);
                    cell_union(self.dim, &mut entry, cell);
                    let growth = cell_area(self.dim, &entry) - area;
                    if best.is_none_or(|(_, min_growth, min_area)| {
                        growth < min_growth || (growth == min_growth && area < min_area)
                    }) {
                        best = Some((entry.id, growth, area));
                    }
                }
            }
            let next = match best {
                Some((id, _, _)) => self.node_acquire(host, id, Some(key)),
                None => Err(corrupt()),
            };
            key = finish(next, self.node_release(host, key))?;
        }
        Ok(key)
    }

    fn adjust_tree(&mut self, mut key: NodeKey, cell: &RtreeCell) -> DbResult<()> {
        let mut count = 0;
        while let Some((parent, i)) = self.node_parent_index(key)? {
            count += 1;
            if count > 100 {
                return Err(corrupt());
            }
            let mut entry = self.cell(parent, i);
            if !cell_contains(self.dim, &entry, cell) {
                cell_union(self.dim, &mut entry, cell);
                self.nodes
                    .get_mut(&parent)
                    .expect("live parent")
                    .node_overwrite_cell(self.width, i, &entry);
            }
            key = parent;
        }
        Ok(())
    }

    fn rowid_write(&mut self, host: &mut H, rowid: i64, node: i64) -> DbResult<()> {
        self.run(
            host,
            Statement::WriteRowid,
            &[SqlParam::Integer(rowid), SqlParam::Integer(node)],
        )?;
        Ok(())
    }

    fn parent_write(&mut self, host: &mut H, node: i64, parent: i64) -> DbResult<()> {
        self.run(
            host,
            Statement::WriteParent,
            &[SqlParam::Integer(node), SqlParam::Integer(parent)],
        )?;
        Ok(())
    }

    fn check_ancestry(&self, mut key: NodeKey, child: NodeKey) -> DbResult<()> {
        for _ in 0..=RTREE_MAX_DEPTH {
            if key == child {
                return Err(corrupt());
            }
            match self.nodes[&key].parent {
                Some(parent) => key = parent,
                None => return Ok(()),
            }
        }
        Err(corrupt())
    }

    fn reparent_cached(&mut self, host: &mut H, id: i64, parent: NodeKey) -> DbResult<()> {
        if let Some(child) = self.node_hash_lookup(id) {
            self.check_ancestry(parent, child)?;
            let old = self.nodes[&child].parent;
            if old != Some(parent) {
                self.node_reference(parent);
                self.nodes.get_mut(&child).expect("live child").parent = Some(parent);
                if let Some(old_parent) = old {
                    self.node_release(host, old_parent)?;
                }
            }
        }
        Ok(())
    }

    fn update_mapping(
        &mut self,
        host: &mut H,
        id: i64,
        key: NodeKey,
        height: usize,
    ) -> DbResult<()> {
        if height == 0 {
            self.rowid_write(host, id, self.nodes[&key].id)
        } else {
            self.reparent_cached(host, id, key)?;
            self.parent_write(host, id, self.nodes[&key].id)
        }
    }

    fn rtree_insert_cell(
        &mut self,
        host: &mut H,
        key: NodeKey,
        cell: &RtreeCell,
        height: usize,
    ) -> DbResult<()> {
        if height != 0 {
            self.reparent_cached(host, cell.id, key)?;
        }
        if self
            .nodes
            .get_mut(&key)
            .expect("live node")
            .node_insert_cell(self.width, cell)
        {
            self.adjust_tree(key, cell)?;
            if height == 0 {
                self.rowid_write(host, cell.id, self.nodes[&key].id)
            } else {
                self.parent_write(host, cell.id, self.nodes[&key].id)
            }
        } else {
            self.split_node(host, key, cell, height)
        }
    }

    fn split_node(
        &mut self,
        host: &mut H,
        key: NodeKey,
        cell: &RtreeCell,
        height: usize,
    ) -> DbResult<()> {
        let n = self.nodes[&key].ncell();
        if n > RTREE_MAXCELLS {
            return Err(corrupt());
        }
        let mut cells = [*cell; RTREE_MAXCELLS + 1];
        for (i, entry) in cells[..n].iter_mut().enumerate() {
            *entry = self.cell(key, i);
        }
        let root = self.nodes[&key].id == ROOT;
        let parent = if root {
            key
        } else {
            self.nodes[&key].parent.ok_or_else(corrupt)?
        };
        let right = self.node_new(Some(parent))?;
        let mut left = None;
        let result = (|| {
            let left_key = if root {
                self.node_new(Some(parent))?
            } else {
                self.node_reference(key);
                key
            };
            left = Some(left_key);
            self.nodes.get_mut(&key).expect("live node").node_zero();
            if !root {
                self.nodes.get_mut(&left_key).expect("live child").data[..2].fill(0);
            }
            if root {
                let depth = self.depth.expect("root acquired") + 1;
                if depth >= RTREE_MAX_DEPTH {
                    return Err(corrupt());
                }

                self.depth = Some(depth);
                write_int16(
                    &mut self.nodes.get_mut(&key).expect("live root").data,
                    depth as u16,
                );
            }
            let mut sorted = [[0; RTREE_MAXCELLS + 1]; RTREE_MAX_DIMENSIONS];
            let (axis, split) =
                split_node_startree(self.dim, self.min_cells(), &cells[..=n], &mut sorted);
            let order = &sorted[axis][..=n];
            let mut left_box = cells[order[0]];
            let mut right_box = cells[order[split]];
            for (i, &index) in order.iter().enumerate() {
                let (target, bounds) = if i < split {
                    (left_key, &mut left_box)
                } else {
                    (right, &mut right_box)
                };
                let target = self.nodes.get_mut(&target).expect("live split node");
                if !target.node_insert_cell(self.width, &cells[index]) {
                    return Err(corrupt());
                }
                cell_union(self.dim, bounds, &cells[index]);
            }
            self.node_write(host, right)?;
            if root {
                self.node_write(host, left_key)?;
            }
            right_box.id = self.nodes[&right].id;
            left_box.id = self.nodes[&left_key].id;
            if root {
                self.rtree_insert_cell(host, parent, &left_box, height + 1)?;
            } else {
                let (_, i) = self.node_parent_index(left_key)?.ok_or_else(corrupt)?;
                self.nodes
                    .get_mut(&parent)
                    .expect("live parent")
                    .node_overwrite_cell(self.width, i, &left_box);
                self.adjust_tree(parent, &left_box)?;
            }
            // Inserting the left branch can split or otherwise reparent nodes.
            let right_parent = self.nodes[&right].parent.ok_or_else(corrupt)?;
            self.rtree_insert_cell(host, right_parent, &right_box, height + 1)?;

            let mut new_is_right = false;
            for i in 0..self.nodes[&right].ncell() {
                let id = self.nodes[&right].node_get_rowid(self.width, i);
                self.update_mapping(host, id, right, height)?;
                new_is_right |= id == cell.id;
            }
            if root {
                for i in 0..self.nodes[&left_key].ncell() {
                    let id = self.nodes[&left_key].node_get_rowid(self.width, i);
                    self.update_mapping(host, id, left_key, height)?;
                }
            } else if !new_is_right {
                self.update_mapping(host, cell.id, left_key, height)?;
            }
            Ok(())
        })();
        let result = finish(result, self.node_release(host, right));
        if let Some(left) = left {
            finish(result, self.node_release(host, left))
        } else {
            result
        }
    }

    fn fix_leaf_parent(&mut self, host: &mut H, mut child: NodeKey) -> DbResult<()> {
        let leaf = child;
        let mut linked = 0;
        while self.nodes[&child].id != ROOT && self.nodes[&child].parent.is_none() {
            linked += 1;
            if linked > self.depth.ok_or_else(corrupt)? {
                return Err(corrupt());
            }
            let id = self
                .read_mapping(host, Statement::ReadParent, self.nodes[&child].id)?
                .ok_or_else(corrupt)?;
            let parent = self.node_acquire(host, id, None)?;
            let mut previous = leaf;
            loop {
                if let Err(error) = self.check_ancestry(parent, previous) {
                    return finish(Err(error), self.node_release(host, parent));
                }
                match self.nodes[&previous].parent {
                    Some(next) => previous = next,
                    None => break,
                }
            }
            // Transfer the acquired reference to the child's parent edge.
            self.nodes.get_mut(&child).expect("live child").parent = Some(parent);
            child = parent;
        }
        Ok(())
    }

    fn remove_node(&mut self, host: &mut H, key: NodeKey, height: usize) -> DbResult<()> {
        let (parent, index) = self.node_parent_index(key)?.ok_or_else(corrupt)?;
        self.nodes.get_mut(&key).expect("live child").parent = None;
        let result = self.delete_cell(host, parent, index, height + 1);
        finish(result, self.node_release(host, parent))?;
        let id = self.nodes[&key].id;
        self.run(host, Statement::DeleteNode, &[SqlParam::Integer(id)])?;
        self.run(host, Statement::DeleteParent, &[SqlParam::Integer(id)])?;
        self.node_hash_delete(id, key);
        self.node_reference(key);
        self.deleted.push((key, height));
        Ok(())
    }

    fn fix_bounding_box(&mut self, mut key: NodeKey) -> DbResult<()> {
        while let Some((parent, index)) = self.node_parent_index(key)? {
            let count = self.nodes[&key].ncell();
            if count == 0 {
                return Err(corrupt());
            }
            let mut bounds = self.cell(key, 0);
            for i in 1..count {
                cell_union(self.dim, &mut bounds, &self.cell(key, i));
            }
            bounds.id = self.nodes[&key].id;
            self.nodes
                .get_mut(&parent)
                .expect("live parent")
                .node_overwrite_cell(self.width, index, &bounds);
            key = parent;
        }
        Ok(())
    }

    fn delete_cell(
        &mut self,
        host: &mut H,
        key: NodeKey,
        index: usize,
        height: usize,
    ) -> DbResult<()> {
        self.fix_leaf_parent(host, key)?;
        let node = self.nodes.get_mut(&key).expect("live node");
        node.node_delete_cell(self.width, index);
        if node.parent.is_some() {
            if node.ncell() < self.min_cells() {
                return self.remove_node(host, key, height);
            }
            self.fix_bounding_box(key)?;
        }
        Ok(())
    }

    fn reinsert_node_content(&mut self, host: &mut H, key: NodeKey, height: usize) -> DbResult<()> {
        for i in 0..self.nodes[&key].ncell() {
            let cell = self.cell(key, i);
            let target = self.choose_leaf(host, &cell, height)?;
            let result = self.rtree_insert_cell(host, target, &cell, height);
            finish(result, self.node_release(host, target))?;
        }
        Ok(())
    }

    fn rtree_new_rowid(&mut self, host: &mut H) -> DbResult<i64> {
        self.run(
            host,
            Statement::WriteRowid,
            &[SqlParam::Null, SqlParam::Null],
        )?;
        Ok(host.last_insert_rowid())
    }

    fn rtree_delete_rowid(&mut self, host: &mut H, id: i64) -> DbResult<()> {
        let root = self.node_acquire(host, ROOT, None)?;
        let mut result = (|| {
            self.deleted
                .try_reserve(self.depth.expect("root acquired") + 1)?;
            if let Some(leaf) = self.find_leaf_node(host, id)? {
                let result = self.nodes[&leaf]
                    .node_rowid_index(self.width, id)
                    .and_then(|index| self.delete_cell(host, leaf, index, 0));
                finish(result, self.node_release(host, leaf))?;
            }
            self.run(host, Statement::DeleteRowid, &[SqlParam::Integer(id)])?;
            let depth = self.depth.expect("root acquired");
            if depth > 0 && self.nodes[&root].ncell() == 1 {
                let child = self.nodes[&root].node_get_rowid(self.width, 0);
                let child = self.node_acquire(host, child, Some(root))?;
                let removed = self.remove_node(host, child, depth - 1);
                finish(removed, self.node_release(host, child))?;
                self.depth = Some(depth - 1);
                let node = self.nodes.get_mut(&root).expect("live root");
                write_int16(&mut node.data, (depth - 1) as u16);
                node.dirty = true;
            }
            Ok(())
        })();
        while let Some((key, height)) = self.deleted.pop() {
            if result.is_ok() {
                result = self.reinsert_node_content(host, key, height);
            }
            self.nodes.remove(&key);
        }
        finish(result, self.node_release(host, root))
    }

    fn rtree_constraint_error(&self, host: &mut H, column: usize) -> DbResult<DbError> {
        let statement = sql(&[
            b"SELECT * FROM ",
            &qualified(&self.schema, &self.name, b"")?,
        ])?;
        let stmt = host.prepare(&statement, Prepare::Normal)?;
        let result = (|| {
            let column_name = host.column_name(&stmt, column)?.unwrap_or_default();
            let message = if column == 0 {
                sql(&[b"UNIQUE constraint failed: ", &self.name, b".", column_name])?
            } else {
                sql(&[
                    b"rtree constraint failed: ",
                    &self.name,
                    b".(",
                    column_name,
                    b"<=",
                    host.column_name(&stmt, column + 1)?.unwrap_or_default(),
                    b")",
                ])?
            };
            Ok(DbError::from_bytes(ResultCode::CONSTRAINT, message))
        })();
        finish(result, host.finalize(stmt))
    }

    /// xUpdate operands: old rowid, requested rowid, then the virtual columns.
    /// Use the original cells: BLOB-to-number coercion uses their encoding.
    /// The host owns SQLite's statement rollback and ON CONFLICT processing.
    pub fn update(
        &mut self,
        host: &mut H,
        data: &[FunctionValue<'_>],
        conflict: ConflictAction,
    ) -> DbResult<Option<i64>> {
        if !self.nodes.is_empty() {
            return Err(DbError::new(LOCKED_VTAB, "database table is locked"));
        }
        let Some(&old) = data.first() else {
            return Err(misuse("missing xUpdate operands"));
        };
        if data.len() == 1 {
            if !old.is_null() {
                self.rtree_delete_rowid(host, old.int_value())?;
            }
            return Ok(None);
        }
        let &new_id = data
            .get(2)
            .ok_or_else(|| misuse("missing xUpdate column values"))?;
        if self.n_aux != 0 && data.len() < 3 + self.dim * 2 + self.n_aux {
            return Err(misuse("missing auxiliary column"));
        }
        let mut cell = RtreeCell::new(self.kind, 0);
        let n = (data.len() - 3).min(self.dim * 2);
        for i in (0..n.saturating_sub(1)).step_by(2) {
            let (lo, hi) = (data[3 + i], data[4 + i]);
            let (lo, hi) = match self.kind {
                CoordType::Int32 => (
                    RtreeCoord::Integer(rtree_value_int32(lo)),
                    RtreeCoord::Integer(rtree_value_int32(hi)),
                ),
                CoordType::Real32 => (
                    RtreeCoord::Real(rtree_value_down(sql_real(lo)?)),
                    RtreeCoord::Real(rtree_value_up(sql_real(hi)?)),
                ),
            };
            if lo.wide() > hi.wide() {
                return Err(self.rtree_constraint_error(host, i + 1)?);
            }
            cell.coords[i] = lo;
            cell.coords[i + 1] = hi;
        }
        let new_id = if new_id.is_no_change() || (old.is_null() && new_id.is_null()) {
            data[1]
        } else {
            new_id
        };
        if !new_id.is_null() {
            cell.id = new_id.int_value();
            if (old.is_null() || old.int_value() != cell.id)
                && self
                    .read_mapping(host, Statement::ReadRowid, cell.id)?
                    .is_some()
            {
                if conflict == ConflictAction::Replace {
                    self.rtree_delete_rowid(host, cell.id)?;
                } else {
                    return Err(self.rtree_constraint_error(host, 0)?);
                }
            }
        }
        if !old.is_null() {
            self.rtree_delete_rowid(host, old.int_value())?;
        }
        if new_id.is_null() {
            cell.id = self.rtree_new_rowid(host)?;
        }
        let leaf = self.choose_leaf(host, &cell, 0)?;
        let inserted = self.rtree_insert_cell(host, leaf, &cell, 0);
        finish(inserted, self.node_release(host, leaf))?;
        if self.n_aux != 0 {
            let mut bindings = [SqlParam::Null; RTREE_MAX_AUX_COLUMN + 1];
            bindings[0] = SqlParam::Integer(cell.id);
            let start = 3 + self.dim * 2;
            for (at, binding) in (start..).zip(&mut bindings[1..=self.n_aux]) {
                let value = data
                    .get(at)
                    .ok_or_else(|| misuse("missing auxiliary column"))?;
                *binding = SqlParam::Cell(*value);
            }
            self.run(host, Statement::WriteAux, &bindings[..=self.n_aux])?;
        }
        Ok(Some(cell.id))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
enum Operator {
    True = b'?',
    False = b'@',
    Eq = b'A',
    Le = b'B',
    Lt = b'C',
    Ge = b'D',
    Gt = b'E',
    Match = b'F',
}

impl Operator {
    fn decode(byte: u8) -> Option<Self> {
        Some(match byte {
            b'A' => Self::Eq,
            b'B' => Self::Le,
            b'C' => Self::Lt,
            b'D' => Self::Ge,
            b'E' => Self::Gt,
            b'F' => Self::Match,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum IndexOperator {
    Eq = 2,
    Gt = 4,
    Le = 8,
    Lt = 16,
    Ge = 32,
    Match = 64,
    Other = 0,
}

impl IndexOperator {
    fn encode(self) -> Option<Operator> {
        Some(match self {
            Self::Eq => Operator::Eq,
            Self::Gt => Operator::Gt,
            Self::Le => Operator::Le,
            Self::Lt => Operator::Lt,
            Self::Ge => Operator::Ge,
            Self::Match => Operator::Match,
            Self::Other => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct IndexConstraint {
    pub column: i32,
    pub op: IndexOperator,
    pub usable: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstraintUsage {
    pub argv_index: usize,
    pub omit: bool,
}

#[derive(Debug)]
pub struct IndexPlan {
    pub strategy: i32,
    pub index_string: Vec<u8>,
    pub usage: Vec<ConstraintUsage>,
    pub estimated_rows: i64,
    pub estimated_cost: f64,
    pub unique: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Within {
    Not = 0,
    Partly = 1,
    Fully = 2,
}

pub type CallbackUser = Option<Box<dyn Any + Send>>;

pub struct GeometryInput<'a> {
    pub parameters: &'a [RtreeDValue],
    pub sql_parameters: &'a [MatchSqlParameter],
    pub coords: &'a [RtreeDValue],
}

pub struct QueryInput<'a> {
    pub geometry: GeometryInput<'a>,
    pub queue: &'a [u32],
    pub rowid: Option<i64>,
    pub level: usize,
    pub max_level: usize,
    pub parent_score: RtreeDValue,
    pub parent_within: Within,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QueryOutput {
    pub within: Within,
    pub score: RtreeDValue,
}

pub type GeometryCallback =
    dyn Fn(GeometryInput<'_>, &mut CallbackUser) -> DbResult<bool> + Send + Sync;
pub type QueryCallback =
    dyn Fn(QueryInput<'_>, &mut CallbackUser, &mut QueryOutput) -> DbResult<()> + Send + Sync;

#[derive(Clone)]
pub enum RtreeGeomCallback {
    Geometry(Arc<GeometryCallback>),
    Query(Arc<QueryCallback>),
}

struct MatchParameters {
    callback: RtreeGeomCallback,
    numeric: Vec<RtreeDValue>,
    sql: Vec<MatchSqlParameter>,
}

/// An owned snapshot of a MATCH SQL argument and its cell metadata.
pub struct MatchSqlParameter {
    pub value: Value,
    pub encoding: Encoding,
    pub from_bind: bool,
    pub subtype: Option<u8>,
}

/// Typed result of a registered geometry/query SQL function. It cannot be
/// constructed from arbitrary SQL BLOB data.
#[derive(Clone)]
pub struct RtreeMatchArg(Arc<MatchParameters>);

impl RtreeMatchArg {
    pub fn new(callback: RtreeGeomCallback, arguments: &[FunctionValue<'_>]) -> DbResult<Self> {
        let mut numeric = Vec::new();
        let mut sql = Vec::new();
        numeric.try_reserve_exact(arguments.len())?;
        sql.try_reserve_exact(arguments.len())?;
        for &argument in arguments {
            let mut cell = argument.copy_cell()?;
            let encoding = cell.encoding();
            let from_bind = argument.is_from_bind();
            // SQLite duplicates NULLs without subtype or pointer payload.
            let subtype = if argument.is_null() {
                None
            } else {
                argument.subtype()
            };
            numeric.push(cell.real_value()?);
            sql.push(MatchSqlParameter {
                value: cell.into_value()?,
                encoding,
                from_bind,
                subtype,
            });
        }
        Ok(Self(Arc::new(MatchParameters {
            callback,
            numeric,
            sql,
        })))
    }
}

fn copy_value(value: &Value) -> DbResult<Value> {
    Ok(match value {
        Value::Text { bytes, encoding } => Value::Text {
            bytes: copy_bytes(bytes)?,
            encoding: *encoding,
        },
        Value::Blob(bytes) => Value::Blob(copy_bytes(bytes)?),
        Value::BlobWithZeros { prefix, tail } => Value::BlobWithZeros {
            prefix: copy_bytes(prefix)?,
            tail: *tail,
        },
        scalar => scalar.clone(),
    })
}

#[derive(Clone, Copy)]
pub enum FilterArg<'a> {
    Sql(&'a Value),
    Match(&'a RtreeMatchArg),
}

enum RtreeConstraint {
    Coordinate {
        coordinate: usize,
        op: Operator,
        value: RtreeDValue,
    },
    Callback {
        arg: RtreeMatchArg,
        user: CallbackUser,
    },
}

fn deserialize_geometry(arg: FilterArg<'_>) -> DbResult<RtreeConstraint> {
    match arg {
        FilterArg::Match(arg) => Ok(RtreeConstraint::Callback {
            arg: arg.clone(),
            user: None,
        }),
        FilterArg::Sql(_) => Err(sql_error("SQL logic error")),
    }
}

fn rtree_leaf_constraint(
    coordinate: usize,
    op: Operator,
    value: RtreeDValue,
    cell: &RtreeCell,
) -> bool {
    let c = cell.coords[coordinate].wide();
    match op {
        Operator::True => true,
        Operator::False | Operator::Match => false,
        Operator::Eq => c == value,
        Operator::Le => c <= value,
        Operator::Lt => c < value,
        Operator::Ge => c >= value,
        Operator::Gt => c > value,
    }
}

fn rtree_nonleaf_constraint(
    coordinate: usize,
    op: Operator,
    value: RtreeDValue,
    cell: &RtreeCell,
) -> bool {
    let lo = cell.coords[coordinate & !1].wide();
    let hi = cell.coords[coordinate | 1].wide();
    match op {
        Operator::True => true,
        Operator::False | Operator::Match => false,
        Operator::Eq => value >= lo && value <= hi,
        Operator::Le | Operator::Lt => value >= lo,
        Operator::Ge | Operator::Gt => value <= hi,
    }
}

#[derive(Clone, Copy, Debug)]
struct RtreeSearchPoint {
    score: RtreeDValue,
    id: i64,
    level: usize,
    within: Within,
    cell: usize,
}

fn rtree_search_point_compare(a: &RtreeSearchPoint, b: &RtreeSearchPoint) -> Ordering {
    if a.score < b.score {
        Ordering::Less
    } else if a.score > b.score {
        Ordering::Greater
    } else {
        a.level.cmp(&b.level)
    }
}

struct PendingCell {
    cell: RtreeCell,
    constraint: usize,
    score: RtreeDValue,
    within: Within,
    result: Option<DbResult<()>>,
}

/// A scan is positioned on a row or at EOF only after `Ready`.
#[must_use = "invoke and resume any pending R-tree callback"]
pub enum ScanStep<'a> {
    Ready,
    Callback(ScanCallback<'a>),
}

/// Borrows only the suspended cursor. Its current node remains pinned while
/// the host is free to run another statement on the same connection.
#[must_use = "invoke the callback before resuming the scan"]
pub struct ScanCallback<'a> {
    pending: &'a mut PendingCell,
    arg: &'a RtreeMatchArg,
    user: &'a mut CallbackUser,
    queue: &'a [u32],
    point: RtreeSearchPoint,
    n_coord: usize,
}

impl ScanCallback<'_> {
    /// Invoke user code outside table and host borrows. `Rtree::resume` consumes
    /// the result, including any callback error.
    pub fn invoke(self) {
        let coords = self.pending.cell.coords.map(RtreeCoord::wide);
        let input = QueryInput {
            geometry: GeometryInput {
                parameters: &self.arg.0.numeric,
                sql_parameters: &self.arg.0.sql,
                coords: &coords[..self.n_coord],
            },
            queue: self.queue,
            rowid: (self.point.level == 1).then_some(self.pending.cell.id),
            level: self.point.level - 1,
            max_level: self.queue.len() - 1,
            parent_score: self.point.score,
            parent_within: self.point.within,
        };
        self.pending.result = Some(rtree_callback_constraint(
            self.arg,
            self.user,
            input,
            &mut self.pending.score,
            &mut self.pending.within,
        ));
    }
}

/// The destructor phase of refilter or close. The cursor's nodes stay pinned.
#[must_use = "invoke without table or host guards before refiltering or closing"]
pub struct CursorCleanup<'a> {
    constraints: &'a mut Vec<RtreeConstraint>,
    pending: &'a mut Option<PendingCell>,
}

impl CursorCleanup<'_> {
    pub fn invoke(self) {
        *self.pending = None;
        for constraint in std::mem::take(self.constraints) {
            if let RtreeConstraint::Callback { arg, user } = constraint {
                drop(user);
                drop(arg);
            }
        }
    }
}

pub struct RtreeCursor<H: SqlHost> {
    owner: Option<Arc<()>>,
    eof: bool,
    strategy: i32,
    constraints: Vec<RtreeConstraint>,
    queue: Vec<RtreeSearchPoint>,
    first: Option<RtreeSearchPoint>,
    nodes: [Option<NodeKey>; RTREE_CACHE_SZ],
    counts: [u32; RTREE_MAX_DEPTH + 2],
    max_level: usize,
    pending: Option<PendingCell>,
    aux_stmt: Option<H::Statement>,
    aux_row: Option<Vec<Value>>,
}

impl<H: SqlHost> RtreeCursor<H> {
    pub fn eof(&self) -> bool {
        self.eof
    }

    /// Run the returned continuation without table or host guards, then
    /// refilter or close the cursor before using it again.
    pub fn cleanup(&mut self) -> CursorCleanup<'_> {
        CursorCleanup {
            constraints: &mut self.constraints,
            pending: &mut self.pending,
        }
    }

    fn rtree_search_point_first(&self) -> Option<RtreeSearchPoint> {
        self.first.or_else(|| self.queue.first().copied())
    }

    fn front_mut(&mut self) -> &mut RtreeSearchPoint {
        self.first.as_mut().unwrap_or_else(|| &mut self.queue[0])
    }

    fn scan_step(&mut self, n_coord: usize) -> ScanStep<'_> {
        let point = self.rtree_search_point_first();
        let Some(pending) = &mut self.pending else {
            return ScanStep::Ready;
        };
        let RtreeConstraint::Callback { arg, user } = &mut self.constraints[pending.constraint]
        else {
            unreachable!("suspended on a callback constraint");
        };
        ScanStep::Callback(ScanCallback {
            pending,
            arg,
            user,
            queue: &self.counts[..=self.max_level],
            point: point.expect("suspended on a search point"),
            n_coord,
        })
    }

    fn rtree_search_point_swap(
        &mut self,
        tree: &mut Rtree<H>,
        host: &mut H,
        a: usize,
        b: usize,
    ) -> DbResult<()> {
        self.queue.swap(a, b);
        if a + 1 < RTREE_CACHE_SZ {
            if b + 1 < RTREE_CACHE_SZ {
                self.nodes.swap(a + 1, b + 1);
            } else if let Some(key) = self.nodes[a + 1].take() {
                tree.node_release(host, key)?;
            }
        }
        Ok(())
    }

    fn rtree_enqueue(
        &mut self,
        tree: &mut Rtree<H>,
        host: &mut H,
        point: RtreeSearchPoint,
    ) -> DbResult<usize> {
        self.queue.try_reserve(1)?;
        let mut i = self.queue.len();
        self.queue.push(point);
        while i != 0 {
            let parent = (i - 1) / 2;
            if rtree_search_point_compare(&self.queue[i], &self.queue[parent]) != Ordering::Less {
                break;
            }
            self.rtree_search_point_swap(tree, host, parent, i)?;
            i = parent;
        }
        Ok(i)
    }

    fn rtree_search_point_new(
        &mut self,
        tree: &mut Rtree<H>,
        host: &mut H,
        point: RtreeSearchPoint,
    ) -> DbResult<()> {
        let front = self.rtree_search_point_first();
        if front.is_none_or(|first| {
            first.score > point.score || (first.score == point.score && first.level > point.level)
        }) {
            if let Some(first) = self.first {
                let i = self.rtree_enqueue(tree, host, point)?;
                self.queue[i] = first;
                if i + 1 < RTREE_CACHE_SZ {
                    self.nodes[i + 1] = self.nodes[0].take();
                } else if let Some(key) = self.nodes[0].take() {
                    tree.node_release(host, key)?;
                }
            }
            self.first = Some(point);
        } else {
            self.rtree_enqueue(tree, host, point)?;
        }
        self.counts[point.level] = self.counts[point.level].wrapping_add(1);
        Ok(())
    }

    fn rtree_search_point_pop(&mut self, tree: &mut Rtree<H>, host: &mut H) -> DbResult<()> {
        let slot = usize::from(self.first.is_none());
        if let Some(key) = self.nodes[slot].take() {
            tree.node_release(host, key)?;
        }
        if let Some(point) = self.first.take() {
            self.counts[point.level] = self.counts[point.level].wrapping_sub(1);
        } else if let Some(first) = self.queue.first() {
            self.counts[first.level] = self.counts[first.level].wrapping_sub(1);
            self.queue.swap_remove(0);
            let n = self.queue.len();
            if n > 0 && n + 1 < RTREE_CACHE_SZ {
                self.nodes[1] = self.nodes[n + 1].take();
            }
            let mut i = 0;
            while 2 * i + 1 < n {
                let mut child = 2 * i + 1;
                if child + 1 < n
                    && rtree_search_point_compare(&self.queue[child + 1], &self.queue[child])
                        == Ordering::Less
                {
                    child += 1;
                }
                if rtree_search_point_compare(&self.queue[child], &self.queue[i]) != Ordering::Less
                {
                    break;
                }
                self.rtree_search_point_swap(tree, host, i, child)?;
                i = child;
            }
        }
        Ok(())
    }

    fn rtree_node_of_first_search_point(
        &mut self,
        tree: &mut Rtree<H>,
        host: &mut H,
    ) -> DbResult<NodeKey> {
        let slot = usize::from(self.first.is_none());
        if let Some(key) = self.nodes[slot] {
            return Ok(key);
        }
        let point = self.rtree_search_point_first().ok_or_else(cursor_abort)?;
        let key = tree.node_acquire(host, point.id, None)?;
        self.nodes[slot] = Some(key);
        Ok(key)
    }
}

fn cursor_abort() -> DbError {
    DbError::new(ResultCode::ABORT, "query aborted")
}

fn rtree_callback_constraint(
    arg: &RtreeMatchArg,
    user: &mut CallbackUser,
    input: QueryInput<'_>,
    score: &mut RtreeDValue,
    within: &mut Within,
) -> DbResult<()> {
    match &arg.0.callback {
        RtreeGeomCallback::Geometry(callback) => {
            if !callback(input.geometry, user)? {
                *within = Within::Not;
            }
            *score = 0.0;
        }
        RtreeGeomCallback::Query(callback) => {
            let mut output = QueryOutput {
                score: input.parent_score,
                within: input.parent_within,
            };
            callback(input, user, &mut output)?;
            *within = (*within).min(output.within);
            if output.score < *score || *score < 0.0 {
                *score = output.score;
            }
        }
    }
    Ok(())
}

impl<H: SqlHost> Rtree<H> {
    pub fn best_index(&self, constraints: &[IndexConstraint]) -> DbResult<IndexPlan> {
        let mut usage = Vec::new();
        usage.try_reserve_exact(constraints.len())?;
        usage.resize(constraints.len(), ConstraintUsage::default());
        let has_match = constraints
            .iter()
            .any(|constraint| constraint.op == IndexOperator::Match);
        let mut index_string = Vec::new();
        for (i, constraint) in constraints.iter().enumerate() {
            if index_string.len() == RTREE_MAX_DIMENSIONS * 8 {
                break;
            }
            if !constraint.usable {
                continue;
            }
            if !has_match && constraint.column <= 0 && constraint.op == IndexOperator::Eq {
                usage.fill(ConstraintUsage::default());
                usage[i] = ConstraintUsage {
                    argv_index: 1,
                    omit: true,
                };
                return Ok(IndexPlan {
                    strategy: 1,
                    index_string: Vec::new(),
                    usage,
                    estimated_rows: 1,
                    estimated_cost: 30.0,
                    unique: true,
                });
            }
            if constraint.op != IndexOperator::Match
                && !(1..=(self.dim * 2) as i32).contains(&constraint.column)
            {
                continue;
            }
            if let Some(op) = constraint.op.encode() {
                append(
                    &mut index_string,
                    &[op as u8, (constraint.column as u8).wrapping_add(b'0' - 1)],
                )?;
                usage[i] = ConstraintUsage {
                    argv_index: index_string.len() / 2,
                    omit: op == Operator::Match,
                };
            }
        }
        let estimated_rows = self.row_estimate >> (index_string.len() / 2);
        Ok(IndexPlan {
            strategy: 2,
            index_string,
            usage,
            estimated_rows,
            estimated_cost: 6.0 * estimated_rows as f64,
            unique: false,
        })
    }

    pub fn open(&mut self) -> RtreeCursor<H> {
        self.n_cursor += 1;
        RtreeCursor {
            owner: Some(Arc::clone(&self.owner)),
            eof: false,
            strategy: 0,
            constraints: Vec::new(),
            queue: Vec::new(),
            first: None,
            nodes: [None; RTREE_CACHE_SZ],
            counts: [0; RTREE_MAX_DEPTH + 2],
            max_level: 0,
            pending: None,
            aux_stmt: None,
            aux_row: None,
        }
    }

    fn check_cursor(&self, cursor: &RtreeCursor<H>) -> DbResult<()> {
        match &cursor.owner {
            Some(owner) if Arc::ptr_eq(&self.owner, owner) => Ok(()),
            Some(_) => Err(misuse("cursor belongs to a different R-tree")),
            None => Err(misuse("R-tree cursor is closed")),
        }
    }

    fn check_cursor_cleanup(&self, cursor: &RtreeCursor<H>) -> DbResult<()> {
        self.check_cursor(cursor)?;
        if cursor
            .constraints
            .iter()
            .any(|constraint| matches!(constraint, RtreeConstraint::Callback { .. }))
        {
            return Err(misuse(
                "R-tree cursor callback cleanup must be invoked first",
            ));
        }
        Ok(())
    }

    fn reset_cursor(&mut self, host: &mut H, cursor: &mut RtreeCursor<H>) -> DbResult<()> {
        cursor.pending = None;
        cursor.constraints = Vec::new();
        let mut result = Ok(());
        for key in cursor.nodes.iter_mut().filter_map(Option::take) {
            result = finish(result, self.node_release(host, key));
        }
        cursor.queue = Vec::new();
        cursor.counts.fill(0);
        cursor.first = None;
        cursor.strategy = 0;
        cursor.max_level = 0;
        cursor.eof = false;
        cursor.aux_row = None;
        if let Some(statement) = &mut cursor.aux_stmt {
            result = finish(result, host.reset(statement));
        }
        result
    }

    /// After a MATCH scan, invoke the cursor's cleanup outside table and host
    /// guards before closing it.
    pub fn close(&mut self, host: &mut H, cursor: &mut RtreeCursor<H>) -> DbResult<()> {
        self.check_cursor_cleanup(cursor)?;
        let mut result = self.reset_cursor(host, cursor);
        if let Some(stmt) = cursor.aux_stmt.take() {
            result = finish(result, host.finalize(stmt));
        }
        cursor.owner = None;
        self.n_cursor -= 1;
        if self.n_cursor == 0 && !self.write_transaction {
            self.node_blob_reset(host);
        }
        result
    }

    /// Start a scan. If it yields a callback, invoke it without holding table
    /// or host guards, then call `resume` until the scan is ready.
    /// Before refiltering a MATCH scan, invoke the cursor's cleanup the same way.
    pub fn filter<'cursor>(
        &mut self,
        host: &mut H,
        cursor: &'cursor mut RtreeCursor<H>,
        strategy: i32,
        index_string: &[u8],
        arguments: &[FilterArg<'_>],
    ) -> DbResult<ScanStep<'cursor>> {
        self.check_cursor_cleanup(cursor)?;
        self.reset_cursor(host, cursor)?;
        cursor.strategy = strategy;
        if strategy == 1 {
            let [FilterArg::Sql(value)] = arguments else {
                return Err(misuse("invalid rowid lookup arguments"));
            };
            if let Some(id) = rtree_rowid_eq_value(value)? {
                if let Some(key) = self.find_leaf_node(host, id)? {
                    let node = &self.nodes[&key];
                    let point =
                        node.node_rowid_index(self.width, id)
                            .map(|cell| RtreeSearchPoint {
                                score: 0.0,
                                id: node.id,
                                level: 0,
                                within: Within::Partly,
                                cell,
                            });
                    match point {
                        Ok(point) => {
                            cursor.rtree_search_point_new(self, host, point)?;
                            cursor.nodes[0] = Some(key);
                            return Ok(ScanStep::Ready);
                        }
                        Err(error) => return finish(Err(error), self.node_release(host, key)),
                    }
                }
            }
            cursor.eof = true;
            return Ok(ScanStep::Ready);
        }
        let (pairs, remainder) = index_string.as_chunks::<2>();
        if strategy != 2 || !remainder.is_empty() || pairs.len() != arguments.len() {
            return Err(misuse("invalid R-tree scan plan"));
        }
        let root = self.node_acquire(host, ROOT, None)?;
        let result = (|| {
            cursor.constraints.try_reserve_exact(arguments.len())?;
            for (pair, &arg) in pairs.iter().zip(arguments) {
                let mut op = Operator::decode(pair[0])
                    .ok_or_else(|| misuse("invalid R-tree index operator"))?;
                let constraint = if op == Operator::Match {
                    deserialize_geometry(arg)?
                } else {
                    let coordinate = usize::from(pair[1].wrapping_sub(b'0'));
                    if coordinate >= self.dim * 2 {
                        return Err(misuse("invalid R-tree coordinate index"));
                    }
                    let value = match arg {
                        FilterArg::Sql(value) => numeric(value)?,
                        FilterArg::Match(_) => Numeric::Null,
                    };
                    let value = match value {
                        Numeric::Integer(i) => {
                            if i.unsigned_abs() >= 1u64 << 48 {
                                op = match op {
                                    Operator::Lt => Operator::Le,
                                    Operator::Gt => Operator::Ge,
                                    _ => op,
                                };
                            }
                            i as f64
                        }
                        Numeric::Real(value) => value,
                        Numeric::Other if matches!(op, Operator::Lt | Operator::Le) => {
                            op = Operator::True;
                            0.0
                        }
                        _ => {
                            op = Operator::False;
                            0.0
                        }
                    };
                    RtreeConstraint::Coordinate {
                        coordinate,
                        op,
                        value,
                    }
                };
                cursor.constraints.push(constraint);
            }
            cursor.max_level = self.depth.expect("root acquired") + 1;
            cursor.rtree_search_point_new(
                self,
                host,
                RtreeSearchPoint {
                    score: 0.0,
                    id: ROOT,
                    level: cursor.max_level,
                    within: Within::Partly,
                    cell: 0,
                },
            )
        })();
        if let Err(error) = result {
            return finish(Err(error), self.node_release(host, root));
        }
        cursor.nodes[0] = Some(root);
        self.rtree_step_to_leaf(host, cursor, None)?;
        Ok(cursor.scan_step(self.dim * 2))
    }

    fn rtree_step_to_leaf(
        &mut self,
        host: &mut H,
        cursor: &mut RtreeCursor<H>,
        mut resumed: Option<PendingCell>,
    ) -> DbResult<()> {
        while let Some(point) = cursor.rtree_search_point_first() {
            if point.level == 0 {
                cursor.eof = false;
                return Ok(());
            }
            let node = cursor.rtree_node_of_first_search_point(self, host)?;
            let n = self.nodes[&node].ncell();
            if n > RTREE_MAXCELLS {
                return Err(corrupt());
            }
            let mut found = false;
            for i in point.cell..n {
                let mut test = resumed.take().unwrap_or_else(|| PendingCell {
                    cell: self.cell(node, i),
                    constraint: 0,
                    score: -1.0,
                    within: Within::Fully,
                    result: None,
                });
                while test.within != Within::Not && test.constraint < cursor.constraints.len() {
                    let constraint = &cursor.constraints[test.constraint];
                    match constraint {
                        RtreeConstraint::Coordinate {
                            coordinate,
                            op,
                            value,
                        } => {
                            let accepts = if point.level == 1 {
                                rtree_leaf_constraint(*coordinate, *op, *value, &test.cell)
                            } else {
                                rtree_nonleaf_constraint(*coordinate, *op, *value, &test.cell)
                            };
                            if !accepts {
                                test.within = Within::Not;
                            }
                        }
                        RtreeConstraint::Callback { .. } => {
                            cursor.pending = Some(test);
                            return Ok(());
                        }
                    }
                    test.constraint += 1;
                }
                cursor.front_mut().cell = i + 1;
                if test.within == Within::Not {
                    continue;
                }
                let level = point.level - 1;
                let (id, index) = if level == 0 {
                    (point.id, i)
                } else {
                    if cursor.queue.iter().any(|queued| queued.id == test.cell.id) {
                        return Err(corrupt());
                    }
                    (test.cell.id, 0)
                };
                if i + 1 == n {
                    cursor.rtree_search_point_pop(self, host)?;
                }
                cursor.rtree_search_point_new(
                    self,
                    host,
                    RtreeSearchPoint {
                        id,
                        cell: index,
                        score: if test.score < 0.0 { 0.0 } else { test.score },
                        level,
                        within: test.within,
                    },
                )?;
                found = true;
                break;
            }
            if !found {
                cursor.rtree_search_point_pop(self, host)?;
            }
        }
        cursor.eof = true;
        Ok(())
    }

    /// Apply a completed callback and continue evaluating the same cell.
    pub fn resume<'cursor>(
        &mut self,
        host: &mut H,
        cursor: &'cursor mut RtreeCursor<H>,
    ) -> DbResult<ScanStep<'cursor>> {
        self.check_cursor(cursor)?;
        let result = cursor
            .pending
            .as_mut()
            .and_then(|test| test.result.take())
            .ok_or_else(|| misuse("no completed R-tree callback to resume"))?;
        let mut resumed = cursor.pending.take().expect("callback result");
        result?;
        resumed.constraint += 1;
        self.rtree_step_to_leaf(host, cursor, Some(resumed))?;
        Ok(cursor.scan_step(self.dim * 2))
    }

    pub fn next<'cursor>(
        &mut self,
        host: &mut H,
        cursor: &'cursor mut RtreeCursor<H>,
    ) -> DbResult<ScanStep<'cursor>> {
        self.check_cursor(cursor)?;
        if cursor.pending.is_some() {
            return Err(misuse("R-tree callback must be resumed before advancing"));
        }
        if cursor.aux_row.take().is_some() {
            if let Some(stmt) = cursor.aux_stmt.as_mut() {
                host.reset(stmt)?;
            }
        }
        cursor.rtree_search_point_pop(self, host)?;
        self.rtree_step_to_leaf(host, cursor, None)?;
        Ok(cursor.scan_step(self.dim * 2))
    }

    fn current_cell(&mut self, host: &mut H, cursor: &mut RtreeCursor<H>) -> DbResult<RtreeCell> {
        self.check_cursor(cursor)?;
        let point = cursor.rtree_search_point_first().ok_or_else(cursor_abort)?;
        let node = cursor.rtree_node_of_first_search_point(self, host)?;
        if point.level != 0 || point.cell >= self.nodes[&node].ncell() {
            return Err(cursor_abort());
        }
        Ok(self.cell(node, point.cell))
    }

    pub fn rowid(&mut self, host: &mut H, cursor: &mut RtreeCursor<H>) -> DbResult<i64> {
        Ok(self.current_cell(host, cursor)?.id)
    }

    pub fn column(
        &mut self,
        host: &mut H,
        cursor: &mut RtreeCursor<H>,
        column: usize,
        no_change: bool,
    ) -> DbResult<Value> {
        let cell = self.current_cell(host, cursor)?;
        if column == 0 {
            return Ok(if no_change {
                Value::NoChange
            } else {
                Value::Integer(cell.id)
            });
        }
        if column <= self.dim * 2 {
            return Ok(cell.coords[column - 1].value());
        }
        if column > self.dim * 2 + self.n_aux {
            return Err(misuse("invalid R-tree column"));
        }
        if cursor.aux_row.is_none() {
            if cursor.aux_stmt.is_none() {
                cursor.aux_stmt = Some(host.prepare(
                    self.aux_sql.as_ref().expect("auxiliary SQL"),
                    Prepare::Normal,
                )?);
            }
            let statement = cursor.aux_stmt.as_mut().expect("auxiliary statement");
            match host.step(statement, &[SqlParam::Integer(cell.id)]) {
                Ok(Some(row)) => cursor.aux_row = Some(row),
                result => return finish(result.map(|_| Value::Null), host.reset(statement)),
            }
        }
        let column = column - self.dim * 2 + 1;
        copy_value(
            cursor
                .aux_row
                .as_ref()
                .and_then(|row| row.get(column))
                .ok_or_else(corrupt)?,
        )
    }
}

/// Version-4 module descriptor. The integrity entry point is supplied by the
/// companion integrity task, which owns its out-of-line implementation.
pub struct RtreeModule<H: SqlHost> {
    pub coordinate_type: CoordType,
    pub integrity: IntegrityCallback<H>,
}

pub type IntegrityCallback<H> = fn(&mut H, &Rtree<H>) -> DbResult<Option<Vec<u8>>>;

impl<H: SqlHost> RtreeModule<H> {
    pub const VERSION: i32 = 4;
    pub const CONSTRAINT_SUPPORT: bool = true;
    pub const INNOCUOUS: bool = true;

    pub fn create(
        &self,
        host: &mut H,
        schema: &[u8],
        name: &[u8],
        args: &[&[u8]],
    ) -> DbResult<Rtree<H>> {
        Rtree::create(host, self.coordinate_type, schema, name, args)
    }

    pub fn connect(
        &self,
        host: &mut H,
        schema: &[u8],
        name: &[u8],
        args: &[&[u8]],
    ) -> DbResult<Rtree<H>> {
        Rtree::connect(host, self.coordinate_type, schema, name, args)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BlobRead {
    BlobOnly,
    BlobFirst,
    Utf8SizeFirst,
}

fn blob_bytes(value: &Value, read: BlobRead) -> DbResult<Option<Cow<'_, [u8]>>> {
    fn expand(len: usize) -> DbResult<Vec<u8>> {
        if len > core::sqlitelimit::SQLITE_MAX_LENGTH as usize {
            return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
        }
        zero_bytes(len)
    }

    Ok(match value {
        Value::Blob(bytes) => Some(Cow::Borrowed(bytes)),
        Value::Text { bytes, encoding }
            if read == BlobRead::BlobFirst
                || (read == BlobRead::Utf8SizeFirst && *encoding == Encoding::Utf8) =>
        {
            Some(Cow::Borrowed(bytes))
        }
        Value::ZeroBlob(n) => {
            let len = usize::try_from(*n)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "string or blob too big"))?;
            Some(Cow::Owned(expand(len)?))
        }
        Value::BlobWithZeros { prefix, tail } => {
            let len = usize::try_from(*tail)
                .ok()
                .and_then(|tail| prefix.len().checked_add(tail))
                .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "string or blob too big"))?;
            let mut out = expand(len)?;
            out[..prefix.len()].copy_from_slice(prefix);
            Some(Cow::Owned(out))
        }
        Value::Text { .. } | Value::Integer(_) | Value::Real(_) | Value::IntReal(_)
            if read != BlobRead::BlobOnly =>
        {
            let mut mem = Mem::from_value(copy_value(value)?, ValueSettings::default());
            mem.value_text(Encoding::Utf8)?
                .map(|bytes| copy_bytes(bytes).map(Cow::Owned))
                .transpose()?
        }
        _ => None,
    })
}

pub fn rtreedepth(value: &Value) -> DbResult<i64> {
    match blob_bytes(value, BlobRead::BlobOnly)? {
        Some(bytes) if bytes.len() >= 2 => Ok(i64::from(read_int16(&bytes))),
        _ => Err(sql_error("Invalid argument to rtreedepth()")),
    }
}

/// Decode the REAL32 interpretation of a node to SQLite's diagnostic Tcl list.
pub fn rtreenode(dimensions: FunctionValue<'_>, data: &Value) -> DbResult<Value> {
    let dim = dimensions.int_value();
    if !(1..=RTREE_MAX_DIMENSIONS as i64).contains(&dim) {
        return Ok(Value::Null);
    }
    let Some(bytes) = blob_bytes(data, BlobRead::BlobFirst)? else {
        return Ok(Value::Null);
    };
    if bytes.len() < HEADER {
        return Ok(Value::Null);
    }
    let n = usize::from(read_int16(&bytes[2..]));
    let width = 8 + dim as usize * 8;
    let Some(cells) = bytes.get(HEADER..HEADER + n * width) else {
        return Ok(Value::Null);
    };
    let mut out = Vec::new();
    for cell in cells.chunks_exact(width) {
        if !out.is_empty() {
            append(&mut out, b" ")?;
        }
        append(&mut out, b"{")?;
        append(&mut out, integer_text(read_int64(cell), &mut [0; 21]))?;
        for bytes in cell[8..].as_chunks::<4>().0 {
            let coord = read_coord(CoordType::Real32, bytes).wide();
            let text = sqlite3_mprintf(
                b" %g",
                &[PrintfArg::Real(coord)],
                &mut PrintfContext::default(),
            )?;
            append(&mut out, &text)?;
        }
        append(&mut out, b"}")?;
    }
    Ok(Value::Text {
        bytes: out,
        encoding: Encoding::Utf8,
    })
}

/// Shared state for the integrity traversal and count checks in the companion
/// task. SQL errors take precedence over a partially accumulated report.
pub struct RtreeCheck<'a, H: SqlHost> {
    host: &'a mut H,
    schema: &'a [u8],
    table: &'a [u8],
    kind: CoordType,
    dimensions: usize,
    get_node: Option<H::Statement>,
    mappings: [Option<H::Statement>; 2],
    error: Option<DbError>,
    report: Option<Vec<u8>>,
    n_error: usize,
}

impl<'a, H: SqlHost> RtreeCheck<'a, H> {
    pub fn new(
        host: &'a mut H,
        schema: &'a [u8],
        table: &'a [u8],
        kind: CoordType,
        dimensions: usize,
    ) -> Self {
        Self {
            host,
            schema,
            table,
            kind,
            dimensions,
            get_node: None,
            mappings: [None, None],
            error: None,
            report: None,
            n_error: 0,
        }
    }

    pub fn prepare(&mut self, sql: &[u8]) -> Option<H::Statement> {
        if self.error.is_some() {
            return None;
        }
        match self.host.prepare(sql, Prepare::Normal) {
            Ok(statement) => Some(statement),
            Err(error) => {
                self.error = Some(error);
                None
            }
        }
    }

    pub fn query(&mut self, sql: &[u8], parameters: &[SqlParam<'_>]) -> Option<Vec<Value>> {
        self.query_with_row(sql, parameters, |_, row| row)
    }

    pub(super) fn query_with_row<T>(
        &mut self,
        sql: &[u8],
        parameters: &[SqlParam<'_>],
        on_row: impl FnOnce(&mut Self, Vec<Value>) -> T,
    ) -> Option<T> {
        let mut statement = self.prepare(sql)?;
        let (row, step_error) = match self.host.step(&mut statement, parameters) {
            Ok(row) => (row.map(|row| on_row(self, row)), None),
            Err(error) => (None, Some(error)),
        };
        self.finalize_query(statement, step_error, false);
        if self.error.is_none() {
            row
        } else {
            None
        }
    }

    pub(super) fn finalize_probe(&mut self, statement: H::Statement, step_error: Option<DbError>) {
        self.finalize_query(statement, step_error, true);
    }

    fn finalize_query(
        &mut self,
        statement: H::Statement,
        step_error: Option<DbError>,
        ignore_corrupt: bool,
    ) {
        // Finalization replaces report errors, except for the schema probe's
        // exact-CORRUPT exception. Typed step errors may not have been latched.
        self.error = match self.host.finalize(statement) {
            Err(error) if ignore_corrupt && error.code == ResultCode::CORRUPT => return,
            Err(error) => Some(error),
            Ok(()) => step_error.map(|mut error| {
                // Like sqlite3ApiExit, normalize allocation failures before masking.
                if error.code == ResultCode::IOERR_NOMEM {
                    return DbError::new(ResultCode::NOMEM, "out of memory");
                }
                error.code = self.host.mask_statement_code(error.code);
                error
            }),
        };
    }

    pub(super) fn column_int(&self, value: &Value) -> i64 {
        sql_int(value, self.host.database_encoding())
    }

    pub fn reset(&mut self, statement: &mut H::Statement) {
        let result = self.host.reset(statement);
        self.record(result);
    }

    fn record<T>(&mut self, result: DbResult<T>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                if self.error.is_none() {
                    self.error = Some(error);
                }
                None
            }
        }
    }

    pub fn append_message(&mut self, message: impl FnOnce() -> DbResult<Vec<u8>>) {
        if self.error.is_some() || self.n_error >= RTREE_CHECK_MAX_ERROR {
            return;
        }
        let result = (|| {
            let message = message()?;
            let previous = self.report.take();
            let separate = previous.is_some();
            let mut report = previous.unwrap_or_default();
            if separate {
                append(&mut report, b"\n")?;
            }
            append(&mut report, &message)?;
            self.report = Some(report);
            Ok(())
        })();
        self.n_error += 1;
        self.record(result);
    }

    fn shadow_statement(
        &mut self,
        prefix: &[u8],
        suffix: &[u8],
        tail: &[u8],
    ) -> Option<H::Statement> {
        let result = qualified(self.schema, self.table, suffix)
            .and_then(|table| sql(&[prefix, &table, tail]));
        let text = self.record(result)?;
        self.prepare(&text)
    }

    pub fn get_node(&mut self, id: i64) -> Option<Vec<u8>> {
        if self.error.is_some() {
            return None;
        }
        if self.get_node.is_none() {
            self.get_node =
                self.shadow_statement(b"SELECT data FROM ", b"_node", b" WHERE nodeno=?1");
        }
        let mut stmt = self.get_node.take()?;
        let result = self.host.step(&mut stmt, &[SqlParam::Integer(id)]);
        let row = self.record(result);
        let data = match row {
            Some(Some(row)) => {
                let result = row
                    .first()
                    .ok_or_else(corrupt)
                    .and_then(|value| blob_bytes(value, BlobRead::Utf8SizeFirst))
                    .and_then(|bytes| match bytes {
                        Some(Cow::Owned(bytes)) if !bytes.is_empty() => Ok(bytes),
                        Some(Cow::Borrowed(bytes)) if !bytes.is_empty() => copy_bytes(bytes),
                        _ => Err(DbError::new(ResultCode::NOMEM, "out of memory")),
                    });
                self.record(result)
            }
            _ => None,
        };
        self.reset(&mut stmt);
        self.get_node = Some(stmt);
        if data.is_none() {
            self.append_message(|| {
                sql(&[
                    b"Node ",
                    integer_text(id, &mut [0; 21]),
                    b" missing from database",
                ])
            });
        }
        data
    }

    pub fn check_mapping(&mut self, leaf: bool, key: i64, expected: i64) {
        if self.error.is_some() {
            return;
        }
        let slot = usize::from(leaf);
        if self.mappings[slot].is_none() {
            self.mappings[slot] = if leaf {
                self.shadow_statement(b"SELECT nodeno FROM ", b"_rowid", b" WHERE rowid=?1")
            } else {
                self.shadow_statement(b"SELECT parentnode FROM ", b"_parent", b" WHERE nodeno=?1")
            };
        }
        let Some(mut stmt) = self.mappings[slot].take() else {
            return;
        };
        let result = self.host.step(&mut stmt, &[SqlParam::Integer(key)]);
        let table = if leaf {
            b"%_rowid".as_slice()
        } else {
            b"%_parent"
        };
        match self.record(result) {
            Some(None) => self.append_message(|| {
                sql(&[
                    b"Mapping (",
                    integer_text(key, &mut [0; 21]),
                    b" -> ",
                    integer_text(expected, &mut [0; 21]),
                    b") missing from ",
                    table,
                    b" table",
                ])
            }),
            Some(Some(row)) => {
                let actual = row
                    .first()
                    .map(|value| self.column_int(value))
                    .ok_or_else(corrupt);
                if let Some(actual) = self.record(actual) {
                    if actual != expected {
                        self.append_message(|| {
                            sql(&[
                                b"Found (",
                                integer_text(key, &mut [0; 21]),
                                b" -> ",
                                integer_text(actual, &mut [0; 21]),
                                b") in ",
                                table,
                                b" table, expected (",
                                integer_text(key, &mut [0; 21]),
                                b" -> ",
                                integer_text(expected, &mut [0; 21]),
                                b")",
                            ])
                        });
                    }
                }
            }
            None => (),
        }
        self.reset(&mut stmt);
        self.mappings[slot] = Some(stmt);
    }

    pub fn check_cell_coord(
        &mut self,
        node: i64,
        cell: usize,
        coords: &[u8],
        parent: Option<&[u8]>,
    ) {
        let Some(len) = self.dimensions.checked_mul(8) else {
            self.record::<()>(Err(corrupt()));
            return;
        };
        if coords.len() < len || parent.is_some_and(|p| p.len() < len) {
            self.record::<()>(Err(corrupt()));
            return;
        }
        let kind = self.kind;
        for (i, pair) in coords[..len].as_chunks::<8>().0.iter().enumerate() {
            let lo = read_coord(kind, pair).wide();
            let hi = read_coord(kind, &pair[4..]).wide();
            let mut message = |relative: bool| {
                self.append_message(|| {
                    sql(&[
                        b"Dimension ",
                        integer_text(i as i64, &mut [0; 21]),
                        b" of cell ",
                        integer_text(cell as i64, &mut [0; 21]),
                        b" on node ",
                        integer_text(node, &mut [0; 21]),
                        if relative {
                            b" is corrupt relative to parent"
                        } else {
                            b" is corrupt"
                        },
                    ])
                })
            };
            if lo > hi {
                message(false);
            }
            if let Some(bytes) = parent {
                let lo_parent = read_coord(kind, &bytes[i * 8..]).wide();
                let hi_parent = read_coord(kind, &bytes[i * 8 + 4..]).wide();
                if lo < lo_parent || hi > hi_parent {
                    message(true);
                }
            }
        }
    }

    pub fn finish(mut self) -> DbResult<Option<Vec<u8>>> {
        for statement in self
            .get_node
            .take()
            .into_iter()
            .chain(self.mappings.iter_mut().filter_map(Option::take))
        {
            // These statements have already been reset, with any error recorded.
            let _ = self.host.finalize(statement);
        }
        match self.error {
            Some(error) => Err(error),
            None => Ok(self.report),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
    use std::sync::Mutex;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Op {
        PageSize,
        NodeSize,
        Stat,
        TableMetadata,
        GetNode,
        PutNode,
        DeleteNode,
        GetRowid,
        PutRowid,
        DeleteRowid,
        GetParent,
        PutParent,
        DeleteParent,
        GetAux,
        PutAux,
    }

    #[derive(Default)]
    struct TestHost {
        declaration: Vec<u8>,
        batches: Vec<Vec<u8>>,
        nodes: BTreeMap<i64, Vec<u8>>,
        node_text: Option<Value>,
        rows: BTreeMap<i64, (Option<i64>, Vec<Value>)>,
        rowid_blob: Option<(i64, Vec<u8>)>,
        encoding: Option<Encoding>,
        parents: BTreeMap<i64, i64>,
        stat: Option<i64>,
        last: i64,
        blobs: usize,
        fail_read: bool,
        fail_step: Option<Op>,
    }

    fn int(value: i64) -> Value {
        Value::Integer(value)
    }

    fn text(value: &[u8]) -> Value {
        Value::Text {
            bytes: value.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn bind_int(value: SqlParam<'_>) -> Option<i64> {
        match value {
            SqlParam::Null => None,
            SqlParam::Integer(value) => Some(value),
            _ => panic!("unexpected integer binding"),
        }
    }

    impl SqlHost for TestHost {
        type Statement = Op;
        type Blob = i64;

        fn token_length(&self, sql: &[u8]) -> usize {
            if sql.first() == Some(&b'"') {
                1 + sql[1..].iter().position(|&b| b == b'"').unwrap() + 1
            } else {
                sql.iter()
                    .position(|b| b.is_ascii_whitespace())
                    .unwrap_or(sql.len())
            }
        }

        fn declare_rtree(&mut self, sql: &[u8]) -> DbResult<()> {
            self.declaration = sql.to_vec();
            Ok(())
        }

        fn execute_batch(&mut self, sql: &[u8]) -> DbResult<()> {
            self.batches.push(sql.to_vec());
            if let Some(at) = sql.windows(9).position(|w| w == b"zeroblob(") {
                let tail = &sql[at + 9..];
                let end = tail.iter().position(|&b| b == b')').unwrap();
                let size = std::str::from_utf8(&tail[..end]).unwrap().parse().unwrap();
                self.nodes.insert(ROOT, vec![0; size]);
            }
            Ok(())
        }

        fn prepare(&mut self, sql: &[u8], mode: Prepare) -> DbResult<Op> {
            let sql = std::str::from_utf8(sql).unwrap();
            let op = if sql.starts_with("PRAGMA ") {
                Op::PageSize
            } else if sql.starts_with("SELECT length(data)") {
                Op::NodeSize
            } else if sql.starts_with("SELECT stat ") {
                Op::Stat
            } else if sql.starts_with("SELECT data ") {
                Op::GetNode
            } else if sql.starts_with("SELECT nodeno ") {
                Op::GetRowid
            } else if sql.starts_with("SELECT parentnode ") {
                Op::GetParent
            } else if sql.starts_with("SELECT * ") {
                if sql.contains("_rowid\"") {
                    Op::GetAux
                } else {
                    Op::TableMetadata
                }
            } else if sql.starts_with("INSERT ") {
                if sql.contains("_node\"") {
                    Op::PutNode
                } else if sql.contains("_rowid\"") {
                    Op::PutRowid
                } else if sql.contains("_parent\"") {
                    Op::PutParent
                } else {
                    panic!("unexpected insert: {sql}");
                }
            } else if sql.starts_with("DELETE ") {
                if sql.contains("_node\"") {
                    Op::DeleteNode
                } else if sql.contains("_rowid\"") {
                    Op::DeleteRowid
                } else if sql.contains("_parent\"") {
                    Op::DeleteParent
                } else {
                    panic!("unexpected delete: {sql}");
                }
            } else if sql.starts_with("UPDATE ") {
                Op::PutAux
            } else {
                panic!("unexpected SQL: {sql}");
            };
            if matches!(
                op,
                Op::PutNode
                    | Op::PutRowid
                    | Op::PutParent
                    | Op::DeleteNode
                    | Op::DeleteRowid
                    | Op::DeleteParent
                    | Op::PutAux
            ) {
                assert_eq!(mode, Prepare::PersistentNoVtab);
            }
            Ok(op)
        }

        fn step(&mut self, stmt: &mut Op, params: &[SqlParam<'_>]) -> DbResult<Option<Vec<Value>>> {
            if self.fail_step == Some(*stmt) {
                self.fail_step = None;
                return Err(DbError::new(ResultCode::IOERR, "test step"));
            }
            let row = match stmt {
                Op::PageSize => Some(vec![int(512)]),
                Op::NodeSize => self
                    .nodes
                    .get(&ROOT)
                    .map(|data| vec![int(data.len() as i64)]),
                Op::Stat => self.stat.map(|n| vec![text(format!("{n} 3").as_bytes())]),
                Op::TableMetadata => panic!("a metadata statement was stepped"),
                Op::GetNode => {
                    let id = bind_int(params[0]).unwrap();
                    match &self.node_text {
                        Some(value) if id == ROOT => Some(vec![value.clone()]),
                        _ => self
                            .nodes
                            .get(&id)
                            .map(|data| vec![Value::Blob(data.clone())]),
                    }
                }
                Op::PutNode => {
                    let id = bind_int(params[0])
                        .unwrap_or_else(|| self.nodes.keys().next_back().unwrap_or(&0) + 1);
                    let SqlParam::Blob(data) = params[1] else {
                        panic!("expected node BLOB")
                    };
                    self.nodes.insert(id, data.to_vec());
                    self.last = id;
                    None
                }
                Op::DeleteNode => {
                    self.nodes.remove(&bind_int(params[0]).unwrap());
                    None
                }
                Op::GetRowid => {
                    let id = bind_int(params[0]).unwrap();
                    match &self.rowid_blob {
                        Some((rowid, bytes)) if *rowid == id => {
                            Some(vec![Value::Blob(bytes.clone())])
                        }
                        _ => self
                            .rows
                            .get(&id)
                            .map(|(node, _)| vec![node.map_or(Value::Null, int)]),
                    }
                }
                Op::PutRowid => {
                    let rowid = bind_int(params[0])
                        .unwrap_or_else(|| self.rows.keys().next_back().unwrap_or(&0) + 1);
                    self.rows.entry(rowid).or_default().0 = bind_int(params[1]);
                    self.last = rowid;
                    None
                }
                Op::DeleteRowid => {
                    self.rows.remove(&bind_int(params[0]).unwrap());
                    None
                }
                Op::GetParent => self
                    .parents
                    .get(&bind_int(params[0]).unwrap())
                    .map(|&parent| vec![int(parent)]),
                Op::PutParent => {
                    self.parents
                        .insert(bind_int(params[0]).unwrap(), bind_int(params[1]).unwrap());
                    None
                }
                Op::DeleteParent => {
                    self.parents.remove(&bind_int(params[0]).unwrap());
                    None
                }
                Op::GetAux => {
                    let id = bind_int(params[0]).unwrap();
                    self.rows.get(&id).map(|(n, aux)| {
                        let mut row = vec![int(id), n.map_or(Value::Null, int)];
                        row.extend_from_slice(aux);
                        row
                    })
                }
                Op::PutAux => {
                    let row = self.rows.get_mut(&bind_int(params[0]).unwrap()).unwrap();
                    row.1 = params[1..]
                        .iter()
                        .map(|param| match param {
                            SqlParam::Cell(value) => value.copy_cell()?.into_value(),
                            _ => panic!("expected an auxiliary value"),
                        })
                        .collect::<DbResult<_>>()?;
                    None
                }
            };
            Ok(row)
        }

        fn reset(&mut self, _: &mut Op) -> DbResult<()> {
            Ok(())
        }

        fn finalize(&mut self, _: Op) -> DbResult<()> {
            Ok(())
        }

        fn mask_statement_code(&self, code: ResultCode) -> ResultCode {
            code.primary()
        }

        fn database_encoding(&self) -> Encoding {
            self.encoding.unwrap_or(Encoding::Utf8)
        }

        fn column_count(&self, stmt: &Op) -> usize {
            assert!(*stmt == Op::TableMetadata);
            self.declaration.split(|&b| b == b',').count()
        }

        fn column_name<'a>(&'a self, stmt: &'a Op, column: usize) -> DbResult<Option<&'a [u8]>> {
            assert!(*stmt == Op::TableMetadata);
            Ok(self
                .declaration
                .strip_prefix(b"CREATE TABLE x(")
                .unwrap()
                .split(|&b| b == b',')
                .nth(column)
                .and_then(|part| part.split(|b| b.is_ascii_whitespace()).next()))
        }

        fn last_insert_rowid(&self) -> i64 {
            self.last
        }

        fn has_table(&mut self, _: &[u8], table: &[u8]) -> DbResult<bool> {
            assert_eq!(table, b"sqlite_stat1");
            Ok(self.stat.is_some())
        }

        fn open_node_blob(&mut self, _: &[u8], _: &[u8], id: i64) -> DbResult<i64> {
            if !self.nodes.contains_key(&id) {
                return Err(sql_error("no such row"));
            }
            self.blobs += 1;
            Ok(id)
        }

        fn reopen_node_blob(&mut self, handle: &mut i64, id: i64) -> DbResult<()> {
            if !self.nodes.contains_key(&id) {
                return Err(sql_error("no such row"));
            }
            *handle = id;
            Ok(())
        }

        fn blob_len(&self, handle: &i64) -> usize {
            self.nodes[handle].len()
        }

        fn read_blob(&mut self, handle: &mut i64, out: &mut [u8]) -> DbResult<()> {
            if self.fail_read {
                return Err(DbError::new(ResultCode::IOERR, "test BLOB read"));
            }
            out.copy_from_slice(&self.nodes[handle]);
            Ok(())
        }

        fn close_blob(&mut self, _: i64) {
            self.blobs -= 1;
        }
    }

    const COLS: &[&[u8]] = &[b"id", b"xmin", b"xmax", b"ymin", b"ymax", b"+label"];
    const ONE_DIM: &[&[u8]] = &[b"id", b"lo", b"hi"];

    fn mem(value: Value) -> Mem<'static> {
        Mem::from_value(value, ValueSettings::default())
    }

    fn update<const N: usize>(
        tree: &mut Rtree<TestHost>,
        host: &mut TestHost,
        data: [Value; N],
        conflict: ConflictAction,
    ) -> DbResult<Option<i64>> {
        let cells = data.map(mem);
        let operands: [_; N] = std::array::from_fn(|i| cells[i].callback_value());
        tree.update(host, &operands, conflict)
    }

    fn insert(
        tree: &mut Rtree<TestHost>,
        host: &mut TestHost,
        id: i64,
        coordinate: i64,
    ) -> DbResult<Option<i64>> {
        update(
            tree,
            host,
            [
                Value::Null,
                Value::Null,
                int(id),
                int(coordinate),
                int(coordinate + 1),
                int(-coordinate),
                int(-coordinate + 1),
                int(id * 2),
            ],
            ConflictAction::Abort,
        )
    }

    fn scan(tree: &mut Rtree<TestHost>, host: &mut TestHost) -> BTreeSet<i64> {
        let mut cursor = tree.open();
        assert!(matches!(
            tree.filter(host, &mut cursor, 2, b"", &[]).unwrap(),
            ScanStep::Ready
        ));
        let mut ids = BTreeSet::new();
        while !cursor.eof() {
            let id = tree.rowid(host, &mut cursor).unwrap();
            assert!(ids.insert(id), "duplicate rowid {id}");
            assert_eq!(
                tree.column(host, &mut cursor, 5, false).unwrap(),
                int(2 * id)
            );
            assert!(matches!(
                tree.next(host, &mut cursor).unwrap(),
                ScanStep::Ready
            ));
        }
        tree.close(host, &mut cursor).unwrap();
        ids
    }

    #[test]
    fn node_format_diagnostics_and_outward_rounding() {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Real32, b"main", b"r", ONE_DIM).unwrap();
        assert_eq!(
            update(
                &mut tree,
                &mut host,
                [
                    Value::Null,
                    Value::Null,
                    int(-7),
                    Value::Real(0.1),
                    Value::Real(0.1)
                ],
                ConflictAction::Abort
            )
            .unwrap(),
            Some(-7)
        );
        let node = &host.nodes[&ROOT];
        assert_eq!(&node[..4], &[0, 0, 0, 1]);
        assert_eq!(&node[4..12], &(-7i64).to_be_bytes());
        assert_eq!(
            &node[12..20],
            &[0x3d, 0xcc, 0xcc, 0xcc, 0x3d, 0xcc, 0xcc, 0xcd]
        );
        let value = Value::Blob(node.clone());
        assert_eq!(
            rtreenode(mem(int(1)).callback_value(), &value).unwrap(),
            text(b"{-7 0.1 0.1}")
        );
        assert_eq!(rtreedepth(&value).unwrap(), 0);
        assert_eq!(
            rtreenode(
                mem(int(2)).callback_value(),
                &Value::Blob(node[..20].to_vec())
            )
            .unwrap(),
            Value::Null
        );
        assert_eq!(
            rtreedepth(&text(b"00")).unwrap_err().code,
            ResultCode::ERROR
        );
        assert_eq!(rtree_value_down(-f64::MIN_POSITIVE).to_bits(), 0x8000_0001);
        assert_eq!(rtree_value_up(f64::MIN_POSITIVE).to_bits(), 1);
        assert_eq!(rtree_value_down(f64::MAX), f32::MAX);
        assert_eq!(rtree_value_up(-f64::MAX), -f32::MAX);
    }

    #[test]
    fn split_serializes_the_last_signed_zero_upper_bound() {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Real32, b"main", b"r", ONE_DIM).unwrap();
        let capacity = ((tree.node_size - HEADER) / tree.width) as i64;
        for id in 1..=capacity + 1 {
            let upper = if id <= capacity { 0.0 } else { -1e-100 };
            update(
                &mut tree,
                &mut host,
                [
                    Value::Null,
                    Value::Null,
                    int(id),
                    Value::Real((id - capacity - 2) as f64),
                    Value::Real(upper),
                ],
                ConflictAction::Abort,
            )
            .unwrap();
        }
        let root = &host.nodes[&ROOT];
        assert_eq!(&root[..HEADER], &[0, 1, 0, 2]);
        assert_eq!(&root[16..20], &0.0f32.to_be_bytes());
        assert_eq!(&root[32..36], &(-0.0f32).to_be_bytes());
    }

    #[test]
    fn rowid_lookup_coerces_a_blob_mapping_in_the_database_encoding() {
        let mut host = TestHost {
            encoding: Some(Encoding::Utf16Be),
            ..TestHost::default()
        };
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        insert(&mut tree, &mut host, 7, 9).unwrap();
        host.rowid_blob = Some((7, b"\x001".to_vec()));
        let mut cursor = tree.open();
        assert!(matches!(
            tree.filter(&mut host, &mut cursor, 1, b"", &[FilterArg::Sql(&int(7))])
                .unwrap(),
            ScanStep::Ready
        ));
        assert_eq!(tree.rowid(&mut host, &mut cursor).unwrap(), 7);
        tree.close(&mut host, &mut cursor).unwrap();
    }

    #[test]
    fn rename_quotes_shadow_names_and_closes_transaction_blob() {
        let mut host = TestHost::default();
        let mut tree = crate::Rtree::create(
            &mut host,
            CoordType::Int32,
            b"odd\"schema",
            b"old\"tree",
            ONE_DIM,
        )
        .unwrap();
        tree.begin_transaction();
        let mut cursor = tree.open();
        assert!(matches!(
            tree.filter(&mut host, &mut cursor, 2, b"", &[]).unwrap(),
            ScanStep::Ready
        ));
        assert!(cursor.eof());
        tree.close(&mut host, &mut cursor).unwrap();
        assert_eq!(host.blobs, 1);

        tree.rename(&mut host, b"new\"tree").unwrap();
        assert_eq!(host.blobs, 0);
        assert_eq!(
            host.batches.last().unwrap(),
            concat!(
                "ALTER TABLE \"odd\"\"schema\".\"old\"\"tree_node\" RENAME TO \"new\"\"tree_node\";",
                "ALTER TABLE \"odd\"\"schema\".\"old\"\"tree_parent\" RENAME TO \"new\"\"tree_parent\";",
                "ALTER TABLE \"odd\"\"schema\".\"old\"\"tree_rowid\" RENAME TO \"new\"\"tree_rowid\";",
            )
            .as_bytes()
        );
    }

    #[test]
    fn split_reconnect_and_condense_keep_shadow_mappings() {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        for id in 1..=520 {
            assert_eq!(insert(&mut tree, &mut host, id, id).unwrap(), Some(id));
        }
        assert!(read_int16(&host.nodes[&ROOT]) >= 2);
        assert_eq!(host.nodes.len() - 1, host.parents.len());
        assert_eq!(scan(&mut tree, &mut host), (1..=520).collect());
        tree.disconnect(&mut host);

        let mut tree = Rtree::connect(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        for id in (4..=520).rev() {
            update(&mut tree, &mut host, [int(id)], ConflictAction::Abort).unwrap();
        }
        assert_eq!(read_int16(&host.nodes[&ROOT]), 0);
        assert_eq!(host.nodes.len(), 1);
        assert!(host.parents.is_empty());
        assert_eq!(scan(&mut tree, &mut host), (1..=3).collect());
        assert!(host.rows.values().all(|(node, _)| *node == Some(ROOT)));
    }

    #[test]
    fn rowid_plan_conflicts_no_change_and_cursor_lock() {
        let mut host = TestHost {
            stat: Some(12),
            ..TestHost::default()
        };
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        let rowid = IndexConstraint {
            column: 0,
            op: IndexOperator::Eq,
            usable: true,
        };
        let lower = IndexConstraint {
            column: 1,
            op: IndexOperator::Gt,
            usable: true,
        };
        let mut plan = tree.best_index(&[lower, rowid]).unwrap();
        assert!(plan.unique);
        assert_eq!(
            plan.usage,
            [
                ConstraintUsage::default(),
                ConstraintUsage {
                    argv_index: 1,
                    omit: true
                }
            ]
        );
        plan = tree
            .best_index(&[
                lower,
                rowid,
                IndexConstraint {
                    column: 0,
                    op: IndexOperator::Match,
                    usable: false,
                },
            ])
            .unwrap();
        assert_eq!(
            (plan.strategy, &plan.index_string[..], plan.estimated_rows),
            (2, &b"E0"[..], 50)
        );
        assert!(!plan.usage[0].omit);

        assert_eq!(
            rtree_rowid_eq_value(&text(b"9223372036854775807")).unwrap(),
            Some(i64::MAX)
        );
        assert_eq!(
            rtree_rowid_eq_value(&Value::Real(i64::MAX as f64)).unwrap(),
            None
        );
        assert_eq!(rtree_rowid_eq_value(&text(b"2.5")).unwrap(), None);
        assert_eq!(rtree_rowid_eq_value(&text(b"2e0")).unwrap(), Some(2));
        assert_eq!(
            rtree_value_int32(mem(int(i64::MIN)).callback_value()),
            i32::MIN
        );
        assert_eq!(
            rtree_value_int32(mem(int(i64::MAX)).callback_value()),
            i32::MAX
        );

        insert(&mut tree, &mut host, 1, 0).unwrap();
        insert(&mut tree, &mut host, 2, 5).unwrap();
        let duplicate = insert(&mut tree, &mut host, 2, 6).unwrap_err();
        assert_eq!(duplicate.code, ResultCode::CONSTRAINT);
        assert_eq!(duplicate.message_bytes(), b"UNIQUE constraint failed: r.id");
        let mut cursor = tree.open();
        assert!(matches!(
            tree.filter(
                &mut host,
                &mut cursor,
                1,
                b"",
                &[FilterArg::Sql(&text(b"2.0"))]
            )
            .unwrap(),
            ScanStep::Ready
        ));
        assert_eq!(tree.rowid(&mut host, &mut cursor).unwrap(), 2);
        assert_eq!(
            tree.column(&mut host, &mut cursor, 0, true).unwrap(),
            Value::NoChange
        );
        assert_eq!(
            insert(&mut tree, &mut host, 3, 5).unwrap_err().code,
            LOCKED_VTAB
        );
        tree.close(&mut host, &mut cursor).unwrap();

        let mut data = [
            int(1),
            int(2),
            Value::NoChange,
            int(4),
            int(3),
            int(0),
            int(0),
            int(44),
        ];
        let reversed =
            update(&mut tree, &mut host, data.clone(), ConflictAction::Replace).unwrap_err();
        assert_eq!(
            reversed.message_bytes(),
            b"rtree constraint failed: r.(xmin<=xmax)"
        );
        assert_eq!(host.rows.len(), 2);
        data[4] = int(5);
        assert_eq!(
            update(&mut tree, &mut host, data, ConflictAction::Replace).unwrap(),
            Some(2)
        );
        assert_eq!(host.rows.len(), 1);
        assert_eq!(host.rows[&2].1, [int(44)]);
    }

    #[test]
    fn match_priority_user_cleanup_and_constraint_errors() {
        struct DropCounter(Arc<AtomicUsize>);
        impl Drop for DropCounter {
            fn drop(&mut self) {
                self.0.fetch_add(1, AtomicOrdering::Relaxed);
            }
        }
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        for id in 1..=4 {
            insert(&mut tree, &mut host, id, id).unwrap();
        }
        let drops = Arc::new(AtomicUsize::new(0));
        let drop_count = drops.clone();
        let arg = RtreeMatchArg::new(
            RtreeGeomCallback::Query(Arc::new(move |input, user, output| {
                if user.is_none() {
                    *user = Some(Box::new(DropCounter(drop_count.clone())));
                }
                assert_eq!(input.geometry.sql_parameters[0].value, int(2));
                assert_eq!(input.level, 0);
                assert_eq!(input.max_level, 1);
                assert_eq!(input.parent_within, Within::Partly);
                assert_eq!(input.geometry.coords[0], input.rowid.unwrap() as f64);
                let x = input.geometry.coords[0];
                output.within = if x < input.geometry.parameters[0] {
                    Within::Not
                } else {
                    Within::Fully
                };
                output.score = 10.0 - x;
                Ok(())
            })),
            &[mem(int(2)).callback_value()],
        )
        .unwrap();
        let mut cursor = tree.open();
        let mut step = tree
            .filter(&mut host, &mut cursor, 2, b"F/", &[FilterArg::Match(&arg)])
            .unwrap();
        let mut ids = Vec::new();
        loop {
            step = match step {
                ScanStep::Callback(callback) => {
                    callback.invoke();
                    tree.resume(&mut host, &mut cursor).unwrap()
                }
                ScanStep::Ready => {
                    if cursor.eof() {
                        break;
                    }
                    ids.push(tree.rowid(&mut host, &mut cursor).unwrap());
                    tree.next(&mut host, &mut cursor).unwrap()
                }
            };
        }
        assert_eq!(ids, [4, 3, 2]);
        assert_eq!(drops.load(AtomicOrdering::Relaxed), 0);
        cursor.cleanup().invoke();
        let invalid = tree
            .filter(
                &mut host,
                &mut cursor,
                2,
                b"F/",
                &[FilterArg::Sql(&Value::Blob(vec![0]))],
            )
            .err()
            .unwrap();
        assert_eq!(invalid.code, ResultCode::ERROR);
        assert_eq!(drops.load(AtomicOrdering::Relaxed), 1);

        let arg = RtreeMatchArg::new(
            RtreeGeomCallback::Geometry(Arc::new(|_, _| {
                Err(DbError::new(ResultCode::INTERRUPT, "callback stopped"))
            })),
            &[],
        )
        .unwrap();
        let ScanStep::Callback(callback) = tree
            .filter(&mut host, &mut cursor, 2, b"F/", &[FilterArg::Match(&arg)])
            .unwrap()
        else {
            panic!("expected a geometry callback");
        };
        callback.invoke();
        let interrupted = tree.resume(&mut host, &mut cursor).err().unwrap();
        assert_eq!(
            (interrupted.code, interrupted.message_bytes()),
            (ResultCode::INTERRUPT, &b"callback stopped"[..])
        );
        cursor.cleanup().invoke();
        tree.close(&mut host, &mut cursor).unwrap();
        assert_eq!(host.blobs, 0);
    }

    #[test]
    fn match_callback_can_read_the_same_tree_but_not_write_it() {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        insert(&mut tree, &mut host, 1, 8).unwrap();
        let mut outer = tree.open();
        let connection = Arc::new(Mutex::new((tree, host)));
        let nested = Arc::clone(&connection);
        let arg = RtreeMatchArg::new(
            RtreeGeomCallback::Query(Arc::new(move |input, _, output| {
                let mut connection = nested.try_lock().expect("outer scan still holds the host");
                let (tree, host) = &mut *connection;
                assert_eq!(scan(tree, host), BTreeSet::from([1]));
                assert_eq!(insert(tree, host, 2, 9).unwrap_err().code, LOCKED_VTAB);
                assert_eq!(input.rowid, Some(1));
                assert_eq!(input.geometry.coords[0], 8.0);
                output.within = Within::Fully;
                Ok(())
            })),
            &[],
        )
        .unwrap();
        let step = {
            let (tree, host) = &mut *connection.lock().unwrap();
            tree.filter(host, &mut outer, 2, b"F/", &[FilterArg::Match(&arg)])
                .unwrap()
        };
        let ScanStep::Callback(callback) = step else {
            panic!("expected a suspended scan");
        };
        callback.invoke();

        {
            let (tree, host) = &mut *connection.lock().unwrap();
            assert!(matches!(
                tree.resume(host, &mut outer).unwrap(),
                ScanStep::Ready
            ));
            assert_eq!(tree.rowid(host, &mut outer).unwrap(), 1);
            assert!(matches!(
                tree.next(host, &mut outer).unwrap(),
                ScanStep::Ready
            ));
            assert!(outer.eof());
        }
        outer.cleanup().invoke();
        let (tree, host) = &mut *connection.lock().unwrap();
        tree.close(host, &mut outer).unwrap();
        assert_eq!(insert(tree, host, 2, 9).unwrap(), Some(2));
    }

    #[test]
    fn match_destructor_can_read_the_same_tree_during_refilter_and_close() {
        struct Reenter {
            connection: Arc<Mutex<(Rtree<TestHost>, TestHost)>>,
            reads: Arc<AtomicUsize>,
        }

        impl Drop for Reenter {
            fn drop(&mut self) {
                let mut connection = self.connection.try_lock().expect("host is still locked");
                let (tree, host) = &mut *connection;
                let pinned = tree
                    .node_hash_lookup(ROOT)
                    .expect("outer cursor lost its pin");
                let refs = tree.nodes[&pinned].refs;
                assert_eq!(scan(tree, host), BTreeSet::from([1]));
                assert_eq!(tree.nodes[&pinned].refs, refs);
                self.reads.fetch_add(1, AtomicOrdering::Relaxed);
            }
        }

        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", COLS).unwrap();
        insert(&mut tree, &mut host, 1, 8).unwrap();
        let mut cursor = tree.open();
        let connection = Arc::new(Mutex::new((tree, host)));
        let nested = Arc::clone(&connection);
        let reads = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&reads);
        let arg = RtreeMatchArg::new(
            RtreeGeomCallback::Geometry(Arc::new(move |_, user| {
                *user = Some(Box::new(Reenter {
                    connection: Arc::clone(&nested),
                    reads: Arc::clone(&seen),
                }));
                Ok(true)
            })),
            &[],
        )
        .unwrap();
        for closing in [false, true] {
            let step = {
                let (tree, host) = &mut *connection.lock().unwrap();
                tree.filter(host, &mut cursor, 2, b"F/", &[FilterArg::Match(&arg)])
                    .unwrap()
            };
            let ScanStep::Callback(callback) = step else {
                panic!("expected a suspended scan");
            };
            callback.invoke();
            {
                let (tree, host) = &mut *connection.lock().unwrap();
                assert!(matches!(
                    tree.resume(host, &mut cursor).unwrap(),
                    ScanStep::Ready
                ));
                assert_eq!(tree.rowid(host, &mut cursor).unwrap(), 1);
                let error = if closing {
                    tree.close(host, &mut cursor).unwrap_err()
                } else {
                    tree.filter(host, &mut cursor, 2, b"", &[]).err().unwrap()
                };
                assert_eq!(error.code, ResultCode::MISUSE);
            }
            cursor.cleanup().invoke();
            assert_eq!(
                reads.load(AtomicOrdering::Relaxed),
                1 + usize::from(closing)
            );
            let (tree, host) = &mut *connection.lock().unwrap();
            if closing {
                tree.close(host, &mut cursor).unwrap();
                assert!(tree.nodes.is_empty());
                assert_eq!(host.blobs, 0);
            } else {
                assert!(matches!(
                    tree.filter(host, &mut cursor, 2, b"", &[]).unwrap(),
                    ScanStep::Ready
                ));
                assert_eq!(tree.rowid(host, &mut cursor).unwrap(), 1);
            }
        }
    }

    #[test]
    fn blob_literals_and_bindings_use_the_encoding_of_their_value_cells() {
        let blob = Value::Blob(b"4\x002\0".to_vec());
        for kind in [CoordType::Int32, CoordType::Real32] {
            for (bound, encoding, expected) in [
                (false, Encoding::Utf16Le, 42),
                (true, Encoding::Utf16Le, 42),
                (true, Encoding::Utf8, 4),
            ] {
                let mut host = TestHost::default();
                let mut tree = Rtree::create(&mut host, kind, b"main", b"r", ONE_DIM).unwrap();
                // OP_Blob and sqlite3_bind_blob both tag cells, not the SQL value's bytes.
                let mut cell = if bound {
                    Mem::from_bound_value(blob.clone(), ValueSettings::default())
                } else {
                    mem(blob.clone())
                };
                cell.change_encoding(encoding).unwrap();
                let null = Mem::default();
                let operand = cell.callback_value();
                let args = [
                    null.callback_value(),
                    null.callback_value(),
                    operand,
                    operand,
                    operand,
                ];
                assert_eq!(
                    tree.update(&mut host, &args, ConflictAction::Abort)
                        .unwrap(),
                    Some(expected)
                );

                let arg = RtreeMatchArg::new(
                    RtreeGeomCallback::Geometry(Arc::new(move |input, _| {
                        assert_eq!(input.parameters, &[expected as f64]);
                        assert_eq!(input.coords, &[expected as f64; 2]);
                        assert_eq!(input.sql_parameters[0].encoding, encoding);
                        assert_eq!(
                            input.sql_parameters[0].value,
                            Value::Blob(b"4\x002\0".to_vec())
                        );
                        Ok(true)
                    })),
                    &[operand],
                )
                .unwrap();
                drop(cell);
                let mut cursor = tree.open();
                let ScanStep::Callback(callback) = tree
                    .filter(&mut host, &mut cursor, 2, b"F/", &[FilterArg::Match(&arg)])
                    .unwrap()
                else {
                    panic!("expected a geometry callback");
                };
                callback.invoke();
                assert!(matches!(
                    tree.resume(&mut host, &mut cursor).unwrap(),
                    ScanStep::Ready
                ));
                assert_eq!(tree.rowid(&mut host, &mut cursor).unwrap(), expected);
                cursor.cleanup().invoke();
                tree.close(&mut host, &mut cursor).unwrap();
            }
        }
    }

    #[test]
    fn rtreenode_uses_the_blob_dimension_cells_encoding() {
        let node = Value::Blob(b"\0\0\0\x01\0\0\0\0\0\0\0\x07\x3f\x80\0\0\x40\0\0\0".to_vec());
        let mut dim = mem(Value::Blob(b"0\x001\0".to_vec()));
        assert_eq!(rtreenode(dim.callback_value(), &node).unwrap(), Value::Null);
        dim.change_encoding(Encoding::Utf16Le).unwrap();
        assert_eq!(
            rtreenode(dim.callback_value(), &node).unwrap(),
            text(b"{7 1 2}")
        );
    }

    #[test]
    fn integrity_checks_utf16_shadow_text_as_utf8_but_rtreenode_reads_it_as_a_blob() {
        let node = Value::Text {
            bytes: vec![b'A', 0, 0, 0],
            encoding: Encoding::Utf16Le,
        };
        let mut host = TestHost {
            node_text: Some(node.clone()),
            ..TestHost::default()
        };
        let mut check = RtreeCheck::new(&mut host, b"main", b"r", CoordType::Int32, 1);
        assert_eq!(check.get_node(ROOT).unwrap(), b"A\0");
        assert_eq!(check.finish().unwrap(), None);
        assert_eq!(
            rtreenode(mem(int(1)).callback_value(), &node).unwrap(),
            text(b"")
        );
    }

    #[test]
    fn corrupt_nodes_and_integrity_diagnostics_preserve_error_codes() {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Int32, b"main", b"r", ONE_DIM).unwrap();
        let mut cursor = tree.open();
        host.nodes.get_mut(&ROOT).unwrap()[1] = RTREE_MAX_DEPTH as u8;
        assert_eq!(
            tree.filter(&mut host, &mut cursor, 2, b"", &[])
                .err()
                .unwrap()
                .code,
            CORRUPT_VTAB
        );
        assert_eq!(host.blobs, 0);
        host.nodes.get_mut(&ROOT).unwrap()[1] = 0;
        host.fail_read = true;
        assert_eq!(
            tree.filter(&mut host, &mut cursor, 2, b"", &[])
                .err()
                .unwrap()
                .code,
            ResultCode::IOERR
        );
        tree.close(&mut host, &mut cursor).unwrap();
        assert_eq!(host.blobs, 0);

        let mut check = RtreeCheck::new(&mut host, b"main", b"r", CoordType::Int32, 1);
        assert!(check.get_node(9).is_none());
        check.check_mapping(true, -10, 5);
        check.check_cell_coord(1, 0, &[0, 0, 0, 2, 0, 0, 0, 1], None);
        assert_eq!(check.finish().unwrap().unwrap(), b"Node 9 missing from database\nMapping (-10 -> 5) missing from %_rowid table\nDimension 0 of cell 0 on node 1 is corrupt");
        host.fail_step = Some(Op::GetNode);
        let mut check = RtreeCheck::new(&mut host, b"main", b"r", CoordType::Int32, 1);
        assert!(check.get_node(9).is_none());
        assert_eq!(check.finish().unwrap_err().code, ResultCode::IOERR);
    }

    #[test]
    fn scan_respects_sql_type_order_and_strict_bounds() {
        let mut host = TestHost::default();
        let mut tree = Rtree::create(&mut host, CoordType::Real32, b"main", b"r", ONE_DIM).unwrap();
        update(
            &mut tree,
            &mut host,
            [
                Value::Null,
                Value::Null,
                int(1),
                Value::Real(f64::INFINITY),
                Value::Real(f64::INFINITY),
            ],
            ConflictAction::Abort,
        )
        .unwrap();
        let mut cursor = tree.open();
        let cases = [
            (b"C0", text(b"Inf"), false),
            (b"C0", Value::Real(f64::INFINITY), true),
            (b"B0", Value::Real(f64::INFINITY), false),
            (b"A0", Value::Null, true),
        ];
        for (plan, value, eof) in cases {
            assert!(matches!(
                tree.filter(&mut host, &mut cursor, 2, plan, &[FilterArg::Sql(&value)])
                    .unwrap(),
                ScanStep::Ready
            ));
            assert_eq!(cursor.eof(), eof, "{value:?}");
        }
        tree.begin_transaction();
        tree.close(&mut host, &mut cursor).unwrap();
        assert_eq!(host.blobs, 1);
        tree.savepoint(&mut host, 1);
        assert_eq!(host.blobs, 0);
        tree.rollback(&mut host);
    }
}
