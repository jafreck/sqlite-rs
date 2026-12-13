//! The read-only `fts5vocab` virtual table.

use crate::buffer::{fts5_mprintf, BufferOps, PoslistView as Poslist};
use crate::config::fts5_dequote;
use crate::index::format::{Fts5Index, Fts5StructureRef};
use crate::index::query::{
    sqlite3_fts5_index_query, sqlite3_fts5_iter_close, sqlite3_fts5_iter_next_scan,
    sqlite3_fts5_iter_posting, sqlite3_fts5_iter_term, Fts5QueryIter, Fts5QueryOptions,
};
use crate::spine::{Fts5Config, Fts5Detail};
use crate::types::{
    fts5_fast_get_varint32, fts5_pos2column, fts5_pos2offset, Fts5Buffer,
    FTS5INDEX_QUERY_NOTOKENDATA, FTS5INDEX_QUERY_SCAN, FTS5_CORRUPT,
};
use core::printf::{PrintfArg, PrintfArg::Text};
use core::sqliteint::{
    Bitmask, DbError, DbResult, Encoding, FunctionValue, PrepareFlags, ResultCode, SqlHost,
    StatementId, StepOutcome, Value, VirtualTableId,
};
use core::vdbemem::Mem;
use std::sync::atomic::{AtomicBool, Ordering};

const FTS5_VOCAB_COL_SCHEMA: &[u8] =
    b"CREATE TABLE vocab(term, col, doc, cnt, PRIMARY KEY(term, col)) WITHOUT ROWID";
const FTS5_VOCAB_ROW_SCHEMA: &[u8] =
    b"CREATE TABLE vocab(term, doc, cnt, PRIMARY KEY(term)) WITHOUT ROWID";
const FTS5_VOCAB_INST_SCHEMA: &[u8] =
    b"CREATE TABLE vocab(term, doc, col, offset, PRIMARY KEY(term, doc, col, offset)) WITHOUT ROWID";
const FTS5_VOCAB_TERM_EQ: u16 = 0x0100;
const FTS5_VOCAB_TERM_GE: u16 = 0x0200;
const FTS5_VOCAB_TERM_LE: u16 = 0x0400;
const FTS5_VOCAB_COLUSED_MASK: u16 = 0xff;
const ROW_OCCURRENCES_USED: u16 = 1 << 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Fts5VocabType {
    Col = 0,
    Row = 1,
    Instance = 2,
}

impl Fts5VocabType {
    pub const fn schema(self) -> &'static [u8] {
        match self {
            Self::Col => FTS5_VOCAB_COL_SCHEMA,
            Self::Row => FTS5_VOCAB_ROW_SCHEMA,
            Self::Instance => FTS5_VOCAB_INST_SCHEMA,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fts5VocabConstraintOp {
    Eq,
    Ge,
    Gt,
    Le,
    Lt,
    Other,
}

#[derive(Clone, Copy, Debug)]
pub struct Fts5VocabConstraint<'a> {
    pub column: i32,
    pub op: Fts5VocabConstraintOp,
    pub usable: bool,
    pub collation: &'a [u8],
}

#[derive(Debug, PartialEq, Eq)]
pub struct Fts5VocabPlan {
    pub index: u16,
    /// Constraint indices in argv order. SQLite must still recheck each constraint.
    pub arguments: [Option<usize>; 2],
    pub estimated_cost: u32,
    pub order_consumed: bool,
}

/// Connection-local operations needed in addition to shadow-table SQL.
pub trait Fts5VocabHost: SqlHost {
    fn declare_vocab(&mut self, schema: &[u8]) -> DbResult<()>;

    /// Resolve the live FTS5 cursor ID returned by the `MATCH '*id'` statement.
    fn fts5_table_from_cursor(
        &self,
        statement: StatementId,
        cursor_id: i64,
    ) -> Option<VirtualTableId>;

    /// Trip active MATCH cursors and flush the source table's pending writes.
    fn flush_fts5_table(&mut self, table: VirtualTableId) -> DbResult<()>;

    /// Lend the source table's index/config and its connection SQL capability.
    /// The vocabulary cursor retains the source statement, not this borrow.
    fn with_fts5_index<T>(
        &mut self,
        table: VirtualTableId,
        operation: impl FnOnce(
            &mut Fts5Index,
            &mut Fts5Config,
            Encoding,
            &mut dyn SqlHost,
        ) -> DbResult<T>,
    ) -> DbResult<T>;
}

pub struct Fts5VocabModule;

impl Fts5VocabModule {
    pub const NAME: &'static [u8] = b"fts5vocab";
    pub const VERSION: i32 = 2;

    pub fn create(host: &mut impl Fts5VocabHost, argv: &[&[u8]]) -> DbResult<Fts5VocabTable> {
        Self::connect(host, argv)
    }

    pub fn connect(host: &mut impl Fts5VocabHost, argv: &[&[u8]]) -> DbResult<Fts5VocabTable> {
        let (database, table, kind) = match *argv {
            [_, database, _, table, kind] => (database, table, kind),
            [_, b"temp", _, database, table, kind] => (database, table, kind),
            _ => {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "wrong number of vtable arguments",
                ));
            }
        };
        let kind_name = dequoted(kind)?;
        let kind = if kind_name.eq_ignore_ascii_case(b"col") {
            Fts5VocabType::Col
        } else if kind_name.eq_ignore_ascii_case(b"row") {
            Fts5VocabType::Row
        } else if kind_name.eq_ignore_ascii_case(b"instance") {
            Fts5VocabType::Instance
        } else {
            return Err(vocab_error(
                b"fts5vocab: unknown table type: %Q",
                &[Text(Some(&kind_name))],
            ));
        };
        host.declare_vocab(kind.schema())?;
        Ok(Fts5VocabTable {
            database: dequoted(database)?,
            table: dequoted(table)?,
            kind,
            utf8: is_utf8(host),
            busy: AtomicBool::new(false),
        })
    }
}

pub trait Fts5VocabRegistry {
    fn register_vocab(&mut self, module: Fts5VocabModule) -> DbResult<()>;
}

pub fn sqlite3_fts5_vocab_init(registry: &mut dyn Fts5VocabRegistry) -> DbResult<()> {
    registry.register_vocab(Fts5VocabModule)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn c_text(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len())]
}

fn dequoted(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut bytes = copy_bytes(c_text(bytes))?;
    fts5_dequote(&mut bytes);
    Ok(bytes)
}

fn vocab_error(format: &[u8], args: &[PrintfArg<'_>]) -> DbError {
    match fts5_mprintf(format, args).and_then(|message| copy_bytes(message.as_ref())) {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message),
        Err(error) => error,
    }
}

fn corrupt() -> DbError {
    DbError::new(FTS5_CORRUPT, "invalid FTS5 vocabulary posting")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn is_utf8(host: &mut dyn SqlHost) -> bool {
    let Ok(Some(stmt)) = host.prepare(b"PRAGMA encoding", PrepareFlags::default()) else {
        return false;
    };
    // If the encoding can't be determined, don't push down ranges or ordering.
    let utf8 = matches!(host.step(stmt), Ok(StepOutcome::Row))
        && matches!(host.column_text(stmt, 0), Ok(Some(text)) if c_text(text).eq_ignore_ascii_case(b"UTF-8"));
    let _ = host.finalize(stmt);
    utf8
}

#[derive(Debug)]
pub struct Fts5VocabTable {
    database: Vec<u8>,
    table: Vec<u8>,
    kind: Fts5VocabType,
    utf8: bool,
    busy: AtomicBool,
}

impl Fts5VocabTable {
    pub fn best_index(
        &self,
        constraints: &[Fts5VocabConstraint<'_>],
        order_by: &[(i32, bool)],
        col_used: Bitmask,
    ) -> Fts5VocabPlan {
        use Fts5VocabConstraintOp::{Eq, Ge, Gt, Le, Lt};
        let (mut eq, mut ge, mut le) = (None, None, None);
        for (i, constraint) in constraints.iter().enumerate() {
            if constraint.usable
                && constraint.column == 0
                && constraint.collation.eq_ignore_ascii_case(b"binary")
            {
                match constraint.op {
                    Eq => eq = Some(i),
                    Ge | Gt if self.utf8 => ge = Some(i),
                    Le | Lt if self.utf8 => le = Some(i),
                    _ => {}
                }
            }
        }

        let mut index = (col_used & u64::from(FTS5_VOCAB_COLUSED_MASK)) as u16;
        let mut arguments = [None; 2];
        let mut estimated_cost = 1_000_000;
        if let Some(eq) = eq {
            index |= FTS5_VOCAB_TERM_EQ;
            arguments[0] = Some(eq);
            estimated_cost = 100;
        } else {
            for (slot, (constraint, flag)) in arguments.iter_mut().zip(
                [(ge, FTS5_VOCAB_TERM_GE), (le, FTS5_VOCAB_TERM_LE)]
                    .into_iter()
                    .filter_map(|(constraint, flag)| Some((constraint?, flag))),
            ) {
                *slot = Some(constraint);
                index |= flag;
                estimated_cost /= 2;
            }
        }
        Fts5VocabPlan {
            index,
            arguments,
            estimated_cost,
            order_consumed: self.utf8 && order_by == [(0, false)],
        }
    }

    pub fn open(&self, host: &mut impl Fts5VocabHost) -> DbResult<Fts5VocabCursor> {
        if self.busy.load(Ordering::Acquire) {
            return Err(self.source_error(b"recursive definition for %s.%s"));
        }
        let name = Some(self.table.as_slice());
        let sql = fts5_mprintf(
            b"SELECT t.%Q FROM %Q.%Q AS t WHERE t.%Q MATCH '*id'",
            &[
                Text(name),
                Text(Some(&self.database)),
                Text(name),
                Text(name),
            ],
        )?;
        let stmt = match host.prepare(sql.as_ref(), PrepareFlags::default()) {
            Ok(Some(stmt)) => stmt,
            Ok(None)
            | Err(DbError {
                code: ResultCode::ERROR,
                ..
            }) => {
                return Err(self.source_error(b"no such fts5 table: %s.%s"));
            }
            Err(error) => return Err(error),
        };

        let table = match self.resolve_source(host, stmt) {
            Ok(Some(table)) => table,
            Ok(None) => {
                host.finalize(stmt)
                    .map_err(|error| crate::types::standard_error(error.code))?;
                return Err(self.source_error(b"no such fts5 table: %s.%s"));
            }
            Err(error) => {
                let _ = host.finalize(stmt);
                return Err(error);
            }
        };
        let cursor = host.flush_fts5_table(table).and_then(|()| {
            host.with_fts5_index(table, |_, config, _, _| {
                Fts5VocabCursor::new(self.kind, table, stmt, config)
            })
        });
        if cursor.is_err() {
            let _ = host.finalize(stmt);
        }
        cursor
    }

    fn resolve_source(
        &self,
        host: &mut impl Fts5VocabHost,
        stmt: StatementId,
    ) -> DbResult<Option<VirtualTableId>> {
        if self.busy.swap(true, Ordering::AcqRel) {
            return Err(self.source_error(b"recursive definition for %s.%s"));
        }
        let _busy = OpenGuard(&self.busy);
        if !matches!(host.step(stmt), Ok(StepOutcome::Row)) {
            return Ok(None);
        }
        let id = match host.column(stmt, 0)? {
            Value::Integer(id) | Value::IntReal(id) => *id,
            Value::Null => 0,
            _ => host.column_value(stmt, 0)?.int_value(),
        };
        Ok(host.fts5_table_from_cursor(stmt, id))
    }

    fn source_error(&self, format: &[u8]) -> DbError {
        vocab_error(
            format,
            &[Text(Some(&self.database)), Text(Some(&self.table))],
        )
    }

    pub fn disconnect(self) {}

    pub fn destroy(self) {}
}

struct OpenGuard<'a>(&'a AtomicBool);

impl Drop for OpenGuard<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

#[derive(Clone, Copy, Default)]
struct Counts {
    documents: i64,
    occurrences: i64,
}

struct Scan {
    iter: Fts5QueryIter<'static>,
    structure: Fts5StructureRef,
}

impl Scan {
    fn term(&self) -> DbResult<Option<&[u8]>> {
        if self.iter.output.is_none() {
            return Ok(None);
        }
        sqlite3_fts5_iter_term(&self.iter)
            .map(Some)
            .ok_or_else(corrupt)
    }

    fn poslist(&self) -> DbResult<Option<Poslist<'_>>> {
        let Some(output) = &self.iter.output else {
            return Ok(None);
        };
        self.iter.poslist_view(&output.poslist).map(Some)
    }
}

#[must_use = "the vocabulary cursor must be closed on its connection"]
pub struct Fts5VocabCursor {
    kind: Fts5VocabType,
    table: VirtualTableId,
    statement: StatementId,
    detail: Fts5Detail,
    scan: Option<Scan>,
    upper_term: Option<Vec<u8>>,
    col_used: u16,
    eof: bool,
    counts: Vec<Counts>,
    column: usize,
    rowid: i64,
    term: Fts5Buffer,
    instance_position: i64,
    instance_offset: usize,
}

fn value_text(value: Option<FunctionValue<'_>>) -> DbResult<Option<Mem<'_>>> {
    value
        .filter(|value| value.is_text())
        .map(FunctionValue::copy_cell)
        .transpose()
}

impl Fts5VocabCursor {
    fn new(
        kind: Fts5VocabType,
        table: VirtualTableId,
        statement: StatementId,
        config: &Fts5Config,
    ) -> DbResult<Self> {
        let count = match kind {
            Fts5VocabType::Col => config.columns.len(),
            Fts5VocabType::Row => 1,
            Fts5VocabType::Instance => 0,
        };
        let mut counts = Vec::new();
        counts.try_reserve_exact(count)?;
        counts.resize(count, Counts::default());
        Ok(Self {
            kind,
            table,
            statement,
            detail: config.detail,
            counts,
            scan: None,
            upper_term: None,
            col_used: 0,
            eof: false,
            column: 0,
            rowid: 0,
            term: Fts5Buffer::default(),
            instance_position: 0,
            instance_offset: 0,
        })
    }

    fn reset(&mut self, host: &mut impl Fts5VocabHost) -> DbResult<()> {
        let closed = if let Some(scan) = self.scan.take() {
            host.with_fts5_index(self.table, |index, _, _, sql| {
                // SQLite's iterator close consumes any index error without reporting it.
                let _ = sqlite3_fts5_iter_close(index, sql, scan.iter);
                Ok(())
            })
        } else {
            Ok(())
        };
        self.upper_term = None;
        self.col_used = 0;
        self.eof = false;
        self.counts.fill(Counts::default());
        self.column = 0;
        self.rowid = 0;
        self.instance_position = 0;
        self.instance_offset = 0;
        closed
    }

    pub fn close(mut self, host: &mut impl Fts5VocabHost) -> DbResult<()> {
        let closed = self.reset(host);
        // xClose ignores the result of finalizing the source statement.
        let _ = host.finalize(self.statement);
        closed
    }

    pub fn filter(
        &mut self,
        host: &mut impl Fts5VocabHost,
        index_number: u16,
        arguments: &[FunctionValue<'_>],
    ) -> DbResult<()> {
        self.reset(host)?;
        let term_flags = FTS5_VOCAB_TERM_EQ | FTS5_VOCAB_TERM_GE | FTS5_VOCAB_TERM_LE;
        if index_number & !(term_flags | FTS5_VOCAB_COLUSED_MASK) != 0
            || (index_number & term_flags).count_ones() as usize != arguments.len()
        {
            return Err(misuse("invalid FTS5 vocabulary filter arguments"));
        }
        self.col_used = index_number & FTS5_VOCAB_COLUSED_MASK;
        let mut arguments = arguments.iter().copied();
        let mut arg = |flag| {
            if index_number & flag == 0 {
                None
            } else {
                arguments.next()
            }
        };
        let eq = arg(FTS5_VOCAB_TERM_EQ);
        let ge = arg(FTS5_VOCAB_TERM_GE);
        let le = arg(FTS5_VOCAB_TERM_LE);
        let (flags, mut seek) = if let Some(eq) = value_text(eq)? {
            (FTS5INDEX_QUERY_NOTOKENDATA, Some(eq))
        } else {
            if let Some(mut le) = value_text(le)? {
                self.upper_term = Some(copy_bytes(le.value_text(Encoding::Utf8)?.unwrap_or(b""))?);
            }
            (FTS5INDEX_QUERY_SCAN, value_text(ge)?)
        };
        let term = match &mut seek {
            Some(value) => value.value_text(Encoding::Utf8)?.unwrap_or(b""),
            None => b"",
        };
        host.with_fts5_index(self.table, |index, config, encoding, sql| {
            let iter = sqlite3_fts5_index_query(
                index,
                sql,
                config,
                encoding,
                term,
                Fts5QueryOptions {
                    flags,
                    ..Default::default()
                },
            )?;
            let Some(structure) = index.structure_ref() else {
                let _ = sqlite3_fts5_iter_close(index, sql, iter);
                return Err(corrupt());
            };
            self.scan = Some(Scan { iter, structure });
            if self.kind == Fts5VocabType::Instance {
                self.instance_new_term()?;
                if self.eof || self.detail == Fts5Detail::None {
                    return Ok(());
                }
            }
            self.advance(index, config, sql)
        })
    }

    pub fn next(&mut self, host: &mut impl Fts5VocabHost) -> DbResult<()> {
        host.with_fts5_index(self.table, |index, config, _, sql| {
            self.advance(index, config, sql)
        })
    }

    fn advance(
        &mut self,
        index: &mut Fts5Index,
        config: &Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        let scan = self
            .scan
            .as_ref()
            .ok_or_else(|| misuse("FTS5 vocabulary cursor is not filtered"))?;
        index.structure_test(&scan.structure)?;
        self.rowid = self.rowid.wrapping_add(1);
        if self.kind == Fts5VocabType::Instance {
            let result = self.instance_next(index, config, host);
            if result.is_err() {
                self.eof = true;
            }
            return result;
        }
        self.aggregate_next(index, config, host)
    }

    fn instance_new_term(&mut self) -> DbResult<()> {
        let scan = self
            .scan
            .as_ref()
            .ok_or_else(|| misuse("FTS5 vocabulary cursor is not filtered"))?;
        let Some(term) = scan.term()? else {
            self.eof = true;
            return Ok(());
        };
        self.eof = self.upper_term.as_deref().is_some_and(|upper| term > upper);
        self.term.set::<BufferOps>(term)
    }

    fn instance_next(
        &mut self,
        index: &mut Fts5Index,
        config: &Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        loop {
            let scan = self
                .scan
                .as_mut()
                .ok_or_else(|| misuse("FTS5 vocabulary cursor is not filtered"))?;
            let poslist = scan
                .poslist()?
                .ok_or_else(|| misuse("FTS5 vocabulary cursor is at EOF"))?;
            if self.detail != Fts5Detail::None
                && !poslist.next_position(&mut self.instance_offset, &mut self.instance_position)?
            {
                return Ok(());
            }
            self.instance_position = 0;
            self.instance_offset = 0;
            sqlite3_fts5_iter_next_scan(index, host, config, &mut scan.iter)?;
            self.instance_new_term()?;
            if self.eof || self.detail == Fts5Detail::None {
                return Ok(());
            }
        }
    }

    fn aggregate_next(
        &mut self,
        index: &mut Fts5Index,
        config: &Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        if self.kind == Fts5VocabType::Col {
            if let Some((column, _)) = self
                .counts
                .iter()
                .enumerate()
                .skip(self.column + 1)
                .find(|(_, count)| count.documents != 0)
            {
                self.column = column;
                return Ok(());
            }
        }
        let scan = self
            .scan
            .as_mut()
            .ok_or_else(|| misuse("FTS5 vocabulary cursor is not filtered"))?;
        let Some(term) = scan
            .term()?
            .filter(|&term| self.upper_term.as_deref().is_none_or(|upper| term <= upper))
        else {
            self.eof = true;
            return Ok(());
        };
        self.term.set::<BufferOps>(term)?;
        self.counts.fill(Counts::default());
        self.column = 0;
        loop {
            let poslist = scan.poslist()?.ok_or_else(corrupt)?;
            if self.kind == Fts5VocabType::Row {
                count_row(
                    &mut self.counts[0],
                    poslist,
                    self.detail == Fts5Detail::Full && self.col_used & ROW_OCCURRENCES_USED != 0,
                )?;
            } else {
                count_columns(&mut self.counts, self.detail, poslist)?;
            }
            sqlite3_fts5_iter_next_scan(index, host, config, &mut scan.iter)?;
            if scan.term()? != Some(self.term.as_bytes()) {
                break;
            }
        }
        if self.kind == Fts5VocabType::Col {
            self.column = self
                .counts
                .iter()
                .position(|count| count.documents != 0)
                .ok_or_else(corrupt)?;
        }
        Ok(())
    }

    pub fn eof(&self) -> bool {
        self.eof
    }

    pub fn rowid(&self) -> i64 {
        self.rowid
    }

    pub fn column(&self, host: &mut impl Fts5VocabHost, column: usize) -> DbResult<Value> {
        if self.eof || self.scan.is_none() {
            return Err(misuse("FTS5 vocabulary cursor is not positioned on a row"));
        }
        if column == 0 {
            return text_value(self.term.as_bytes());
        }
        match (self.kind, column) {
            (Fts5VocabType::Col, 1) if self.detail == Fts5Detail::None => Ok(Value::Null),
            (Fts5VocabType::Col, 1) => self.column_name(host, self.column),
            (Fts5VocabType::Col, 2) => Ok(positive_count(self.counts[self.column].documents)),
            (Fts5VocabType::Col, 3) => Ok(positive_count(self.counts[self.column].occurrences)),
            (Fts5VocabType::Row, 1) => Ok(positive_count(self.counts[0].documents)),
            (Fts5VocabType::Row, 2) => Ok(positive_count(self.counts[0].occurrences)),
            (Fts5VocabType::Instance, 1) => {
                let scan = self.scan.as_ref().ok_or_else(corrupt)?;
                let posting = sqlite3_fts5_iter_posting(&scan.iter)?.ok_or_else(corrupt)?;
                Ok(Value::Integer(posting.rowid))
            }
            (Fts5VocabType::Instance, 2) => {
                let index = match self.detail {
                    Fts5Detail::Full => fts5_pos2column(self.instance_position),
                    Fts5Detail::Columns => self.instance_position as i32,
                    Fts5Detail::None => return Ok(Value::Null),
                };
                match usize::try_from(index) {
                    Ok(index) => self.column_name(host, index),
                    Err(_) => Ok(Value::Null),
                }
            }
            (Fts5VocabType::Instance, 3) if self.detail == Fts5Detail::Full => Ok(Value::Integer(
                i64::from(fts5_pos2offset(self.instance_position)),
            )),
            (Fts5VocabType::Instance, 3) => Ok(Value::Null),
            _ => Err(misuse("invalid FTS5 vocabulary column")),
        }
    }

    fn column_name(&self, host: &mut impl Fts5VocabHost, index: usize) -> DbResult<Value> {
        host.with_fts5_index(self.table, |_, config, _, _| {
            config
                .columns
                .get(index)
                .map_or(Ok(Value::Null), |col| text_value(c_text(&col.name)))
        })
    }
}

fn text_value(bytes: &[u8]) -> DbResult<Value> {
    Ok(Value::Text {
        bytes: copy_bytes(bytes)?,
        encoding: Encoding::Utf8,
    })
}

fn positive_count(count: i64) -> Value {
    if count > 0 {
        Value::Integer(count)
    } else {
        Value::Null
    }
}

fn count_row(count: &mut Counts, poslist: Poslist<'_>, read_occurrences: bool) -> DbResult<()> {
    if read_occurrences {
        let mut offset = 0;
        while offset < poslist.logical_len {
            if fts5_fast_get_varint32(poslist.backing, &mut offset)? == 1 {
                // The column number itself is not an occurrence.
                fts5_fast_get_varint32(poslist.backing, &mut offset)?;
            } else {
                count.occurrences += 1;
            }
        }
    }
    count.documents += 1;
    Ok(())
}

fn count_columns(counts: &mut [Counts], detail: Fts5Detail, poslist: Poslist<'_>) -> DbResult<()> {
    if detail == Fts5Detail::None {
        counts.first_mut().ok_or_else(corrupt)?.documents += 1;
        return Ok(());
    }
    let (mut offset, mut position, mut previous) = (0, 0, None);
    while !poslist.next_position(&mut offset, &mut position)? {
        let column = match detail {
            Fts5Detail::Full => i64::from(fts5_pos2column(position)),
            _ => position,
        };
        let count = usize::try_from(column)
            .ok()
            .and_then(|i| counts.get_mut(i))
            .ok_or_else(corrupt)?;
        if detail == Fts5Detail::Columns || previous != Some(column) {
            count.documents += 1;
        }
        if detail == Fts5Detail::Full {
            count.occurrences += 1;
        }
        previous = Some(column);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::format::{fts5_get_u16, fts5_segment_rowid};
    use crate::index::query::{
        sqlite3_fts5_index_begin_write, sqlite3_fts5_index_reinit, sqlite3_fts5_index_sync,
        sqlite3_fts5_index_write,
    };
    use crate::spine::Fts5Column;
    use core::sqliteint::{BlobId, BlobMode, VariableNumber};
    use core::vdbemem::ValueSettings;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    const SOURCE: VirtualTableId = VirtualTableId(7);
    const CURSOR_ID: i64 = i64::MAX - 5;

    struct Statement {
        sql: Vec<u8>,
        args: [Value; 3],
    }

    struct Host {
        source: Option<(Fts5Index, Fts5Config)>,
        statements: BTreeMap<u32, Statement>,
        blocks: BTreeMap<i64, Vec<u8>>,
        splits: BTreeMap<(i64, Vec<u8>), i64>,
        next: u32,
        row: Option<Value>,
        blob_rowid: Option<i64>,
        schema: Vec<u8>,
        encoding: &'static [u8],
        source_sql: Vec<u8>,
        source_projection: Option<Value>,
        reenter: Option<Arc<Fts5VocabTable>>,
        source_finalize_error: Option<DbError>,
        flushes: usize,
    }

    impl Host {
        fn new(detail: Fts5Detail) -> Self {
            let mut config = Fts5Config::new(b"attached".to_vec(), b"f'ts".to_vec());
            config.detail = detail;
            config.settings.page_size = Some(128);
            config.settings.cookie = 0;
            config.settings.version = Some(4);
            config.columns = [b"title".as_slice(), b"unused", b"body"]
                .into_iter()
                .map(|name| Fts5Column {
                    name: name.to_vec(),
                    unindexed: false,
                })
                .collect();
            let index = Fts5Index::new(&config).unwrap();
            let mut host = Self {
                source: Some((index, config)),
                statements: BTreeMap::new(),
                blocks: BTreeMap::new(),
                splits: BTreeMap::new(),
                next: 0,
                row: None,
                blob_rowid: None,
                schema: Vec::new(),
                encoding: b"uTf-8",
                source_sql: Vec::new(),
                source_projection: Some(Value::Integer(CURSOR_ID)),
                reenter: None,
                source_finalize_error: None,
                flushes: 0,
            };
            host.with_fts5_index(SOURCE, |index, config, _, sql| {
                sqlite3_fts5_index_reinit(index, sql, config)
            })
            .unwrap();
            host
        }

        fn populate(&mut self) {
            self.with_fts5_index(SOURCE, |index, config, encoding, sql| {
                for (rowid, tokens) in [
                    (
                        -5,
                        &[
                            (0, 0, b"a".as_slice()),
                            (0, 3, b"a"),
                            (2, 1, b"a"),
                            (2, 2, b"ab"),
                        ][..],
                    ),
                    (19, &[(2, 0, b"a".as_slice()), (2, 1, b"z")][..]),
                ] {
                    sqlite3_fts5_index_begin_write(index, sql, config, encoding, false, rowid)?;
                    for &(col, pos, token) in tokens {
                        sqlite3_fts5_index_write(index, config, col, pos, token)?;
                    }
                }
                Ok(())
            })
            .unwrap();
        }

        fn vocab(&mut self, kind: &[u8]) -> Fts5VocabTable {
            Fts5VocabModule::create(
                self,
                &[
                    b"fts5vocab",
                    b"temp",
                    b"v",
                    b"[attached]",
                    b"\"f'ts\"",
                    kind,
                ],
            )
            .unwrap()
        }

        fn rows(&mut self, cursor: &mut Fts5VocabCursor, columns: usize) -> Vec<(i64, Vec<Value>)> {
            let mut rows = Vec::new();
            while !cursor.eof() {
                let values = (0..columns)
                    .map(|col| cursor.column(self, col).unwrap())
                    .collect();
                rows.push((cursor.rowid(), values));
                cursor.next(self).unwrap();
            }
            rows
        }

        fn lock_count(&self) -> usize {
            self.statements
                .values()
                .filter(|statement| statement.sql.ends_with(b"MATCH '*id'"))
                .count()
        }
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            if sql.ends_with(b"MATCH '*id'") {
                self.source_sql = sql.to_vec();
            }
            self.next += 1;
            self.statements.insert(
                self.next,
                Statement {
                    sql: sql.to_vec(),
                    args: [Value::Null, Value::Null, Value::Null],
                },
            );
            Ok(Some(StatementId(self.next)))
        }

        fn bind(&mut self, id: StatementId, param: VariableNumber, value: &Value) -> DbResult<()> {
            self.statements.get_mut(&id.0).unwrap().args[param as usize - 1] = value.clone();
            Ok(())
        }

        fn step(&mut self, id: StatementId) -> DbResult<StepOutcome> {
            let Statement { sql, args } = &self.statements[&id.0];
            let integer = |i| match args[i] {
                Value::Integer(value) => value,
                ref value => panic!("expected integer bind, got {value:?}"),
            };
            let blob = |i| match &args[i] {
                Value::Blob(bytes) => bytes,
                value => panic!("expected blob bind, got {value:?}"),
            };
            self.row = if sql.ends_with(b"MATCH '*id'") {
                if let Some(table) = self.reenter.take() {
                    table.open(self)?.close(self)?;
                }
                self.source_projection.clone()
            } else if sql == b"PRAGMA encoding" {
                Some(text(self.encoding))
            } else if sql.ends_with(b".data_version") {
                Some(Value::Integer(1))
            } else if sql.ends_with(b"_data'(id, block) VALUES(?,?)") {
                self.blocks.insert(integer(0), blob(1).clone());
                None
            } else if sql.ends_with(b"_idx'(segid,term,pgno) VALUES(?,?,?)") {
                self.splits
                    .insert((integer(0), blob(1).clone()), integer(2));
                None
            } else if sql.starts_with(b"SELECT pgno FROM ") {
                let segment = integer(0);
                self.splits
                    .iter()
                    .rev()
                    .find(|((segid, term), _)| *segid == segment && term <= blob(1))
                    .map(|(_, &page)| Value::Integer(page))
            } else {
                panic!("unexpected SQL: {}", String::from_utf8_lossy(sql))
            };
            Ok(if self.row.is_some() {
                StepOutcome::Row
            } else {
                StepOutcome::Done
            })
        }

        fn column(&self, _: StatementId, col: usize) -> DbResult<&Value> {
            assert_eq!(col, 0);
            Ok(self.row.as_ref().unwrap())
        }

        fn column_blob(&mut self, _: StatementId, _: usize) -> DbResult<Option<&[u8]>> {
            panic!("unexpected SQL column BLOB access")
        }

        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            self.row = None;
            Ok(())
        }

        fn clear_bindings(&mut self, id: StatementId) -> DbResult<()> {
            self.statements
                .get_mut(&id.0)
                .unwrap()
                .args
                .fill(Value::Null);
            Ok(())
        }

        fn finalize(&mut self, id: StatementId) -> DbResult<()> {
            let statement = self.statements.remove(&id.0).unwrap();
            if statement.sql.ends_with(b"MATCH '*id'") {
                return self.source_finalize_error.take().map_or(Ok(()), Err);
            }
            Ok(())
        }

        fn changes(&self) -> i64 {
            1
        }
        fn last_insert_rowid(&self) -> i64 {
            0
        }
        fn set_last_insert_rowid(&mut self, _: i64) {}

        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            rowid: i64,
            mode: BlobMode,
        ) -> DbResult<BlobId> {
            assert_eq!(mode, BlobMode::ReadOnly);
            assert!(self.blob_rowid.is_none());
            self.blob_reopen(BlobId(1), rowid)?;
            Ok(BlobId(1))
        }

        fn blob_reopen(&mut self, id: BlobId, rowid: i64) -> DbResult<()> {
            assert_eq!(id, BlobId(1));
            self.blob_rowid = None;
            if !self.blocks.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "missing block"));
            }
            self.blob_rowid = Some(rowid);
            Ok(())
        }

        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(self.blocks[&self.blob_rowid.unwrap()].len())
        }

        fn blob_read(&mut self, _: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
            output.copy_from_slice(
                &self.blocks[&self.blob_rowid.unwrap()][offset..offset + output.len()],
            );
            Ok(())
        }

        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            panic!("unexpected incremental BLOB write")
        }

        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            self.blob_rowid = None;
            Ok(())
        }
    }

    impl Fts5VocabHost for Host {
        fn declare_vocab(&mut self, schema: &[u8]) -> DbResult<()> {
            self.schema = schema.to_vec();
            Ok(())
        }

        fn fts5_table_from_cursor(
            &self,
            statement: StatementId,
            cursor_id: i64,
        ) -> Option<VirtualTableId> {
            assert!(self.statements[&statement.0].sql.ends_with(b"MATCH '*id'"));
            (cursor_id == CURSOR_ID).then_some(SOURCE)
        }

        fn flush_fts5_table(&mut self, table: VirtualTableId) -> DbResult<()> {
            assert_eq!(self.lock_count(), 1);
            self.flushes += 1;
            self.with_fts5_index(table, |index, config, encoding, sql| {
                sqlite3_fts5_index_sync(index, sql, config, encoding)
            })
        }

        fn with_fts5_index<T>(
            &mut self,
            table: VirtualTableId,
            operation: impl FnOnce(
                &mut Fts5Index,
                &mut Fts5Config,
                Encoding,
                &mut dyn SqlHost,
            ) -> DbResult<T>,
        ) -> DbResult<T> {
            assert_eq!(table, SOURCE);
            let (mut index, mut config) = self.source.take().unwrap();
            let result = operation(&mut index, &mut config, Encoding::Utf8, self);
            self.source = Some((index, config));
            result
        }
    }

    fn text(bytes: &[u8]) -> Value {
        text_value(bytes).unwrap()
    }

    fn arg(value: Value) -> Mem<'static> {
        Mem::from_value(value, ValueSettings::default())
    }

    fn constraint(op: Fts5VocabConstraintOp) -> Fts5VocabConstraint<'static> {
        Fts5VocabConstraint {
            column: 0,
            op,
            usable: true,
            collation: b"BiNaRy",
        }
    }

    #[test]
    fn planner_prefers_last_binary_equality_and_gates_ranges_on_utf8() {
        use Fts5VocabConstraintOp::*;
        let mut host = Host::new(Fts5Detail::Full);
        let table = host.vocab(b"\"RoW\"");
        assert_eq!(host.schema, FTS5_VOCAB_ROW_SCHEMA);
        let bounds = [constraint(Lt), constraint(Gt), constraint(Le)];
        let plan = table.best_index(&bounds, &[(0, false)], 5);
        assert_eq!(
            plan,
            Fts5VocabPlan {
                index: FTS5_VOCAB_TERM_GE | FTS5_VOCAB_TERM_LE | 5,
                arguments: [Some(1), Some(2)],
                estimated_cost: 250_000,
                order_consumed: true,
            }
        );
        let mut candidates = bounds.to_vec();
        candidates.extend([
            constraint(Eq),
            constraint(Eq),
            Fts5VocabConstraint {
                collation: b"nocase",
                ..constraint(Eq)
            },
            Fts5VocabConstraint {
                usable: false,
                ..constraint(Eq)
            },
        ]);
        host.encoding = b"UTF-16le";
        let table = host.vocab(b"row");
        let plan = table.best_index(&candidates, &[(0, false)], 5);
        assert_eq!(plan.index, FTS5_VOCAB_TERM_EQ | 5);
        assert_eq!(plan.arguments, [Some(4), None]);
        assert_eq!(plan.estimated_cost, 100);
        assert!(!plan.order_consumed);
        assert_eq!(table.best_index(&bounds, &[], 5).estimated_cost, 1_000_000);
    }

    #[test]
    fn open_dequotes_source_holds_statement_and_clears_recursive_guard_on_error() {
        let mut host = Host::new(Fts5Detail::Full);
        let bad_arity = Fts5VocabModule::connect(
            &mut host,
            &[b"fts5vocab", b"main", b"v", b"other", b"fts", b"row"],
        )
        .unwrap_err();
        assert_eq!(
            bad_arity.message_bytes(),
            b"wrong number of vtable arguments"
        );
        let bad_type = Fts5VocabModule::connect(
            &mut host,
            &[b"fts5vocab", b"main", b"v", b"fts", b"'can''t'"],
        )
        .unwrap_err();
        assert_eq!(
            bad_type.message_bytes(),
            b"fts5vocab: unknown table type: 'can''t'"
        );

        let table = Arc::new(host.vocab(b"row"));
        host.source_projection = None;
        assert_eq!(
            table.open(&mut host).err().unwrap().message_bytes(),
            b"no such fts5 table: attached.f'ts"
        );
        host.source_projection = Some(Value::Integer(CURSOR_ID));
        host.reenter = Some(Arc::clone(&table));
        assert_eq!(
            table.open(&mut host).err().unwrap().message_bytes(),
            b"no such fts5 table: attached.f'ts"
        );
        host.reenter = Some(Arc::clone(&table));
        host.source_finalize_error = Some(DbError::new(ResultCode(266), "nested IO diagnostic"));
        assert_eq!(
            table.open(&mut host).err().unwrap(),
            crate::types::standard_error(ResultCode(266))
        );
        table.busy.store(true, Ordering::Release);
        assert_eq!(
            table.open(&mut host).err().unwrap().message_bytes(),
            b"recursive definition for attached.f'ts"
        );
        table.busy.store(false, Ordering::Release);
        assert_eq!(host.lock_count(), 0);

        let cursor = table.open(&mut host).unwrap();
        assert_eq!(
            host.source_sql,
            b"SELECT t.'f''ts' FROM 'attached'.'f''ts' AS t WHERE t.'f''ts' MATCH '*id'"
        );
        assert_eq!((host.lock_count(), host.flushes), (1, 1));
        cursor.close(&mut host).unwrap();
        assert_eq!(host.lock_count(), 0);
    }

    #[test]
    fn null_source_projection_reports_missing_table_and_finalizes_statement() {
        let mut host = Host::new(Fts5Detail::Full);
        let table = host.vocab(b"row");
        host.source_projection = Some(Value::Null);
        let error = table.open(&mut host).err().unwrap();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"no such fts5 table: attached.f'ts");
        assert_eq!((host.lock_count(), host.flushes), (0, 0));
    }

    #[test]
    fn row_and_column_counts_respect_term_bounds_and_projection() {
        let mut host = Host::new(Fts5Detail::Full);
        host.populate();
        let table = host.vocab(b"row");
        let mut cursor = table.open(&mut host).unwrap();
        let bounds = table.best_index(
            &[
                constraint(Fts5VocabConstraintOp::Gt),
                constraint(Fts5VocabConstraintOp::Le),
            ],
            &[(0, false)],
            7,
        );
        let lower = arg(text(b"a"));
        let upper = arg(text(b"ab"));
        cursor
            .filter(
                &mut host,
                bounds.index,
                &[lower.callback_value(), upper.callback_value()],
            )
            .unwrap();
        // The strict lower bound is inclusive in the scan and rechecked by SQL.
        assert_eq!(
            host.rows(&mut cursor, 3),
            [
                (1, vec![text(b"a"), Value::Integer(2), Value::Integer(4)]),
                (2, vec![text(b"ab"), Value::Integer(1), Value::Integer(1)]),
            ]
        );
        cursor
            .filter(&mut host, FTS5_VOCAB_TERM_GE | 7, &[upper.callback_value()])
            .unwrap();
        assert_eq!(
            host.rows(&mut cursor, 3),
            [
                (1, vec![text(b"ab"), Value::Integer(1), Value::Integer(1)]),
                (2, vec![text(b"z"), Value::Integer(1), Value::Integer(1)]),
            ]
        );

        let utf16 = arg(Value::Text {
            bytes: vec![b'a', 0],
            encoding: Encoding::Utf16Le,
        });
        cursor
            .filter(&mut host, FTS5_VOCAB_TERM_EQ | 3, &[utf16.callback_value()])
            .unwrap();
        assert_eq!(
            host.rows(&mut cursor, 3),
            [(1, vec![text(b"a"), Value::Integer(2), Value::Null])]
        );

        let nontext = arg(Value::Blob(b"a".to_vec()));
        cursor
            .filter(
                &mut host,
                FTS5_VOCAB_TERM_EQ | 7,
                &[nontext.callback_value()],
            )
            .unwrap();
        assert_eq!(host.rows(&mut cursor, 3).len(), 3);
        let empty = arg(text(b""));
        cursor
            .filter(&mut host, FTS5_VOCAB_TERM_LE | 7, &[empty.callback_value()])
            .unwrap();
        assert!(cursor.eof());
        cursor.close(&mut host).unwrap();

        let mut cursor = host.vocab(b"col").open(&mut host).unwrap();
        cursor
            .filter(
                &mut host,
                FTS5_VOCAB_TERM_EQ | 15,
                &[lower.callback_value()],
            )
            .unwrap();
        assert_eq!(
            host.rows(&mut cursor, 4),
            [
                (
                    1,
                    vec![
                        text(b"a"),
                        text(b"title"),
                        Value::Integer(1),
                        Value::Integer(2)
                    ]
                ),
                (
                    2,
                    vec![
                        text(b"a"),
                        text(b"body"),
                        Value::Integer(2),
                        Value::Integer(2)
                    ]
                ),
            ]
        );
        cursor.close(&mut host).unwrap();
        assert_eq!(host.blob_rowid, None);
    }

    #[test]
    fn equality_keeps_tokendata_suffixes_and_scans_only_the_main_index() {
        let mut host = Host::new(Fts5Detail::Full);
        host.with_fts5_index(SOURCE, |index, config, encoding, sql| {
            config.token_data = true;
            config.prefix_indexes = vec![1];
            sqlite3_fts5_index_begin_write(index, sql, config, encoding, false, 10)?;
            sqlite3_fts5_index_write(index, config, 0, 0, b"one")?;
            sqlite3_fts5_index_write(index, config, 0, 1, b"one\0payload")
        })
        .unwrap();
        let mut cursor = host.vocab(b"row").open(&mut host).unwrap();
        for token in [b"one".as_slice(), b"one\0payload"] {
            let value = arg(text(token));
            cursor
                .filter(&mut host, FTS5_VOCAB_TERM_EQ | 7, &[value.callback_value()])
                .unwrap();
            assert_eq!(
                host.rows(&mut cursor, 3),
                [(1, vec![text(token), Value::Integer(1), Value::Integer(1)]),]
            );
        }
        cursor.filter(&mut host, 1, &[]).unwrap();
        assert_eq!(
            host.rows(&mut cursor, 1),
            [(1, vec![text(b"one")]), (2, vec![text(b"one\0payload")]),]
        );
        cursor.close(&mut host).unwrap();
    }

    #[test]
    fn instance_rows_preserve_detail_specific_fields_and_abort_on_structure_change() {
        let term = arg(text(b"a"));
        for (detail, expected) in [
            (
                Fts5Detail::Full,
                vec![
                    (1, -5, text(b"title"), Value::Integer(0)),
                    (2, -5, text(b"title"), Value::Integer(3)),
                    (3, -5, text(b"body"), Value::Integer(1)),
                    (4, 19, text(b"body"), Value::Integer(0)),
                ],
            ),
            (
                Fts5Detail::Columns,
                vec![
                    (1, -5, text(b"title"), Value::Null),
                    (2, -5, text(b"body"), Value::Null),
                    (3, 19, text(b"body"), Value::Null),
                ],
            ),
            (
                Fts5Detail::None,
                vec![
                    (0, -5, Value::Null, Value::Null),
                    (1, 19, Value::Null, Value::Null),
                ],
            ),
        ] {
            let mut host = Host::new(detail);
            host.populate();
            let mut cursor = host.vocab(b"instance").open(&mut host).unwrap();
            cursor
                .filter(&mut host, FTS5_VOCAB_TERM_LE | 15, &[term.callback_value()])
                .unwrap();
            let expected: Vec<_> = expected
                .into_iter()
                .map(|(rowid, doc, col, offset)| {
                    (rowid, vec![text(b"a"), Value::Integer(doc), col, offset])
                })
                .collect();
            assert_eq!(host.rows(&mut cursor, 4), expected);

            cursor.filter(&mut host, 15, &[]).unwrap();
            let rowid = cursor.rowid();
            host.source.as_mut().unwrap().0.invalidate_structure();
            assert_eq!(cursor.next(&mut host).unwrap_err().code, ResultCode::ABORT);
            assert_eq!(cursor.rowid(), rowid);
            cursor.close(&mut host).unwrap();
        }
    }

    #[test]
    fn leaf_backing_finishes_started_fields_without_starting_another() {
        let mut host = Host::new(Fts5Detail::Full);
        host.with_fts5_index(SOURCE, |index, config, encoding, sql| {
            sqlite3_fts5_index_begin_write(index, sql, config, encoding, false, 5)?;
            sqlite3_fts5_index_write(index, config, 0, 0, b"a")?;
            sqlite3_fts5_index_sync(index, sql, config, encoding)
        })
        .unwrap();
        let page_id = fts5_segment_rowid(1, 1);
        let page = host.blocks.get_mut(&page_id).unwrap();
        let logical_end = usize::from(fts5_get_u16(&page[2..]).unwrap());
        assert_eq!(&page[logical_end - 1..], &[2, 4]);

        for (last_byte, offset) in [(0x81, Some(130)), (1, None)] {
            // The footer's 4 completes 0x81 as 132, or supplies the column for a
            // marker whose following offset is zero in the initialized padding.
            host.blocks.get_mut(&page_id).unwrap()[logical_end - 1] = last_byte;
            let doc = Value::Integer(1);
            let count = offset.map_or(Value::Null, |_| Value::Integer(1));
            if last_byte == 1 {
                host.with_fts5_index(SOURCE, |index, config, encoding, sql| {
                    use crate::expr::matching::sqlite3_fts5_expr_new;
                    use crate::expr::phrases::{Fts5ExprCursor, Fts5ExprIndex, Fts5ExprOrder};
                    use crate::parse::parse_match_with;
                    use crate::spine::Fts5Token;
                    let expr = sqlite3_fts5_expr_new(
                        config,
                        false,
                        None,
                        b"^a",
                        |lexer, config, phrase_to_and| {
                            parse_match_with(
                                lexer,
                                config,
                                phrase_to_and,
                                None,
                                &mut |input, emit| {
                                    emit(Fts5Token {
                                        text: input.text,
                                        start: 0,
                                        end: input.text.len(),
                                        flags: 0,
                                    })
                                },
                            )
                        },
                    )?;
                    let mut cursor = Fts5ExprCursor::new(&expr)?;
                    cursor.first(
                        &mut Fts5ExprIndex {
                            index,
                            config,
                            encoding,
                            host: sql,
                        },
                        i64::MIN,
                        i64::MAX,
                        Fts5ExprOrder::Ascending,
                    )?;
                    assert!(cursor.eof());
                    cursor.close(index, sql)
                })
                .unwrap();
            }
            let mut row = host.vocab(b"row").open(&mut host).unwrap();
            row.filter(&mut host, 7, &[]).unwrap();
            assert_eq!(
                host.rows(&mut row, 3),
                [(1, vec![text(b"a"), doc.clone(), count.clone()])]
            );
            row.close(&mut host).unwrap();

            let mut col = host.vocab(b"col").open(&mut host).unwrap();
            let result = col.filter(&mut host, 15, &[]);
            if offset.is_some() {
                result.unwrap();
                assert_eq!(
                    host.rows(&mut col, 4),
                    [(1, vec![text(b"a"), text(b"title"), doc, count])]
                );
            } else {
                assert_eq!(result.unwrap_err().code, FTS5_CORRUPT);
            }
            col.close(&mut host).unwrap();

            let mut instance = host.vocab(b"instance").open(&mut host).unwrap();
            instance.filter(&mut host, 15, &[]).unwrap();
            let expected: Vec<_> = offset
                .map(|offset| {
                    (
                        1,
                        vec![
                            text(b"a"),
                            Value::Integer(5),
                            text(b"title"),
                            Value::Integer(offset),
                        ],
                    )
                })
                .into_iter()
                .collect();
            assert_eq!(host.rows(&mut instance, 4), expected);
            instance.close(&mut host).unwrap();
        }
    }

    #[test]
    fn reduced_detail_aggregates_use_null_counts_and_corrupt_columns_error() {
        let term = arg(text(b"a"));
        for (detail, expected) in [
            (
                Fts5Detail::Columns,
                vec![
                    (
                        1,
                        vec![text(b"a"), text(b"title"), Value::Integer(1), Value::Null],
                    ),
                    (
                        2,
                        vec![text(b"a"), text(b"body"), Value::Integer(2), Value::Null],
                    ),
                ],
            ),
            (
                Fts5Detail::None,
                vec![(
                    1,
                    vec![text(b"a"), Value::Null, Value::Integer(2), Value::Null],
                )],
            ),
        ] {
            let mut host = Host::new(detail);
            host.populate();
            let mut cursor = host.vocab(b"col").open(&mut host).unwrap();
            cursor
                .filter(&mut host, FTS5_VOCAB_TERM_EQ | 15, &[term.callback_value()])
                .unwrap();
            assert_eq!(host.rows(&mut cursor, 4), expected);
            cursor.close(&mut host).unwrap();
        }
        let error = count_columns(
            &mut [Counts::default(); 2],
            Fts5Detail::Full,
            Poslist {
                backing: &[1, 2, 2],
                logical_len: 3,
            },
        )
        .unwrap_err();
        assert_eq!(error.code, FTS5_CORRUPT);
    }
}
