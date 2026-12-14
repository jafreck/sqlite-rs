//! Read-only fts4aux virtual table.

use crate::fts3_eval::{doclist_varint, new_reader};
use crate::fts3_tokenizer::{c_string, copy_bytes, dequote_argument, ConfiguredTokenizer};
use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
use crate::fts3int::{
    peer_signatures, Fts3AuxRegistry, Fts3Index, Fts3MultiSegReader, Fts3SegFilter,
    Fts3SegReaderRequest, Fts3SharedRegistry, Fts3SqlHost, Fts3Step, Fts3Table, PrepareLifetime,
    PrepareVtabs, StatTable, FTS3_SEGCURSOR_ALL, FTS3_SEGMENT_IGNORE_EMPTY,
    FTS3_SEGMENT_REQUIRE_POS, FTS3_SEGMENT_SCAN, FTS_CORRUPT_VTAB,
};
use crate::{
    fts3_seg_reader_finish, fts3_seg_reader_start, fts3_seg_reader_step, fts3_segments_close,
};
use core::printf::{sqlite3_mprintf, PrintfArg};
use core::sqliteint::{
    ConnectionId, DbError, DbResult, Encoding, FunctionValue, ResultCode, Value, VirtualTableId,
};

pub const FTS3_AUX_SCHEMA: &[u8] =
    b"CREATE TABLE x(term, col, documents, occurrences, languageid HIDDEN, PRIMARY KEY(term, col, languageid)) WITHOUT ROWID";
pub const FTS4AUX_EQ_CONSTRAINT: i32 = 1;
pub const FTS4AUX_GE_CONSTRAINT: i32 = 2;
pub const FTS4AUX_LE_CONSTRAINT: i32 = 4;

const SQLITE_INDEX_CONSTRAINT_EQ: u8 = 2;
const SQLITE_INDEX_CONSTRAINT_GT: u8 = 4;
const SQLITE_INDEX_CONSTRAINT_LE: u8 = 8;
const SQLITE_INDEX_CONSTRAINT_LT: u8 = 16;
const SQLITE_INDEX_CONSTRAINT_GE: u8 = 32;

pub fn fts3_init_aux(
    registry: &mut dyn Fts3AuxRegistry,
    wrapper: Fts3SharedRegistry,
) -> DbResult<()> {
    registry.register_aux_module(wrapper)
}

pub trait Fts3AuxHost: Fts3SqlHost {
    fn fts3_index_descending(
        &self,
        id: VirtualTableId,
        database: &[u8],
        name: &[u8],
    ) -> DbResult<Option<bool>>;
}

pub struct Fts3auxTable {
    table: Fts3Table,
    wrapper: Fts3SharedRegistry,
}

#[derive(Clone, Copy)]
pub struct Fts3auxConstraint<'a> {
    pub column: i32,
    pub op: u8,
    pub usable: bool,
    pub collation: &'a [u8],
}

#[derive(Debug, PartialEq, Eq)]
pub struct Fts3auxPlan {
    pub index: i32,
    /// Constraint indices in argv order. The host must still recheck them.
    pub arguments: [Option<usize>; 3],
    pub estimated_cost: u32,
    pub order_consumed: bool,
}

pub fn fts3aux_best_index(
    constraints: &[Fts3auxConstraint<'_>],
    order_by: &[(i32, bool)],
) -> Fts3auxPlan {
    let (mut eq, mut ge, mut le, mut language) = (None, None, None, None);
    for (i, c) in constraints.iter().enumerate() {
        if c.usable && c.collation.eq_ignore_ascii_case(b"binary") {
            match (c.column, c.op) {
                (0, SQLITE_INDEX_CONSTRAINT_EQ) => eq = Some(i),
                (0, SQLITE_INDEX_CONSTRAINT_GT | SQLITE_INDEX_CONSTRAINT_GE) => ge = Some(i),
                (0, SQLITE_INDEX_CONSTRAINT_LT | SQLITE_INDEX_CONSTRAINT_LE) => le = Some(i),
                (4, SQLITE_INDEX_CONSTRAINT_EQ) => language = Some(i),
                _ => {}
            }
        }
    }
    let (index, cost, terms) = if eq.is_some() {
        (FTS4AUX_EQ_CONSTRAINT, 5, [eq, None])
    } else {
        (
            if ge.is_some() {
                FTS4AUX_GE_CONSTRAINT
            } else {
                0
            } | if le.is_some() {
                FTS4AUX_LE_CONSTRAINT
            } else {
                0
            },
            20_000 >> (u32::from(ge.is_some()) + u32::from(le.is_some())),
            [ge, le],
        )
    };
    let mut arguments = [None; 3];
    for (out, arg) in arguments
        .iter_mut()
        .zip(terms.into_iter().chain([language]).flatten())
    {
        *out = Some(arg);
    }
    Fts3auxPlan {
        index,
        arguments,
        estimated_cost: cost - u32::from(language.is_some()),
        order_consumed: order_by == [(0, false)],
    }
}

impl Fts3auxTable {
    pub fn connect(
        connection: ConnectionId,
        handle: VirtualTableId,
        wrapper: Fts3SharedRegistry,
        database: &[u8],
        args: &[&[u8]],
        declare: impl FnOnce(&[u8]) -> DbResult<()>,
    ) -> DbResult<Self> {
        let database = c_string(database);
        let (database, name) = match args {
            [name] => (database, c_string(name)),
            [db, name] if database.eq_ignore_ascii_case(b"temp") => (c_string(db), c_string(name)),
            _ => {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "invalid arguments to fts4aux constructor",
                ))
            }
        };
        declare(FTS3_AUX_SCHEMA)?;
        let mut indexes = Vec::new();
        indexes.try_reserve_exact(1)?;
        indexes.push(Fts3Index::new(0));
        Ok(Self {
            table: Fts3Table {
                connection,
                handle,
                database: copy_bytes(database)?,
                name: dequote_argument(name)?,
                columns: Vec::new(),
                not_indexed: Vec::new(),
                tokenizer: ConfiguredTokenizer::create(fts3_simple_tokenizer_module(), &[])?,
                content_table: None,
                language_id_column: None,
                auto_incremental_merge: 0,
                leaf_blocks_added: 0,
                content_lock_depth: 0,
                writes: 0,
                statements: [None; 40],
                seek_statement: None,
                read_expr_list: Vec::new(),
                write_expr_list: Vec::new(),
                node_size: 0,
                fts4: false,
                stat_table: StatTable::Absent,
                has_docsize: false,
                descending_index: false,
                ignore_savepoint: false,
                page_size: 0,
                segments_table: Vec::new(),
                open_segments_blob: None,
                savepoint: 0,
                indexes,
                max_pending_data: 0,
                pending_data: 0,
                previous_docid: 0,
                previous_language_id: 0,
                previous_delete: false,
            },
            wrapper,
        })
    }

    fn configure(&mut self, host: &mut dyn Fts3AuxHost) -> DbResult<()> {
        let sql = sqlite3_mprintf(
            b"PRAGMA %Q.table_info(%Q)",
            &[
                PrintfArg::Text(Some(&self.table.database)),
                PrintfArg::Text(Some(&self.table.name)),
            ],
            &mut Default::default(),
        )?;
        let result = (|| {
            let statement =
                host.prepare_from_ddl(&sql, PrepareLifetime::Transient, PrepareVtabs::Allow)?;
            let run = (|| {
                while host.step(statement)? == Fts3Step::Row {}
                Ok(())
            })();
            run.and(host.finalize(statement))
        })();
        if let Err(error) = result {
            // A missing table or unavailable tokenizer does not preclude a shadow scan.
            if error.code == ResultCode::NOMEM {
                return Err(error);
            }
        }
        let registry = self
            .wrapper
            .read()
            .map_err(|_| DbError::new(ResultCode::INTERNAL, "FTS3 table registry lock poisoned"))?;
        self.table.descending_index = false;
        for id in registry.connected_tables() {
            if let Some(descending) =
                host.fts3_index_descending(id, &self.table.database, &self.table.name)?
            {
                self.table.descending_index = descending;
                break;
            }
        }
        Ok(())
    }

    pub fn disconnect(mut self, host: &mut dyn Fts3SqlHost) {
        fts3_segments_close(host, &mut self.table);
        for statement in self.table.statements.into_iter().flatten() {
            // Like xDisconnect, finalization is cleanup, not statement execution.
            let _ = host.finalize(statement);
        }
    }

    pub fn open(&self) -> Fts3auxCursor {
        Fts3auxCursor::new()
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Fts3auxColstats {
    documents: i64,
    occurrences: i64,
}

pub struct Fts3auxCursor {
    reader: Fts3MultiSegReader,
    upper: Option<Vec<u8>>,
    language: i32,
    eof: bool,
    rowid: i64,
    column: usize,
    stats: Vec<Fts3auxColstats>,
}

fn text_bound(value: FunctionValue<'_>) -> DbResult<Option<Vec<u8>>> {
    if !value.is_text() {
        return Ok(None);
    }
    value
        .copy_cell()?
        .value_text(Encoding::Utf8)?
        .map(|text| copy_bytes(c_string(text)))
        .transpose()
}

impl Fts3auxCursor {
    fn new() -> Self {
        Self {
            reader: new_reader(),
            upper: None,
            language: 0,
            eof: false,
            rowid: 0,
            column: 0,
            stats: Vec::new(),
        }
    }

    pub fn close(mut self, host: &mut dyn Fts3SqlHost, table: &mut Fts3auxTable) {
        fts3_segments_close(host, &mut table.table);
        fts3_seg_reader_finish(&mut self.reader);
    }

    pub fn filter(
        &mut self,
        host: &mut dyn Fts3AuxHost,
        table: &mut Fts3auxTable,
        open_segments: peer_signatures::SegReaderCursor,
        index: i32,
        arguments: &[FunctionValue<'_>],
    ) -> DbResult<()> {
        let scan = index != FTS4AUX_EQ_CONSTRAINT;
        if scan && index & !(FTS4AUX_GE_CONSTRAINT | FTS4AUX_LE_CONSTRAINT) != 0 {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid fts4aux query plan",
            ));
        }
        fts3_seg_reader_finish(&mut self.reader);
        *self = Self::new();
        let mut args = arguments.iter().copied();
        let mut next_bound = |enabled| {
            if enabled {
                let value = args.next().ok_or_else(|| {
                    DbError::new(ResultCode::MISUSE, "missing fts4aux constraint value")
                })?;
                text_bound(value)
            } else {
                Ok(None)
            }
        };
        let term = next_bound(!scan || index & FTS4AUX_GE_CONSTRAINT != 0)?;
        self.upper = next_bound(index & FTS4AUX_LE_CONSTRAINT != 0)?;
        if let Some(value) = args.next() {
            self.language = (value.int_value() as i32).max(0);
        }
        table.configure(host)?;
        open_segments(
            host,
            &mut table.table,
            Fts3SegReaderRequest {
                language_id: self.language,
                index: 0,
                level: FTS3_SEGCURSOR_ALL,
                term: term.as_deref(),
                prefix: false,
                scan,
            },
            &mut self.reader,
        )?;
        fts3_seg_reader_start(
            host,
            &mut table.table,
            &mut self.reader,
            Fts3SegFilter {
                term,
                column: 0,
                flags: FTS3_SEGMENT_REQUIRE_POS
                    | FTS3_SEGMENT_IGNORE_EMPTY
                    | if scan { FTS3_SEGMENT_SCAN } else { 0 },
            },
        )?;
        self.next(host, table)
    }

    pub fn next(&mut self, host: &mut dyn Fts3SqlHost, table: &mut Fts3auxTable) -> DbResult<()> {
        self.rowid = self.rowid.wrapping_add(1);
        while self.column + 1 < self.stats.len() {
            self.column += 1;
            if self.stats[self.column].documents > 0 {
                return Ok(());
            }
        }
        match fts3_seg_reader_step(host, &mut table.table, &mut self.reader) {
            Ok(Fts3Step::Row) => {}
            result => {
                self.eof = true;
                return result.map(|_| ());
            }
        }
        if self
            .upper
            .as_ref()
            .is_some_and(|upper| self.reader.term > *upper)
        {
            self.eof = true;
            return Ok(());
        }
        self.column = 0;
        load_stats(&mut self.stats, &self.reader.doclist)
    }

    pub fn eof(&self) -> bool {
        self.eof
    }

    pub fn rowid(&self) -> i64 {
        self.rowid
    }

    pub fn column(&self, column: i32) -> DbResult<Value> {
        let stat = self
            .stats
            .get(self.column)
            .filter(|_| !self.eof)
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "fts4aux cursor is not on a row"))?;
        match column {
            0 => Ok(Value::Text {
                bytes: copy_bytes(&self.reader.term)?,
                encoding: Encoding::Utf8,
            }),
            1 if self.column == 0 => Ok(Value::Text {
                bytes: copy_bytes(b"*")?,
                encoding: Encoding::Utf8,
            }),
            1 => Ok(Value::Integer(self.column as i64 - 1)),
            2 => Ok(Value::Integer(stat.documents)),
            3 => Ok(Value::Integer(stat.occurrences)),
            4 => Ok(Value::Integer(i64::from(self.language))),
            _ => Err(DbError::new(ResultCode::RANGE, "invalid fts4aux column")),
        }
    }
}

fn grow_stats(output: &mut Vec<Fts3auxColstats>, count: usize) -> DbResult<()> {
    if count > output.len() {
        output.try_reserve(count - output.len())?;
        output.resize(count, Fts3auxColstats::default());
    }
    Ok(())
}

fn load_stats(output: &mut Vec<Fts3auxColstats>, mut doclist: &[u8]) -> DbResult<()> {
    grow_stats(output, 2)?;
    output.fill(Fts3auxColstats::default());
    enum State {
        Docid,
        FirstPosition,
        Position,
        Column,
    }
    let mut state = State::Docid;
    let mut column = 0;
    while !doclist.is_empty() {
        let value = doclist_varint(&mut doclist)?;
        state = match state {
            State::Docid => {
                output[0].documents += 1;
                column = 1;
                State::FirstPosition
            }
            State::Column => {
                let col = value as i32;
                if !(1..=32767).contains(&col) {
                    return Err(DbError::new(
                        FTS_CORRUPT_VTAB,
                        "invalid fts4aux doclist column",
                    ));
                }
                column = col as usize + 1;
                grow_stats(output, column + 1)?;
                output[column].documents += 1;
                State::Position
            }
            State::FirstPosition | State::Position => {
                if matches!(state, State::FirstPosition) && value > 1 {
                    output[1].documents += 1;
                }
                match value {
                    0 => State::Docid,
                    1 => State::Column,
                    _ => {
                        output[column].occurrences += 1;
                        output[0].occurrences += 1;
                        State::Position
                    }
                }
            }
        };
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fts3_tokenizer::TokenizerRegistry;
    use crate::fts3int::{Fts3HashWrapper, SegmentBlobId};
    use core::sqliteint::StatementId;
    use core::vdbemem::{ByteLength, ByteSource, Mem};
    use std::sync::{Arc, RwLock};

    struct RangeHost;

    impl Fts3SqlHost for RangeHost {
        fn prepare_from_ddl(
            &mut self,
            sql: &[u8],
            _: PrepareLifetime,
            _: PrepareVtabs,
        ) -> DbResult<StatementId> {
            assert!(sql.starts_with(b"PRAGMA"));
            Ok(StatementId(1))
        }
        fn bind(&mut self, _: StatementId, _: i32, _: Value) -> DbResult<()> {
            unreachable!()
        }
        fn step(&mut self, _: StatementId) -> DbResult<Fts3Step> {
            Ok(Fts3Step::Done)
        }
        fn column(&self, _: StatementId, _: i32) -> DbResult<FunctionValue<'_>> {
            unreachable!()
        }
        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn finalize(&mut self, _: StatementId) -> DbResult<()> {
            Ok(())
        }
        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }
        fn open_read_blob(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            _: i64,
        ) -> DbResult<SegmentBlobId> {
            unreachable!()
        }
        fn reopen_blob(&mut self, _: SegmentBlobId, _: i64) -> DbResult<()> {
            unreachable!()
        }
        fn blob_len(&self, _: SegmentBlobId) -> DbResult<usize> {
            unreachable!()
        }
        fn read_blob(&mut self, _: SegmentBlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
            unreachable!()
        }
        fn close_read_blob(&mut self, _: SegmentBlobId) {
            unreachable!()
        }
    }

    impl Fts3AuxHost for RangeHost {
        fn fts3_index_descending(
            &self,
            _: VirtualTableId,
            _: &[u8],
            _: &[u8],
        ) -> DbResult<Option<bool>> {
            Ok(None)
        }
    }

    #[test]
    fn range_plan_delivers_the_inclusive_superset_to_the_cursor() {
        let constraint = |op| Fts3auxConstraint {
            column: 0,
            op,
            usable: true,
            collation: b"BINARY",
        };
        let mut table = Fts3auxTable::connect(
            ConnectionId(0),
            VirtualTableId(0),
            Arc::new(RwLock::new(Fts3HashWrapper::new(Arc::new(
                TokenizerRegistry::default(),
            )))),
            b"main",
            &[b"docs"],
            |_| Ok(()),
        )
        .unwrap();
        let text = |b| {
            Mem::from_value(
                Value::Text {
                    bytes: vec![b],
                    encoding: Encoding::Utf8,
                },
                Default::default(),
            )
        };
        for (bounds, expected) in [
            (vec![(SQLITE_INDEX_CONSTRAINT_GT, b'b')], b"bcde".as_slice()),
            (vec![(SQLITE_INDEX_CONSTRAINT_GE, b'b')], b"bcde"),
            (vec![(SQLITE_INDEX_CONSTRAINT_LT, b'd')], b"abcd"),
            (vec![(SQLITE_INDEX_CONSTRAINT_LE, b'd')], b"abcd"),
            (
                vec![
                    (SQLITE_INDEX_CONSTRAINT_LE, b'd'),
                    (SQLITE_INDEX_CONSTRAINT_GE, b'b'),
                ],
                b"bcd",
            ),
        ] {
            let constraints: Vec<_> = bounds.iter().map(|&(op, _)| constraint(op)).collect();
            let plan = fts3aux_best_index(&constraints, &[(0, false)]);
            let cells: Vec<_> = bounds.iter().map(|&(_, b)| text(b)).collect();
            let arguments: Vec<_> = plan
                .arguments
                .into_iter()
                .flatten()
                .map(|i| cells[i].callback_value())
                .collect();
            let mut cursor = table.open();
            cursor
                .filter(
                    &mut RangeHost,
                    &mut table,
                    |_, _, _, reader| {
                        let mut leaf = Vec::new();
                        for term in b'a'..=b'e' {
                            leaf.extend([0, 1, term, 3, 1, 2, 0]);
                        }
                        reader
                            .segments
                            .push(crate::fts3_seg_reader_new(1, false, 0, 0, 0, &leaf)?);
                        Ok(())
                    },
                    plan.index,
                    &arguments,
                )
                .unwrap();
            let mut terms = Vec::new();
            while !cursor.eof() {
                if matches!(cursor.column(1).unwrap(), Value::Text { bytes, .. } if bytes == b"*") {
                    let Value::Text { bytes, .. } = cursor.column(0).unwrap() else {
                        panic!("expected term")
                    };
                    terms.extend(bytes);
                }
                cursor.next(&mut RangeHost, &mut table).unwrap();
            }
            assert_eq!(terms, expected);
        }
    }

    #[test]
    fn first_position_varint_is_decoded_before_counting_column_zero() {
        let mut stats = Vec::new();
        load_stats(&mut stats, &[1, 0x81, 0, 2, 2, 0]).unwrap();
        assert_eq!(
            stats,
            [
                Fts3auxColstats {
                    documents: 1,
                    occurrences: 1
                },
                Fts3auxColstats::default(),
                Fts3auxColstats::default(),
                Fts3auxColstats {
                    documents: 1,
                    occurrences: 1
                },
            ]
        );
        assert_eq!(
            load_stats(&mut stats, &[1, 1, 0, 0]).unwrap_err().code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn borrowed_blob_bound_is_ignored_even_if_it_contains_text() {
        let bytes = b"abc\0def";
        let blob = Mem::from_value(Value::Blob(bytes.to_vec()), Default::default());
        let mut bound = Mem::default();
        bound.shallow_copy_from(&blob).unwrap();
        assert_eq!(text_bound(bound.callback_value()).unwrap(), None);
        bound
            .set_text(
                Some(ByteSource::Static(bytes)),
                ByteLength::Exact(bytes.len()),
            )
            .unwrap();
        assert_eq!(
            text_bound(bound.callback_value()).unwrap().as_deref(),
            Some(b"abc".as_slice())
        );
    }
}
