//! Incremental BLOB handles. The suspended statement owns the table cursor
//! and the transaction; the handle only caches the selected field's range.

#![forbid(unsafe_code)]

use std::{
    cell::{OnceCell, RefCell},
    sync::Arc,
};

use compiler::CompileHost;
use core::malloc::{Allocation, ConnectionMemory};
use core::printf::{sqlite3_vsnprintf, PrintfArg};
use core::sqliteint::{
    schema_table, Affinity, ConnectionFlags, ConnectionId, DbError, DbFlags, DbId, DbResult,
    Encoding, Expr, ExprArguments, ExprFlags, ExprOp, IndexedColumn, KeyInfo, OpenState, Parse,
    PreUpdateHook, PreUpdateValues, PrepareFlags, ResultCode, SchemaLoadState, SchemaRoot,
    StatementId, Table, TableFlags, TableId, TableKind, Value, LEGACY_SCHEMA_TABLE,
    PREFERRED_SCHEMA_TABLE, PREFERRED_TEMP_SCHEMA_TABLE,
};
use core::util::fault_sim;
use core::vdbemem::{value_from_expr, ValueEnvironment, ValueSettings};
use storage::btmutex::BtreeGuard;
use storage::btree::{
    mutation::{mark_incremental_blob, write_payload},
    page::{get_and_init_page, sqlite3_btree_cursor_has_moved, sqlite3_btree_cursor_restore},
    BtCursor, Btree,
};
use vm::vdbe::BtreeSource;
use vm::vdbeapi::{unpack_preupdate_record, Statement};
use vm::vdbeaux::part_01::PreparedCode;
use vm::vdbeaux::part_02::{
    preupdate_hook, serial_type_len, PreUpdateChange, PreUpdateKey, StatementMetadata,
};
use vm::vdbeint::MAX_SCHEMA_RETRY;
use vm::{Instruction, Opcode, Operand, Pc, ProgramBuilder, ProgramLayout, P4};

use crate::legacy::{c_string, copy_bytes, join_sql, out_of_memory};
use crate::main::{part_01::sqlite3_errstr, part_02::misuse_error};
use crate::prepare::{sqlite3_parse_object_init, sqlite3_parse_object_reset, PrepareHost};

const LIMIT_VDBE_OP: usize = 5;

/// Connection effects for the internal BLOB statement. Registration pins the
/// connection until retirement, including when close_v2 has made it a zombie.
pub trait BlobHost: PrepareHost {
    fn register_blob_statement(&mut self, code: PreparedCode) -> DbResult<StatementId>;
    fn seek_blob_statement(&mut self, id: StatementId, pc: Pc, rowid: i64) -> DbResult<bool>;
    fn with_blob_statement<T>(
        &mut self,
        id: StatementId,
        run: impl FnOnce(&mut Self, &mut Statement) -> DbResult<T>,
    ) -> DbResult<T>;
    fn finalize_blob_statement(&mut self, id: StatementId) -> DbResult<()>;
    fn set_blob_result(&mut self, code: ResultCode, cause: Option<&DbError>);
    /// Retire the statement after VM finalization, even when finalization fails.
    fn retire_blob_statement(&mut self, id: StatementId);
    /// Enter one tree under the existing connection admission. Only a write
    /// supplies a table ID for preupdate lookup. Lend stable catalog data and
    /// a snapshot of the hook without holding reentrant Rust data guards.
    fn with_blob_tree<T>(
        &mut self,
        database: DbId,
        write_table: Option<TableId>,
        run: impl FnOnce(&mut Btree, &BtreeGuard<'_>, Option<BlobPreUpdate<'_>>) -> DbResult<T>,
    ) -> DbResult<T>;
    /// Apply OOM precedence and result-code masking without otherwise
    /// replacing the connection's currently published diagnostic.
    fn blob_api_exit(&mut self, code: ResultCode) -> ResultCode;
}

pub struct BlobPreUpdate<'a> {
    pub hook: PreUpdateHook,
    pub database: &'a [u8],
    pub table: &'a Table,
    pub encoding: Encoding,
    pub memory: Option<ConnectionMemory>,
    pub value_settings: ValueSettings,
}

#[must_use = "an open BLOB must be closed on its connection"]
pub struct Incrblob {
    connection: ConnectionId,
    database: DbId,
    table: TableId,
    column: u16,
    length: i32,
    payload_offset: u32,
    seek_pc: Pc,
    statement: Option<StatementId>,
    _allocation: Option<Allocation>,
}

fn error(code: ResultCode) -> DbError {
    DbError::new(code, sqlite3_errstr(code))
}

fn misuse() -> DbError {
    error(misuse_error(line!() as i32))
}

fn diagnostic(parts: &[&[u8]]) -> DbError {
    match join_sql(parts) {
        Ok(bytes) => DbError::from_bytes(ResultCode::ERROR, bytes),
        Err(error) => error,
    }
}

fn api_exit<T>(host: &mut impl BlobHost, result: DbResult<T>) -> DbResult<T> {
    let code = result
        .as_ref()
        .map_or_else(|error| error.code, |_| ResultCode::OK);
    let code = host.blob_api_exit(code);
    if code == ResultCode::NOMEM {
        Err(out_of_memory())
    } else {
        result.map_err(|mut error| {
            error.code = code;
            error
        })
    }
}

fn publish(host: &mut impl BlobHost, cause: Option<&DbError>, message: bool) {
    let code = cause.map_or(ResultCode::OK, |error| error.code);
    host.set_blob_result(code, if message { cause } else { None });
}

enum FinalizeMode {
    Public,
    Internal,
}

fn finalize(
    host: &mut impl BlobHost,
    statement: Option<StatementId>,
    mode: FinalizeMode,
) -> DbResult<()> {
    if let Some(id) = statement {
        let result = host.finalize_blob_statement(id);
        // Public finalization masks the return code, not the diagnostic, while
        // the statement still pins a potentially zombie connection.
        let result = match mode {
            FinalizeMode::Public => api_exit(host, result),
            FinalizeMode::Internal => result,
        };
        host.retire_blob_statement(id);
        result
    } else {
        Ok(())
    }
}

fn discard_statement(host: &mut impl BlobHost, blob: &mut Incrblob) {
    drop(finalize(
        host,
        blob.statement.take(),
        FinalizeMode::Internal,
    ));
}

fn locate_table(
    host: &mut impl BlobHost,
    parse: &mut Parse<'_>,
    database: Option<&[u8]>,
    name: &[u8],
) -> DbResult<TableId> {
    if !host
        .connection()
        .db_flags
        .contains(DbFlags::SCHEMA_KNOWN_OK)
    {
        host.read_schema(parse).map_err(|mut cause| {
            // A schema read treats IOERR_NOMEM as an OOM fault; xConnect does not.
            if cause.code == ResultCode::IOERR_NOMEM
                || parse
                    .error
                    .as_ref()
                    .is_some_and(|error| error.code == ResultCode::IOERR_NOMEM)
            {
                cause.code = ResultCode::NOMEM;
            }
            cause
        })?;
    }
    let databases = host.connection().databases;
    let count = databases.len();
    let db_id = |index: usize| {
        u8::try_from(index)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(|| error(ResultCode::INTERNAL))
    };
    if let Some(database) = database {
        let index = databases
            .iter()
            .position(|slot| c_string(&slot.schema_name).eq_ignore_ascii_case(database))
            .or_else(|| (count != 0 && database.eq_ignore_ascii_case(b"main")).then_some(0));
        if let Some(index) = index {
            let db = db_id(index)?;
            let tables = &CompileHost::schema(host, db)?.schema.tables;
            let alias = name.eq_ignore_ascii_case(PREFERRED_SCHEMA_TABLE)
                || (db == DbId::TEMP
                    && (name.eq_ignore_ascii_case(LEGACY_SCHEMA_TABLE)
                        || name.eq_ignore_ascii_case(PREFERRED_TEMP_SCHEMA_TABLE)));
            if let Some(&id) = tables
                .find(name)
                .or_else(|| alias.then(|| tables.find(schema_table(db))).flatten())
            {
                return Ok(id);
            }
        }
    } else {
        for index in [1, 0].into_iter().chain(2..count).filter(|&i| i < count) {
            if let Some(&id) = CompileHost::schema(host, db_id(index)?)?
                .schema
                .tables
                .find(name)
            {
                return Ok(id);
            }
        }
        for (db, alias) in [
            (DbId::MAIN, PREFERRED_SCHEMA_TABLE),
            (DbId::TEMP, PREFERRED_TEMP_SCHEMA_TABLE),
        ] {
            if db.index() < count && name.eq_ignore_ascii_case(alias) {
                if let Some(&id) = CompileHost::schema(host, db)?
                    .schema
                    .tables
                    .find(schema_table(db))
                {
                    return Ok(id);
                }
            }
        }
    }
    if host.connection().schema_load.busy == SchemaLoadState::Idle {
        if let Some((_, id)) = host.locate_eponymous_table(name)? {
            return Ok(id);
        }
    }
    Err(match database {
        Some(db) => diagnostic(&[b"no such table: ", db, b".", name]),
        None => diagnostic(&[b"no such table: ", name]),
    })
}

fn blob_column_ref(expr: &Expr, column: u16) -> bool {
    if expr.op == ExprOp::Column && i32::from(expr.column_or_variable) == i32::from(column) {
        return true;
    }
    if expr
        .flags
        .intersects(ExprFlags::LEAF.union(ExprFlags::TOKEN_ONLY))
    {
        return false;
    }
    expr.left
        .as_deref()
        .is_some_and(|expr| blob_column_ref(expr, column))
        || expr
            .right
            .as_deref()
            .is_some_and(|expr| blob_column_ref(expr, column))
        || matches!(&expr.arguments, ExprArguments::List(args)
            if args.0.iter().any(|arg| blob_column_ref(&arg.expr, column)))
    // Schema validation disallows subqueries and window functions in predicates.
}

fn check_writable(host: &impl BlobHost, table: &Table, column: u16) -> DbResult<()> {
    for &index in &table.indexes {
        let index = host.index(index)?;
        if index
            .columns
            .iter()
            .take(usize::from(index.key_columns))
            .any(|entry| {
                matches!(entry, IndexedColumn::Expression)
                    || *entry == IndexedColumn::Column(column)
            })
            || index
                .predicate
                .as_ref()
                .is_some_and(|expr| blob_column_ref(expr, column))
        {
            return Err(DbError::new(
                ResultCode::ERROR,
                "cannot open indexed column for writing",
            ));
        }
    }
    if host
        .connection()
        .flags
        .contains(ConnectionFlags::FOREIGN_KEYS)
    {
        if let TableKind::Ordinary { foreign_keys, .. } = &table.kind {
            if foreign_keys
                .iter()
                .any(|fk| fk.columns.iter().any(|key| key.child_index == column))
            {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "cannot open foreign key column for writing",
                ));
            }
        }
    }
    Ok(())
}

fn blob_program(
    database: DbId,
    table: &Table,
    cookie: i32,
    generation: u32,
    writable: bool,
    opcode_limit: usize,
) -> DbResult<(PreparedCode, Pc)> {
    let SchemaRoot::Page(root) = table.root else {
        return Err(error(ResultCode::CORRUPT));
    };
    let root = i32::try_from(root).map_err(|_| error(ResultCode::CORRUPT))?;
    let db = database.index() as i32;
    let writes = i32::from(writable);
    let columns = i32::try_from(table.columns.len()).map_err(|_| error(ResultCode::CORRUPT))?;
    let mut program = ProgramBuilder::with_opcode_limit(
        ProgramLayout {
            registers: 1,
            cursors: 1,
            ..Default::default()
        },
        opcode_limit,
    );
    program.metadata.databases.set(database);
    if database != DbId::TEMP {
        program.metadata.lock_mask.set(database);
    }

    program.emit(Instruction::new(Opcode::Init, 0, 1, 0))?;
    let mut transaction = Instruction::new(Opcode::Transaction, db, writes, cookie);
    transaction.p4 = P4::Int32(generation as i32);
    transaction.p5 = 1;
    program.emit(transaction)?;
    let mut lock = Instruction::new(Opcode::TableLock, db, root, writes);
    lock.p4 = P4::Bytes(Arc::from(copy_bytes(&table.name)?));
    program.emit(lock)?;
    let opcode = if writable {
        Opcode::OpenWrite
    } else {
        Opcode::OpenRead
    };
    let mut open = Instruction::new(opcode, 0, root, db);
    open.p4 = P4::Int32(columns + 1);
    program.emit(open)?;
    let missing = program.new_label()?;
    let mut seek = Instruction::new(Opcode::NotExists, 0, 0, 1);
    seek.p2 = Operand::Label(missing);
    let seek_pc = program.emit(seek)?;
    // Read a non-existent trailing column to populate the header cache
    // without materializing the selected field.
    program.emit(Instruction::new(Opcode::Column, 0, columns, 1))?;
    program.emit(Instruction::new(Opcode::ResultRow, 1, 0, 0))?;
    program.resolve_label(missing)?;
    program.emit(Instruction::new(Opcode::Halt, 0, 0, 0))?;
    Ok((
        PreparedCode {
            program: Arc::new(program.finish()?),
            columns: Default::default(),
            variable_names: Default::default(),
            metadata: StatementMetadata::new(PrepareFlags(0)),
            reprepare_on_bind: Default::default(),
            uses_statement_journal: false,
            max_arguments: 0,
            explain: None,
        },
        seek_pc,
    ))
}

fn prepare_blob(
    host: &mut impl BlobHost,
    parse: &mut Parse<'_>,
    database: Option<&[u8]>,
    name: &[u8],
    column: &[u8],
    writable: bool,
) -> DbResult<Incrblob> {
    let table_id = locate_table(host, parse, database, name).map_err(|cause| {
        // A failed lookup is reported as SQLITE_ERROR with the parse diagnostic.
        let oom = cause.code == ResultCode::NOMEM;
        let mut diagnostic = parse.error.take().unwrap_or(cause);
        if oom || diagnostic.code == ResultCode::NOMEM {
            return out_of_memory();
        }
        diagnostic.code = ResultCode::ERROR;
        diagnostic
    })?;
    let table = host.table(table_id)?;
    let disallowed: Option<&[u8]> = if table.is_virtual() {
        Some(b"cannot open virtual table: ")
    } else if !table.has_rowid() {
        Some(b"cannot open table without rowid: ")
    } else if table.flags.intersects(TableFlags::HAS_GENERATED) {
        Some(b"cannot open table with generated columns: ")
    } else if table.is_view() {
        Some(b"cannot open view: ")
    } else {
        None
    };
    if let Some(prefix) = disallowed {
        return Err(diagnostic(&[prefix, name]));
    }
    // Schema identity, not the spelling of the requested database, picks
    // the first slot if the same schema is attached more than once.
    let database = host
        .connection()
        .databases
        .iter()
        .position(|db| db.schema == table.schema)
        .and_then(|i| u8::try_from(i).ok())
        .and_then(DbId::new)
        .ok_or_else(|| error(ResultCode::SCHEMA))?;
    if database == DbId::TEMP {
        host.open_temp_database(parse)?;
    }
    let table = host.table(table_id)?;
    let column = table
        .columns
        .iter()
        .position(|entry| entry.name.eq_ignore_ascii_case(column))
        .ok_or_else(|| diagnostic(&[b"no such column: \"", column, b"\""]))?;
    let column = u16::try_from(column).map_err(|_| error(ResultCode::CORRUPT))?;
    if writable {
        check_writable(host, table, column)?;
    }
    let schema = CompileHost::schema(host, database)?.schema;
    let view = host.connection();
    let (code, seek_pc) = blob_program(
        database,
        table,
        schema.cookie,
        schema.generation,
        writable,
        view.limits[LIMIT_VDBE_OP] as usize,
    )?;
    let connection = view.id;
    let statement = host.register_blob_statement(code)?;
    Ok(Incrblob {
        connection,
        database,
        table: table_id,
        column,
        length: 0,
        payload_offset: 0,
        seek_pc,
        statement: Some(statement),
        _allocation: None,
    })
}

fn no_row(rowid: i64) -> DbError {
    let mut bytes = [0; 48];
    match sqlite3_vsnprintf(
        &mut bytes,
        b"no such rowid: %lld",
        &[PrintfArg::Integer(rowid)],
        &mut Default::default(),
    ) {
        Ok(n) => diagnostic(&[&bytes[..n]]),
        Err(error) => error,
    }
}

fn blob_seek_to_row(host: &mut impl BlobHost, blob: &mut Incrblob, rowid: i64) -> DbResult<()> {
    let id = blob.statement.ok_or_else(|| error(ResultCode::ABORT))?;
    let seek = host.seek_blob_statement(id, blob.seek_pc, rowid);
    match seek {
        Ok(true) => {
            let selected = host.with_blob_statement(id, |host, statement| {
                statement.with_blob_cursor(u32::from(blob.column), |source, cursor, serial, offset| {
                    if serial < 12 {
                        return Err(DbError::new(
                            ResultCode::ERROR,
                            match serial {
                                0 => "cannot open value of type null",
                                7 => "cannot open value of type real",
                                _ => "cannot open value of type integer",
                            },
                        ));
                    }
                    if source != BtreeSource::Database(blob.database) {
                        return Err(error(ResultCode::INTERNAL));
                    }
                    host.with_blob_tree(blob.database, None, |tree, guard, _| {
                        mark_incremental_blob(tree, guard, cursor)?;
                        Ok((serial_type_len(serial) as i32, offset))
                    })
                })
            });
            match selected {
                Ok((length, payload_offset)) => {
                    blob.length = length;
                    blob.payload_offset = payload_offset;
                    Ok(())
                }
                Err(error) => {
                    // A non-TEXT/BLOB serial type takes precedence over halt.
                    drop(finalize(host, blob.statement.take(), FinalizeMode::Public));
                    Err(error)
                }
            }
        }
        Ok(false) => finalize(host, blob.statement.take(), FinalizeMode::Public)
            .and_then(|()| Err(no_row(rowid))),
        Err(cause) => {
            finalize(host, blob.statement.take(), FinalizeMode::Public).and(Err(cause))
        }
    }
}

pub fn sqlite3_blob_open(
    host: &mut impl BlobHost,
    database: Option<&[u8]>,
    table: &[u8],
    column: &[u8],
    rowid: i64,
    write_flag: i32,
) -> DbResult<Incrblob> {
    host.with_prepare(|host| {
        if host.connection().open_state != OpenState::Open {
            return Err(misuse());
        }
        let result = (|| {
            let memory = CompileHost::connection_memory(host).cloned();
            let allocation = memory
                .as_ref()
                .map(|memory| memory.allocate(std::mem::size_of::<Incrblob>()))
                .transpose()?;
            let mut attempts = 0;
            loop {
                let mut parse = memory
                    .as_ref()
                    .map_or_else(Parse::default, sqlite3_parse_object_init);
                let prepared = host.with_prepare_btrees(|host| {
                    prepare_blob(
                        host,
                        &mut parse,
                        database.map(c_string),
                        c_string(table),
                        c_string(column),
                        write_flag != 0,
                    )
                });
                let mut blob = match prepared {
                    Ok(blob) => blob,
                    Err(cause) => {
                        sqlite3_parse_object_reset(parse, || host.lookaside_for_prepare(false));
                        return Err(cause);
                    }
                };
                let result = blob_seek_to_row(host, &mut blob, rowid);
                sqlite3_parse_object_reset(parse, || host.lookaside_for_prepare(false));
                attempts += 1;
                match result {
                    Ok(()) => {
                        blob._allocation = allocation;
                        return Ok(blob);
                    }
                    Err(error)
                        if attempts < MAX_SCHEMA_RETRY && error.code == ResultCode::SCHEMA => {}
                    Err(error) => return Err(error),
                }
            }
        })();
        let result =
            if CompileHost::connection_memory(host).is_some_and(|memory| memory.malloc_failed()) {
                if let Ok(mut blob) = result {
                    discard_statement(host, &mut blob);
                }
                Err(out_of_memory())
            } else {
                result
            };
        publish(host, result.as_ref().err(), true);
        api_exit(host, result)
    })
}

pub fn sqlite3_blob_close(host: &mut impl BlobHost, blob: &mut Option<Incrblob>) -> DbResult<()> {
    if blob.is_none() {
        return Ok(());
    }
    let statement = host.with_prepare(|host| {
        if blob
            .as_ref()
            .is_some_and(|blob| blob.connection != host.connection().id)
        {
            return Err(misuse());
        }
        Ok(blob.take().and_then(|mut blob| blob.statement.take()))
    })?;
    match statement {
        Some(statement) => {
            host.with_prepare(|host| finalize(host, Some(statement), FinalizeMode::Public))
        }
        None => Ok(()),
    }
}

pub fn sqlite3_blob_bytes(blob: Option<&Incrblob>) -> i32 {
    blob.filter(|blob| blob.statement.is_some())
        .map_or(0, |blob| blob.length)
}

pub fn sqlite3_blob_reopen(
    host: &mut impl BlobHost,
    blob: Option<&mut Incrblob>,
    rowid: i64,
) -> DbResult<()> {
    let blob = blob.ok_or_else(misuse)?;
    host.with_prepare(|host| {
        if blob.connection != host.connection().id {
            return Err(misuse());
        }
        let result = match blob.statement {
            Some(id) => {
                let result = host
                    .with_blob_statement(id, |_, statement| statement.set_blob_io_error(None))
                    .and_then(|()| blob_seek_to_row(host, blob, rowid));
                if let Err(cause) = &result {
                    discard_statement(host, blob);
                    publish(host, Some(cause), true);
                }
                result
            }
            None => Err(error(ResultCode::ABORT)),
        };
        api_exit(host, result)
    })
}

enum BlobIo<'a> {
    Read(&'a mut [u8]),
    Write(&'a [u8]),
}

impl BlobIo<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Read(bytes) => bytes.len(),
            Self::Write(bytes) => bytes.len(),
        }
    }

    fn prefix(&mut self, count: usize) -> BlobIo<'_> {
        match self {
            Self::Read(bytes) => BlobIo::Read(&mut bytes[..count]),
            Self::Write(bytes) => BlobIo::Write(&bytes[..count]),
        }
    }
}

enum PayloadResult {
    Done,
    Moved(i64),
}

fn blob_payload(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    preupdate: Option<BlobPreUpdate<'_>>,
    column: u16,
    offset: u32,
    io: BlobIo<'_>,
) -> DbResult<PayloadResult> {
    match io {
        BlobIo::Read(bytes) => {
            if sqlite3_btree_cursor_has_moved(Some(cursor)) {
                if sqlite3_btree_cursor_restore(tree, guard, cursor, get_and_init_page, None, None)?
                {
                    return Err(error(ResultCode::ABORT));
                }
                return cursor.integer_key(tree, guard).map(PayloadResult::Moved);
            }
            cursor.read_payload(tree, guard, offset, bytes)?;
        }
        BlobIo::Write(bytes) => {
            if let Some(preupdate) = preupdate {
                let moved = sqlite3_btree_cursor_has_moved(Some(cursor))
                    && sqlite3_btree_cursor_restore(
                        tree,
                        guard,
                        cursor,
                        get_and_init_page,
                        None,
                        None,
                    )?;
                if !moved {
                    let rowid = cursor.integer_key(tree, guard)?;
                    preupdate.invoke(tree, guard, cursor, rowid, column)?;
                }
            }
            write_payload(tree, guard, cursor, offset, bytes)?;
        }
    }
    Ok(PayloadResult::Done)
}

fn blob_read_write(
    host: &mut impl BlobHost,
    blob: Option<&mut Incrblob>,
    count: i32,
    offset: i32,
    mut io: BlobIo<'_>,
) -> DbResult<()> {
    let blob = blob.ok_or_else(misuse)?;
    host.with_prepare(|host| {
        if blob.connection != host.connection().id {
            return Err(misuse());
        }
        let mut retry = false;
        let (result, message) = loop {
            // SQLite checks the old range even after the statement has expired.
            if count < 0
                || offset < 0
                || i64::from(offset) + i64::from(count) > i64::from(blob.length)
            {
                break (Err(error(ResultCode::ERROR)), false);
            }
            let Some(id) = blob.statement else {
                break (Err(error(ResultCode::ABORT)), false);
            };
            if count as usize > io.len() {
                return Err(misuse());
            }
            let absolute_offset = blob
                .payload_offset
                .checked_add(offset as u32)
                .ok_or_else(|| error(ResultCode::CORRUPT));
            let access = absolute_offset.and_then(|absolute_offset| host.with_blob_statement(id, |host, statement| {
                statement.with_blob_cursor(u32::from(blob.column), |source, cursor, _, _| {
                    if source != BtreeSource::Database(blob.database) {
                        return Err(error(ResultCode::INTERNAL));
                    }
                    let write_table = matches!(io, BlobIo::Write(_)).then_some(blob.table);
                    host.with_blob_tree(blob.database, write_table, |tree, guard, preupdate| {
                        blob_payload(
                            tree, guard, cursor, preupdate, blob.column, absolute_offset,
                            io.prefix(count as usize),
                        )
                    })
                })
            }));
            match access {
                Ok(PayloadResult::Done) => break (set_io_error(host, id, None), false),
                Ok(PayloadResult::Moved(rowid)) => {
                    if let Err(cause) = set_io_error(host, id, None) {
                        discard_statement(host, blob);
                        break (Err(cause), true);
                    }
                    if retry || fault_sim(210) != ResultCode::OK {
                        discard_statement(host, blob);
                        break (Err(error(ResultCode::ABORT)), false);
                    }
                    if let Err(error) = blob_seek_to_row(host, blob, rowid) {
                        break (Err(error), true);
                    }
                    retry = true;
                }
                Err(cause) => {
                    if cause.code == ResultCode::ABORT {
                        discard_statement(host, blob);
                    } else {
                        if let Err(status_error) =
                            set_io_error(host, id, Some(error(cause.code)))
                        {
                            discard_statement(host, blob);
                            break (Err(status_error), true);
                        }
                    }
                    break (Err(cause), false);
                }
            }
        };
        publish(host, result.as_ref().err(), message);
        api_exit(host, result)
    })
}

fn set_io_error(
    host: &mut impl BlobHost,
    id: StatementId,
    cause: Option<DbError>,
) -> DbResult<()> {
    host.with_blob_statement(id, |_, statement| statement.set_blob_io_error(cause))
}

pub fn sqlite3_blob_read(
    host: &mut impl BlobHost,
    blob: Option<&mut Incrblob>,
    output: &mut [u8],
    count: i32,
    offset: i32,
) -> DbResult<()> {
    blob_read_write(host, blob, count, offset, BlobIo::Read(output))
}

pub fn sqlite3_blob_write(
    host: &mut impl BlobHost,
    blob: Option<&mut Incrblob>,
    input: &[u8],
    count: i32,
    offset: i32,
) -> DbResult<()> {
    blob_read_write(host, blob, count, offset, BlobIo::Write(input))
}

impl BlobPreUpdate<'_> {
    fn invoke(
        self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        cursor: &mut BtCursor,
        rowid: i64,
        column: u16,
    ) -> DbResult<()> {
        let columns = self
            .table
            .columns
            .len()
            .try_into()
            .map_err(|_| error(ResultCode::CORRUPT))?;
        let values = BlobOldValues {
            table: self.table,
            tree,
            guard,
            cursor: RefCell::new(cursor),
            rowid: Value::Integer(rowid),
            info: KeyInfo::PreUpdate {
                encoding: self.encoding,
                key_fields: columns,
            },
            encoding: self.encoding,
            memory: self.memory,
            value_settings: self.value_settings,
            unpacked: OnceCell::new(),
            converted: OnceCell::new(),
        };
        preupdate_hook(
            &self.hook,
            self.database,
            self.table,
            PreUpdateChange {
                key: PreUpdateKey::Delete(rowid),
                trigger_depth: 0,
                blob_write_column: Some(column),
                values: &values,
            },
        )
    }
}

struct BlobOldValues<'a> {
    table: &'a Table,
    tree: &'a Btree,
    guard: &'a BtreeGuard<'a>,
    cursor: RefCell<&'a mut BtCursor>,
    rowid: Value,
    info: KeyInfo,
    encoding: Encoding,
    memory: Option<ConnectionMemory>,
    value_settings: ValueSettings,
    unpacked: OnceCell<Vec<Value>>,
    converted: OnceCell<Vec<OnceCell<Value>>>,
}

fn cache<T>(cell: &OnceCell<T>, read: impl FnOnce() -> DbResult<T>) -> DbResult<&T> {
    if let Some(value) = cell.get() {
        return Ok(value);
    }
    cell.set(read()?).map_err(|_| error(ResultCode::MISUSE))?;
    cell.get().ok_or_else(|| error(ResultCode::INTERNAL))
}

impl BlobOldValues<'_> {
    fn unpack(&self) -> DbResult<Vec<Value>> {
        let mut cursor = self
            .cursor
            .try_borrow_mut()
            .map_err(|_| error(ResultCode::MISUSE))?;
        let size = cursor.payload_size(self.tree, self.guard)? as usize;
        if let Some(memory) = &self.memory {
            let mut allocation = memory.allocate(size)?;
            let record = &mut allocation.as_mut()[..size];
            cursor.read_payload(self.tree, self.guard, 0, record)?;
            return unpack_preupdate_record(&self.info, record);
        }
        let mut record = Vec::new();
        record.try_reserve_exact(size)?;
        record.resize(size, 0);
        cursor.read_payload(self.tree, self.guard, 0, &mut record)?;
        unpack_preupdate_record(&self.info, &record)
    }

    fn old_value(&self, column: u16) -> DbResult<&Value> {
        let slot = usize::from(column);
        let definition = self
            .table
            .columns
            .get(slot)
            .ok_or_else(|| error(ResultCode::RANGE))?;
        if self.table.integer_primary_key_column == Some(column) {
            return Ok(&self.rowid);
        }
        if let Some(value) = self.converted.get().and_then(|cells| cells[slot].get()) {
            return Ok(value);
        }
        let record = cache(&self.unpacked, || self.unpack())?;
        let value = match record.get(slot) {
            Some(Value::Integer(number) | Value::IntReal(number))
                if definition.affinity == Affinity::Real =>
            {
                Value::Real(*number as f64)
            }
            Some(value) => return Ok(value),
            None => {
                let Some(index) = definition.default_index else {
                    return Ok(&Value::Null);
                };
                let TableKind::Ordinary { defaults, .. } = &self.table.kind else {
                    return Err(error(ResultCode::CORRUPT));
                };
                let expr = defaults
                    .0
                    .get(usize::from(index.get() - 1))
                    .ok_or_else(|| error(ResultCode::CORRUPT))?;
                value_from_expr(self, Some(&expr.expr), self.encoding, definition.affinity)?
                    .ok_or_else(|| error(ResultCode::CORRUPT))?
            }
        };
        let converted = cache(&self.converted, || {
            let mut cells = Vec::new();
            cells.try_reserve_exact(self.table.columns.len())?;
            cells.resize_with(self.table.columns.len(), OnceCell::new);
            Ok(cells)
        })?;
        cache(&converted[slot], || Ok(value))
    }
}

impl ValueEnvironment for BlobOldValues<'_> {
    fn value_settings(&self) -> ValueSettings {
        self.value_settings
    }

    fn connection_encoding(&self) -> Encoding {
        self.encoding
    }

    fn value_memory(&self) -> Option<ConnectionMemory> {
        self.memory.clone()
    }
}

impl PreUpdateValues for BlobOldValues<'_> {
    fn old(&self, column: u16) -> DbResult<&Value> {
        self.old_value(column).inspect_err(|error| {
            if error.code == ResultCode::NOMEM {
                if let Some(memory) = &self.memory {
                    memory.oom_fault();
                }
            }
        })
    }

    fn new_value(&self, _: u16) -> DbResult<&Value> {
        Err(error(ResultCode::MISUSE))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{cmp::Ordering, num::NonZeroU32, sync::Mutex};

    use compiler::{CatalogSchema, SchemaObject, VtabPlan, VtabPlanRequest};
    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, BtreeId, ChangeOp, CollationHost, Column,
        ColumnType, ConflictAction, ConnectionView, Db, DbMask, DiagnosticHost, FKey,
        ForeignKeyColumn, FunctionResolution, Index, IndexId, IndexKind, IndexSample,
        InterruptFlag, SavepointOp, Schema, SchemaId, SchemaInitInfo, SqlHost, Trigger, TriggerId,
        VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use storage::btmutex::BtreeLocks;
    use storage::btree::{
        cursor::{close_cursor, open_cursor_locked},
        mutation::{create_table, insert, InsertHint},
        transaction::{begin_statement, begin_transaction, commit, open, savepoint, BeginOptions},
        BtreePayload, TransactionRequest, BTREE_INTKEY, BTREE_MEMORY, BTREE_WRCSR,
    };
    use vfs::{
        os::{OpenFlags, IOERR_WRITE},
        os_unix::part_02::UnixVfs,
    };
    use vm::vdbe::{
        AdmittedTree, AutocommitChange, ChangeSite, FinalizationRun, HaltContext, HaltOutcome,
        LockedRun, PreUpdateInput, PreUpdateRecord, TransactionCursorHost,
        TransactionCursorServices, TransactionState, TriggerCounters, VirtualCursorId,
        VmFinalizationHost,
    };
    use vm::vdbeapi::{preupdate_blobwrite, preupdate_old, StatementHost};
    use vm::vdbeaux::part_02::ReprepareInput;
    use vm::vdbeint::ExplainMode;
    use vm::{Mem, Step, VmHost};

    const ID: TableId = TableId(8);

    struct Fixture<'a> {
        tree: Btree,
        guard: BtreeGuard<'a>,
        db: [Db; 1],
        schema: Schema,
        schema_load: SchemaInitInfo,
        flags: ConnectionFlags,
        table: Table,
        index: Option<Index>,
        interrupt: InterruptFlag,
        transaction: TransactionState,
        hook: Option<PreUpdateHook>,
        blob: Option<Statement>,
        begins: usize,
        registered: u32,
        retired: u32,
        halts: Vec<ResultCode>,
        halt_error: Option<DbError>,
        extended_results: bool,
        api_exits: Vec<(ResultCode, usize)>,
        schema_read_error: Option<DbError>,
        eponymous_error: Option<DbError>,
        diagnostic: Option<DbError>,
    }

    fn column(name: &[u8]) -> Column {
        Column {
            name: name.into(),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Blob,
            not_null: ConflictAction::None,
            size_estimate: 0,
            name_hash: 0,
            default_index: None,
            flags: Default::default(),
        }
    }

    fn put(tree: &mut Btree, guard: &BtreeGuard<'_>, root: u32, rowid: i64, data: &[u8]) {
        let mut writer = open_cursor_locked(tree, guard, root, BTREE_WRCSR, None).unwrap();
        insert(
            tree,
            guard,
            &mut writer,
            &BtreePayload::Table {
                rowid,
                data,
                zero_tail: 0,
            },
            InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            },
            None,
        )
        .unwrap();
        close_cursor(tree, guard, writer).unwrap();
    }

    fn with_fixture(run: impl FnOnce(Fixture<'_>)) {
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        let root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        for (rowid, data) in [
            (-7, b"\x03\x00\x12abc".as_slice()),
            (i64::MAX, b"\x03\x00\x11\xffz"),
            (0, b"\x03\x00\x0c"),
            (7, b"\x03\x00\x01\x2a"),
            (8, b"\x03\x00\x07\x40\x08\x00\x00\x00\x00\x00\x00"),
            (9, b"\x02\x00"),
        ] {
            put(&mut tree, &guard, root, rowid, data);
        }
        commit(&mut tree, &guard, Default::default()).unwrap();
        let mut schema = Schema::default();
        schema
            .tables
            .insert(b"objects".as_slice().into(), Some(ID))
            .unwrap();
        run(Fixture {
            tree,
            guard,
            db: [Db {
                schema_name: b"main".as_slice().into(),
                btree: Some(BtreeId(1)),
                safety_level: 1,
                explicit_synchronous: false,
                schema: SchemaId(1),
            }],
            schema,
            schema_load: SchemaInitInfo::default(),
            flags: ConnectionFlags::default(),
            table: Table {
                name: b"objects".as_slice().into(),
                columns: vec![column(b"id"), column(b"body")],
                indexes: Vec::new(),
                affinities: Vec::new(),
                checks_or_view_column_names: Default::default(),
                root: SchemaRoot::Page(root),
                flags: TableFlags::default(),
                integer_primary_key_column: Some(0),
                non_virtual_columns: 2,
                row_estimate: 0,
                row_size_estimate: 0,
                key_conflict: ConflictAction::None,
                kind: TableKind::Ordinary {
                    add_column_offset: 0,
                    foreign_keys: Vec::new(),
                    defaults: Default::default(),
                },
                triggers: Vec::new(),
                schema: SchemaId(1),
                column_hashes: [0; 16],
            },
            index: None,
            interrupt: InterruptFlag::default(),
            transaction: TransactionState::default(),
            hook: None,
            begins: 0,
            blob: None,
            registered: 0,
            retired: 0,
            halts: Vec::new(),
            halt_error: None,
            extended_results: false,
            api_exits: Vec::new(),
            schema_read_error: None,
            eponymous_error: None,
            diagnostic: None,
        });
    }

    macro_rules! unexpected {
        ($(fn $name:ident($($args:tt)*) $(-> $ret:ty)?;)*) => {
            $(fn $name($($args)*) $(-> $ret)? { panic!("unexpected {}", stringify!($name)) })*
        };
    }

    impl CompileHost for Fixture<'_> {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(1),
                databases: &self.db,
                encoding: Encoding::Utf8,
                flags: self.flags,
                db_flags: if self.schema_read_error.is_none() {
                    DbFlags::SCHEMA_KNOWN_OK
                } else {
                    DbFlags::default()
                },
                disabled_optimizations: 0,
                limits: &HARD_LIMITS,
                schema_load: &self.schema_load,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }
        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            assert_eq!(db, DbId::MAIN);
            Ok(CatalogSchema {
                id: self.db[0].schema,
                schema: &self.schema,
                shared_cache: false,
            })
        }
        fn table(&self, id: TableId) -> DbResult<&Table> {
            assert_eq!(id, ID);
            Ok(&self.table)
        }
        fn index(&self, id: IndexId) -> DbResult<&Index> {
            assert_eq!(id, IndexId(1));
            Ok(self.index.as_ref().unwrap())
        }
        fn locate_eponymous_table(&mut self, _: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
            self.eponymous_error.take().map_or(Ok(None), Err)
        }
        fn read_schema(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
            let diagnostic = self
                .schema_read_error
                .take()
                .expect("unexpected schema read");
            let cause = error(diagnostic.code);
            parse.error = Some(diagnostic);
            Err(cause)
        }
        unexpected! {
            fn trigger(&self, _: TriggerId) -> DbResult<&Trigger>;
            fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]>;
            fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()>;
            fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_>;
            fn collations(&mut self) -> &mut dyn CollationHost;
            fn diagnostics(&mut self) -> &mut dyn DiagnosticHost;
            fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
            fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId>;
            fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()>;
            fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    impl PrepareHost for Fixture<'_> {
        fn with_prepare<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            run(self)
        }
        fn with_prepare_btrees<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            run(self)
        }
        unexpected! {
            fn check_schema_locks(&mut self) -> DbResult<()>;
            fn drain_vtab_disconnects(&mut self) -> DbResult<()>;
            fn reset_schema(&mut self, _: Option<DbId>) -> DbResult<()>;
            fn lookaside_for_prepare(&mut self, _: bool);
            fn prepare_interrupt(&self) -> Option<Arc<InterruptFlag>>;
            fn has_active_vm(&self) -> bool;
            fn reset_prepare_busy_count(&mut self);
            fn prepare_api_exit(&mut self, _: Option<&DbError>, _: Option<usize>) -> ResultCode;
        }
    }

    impl VmHost for Fixture<'_> {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn with_btree_locks(&mut self, mask: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
            assert!(mask.test(DbId::MAIN));
            run(self);
            Ok(())
        }
        fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
            Ok(self)
        }
        fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
            assert_eq!(source, BtreeSource::Database(DbId::MAIN));
            Ok((&mut self.tree, &self.guard))
        }
        fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
            let (tree, guard) = self.btree(source)?;
            close_cursor(tree, guard, cursor).map(drop)
        }
        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }
        fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
            self.halts
                .push(halt.error.map_or(ResultCode::OK, |error| error.code));
            self.halt_error
                .take()
                .map_or(HaltOutcome::Complete, HaltOutcome::ReplaceError)
        }
        fn schema(&self, db: DbId) -> DbResult<&Schema> {
            Ok(CompileHost::schema(self, db)?.schema)
        }
        fn reset_schema(&mut self, db: DbId) -> DbResult<()> {
            assert_eq!(db, DbId::MAIN);
            self.schema.cookie = 0;
            self.schema.generation += 1;
            Ok(())
        }
        unexpected! {
            fn publish_trigger_changes(&mut self, _: i64);
            fn restore_trigger_counters(&mut self, _: TriggerCounters);
        }
    }

    impl TransactionCursorHost for Fixture<'_> {
        fn transaction_cursor_services(&mut self) -> DbResult<&mut dyn TransactionCursorServices> {
            Ok(self)
        }
    }

    impl TransactionCursorServices for Fixture<'_> {
        fn transaction_state(&mut self) -> &mut TransactionState {
            &mut self.transaction
        }
        fn begin_database(&mut self, db: DbId, mode: TransactionRequest) -> DbResult<Option<i32>> {
            assert_eq!(db, DbId::MAIN);
            self.begins += 1;
            let mut cookie = 0;
            begin_transaction(
                &mut self.tree,
                &self.guard,
                mode,
                Some(&mut cookie),
                BeginOptions::default(),
            )?;
            Ok(Some(cookie as i32))
        }
        fn uses_statement_journal(&self) -> bool {
            false
        }
        fn expired(&self) -> bool {
            false
        }
        fn expire_on_schema_mismatch(&mut self) {}
        unexpected! {
            fn check_deferred_foreign_keys(&mut self) -> DbResult<()>;
            fn rollback_all(&mut self, _: ResultCode);
            fn stage_autocommit(&mut self, _: AutocommitChange);
            fn remember_statement_constraints(&mut self, _: NonZeroU32, _: (i64, i64));
            fn trip_savepoint_cursors(&mut self, _: DbId, _: ResultCode, _: bool) -> DbResult<()>;
            fn apply_savepoint(&mut self, _: DbId, _: SavepointOp, _: i32) -> DbResult<()>;
            fn expire_and_reset_schemas(&mut self) -> DbResult<()>;
            fn schema_parse_active(&self) -> bool;
            fn schema_cookie_written(&mut self, _: DbId, _: i32);
            fn file_format_written(&mut self, _: DbId, _: u8);
            fn expire_for_temp_cookie(&mut self);
            fn btree_with_interrupt(&mut self, _: BtreeSource) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)>;
            fn btree_pair(&mut self, _: BtreeSource, _: BtreeSource) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)>;
            fn has_pre_update_hook(&self) -> bool;
            fn has_update_hook(&self) -> bool;
            fn trigger_depth(&self) -> usize;
            fn pre_update(&mut self, _: &ChangeSite, _: Option<PreUpdateRecord<'_>>, _: Option<PreUpdateInput<'_>>) -> DbResult<()>;
            fn post_update(&mut self, _: &ChangeSite);
            fn set_last_insert_rowid(&mut self, _: i64);
        }
    }

    impl VmFinalizationHost for Fixture<'_> {
        unexpected! {
            fn with_finalization_locks(&mut self, _: DbMask, _: &mut FinalizationRun<'_>);
            fn dispose_virtual_cursor(&mut self, _: VirtualCursorId);
            fn discard_statement(&mut self, _: HaltContext<'_>) -> DbResult<()>;
        }
    }

    impl StatementHost for Fixture<'_> {
        fn set_api_result(&mut self, code: ResultCode, cause: Option<&DbError>) {
            self.diagnostic =
                (code != ResultCode::OK).then(|| cause.cloned().unwrap_or_else(|| error(code)));
        }
        fn active_statement_count(&self) -> usize {
            (self.registered - self.retired) as usize
        }
        fn enter_execution(&mut self) {}
        fn leave_execution(&mut self) {}
        unexpected! {
            fn set_api_code(&mut self, _: ResultCode);
            fn trigger_eqp(&self) -> bool;
            fn log_misuse(&mut self, _: &DbError, _: Option<&[u8]>);
            fn profile_enabled(&self) -> bool;
            fn profile_clock(&mut self) -> Option<i64>;
            fn legacy_profile(&mut self, _: &[u8], _: i64);
            fn trace_profile(&mut self, _: StatementId, _: i64);
            fn autocommit(&self) -> bool;
            fn wal_database_count(&self) -> usize;
            fn take_wal_frames(&mut self, _: usize) -> u32;
            fn wal_callback(&mut self, _: usize, _: u32) -> DbResult<()>;
            fn reprepare(&mut self, _: ReprepareInput<'_>, _: &[Mem<'static>], _: Option<ExplainMode>) -> DbResult<PreparedCode>;
            fn display_p4(&mut self, _: &P4) -> DbResult<Option<Vec<u8>>>;
            fn column_malloc_failure(&mut self);
        }
    }

    impl BlobHost for Fixture<'_> {
        fn register_blob_statement(&mut self, code: PreparedCode) -> DbResult<StatementId> {
            let ready = code.into_ready(self)?;
            assert!(self.blob.is_none());
            self.registered += 1;
            let id = StatementId(self.registered);
            self.blob = Some(Statement::new(id, self.connection().id, ready));
            Ok(id)
        }
        fn seek_blob_statement(&mut self, id: StatementId, pc: Pc, rowid: i64) -> DbResult<bool> {
            self.with_blob_statement(id, |host, stmt| match stmt.seek_blob_row(host, pc, rowid)? {
                Step::Row(_) => Ok(true),
                Step::Done => Ok(false),
                Step::Busy(error) | Step::Reprepare(error) => Err(error),
            })
        }
        fn with_blob_statement<T>(
            &mut self,
            id: StatementId,
            run: impl FnOnce(&mut Self, &mut Statement) -> DbResult<T>,
        ) -> DbResult<T> {
            let mut statement = self.blob.take().unwrap();
            assert_eq!(id, statement.id);
            let result = run(self, &mut statement);
            self.blob = Some(statement);
            result
        }
        fn finalize_blob_statement(&mut self, id: StatementId) -> DbResult<()> {
            let statement = self.blob.take().unwrap();
            assert_eq!(id, statement.id);
            statement.finalize(self)
        }
        fn set_blob_result(&mut self, code: ResultCode, cause: Option<&DbError>) {
            self.set_api_result(code, cause);
        }
        fn retire_blob_statement(&mut self, _: StatementId) {
            self.retired += 1;
        }
        fn with_blob_tree<T>(
            &mut self,
            database: DbId,
            write_table: Option<TableId>,
            run: impl FnOnce(&mut Btree, &BtreeGuard<'_>, Option<BlobPreUpdate<'_>>) -> DbResult<T>,
        ) -> DbResult<T> {
            assert_eq!(database, DbId::MAIN);
            let preupdate = write_table
                .and(self.hook.clone())
                .map(|hook| BlobPreUpdate {
                    hook,
                    database: &self.db[0].schema_name,
                    table: &self.table,
                    encoding: Encoding::Utf8,
                    memory: None,
                    value_settings: ValueSettings::default(),
                });
            run(&mut self.tree, &self.guard, preupdate)
        }
        fn blob_api_exit(&mut self, code: ResultCode) -> ResultCode {
            self.api_exits.push((code, self.active_statement_count()));
            if self.extended_results {
                code
            } else {
                code.primary()
            }
        }
    }

    #[test]
    fn public_finalize_masks_the_return_before_retiring_the_statement() {
        for extended_results in [false, true] {
            with_fixture(|mut host| {
                host.extended_results = extended_results;
                let expected = if extended_results {
                    IOERR_WRITE
                } else {
                    ResultCode::IOERR
                };
                let failure = DbError::new(IOERR_WRITE, "committing BLOB write failed");
                let mut blob =
                    Some(sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 1).unwrap());
                host.halt_error = Some(failure.clone());
                host.api_exits.clear();
                let cause = sqlite3_blob_close(&mut host, &mut blob).unwrap_err();
                assert_eq!(cause.code, expected);
                assert_eq!(cause.message_bytes(), failure.message_bytes());
                assert_eq!(host.diagnostic.as_ref(), Some(&failure));
                assert_eq!(host.api_exits, [(IOERR_WRITE, 1)]);
                assert!(blob.is_none());
                assert_eq!(host.active_statement_count(), 0);

                let mut blob =
                    Some(sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 1).unwrap());
                host.halt_error = Some(failure.clone());
                host.api_exits.clear();
                let cause = sqlite3_blob_reopen(&mut host, blob.as_mut(), -8).unwrap_err();
                assert_eq!(cause.code, expected);
                assert_eq!(cause.message_bytes(), failure.message_bytes());
                assert_eq!(host.diagnostic.as_ref(), Some(&cause));
                assert_eq!(host.api_exits, [(IOERR_WRITE, 1), (expected, 0)]);
                assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 0);
                assert_eq!(host.active_statement_count(), 0);
                sqlite3_blob_close(&mut host, &mut blob).unwrap();
            });
        }
    }

    #[test]
    fn open_reports_lookup_failures_as_sqlite_error_except_for_oom() {
        with_fixture(|mut host| {
            host.schema_read_error = Some(DbError::from_bytes(
                ResultCode::CORRUPT,
                b"malformed schema: \xff".as_slice(),
            ));
            let cause = sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 0)
                .err()
                .unwrap();
            assert_eq!(cause.code, ResultCode::ERROR);
            assert_eq!(cause.message_bytes(), b"malformed schema: \xff");
            assert_eq!(host.diagnostic.as_ref(), Some(&cause));

            for code in [ResultCode::AUTH, ResultCode::IOERR_NOMEM] {
                host.eponymous_error = Some(DbError::from_bytes(
                    code,
                    b"module rejected: \xff".as_slice(),
                ));
                let cause = sqlite3_blob_open(&mut host, None, b"module", b"body", -7, 0)
                    .err()
                    .unwrap();
                assert_eq!(cause.code, ResultCode::ERROR);
                assert_eq!(cause.message_bytes(), b"module rejected: \xff");
                assert_eq!(host.diagnostic.as_ref(), Some(&cause));
            }

            host.schema_read_error = Some(error(ResultCode::IOERR_NOMEM));
            let cause = sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 0)
                .err()
                .unwrap();
            assert_eq!(cause.code, ResultCode::NOMEM);
            assert_eq!(host.diagnostic.as_ref(), Some(&cause));
            assert_eq!(host.registered, 0);
        });
    }

    #[test]
    fn open_retries_schema_and_reopen_keeps_the_transaction_and_preupdate_semantics() {
        with_fixture(|mut host| {
            host.schema.cookie = 44;
            let writes = Arc::new(Mutex::new(Vec::new()));
            let events = Arc::clone(&writes);
            host.hook = Some(Arc::new(move |event| {
                assert_eq!(
                    (event.op, event.database, event.table),
                    (ChangeOp::Delete, b"main".as_slice(), b"objects".as_slice())
                );
                assert_eq!((event.old_rowid, event.new_rowid), (Some(-7), Some(-7)));
                assert_eq!(preupdate_blobwrite(Some(&event)), 1);
                assert_eq!(preupdate_old(Some(&event), 0).unwrap(), &Value::Integer(-7));
                events
                    .lock()
                    .unwrap()
                    .push(preupdate_old(Some(&event), 1).unwrap().clone());
            }));
            let mut blob = Some(
                sqlite3_blob_open(&mut host, Some(b"MAIN"), b"Objects", b"BODY", -7, -1).unwrap(),
            );
            assert_eq!((host.registered, host.retired, host.begins), (2, 1, 2));
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 3);
            sqlite3_blob_write(&mut host, blob.as_mut(), b"Xignored", 1, 1).unwrap();
            let mut bytes = [0; 3];
            sqlite3_blob_read(&mut host, blob.as_mut(), &mut bytes, 3, 0).unwrap();
            assert_eq!(&bytes, b"aXc");
            assert_eq!(*writes.lock().unwrap(), [Value::Blob(b"abc".to_vec())]);

            sqlite3_blob_reopen(&mut host, blob.as_mut(), i64::MAX).unwrap();
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 2);
            sqlite3_blob_read(&mut host, blob.as_mut(), &mut bytes, 2, 0).unwrap();
            assert_eq!(bytes, [0xff, b'z', b'c']);
            sqlite3_blob_reopen(&mut host, blob.as_mut(), 0).unwrap();
            sqlite3_blob_read(&mut host, blob.as_mut(), &mut [], 0, 0).unwrap();
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 0);
            assert_eq!(host.begins, 2);
            sqlite3_blob_close(&mut host, &mut blob).unwrap();
            assert_eq!(host.halts, [ResultCode::SCHEMA, ResultCode::OK]);
            assert_eq!(host.registered, host.retired);
        });
    }

    #[test]
    fn bounds_are_transient_and_failed_reopen_permanently_invalidates_the_handle() {
        with_fixture(|mut host| {
            let mut blob =
                Some(sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 0).unwrap());
            for (count, offset) in [(-1, 0), (0, -1), (i32::MAX, i32::MAX), (1, 3)] {
                assert_eq!(
                    sqlite3_blob_read(&mut host, blob.as_mut(), &mut [0], count, offset)
                        .unwrap_err()
                        .code,
                    ResultCode::ERROR
                );
            }
            sqlite3_blob_read(&mut host, blob.as_mut(), &mut [], 0, 3).unwrap();
            assert_eq!(
                sqlite3_blob_write(&mut host, blob.as_mut(), b"x", 1, 0)
                    .unwrap_err()
                    .code,
                ResultCode::READONLY
            );
            assert_eq!(
                sqlite3_blob_close(&mut host, &mut blob).unwrap_err().code,
                ResultCode::READONLY
            );
            assert!(blob.is_none());

            blob = Some(sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 0).unwrap());
            let cause = sqlite3_blob_reopen(&mut host, blob.as_mut(), i64::MIN).unwrap_err();
            assert_eq!(
                cause.message_bytes(),
                b"no such rowid: -9223372036854775808"
            );
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 0);
            assert_eq!(
                sqlite3_blob_reopen(&mut host, blob.as_mut(), -7)
                    .unwrap_err()
                    .code,
                ResultCode::ABORT
            );
            assert_eq!(host.diagnostic.as_ref(), Some(&cause));
            assert_eq!(
                sqlite3_blob_read(&mut host, blob.as_mut(), &mut [], 0, 4)
                    .unwrap_err()
                    .code,
                ResultCode::ERROR
            );
            assert_eq!(
                sqlite3_blob_read(&mut host, blob.as_mut(), &mut [], 0, 0)
                    .unwrap_err()
                    .code,
                ResultCode::ABORT
            );
            sqlite3_blob_close(&mut host, &mut blob).unwrap();
            sqlite3_blob_close(&mut host, &mut blob).unwrap();
            for (row, message) in [(7, "integer"), (8, "real"), (9, "null")] {
                let cause = sqlite3_blob_open(&mut host, None, b"objects", b"body", row, 0)
                    .err()
                    .unwrap();
                assert_eq!(
                    cause.message_bytes(),
                    format!("cannot open value of type {message}").as_bytes()
                );
            }
            assert_eq!(host.registered, host.retired);
        });
    }

    #[test]
    fn rollback_refreshes_both_the_payload_offset_and_length_before_retry() {
        with_fixture(|mut host| {
            begin_transaction(
                &mut host.tree,
                &host.guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
            begin_statement(&host.tree, &host.guard, 1, 0).unwrap();
            let SchemaRoot::Page(root) = host.table.root else {
                unreachable!()
            };
            put(
                &mut host.tree,
                &host.guard,
                root,
                -7,
                b"\x03\x15\x16prefABCDE",
            );
            let mut blob =
                Some(sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 0).unwrap());
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 5);
            savepoint(&host.tree, &host.guard, SavepointOp::Rollback, 0).unwrap();
            let mut bytes = [b'!'; 5];
            assert_eq!(
                sqlite3_blob_read(&mut host, blob.as_mut(), &mut bytes, 4, 0)
                    .unwrap_err()
                    .code,
                ResultCode::ERROR
            );
            assert_eq!(&bytes, b"!!!!!");
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 3);
            sqlite3_blob_read(&mut host, blob.as_mut(), &mut bytes, 3, 0).unwrap();
            assert_eq!(&bytes, b"abc!!");
            assert_eq!(host.begins, 1);

            put(&mut host.tree, &host.guard, root, -7, b"\x03\x00\x12xyz");
            host.api_exits.clear();
            assert_eq!(
                sqlite3_blob_read(&mut host, blob.as_mut(), &mut bytes, 3, 0)
                    .unwrap_err()
                    .code,
                ResultCode::ABORT
            );
            assert_eq!(host.api_exits, [(ResultCode::ABORT, 0)]);
            assert_eq!(sqlite3_blob_bytes(blob.as_ref()), 0);
            assert_eq!(host.registered, host.retired);
            sqlite3_blob_close(&mut host, &mut blob).unwrap();
        });
    }

    #[test]
    fn write_open_checks_index_keys_partial_predicates_and_enabled_foreign_keys() {
        with_fixture(|mut host| {
            let TableKind::Ordinary { foreign_keys, .. } = &mut host.table.kind else {
                unreachable!()
            };
            foreign_keys.push(FKey {
                child: ID,
                parent_name: b"parent".as_slice().into(),
                columns: vec![ForeignKeyColumn {
                    child_index: 1,
                    parent_name: None,
                }],
                deferred: false,
                on_delete: ConflictAction::None,
                on_update: ConflictAction::None,
                action_triggers: [None; 2],
            });
            host.flags.insert(ConnectionFlags::FOREIGN_KEYS);
            let fail = |host: &mut Fixture<'_>| {
                sqlite3_blob_open(host, None, b"objects", b"body", -7, 1)
                    .err()
                    .unwrap()
            };
            assert_eq!(
                fail(&mut host).message_bytes(),
                b"cannot open foreign key column for writing"
            );

            let mut refers = Expr::new(ExprOp::Column, core::sqliteint::ExprOrigin::Offset(0));
            refers.column_or_variable = 1;
            let mut predicate = Expr::new(ExprOp::Token(0), core::sqliteint::ExprOrigin::Offset(0));
            predicate.left = Some(Box::new(refers));
            host.table.indexes.push(IndexId(1));
            host.index = Some(Index {
                name: b"filter".as_slice().into(),
                columns: vec![IndexedColumn::Column(0), IndexedColumn::Rowid],
                row_estimates: Vec::new(),
                table: ID,
                affinities: Vec::new(),
                schema: SchemaId(1),
                sort_orders: Vec::new(),
                collations: Vec::new(),
                predicate: Some(predicate),
                expressions: Default::default(),
                root: SchemaRoot::Unassigned,
                row_size_estimate: 0,
                key_columns: 1,
                on_error: ConflictAction::None,
                kind: IndexKind::Application,
                unordered: false,
                unique_not_null: false,
                resized: false,
                covering: false,
                no_skip_scan: false,
                has_stat1: false,
                no_query: false,
                ascending_key_bug: false,
                has_virtual_column: false,
                has_expression: false,
                not_indexed_columns: 0,
            });
            assert_eq!(
                fail(&mut host).message_bytes(),
                b"cannot open indexed column for writing"
            );
            let index = host.index.as_mut().unwrap();
            index.predicate = None;
            index.columns[0] = IndexedColumn::Expression;
            assert_eq!(
                fail(&mut host).message_bytes(),
                b"cannot open indexed column for writing"
            );
            assert_eq!(host.registered, 0);

            let mut blob =
                Some(sqlite3_blob_open(&mut host, None, b"objects", b"body", -7, 0).unwrap());
            sqlite3_blob_close(&mut host, &mut blob).unwrap();
            host.table.flags.insert(TableFlags::HAS_GENERATED);
            assert_eq!(
                fail(&mut host).message_bytes(),
                b"cannot open table with generated columns: objects"
            );
        });
    }
}
