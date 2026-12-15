//! ANALYZE lowering and sqlite_stat1 loading. The default profile compiles
//! neither STAT4 nor EXPLAIN comments, but existing sqlite_stat3/stat4 tables
//! are still cleared.

use std::{
    fmt::Write,
    num::{NonZeroU16, NonZeroU32},
    sync::{Arc, LazyLock, Mutex},
};

use core::malloc::ConnectionMemory;
use core::printf::{sqlite3_vmprintf_for_connection, PrintfArg, PrintfContext};
use core::sqliteint::{
    Affinity, AuthorizerDecision, CollationLookup, CursorId, DbError, DbId, DbResult, Encoding,
    FuncDef, FunctionContext, FunctionImplementation, FunctionValue, Index, IndexId, IndexSample,
    KeyCollation, KeyInfo, LocateFlags, LogEst, NameFlags, Optimization, Pc, PrepareFlags, Register,
    ResultCode, RowCount, Schema, SchemaRoot, SqlHost, StatementId, StepOutcome, Table, TableFlags,
    TableId, Token, Value, OPFLAG_APPEND, OPFLAG_P2ISREG, SQLITE_MAX_DB, SQLITE_NULLEQ,
};
use core::util::{atoi, log_est, stricmp};
use syntax::parse::part_01::ParseError;
use vm::{
    Instruction, Opcode,
    Operand::{self, Cursor, Database, Int, Label as Jump, Register as Reg},
    ProgramBuilder, P4,
};

use crate::auth::auth_check;
use crate::build::{
    catalog::{
        find_db, find_index, find_table_in_schema, locate_table, name_from_token, nested_parse,
        table_lock, two_part_name,
    },
    indexes::default_row_est,
    sources_txn::begin_write_operation,
};
use crate::delete::{copy_bytes, database_name, emit, error_parts, label, op, register_at, root_page};
use crate::dispatch::CompileActions;
use crate::insert::sqlite3_open_table;
use crate::spine::CompileContext as Context;

const SQLITE_ANALYZE: i32 = 28;
const STAT1: &[u8] = b"sqlite_stat1";
const STAT_TABLES: [&[u8]; 3] = [STAT1, b"sqlite_stat4", b"sqlite_stat3"];
const STAT1_COLUMNS: NonZeroU16 = NonZeroU16::new(3).unwrap();
const ZERO: Operand = Int(0);
const ACCUM_TAG: &[u8] = b"sqlite:StatAccum\0";

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

struct StatAccum {
    estimated_rows: RowCount,
    rows: RowCount,
    limit: u32,
    key_columns: usize,
    skip_ahead: u8,
    // The current row's nDLt for each prefix. STAT1 needs no other sample fields.
    distinct_less_than: Vec<RowCount>,
}

impl StatAccum {
    fn new(
        columns: usize,
        key_columns: usize,
        estimated_rows: RowCount,
        limit: u32,
    ) -> DbResult<Self> {
        if key_columns == 0 || key_columns > columns {
            return Err(internal("invalid stat_init column counts"));
        }
        let mut distinct_less_than = Vec::new();
        distinct_less_than.try_reserve_exact(columns)?;
        distinct_less_than.resize(columns, 0);
        Ok(Self {
            estimated_rows,
            rows: 0,
            limit,
            key_columns,
            skip_ahead: 0,
            distinct_less_than,
        })
    }

    fn push(&mut self, changed: usize) -> DbResult<Option<bool>> {
        if changed >= self.distinct_less_than.len() {
            return Err(internal("invalid stat_push change column"));
        }
        if self.rows != 0 {
            for count in &mut self.distinct_less_than[changed..] {
                *count += 1;
            }
        }
        self.rows += 1;
        if self.limit != 0
            && self.rows > RowCount::from(self.limit) * (RowCount::from(self.skip_ahead) + 1)
        {
            self.skip_ahead = self.skip_ahead.wrapping_add(1);
            return Ok(Some(self.distinct_less_than[0] != 0));
        }
        Ok(None)
    }

    fn stat1(&self) -> DbResult<Value> {
        let mut text = String::new();
        // Each u64 is at most 20 digits, plus the separator.
        let capacity = self
            .key_columns
            .checked_mul(21)
            .and_then(|n| n.checked_add(20))
            .ok_or_else(|| DbError::new(ResultCode::NOMEM, "stat1 text size overflows"))?;
        text.try_reserve_exact(capacity)?;
        let total = if self.skip_ahead == 0 {
            self.rows
        } else {
            self.estimated_rows
        };
        write!(text, "{total}").expect("writing to String is infallible");
        for &less in &self.distinct_less_than[..self.key_columns] {
            let distinct = less + 1;
            let mut average = self.rows.div_ceil(distinct);
            if average == 2 && self.rows.wrapping_mul(10) <= distinct.wrapping_mul(11) {
                average = 1;
            }
            write!(text, " {average}").expect("writing to String is infallible");
        }
        Ok(Value::Text {
            bytes: text.into_bytes(),
            encoding: Encoding::Utf8,
        })
    }
}

fn set_stat_result(context: &mut dyn FunctionContext, result: DbResult<Value>) {
    match result {
        Ok(value) => context.set_result(value),
        Err(error) if error.code == ResultCode::NOMEM => context.set_error_nomem(),
        Err(error) => context.set_error(error),
    }
}

fn stat_init(context: &mut dyn FunctionContext, args: &[FunctionValue<'_>]) {
    let result = (|| {
        let [columns, key_columns, estimate, limit] = args else {
            return Err(internal("invalid stat_init arity"));
        };
        let width = |value: FunctionValue<'_>| {
            usize::try_from(value.int_value()).map_err(|_| internal("negative stat_init width"))
        };
        let limit =
            u32::try_from(limit.int_value()).map_err(|_| internal("invalid analysis limit"))?;
        StatAccum::new(
            width(*columns)?,
            width(*key_columns)?,
            estimate.int_value() as u64,
            limit,
        )
    })();
    match result {
        Ok(accum) => context.set_result_pointer(Box::new(Mutex::new(accum)), ACCUM_TAG, None),
        Err(error) => set_stat_result(context, Err(error)),
    }
}

fn with_accum<T>(
    arg: FunctionValue<'_>,
    run: impl FnOnce(&mut StatAccum) -> DbResult<T>,
) -> DbResult<T> {
    arg.with_pointer::<Mutex<StatAccum>, _>(ACCUM_TAG, |state| {
        let mut state = state
            .lock()
            .map_err(|_| internal("poisoned ANALYZE accumulator"))?;
        run(&mut state)
    })
    .ok_or_else(|| internal("invalid ANALYZE accumulator"))?
}

fn stat_push(context: &mut dyn FunctionContext, args: &[FunctionValue<'_>]) {
    let result = (|| {
        let [state, changed] = args else {
            return Err(internal("invalid stat_push arity"));
        };
        let changed = usize::try_from(changed.int_value())
            .map_err(|_| internal("negative stat_push change column"))?;
        let action = with_accum(*state, |accum| accum.push(changed))?;
        Ok(action.map_or(Value::Null, |stop| Value::Integer(i64::from(stop))))
    })();
    set_stat_result(context, result);
}

fn stat_get(context: &mut dyn FunctionContext, args: &[FunctionValue<'_>]) {
    let result = match args {
        [state] => with_accum(*state, |accum| accum.stat1()),
        _ => Err(internal("invalid stat_get arity")),
    };
    set_stat_result(context, result);
}

fn stat_function(
    name: &'static [u8],
    arity: i16,
    run: fn(&mut dyn FunctionContext, &[FunctionValue<'_>]),
) -> Arc<FuncDef> {
    // These definitions are private to the VDBE and have no SQL registry entry.
    Arc::new(FuncDef {
        name: name.into(),
        arity,
        encoding: Encoding::Utf8,
        flags: Encoding::Utf8 as u32,
        implementation: FunctionImplementation::Scalar(Arc::new(run)),
        destructor: None,
    })
}

static STAT_INIT: LazyLock<Arc<FuncDef>> =
    LazyLock::new(|| stat_function(b"stat_init", 4, stat_init));
static STAT_PUSH: LazyLock<Arc<FuncDef>> =
    LazyLock::new(|| stat_function(b"stat_push", 2, stat_push));
static STAT_GET: LazyLock<Arc<FuncDef>> = LazyLock::new(|| stat_function(b"stat_get", 1, stat_get));

fn stat_call(
    context: &mut Context<'_, '_, '_>,
    function: &Arc<FuncDef>,
    constant_mask: u32,
    first: Register,
    result: Register,
) -> DbResult<()> {
    context.with_vdbe(|vdbe| {
        vdbe.add_function_call(
            Arc::clone(function),
            function.arity as u32,
            constant_mask,
            Some(first),
            result,
            NameFlags::default(),
        )?;
        Ok(())
    })
}

fn call_stat_get(
    context: &mut Context<'_, '_, '_>,
    state: Register,
    output: Register,
) -> DbResult<()> {
    stat_call(context, &STAT_GET, 0, state, output)
}

/// Connection-owned settings captured at prepare, not inferred from VM state.
#[derive(Clone, Copy)]
pub struct AnalyzeOptions {
    /// The effective `analysis_limit` (nonnegative, with zero meaning unlimited).
    pub row_scan_limit: i32,
    /// True when not entered from an internal sqlite3_exec operation.
    pub expire_statements: bool,
}

enum StatFilter<'a> {
    Table(&'a [u8]),
    Index(&'a [u8]),
}

fn sql_text(bytes: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(bytes))
}

// A latched SQL error ends bytecode generation, not table authorization.
fn compile_stat_sql(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    format: &[u8],
    args: &[PrintfArg<'_>],
) -> DbResult<bool> {
    match nested_parse(context, actions, format, args) {
        Ok(()) => Ok(true),
        Err(error)
            if error.error.code != ResultCode::NOMEM
                && context.is_recorded_parse_error(&error.error) =>
        {
            Ok(false)
        }
        Err(error) => Err(error.error),
    }
}

fn create_stat1(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    name: &[u8],
) -> DbResult<Option<Register>> {
    let start = context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
    if !compile_stat_sql(
        context,
        actions,
        b"CREATE TABLE %Q.sqlite_stat1(tbl,idx,stat)",
        &[sql_text(name)],
    )? {
        return Ok(None);
    }
    context.with_vdbe(|vdbe| {
        let code = vdbe.code();
        let mut root = None;
        // The plain three-column CREATE has exactly one CreateBtree. Its
        // runtime root may not have been installed in the catalog yet.
        for address in start.0..code.next_pc().0 {
            let instruction = code.instruction_mut(Pc(address))?;
            if instruction.opcode == Opcode::CreateBtree
                && instruction.p1.as_database()? == db
                && root.replace(instruction.p2.as_register()?).is_some()
            {
                return Err(internal(
                    "sqlite_stat1 creation emitted multiple B-tree roots",
                ));
            }
        }
        root.map(Some)
            .ok_or_else(|| internal("sqlite_stat1 creation did not emit a B-tree root"))
    })
}

fn open_stat_table(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    name: &[u8],
    filter: Option<StatFilter<'_>>,
) -> DbResult<Option<CursorId>> {
    let cursor = context.alloc_cursors(NonZeroU32::new(STAT_TABLES.len() as u32).unwrap())?;
    let mut stat1_root = None;
    for table_name in STAT_TABLES {
        if let Some(table) = find_table_in_schema(context, db, table_name)? {
            // A virtual table occupying this name has root zero. Let the
            // generated DELETE resolve normally and the B-tree op detect it.
            let root = match context.catalog_table(db, table)?.root {
                SchemaRoot::Unassigned | SchemaRoot::Page(0) => ZERO,
                root => root_page(root)?,
            };
            table_lock(context, db, root.as_i32()? as u32, true, table_name)?;
            if let Some(filter) = &filter {
                let (column, value): (&[u8], _) = match filter {
                    StatFilter::Table(name) => (b"tbl", *name),
                    StatFilter::Index(name) => (b"idx", *name),
                };
                if !compile_stat_sql(
                    context,
                    actions,
                    b"DELETE FROM %Q.%s WHERE %s=%Q",
                    &[
                        sql_text(name),
                        sql_text(table_name),
                        sql_text(column),
                        sql_text(value),
                    ],
                )? {
                    return Ok(None);
                }
            } else if context.has_preupdate_hook()? {
                if !compile_stat_sql(
                    context,
                    actions,
                    b"DELETE FROM %Q.%s",
                    &[sql_text(name), sql_text(table_name)],
                )? {
                    return Ok(None);
                }
            } else {
                op(context, Opcode::Clear, [root, Database(db), ZERO])?;
            }
            if table_name == STAT1 {
                stat1_root = Some((root, 0));
            }
        } else if table_name == STAT1 {
            let Some(root) = create_stat1(context, actions, db, name)? else {
                return Ok(None);
            };
            stat1_root = Some((Reg(root), OPFLAG_P2ISREG));
        }
    }
    let (root, flags) = stat1_root.ok_or_else(|| internal("missing sqlite_stat1 root"))?;
    emit(
        context,
        Opcode::OpenWrite,
        [Cursor(cursor), root, Database(db)],
        P4::Int32(i32::from(STAT1_COLUMNS.get())),
        u16::from(flags),
    )?;
    Ok(Some(cursor))
}

struct ScanWorkspace {
    table_cursor: CursorId,
    index_cursor: CursorId,
    rowid: Register,
    state: Register,
    changed: Register,
    key_columns: Register,
    scratch: Register,
    limit: Register,
    table_name: Register,
    index_name: Register,
    statistic: Register,
    previous: Register,
}

impl ScanWorkspace {
    fn new(context: &mut Context<'_, '_, '_>) -> DbResult<Self> {
        let table_cursor = context.alloc_cursors(NonZeroU32::new(2).unwrap())?;
        let rowid = context.alloc_registers(NonZeroU32::new(10).unwrap())?;
        let at = |offset| register_at(rowid, offset);
        Ok(Self {
            table_cursor,
            index_cursor: CursorId(table_cursor.0 + 1),
            rowid,
            state: at(1)?,
            changed: at(2)?,
            key_columns: at(3)?,
            scratch: at(4)?,
            limit: at(5)?,
            table_name: at(6)?,
            index_name: at(7)?,
            statistic: at(8)?,
            previous: at(9)?,
        })
    }
}

struct ScanTarget {
    db: DbId,
    stat_cursor: CursorId,
    preupdate: bool,
    row_scan_limit: i32,
}

fn stat1_insert(
    context: &mut Context<'_, '_, '_>,
    scan: &ScanWorkspace,
    target: &ScanTarget,
) -> DbResult<()> {
    static TEXT_AFFINITIES: LazyLock<Arc<[Affinity]>> =
        LazyLock::new(|| Arc::new([Affinity::Text; 3]));
    emit(
        context,
        Opcode::MakeRecord,
        [Reg(scan.table_name), Int(3), Reg(scan.scratch)],
        P4::Affinities(Arc::clone(&TEXT_AFFINITIES)),
        0,
    )?;
    op(
        context,
        Opcode::NewRowid,
        [Cursor(target.stat_cursor), Reg(scan.rowid), ZERO],
    )?;
    context.with_vdbe(|vdbe| {
        emit_stat1_insert(
            vdbe.code(),
            target.stat_cursor,
            scan.scratch,
            scan.rowid,
            target.preupdate,
        )
    })
}

fn emit_stat1_insert(
    code: &mut ProgramBuilder,
    cursor: CursorId,
    record: Register,
    rowid: Register,
    preupdate: bool,
) -> DbResult<()> {
    let insert = Instruction {
        opcode: Opcode::Insert,
        p1: Cursor(cursor),
        p2: Reg(record),
        p3: Reg(rowid),
        p4: P4::None,
        p5: u16::from(OPFLAG_APPEND),
    };
    if preupdate {
        code.emit_preupdate_insert(insert, STAT1.into(), STAT1_COLUMNS)?;
    } else {
        code.emit(insert)?;
    }
    Ok(())
}

fn analyze_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    index_id: IndexId,
    table_name: &[u8],
    has_rowid: bool,
    lowering: Option<(&ScanWorkspace, &ScanTarget)>,
) -> DbResult<bool> {
    let index = context.catalog_index_owned(db, index_id)?;
    let primary = !has_rowid && index.is_primary_key();
    let key_columns = usize::from(index.key_columns);
    let columns = if primary {
        key_columns
    } else {
        index.columns.len()
    };
    if key_columns == 0 || key_columns > columns {
        return Err(internal("invalid ANALYZE index width"));
    }
    let tested = if primary || !index.unique_not_null {
        columns - 1
    } else {
        key_columns - 1
    };
    let partial = index.predicate.is_some();
    let unique_fast_path = tested == 1 && key_columns == 1 && index.is_unique();
    let key = if lowering.is_some() && !parse_failed(context)? {
        let key = context.catalog_index_key_info(db, index_id);
        latch_collation_error(context, key)?
    } else {
        None
    };
    // Unlike KeyInfo construction, the prefix comparisons still resolve their
    // declared collations after a SQL error, including on subsequent indexes.
    let collations = index
        .collations
        .get(..tested)
        .ok_or_else(|| internal("incomplete ANALYZE collations"))?;
    let mut prefixes = Vec::new();
    if key.is_some() {
        prefixes.try_reserve_exact(tested)?;
    }
    let loading = context.connection().schema_load.busy;
    for collation in collations {
        let name: &[u8] = match collation {
            KeyCollation::IntrinsicBinary => core::global::SQLITE3_STR_BINARY,
            KeyCollation::Named(name) => name,
        };
        let result = context.with_collations(|parse, host| {
            match host.locate_coll_seq(parse, name, loading)? {
                CollationLookup::Callable(collation) => {
                    if key.is_some() {
                        prefixes.push(P4::Collation {
                            name: Arc::from(copy_bytes(collation.name)?),
                            encoding: collation.encoding,
                        });
                    }
                    Ok(())
                }
                _ => Err(error_parts(
                    ResultCode::ERROR_MISSING_COLLSEQ,
                    &[b"no such collation sequence: ", name],
                )),
            }
        });
        context.validate_planning_catalog()?;
        latch_collation_error(context, result)?;
    }
    let (Some(key), Some((scan, target))) = (key, lowering) else {
        return Ok(!partial);
    };
    if parse_failed(context)? {
        return Ok(!partial);
    }
    if !matches!(key.as_ref(), KeyInfo::Index { fields, .. } if fields.len() >= tested) {
        return Err(internal("incomplete ANALYZE key descriptor"));
    }
    let cursor = Cursor(scan.index_cursor);
    let name = copy_bytes(if primary { table_name } else { &index.name })?;
    let root = root_page(index.root)?;
    let previous_end = register_at(scan.previous, tested)?;
    context.with_parse(|parse| {
        crate::expr::matching_aggregates::touch_register(parse, previous_end);
        Ok(())
    })?;
    context.with_vdbe(|vdbe| vdbe.code().emit_load_string(scan.index_name, &name))?;
    emit(
        context,
        Opcode::OpenRead,
        [cursor, root, Database(target.db)],
        P4::KeyInfo(Arc::clone(&key)),
        0,
    )?;

    let count_estimate = Optimization::Stat4.disabled(context.connection().disabled_optimizations);
    op(
        context,
        Opcode::Integer,
        [Int(target.row_scan_limit), Reg(scan.limit), ZERO],
    )?;
    op(
        context,
        Opcode::Integer,
        [Int(columns as i32), Reg(scan.changed), ZERO],
    )?;
    op(
        context,
        Opcode::Integer,
        [Int(key_columns as i32), Reg(scan.key_columns), ZERO],
    )?;
    op(
        context,
        Opcode::Count,
        [cursor, Reg(scan.scratch), Int(i32::from(count_estimate))],
    )?;
    stat_call(context, &STAT_INIT, 0, scan.changed, scan.state)?;

    let end = label(context)?;
    let done = label(context)?;
    let empty = if partial { done } else { end };
    op(context, Opcode::Rewind, [cursor, Jump(empty), ZERO])?;
    op(context, Opcode::Integer, [ZERO, Reg(scan.changed), ZERO])?;
    let next_row = label(context)?;
    if tested != 0 {
        let distinct = label(context)?;
        let mut changed = Vec::new();
        changed.try_reserve_exact(tested)?;
        for _ in 0..tested {
            changed.push(label(context)?);
        }
        op(context, Opcode::Goto, [ZERO, Jump(changed[0]), ZERO])?;
        context.resolve_label(next_row)?;
        if unique_fast_path {
            op(
                context,
                Opcode::NotNull,
                [Reg(scan.previous), Jump(distinct), ZERO],
            )?;
        }
        for (i, (collation, &changed)) in prefixes.into_iter().zip(&changed).enumerate() {
            let previous = register_at(scan.previous, i)?;
            op(
                context,
                Opcode::Integer,
                [Int(i as i32), Reg(scan.changed), ZERO],
            )?;
            op(
                context,
                Opcode::Column,
                [cursor, Int(i as i32), Reg(scan.scratch)],
            )?;
            emit(
                context,
                Opcode::Ne,
                [Reg(scan.scratch), Jump(changed), Reg(previous)],
                collation,
                u16::from(SQLITE_NULLEQ),
            )?;
        }
        op(
            context,
            Opcode::Integer,
            [Int(tested as i32), Reg(scan.changed), ZERO],
        )?;
        op(context, Opcode::Goto, [ZERO, Jump(distinct), ZERO])?;
        for (i, jump) in changed.into_iter().enumerate() {
            context.resolve_label(jump)?;
            op(
                context,
                Opcode::Column,
                [cursor, Int(i as i32), Reg(register_at(scan.previous, i)?)],
            )?;
        }
        context.resolve_label(distinct)?;
    } else {
        context.resolve_label(next_row)?;
    }

    stat_call(context, &STAT_PUSH, 1, scan.state, scan.scratch)?;
    if target.row_scan_limit != 0 {
        let advance = label(context)?;
        op(
            context,
            Opcode::IsNull,
            [Reg(scan.scratch), Jump(advance), ZERO],
        )?;
        op(context, Opcode::If, [Reg(scan.scratch), Jump(done), ZERO])?;
        // A zero from stat_push means only one leftmost value has been seen.
        emit(
            context,
            Opcode::SeekGT,
            [cursor, Jump(done), Reg(scan.previous)],
            P4::Int32(1),
            0,
        )?;
        context.resolve_label(advance)?;
    }
    op(context, Opcode::Next, [cursor, Jump(next_row), ZERO])?;
    context.resolve_label(done)?;
    call_stat_get(context, scan.state, scan.statistic)?;
    stat1_insert(context, scan, target)?;
    context.resolve_label(end)?;
    Ok(!partial)
}

fn authorize_analyze_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    database: &[u8],
    table_id: TableId,
) -> DbResult<Option<Box<[u8]>>> {
    let table = context.catalog_table(db, table_id)?;
    if !table.is_ordinary()
        || table
            .name
            .get(..7)
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"sqlite_"))
    {
        return Ok(None);
    }
    let name = copy_bytes(&table.name)?;
    let authorized = auth_check(context, SQLITE_ANALYZE, Some(&name), None, Some(database))?;
    context.validate_planning_catalog()?;
    Ok((authorized == AuthorizerDecision::Allow).then_some(name))
}

fn parse_failed(context: &mut Context<'_, '_, '_>) -> DbResult<bool> {
    context.with_parse(|parse| Ok(parse.error.is_some() || parse.errors != 0))
}

fn latch_collation_error<T>(
    context: &mut Context<'_, '_, '_>,
    result: DbResult<T>,
) -> DbResult<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error)
            if matches!(error.code, ResultCode::ERROR_MISSING_COLLSEQ | ResultCode::ERROR_RETRY) =>
        {
            context.validate_planning_catalog()?;
            crate::auth::record_error(context, error)?;
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

fn analyze_one_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    database: &[u8],
    table_id: TableId,
    only_index: Option<IndexId>,
    mut lowering: Option<(&ScanWorkspace, &mut ScanTarget)>,
) -> DbResult<()> {
    let Some(name) = authorize_analyze_table(context, db, database, table_id)? else {
        return Ok(());
    };
    let table = context.catalog_table_owned(db, table_id)?;
    if let Some((scan, target)) = &mut lowering {
        if !parse_failed(context)? {
            target.preupdate = context.has_preupdate_hook()?;
            let result =
                sqlite3_open_table(context, db, &table, scan.table_cursor, Opcode::OpenRead);
            if latch_collation_error(context, result)?.is_some() {
                context.with_vdbe(|vdbe| vdbe.code().emit_load_string(scan.table_name, &name))?;
            }
        }
    }
    let mut need_count = only_index.is_none();
    let lowering = lowering.map(|(scan, target)| (scan, &*target));
    for &index in &table.indexes {
        if only_index.is_none_or(|only| index == only)
            && analyze_index(context, db, index, &name, table.has_rowid(), lowering)?
        {
            need_count = false;
        }
    }
    if let Some((scan, target)) = lowering.filter(|_| need_count) {
        if parse_failed(context)? {
            return Ok(());
        }
        let done = label(context)?;
        op(
            context,
            Opcode::Count,
            [Cursor(scan.table_cursor), Reg(scan.statistic), ZERO],
        )?;
        op(
            context,
            Opcode::IfNot,
            [Reg(scan.statistic), Jump(done), ZERO],
        )?;
        op(context, Opcode::Null, [ZERO, Reg(scan.index_name), ZERO])?;
        stat1_insert(context, scan, target)?;
        context.resolve_label(done)?;
    }
    Ok(())
}

fn load_analysis(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<()> {
    if !parse_failed(context)? {
        op(context, Opcode::LoadAnalysis, [Database(db), ZERO, ZERO])?;
    }
    Ok(())
}

fn analyze_database(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    limit: i32,
) -> DbResult<()> {
    let failed = parse_failed(context)?;
    if !failed {
        begin_write_operation(context, false, db)?;
    }
    let name = database_name(context, db)?;
    let stat_cursor = if failed {
        None
    } else {
        open_stat_table(context, actions, db, &name, None)?
    };
    let Some(stat_cursor) = stat_cursor else {
        // A previous failure prevents lowering, not the remaining callbacks.
        for table in table_ids(context.catalog_schema(db)?.schema)? {
            analyze_one_table(context, db, &name, table, None, None)?;
        }
        return Ok(());
    };
    let scan = ScanWorkspace::new(context)?;
    let mut target = ScanTarget {
        db,
        stat_cursor,
        preupdate: false,
        row_scan_limit: limit,
    };
    let tables = table_ids(context.catalog_schema(db)?.schema)?;
    for table in tables {
        analyze_one_table(context, db, &name, table, None, Some((&scan, &mut target)))?;
    }
    load_analysis(context, db)
}

fn analyze_table(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    table: TableId,
    index: Option<IndexId>,
    limit: i32,
) -> DbResult<()> {
    begin_write_operation(context, false, db)?;
    let name = database_name(context, db)?;
    let filter_name = match index {
        Some(index) => copy_bytes(&context.catalog_index(db, index)?.name)?,
        None => copy_bytes(&context.catalog_table(db, table)?.name)?,
    };
    let filter = if index.is_some() {
        StatFilter::Index(&filter_name)
    } else {
        StatFilter::Table(&filter_name)
    };
    let Some(stat_cursor) = open_stat_table(context, actions, db, &name, Some(filter))? else {
        return analyze_one_table(context, db, &name, table, index, None);
    };
    let scan = ScanWorkspace::new(context)?;
    let mut target = ScanTarget {
        db,
        stat_cursor,
        preupdate: false,
        row_scan_limit: limit,
    };
    analyze_one_table(context, db, &name, table, index, Some((&scan, &mut target)))?;
    load_analysis(context, db)
}

pub fn sqlite3_analyze<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    actions: &mut impl CompileActions,
    first: Option<Token<'sql>>,
    second: Option<Token<'sql>>,
    options: AnalyzeOptions,
) -> Result<(), ParseError> {
    let limit = options.row_scan_limit;
    if limit < 0 {
        return Err(internal("negative analysis_limit").into());
    }
    context.read_schema()?;
    if let Some(first) = first {
        let second = second.filter(|token| !token.bytes.is_empty());
        let database = if second.is_none() {
            find_db(context.connection().databases, Some(first))?
        } else {
            None
        };
        if let Some(db) = database {
            analyze_database(context, actions, db, limit)?;
        } else {
            let (db, token) = two_part_name(context, first, second)?;
            let db_name = second.map(|_| database_name(context, db)).transpose()?;
            let qualifier = db_name.as_deref();
            let name =
                name_from_token(Some(token))?.ok_or_else(|| internal("missing ANALYZE name"))?;
            if let Some((db, index)) = find_index(context, &name, qualifier)? {
                let table = context.catalog_index(db, index)?.table;
                analyze_table(context, actions, db, table, Some(index), limit)?;
            } else if let Some((db, table)) =
                locate_table(context, LocateFlags::default(), &name, qualifier)?
            {
                analyze_table(context, actions, db, table, None, limit)?;
            }
        }
    } else {
        let count = context.connection().databases.len();
        if second.is_some() || count > SQLITE_MAX_DB {
            return Err(internal("invalid unqualified ANALYZE target").into());
        }
        for db in (0..count as u8)
            .filter_map(DbId::new)
            .filter(|&db| db != DbId::TEMP)
        {
            analyze_database(context, actions, db, limit)?;
        }
    }
    if options.expire_statements && !parse_failed(context)? {
        op(context, Opcode::Expire, [ZERO; 3])?;
    }
    Ok(())
}

/// Connection-owned catalog and nested execution services for OP_LoadAnalysis.
/// Keep catalog IDs valid across nested SQL or return a schema-change error.
/// Statistics updates do not advance the catalog's generation.
pub trait AnalysisHost {
    fn analysis_schema(&self, db: DbId) -> DbResult<(&[u8], &Schema)>;
    fn analysis_table(&mut self, id: TableId) -> DbResult<&mut Table>;
    fn analysis_index(&mut self, id: IndexId) -> DbResult<&mut Index>;
    /// Connection memory and the current SQLITE_LIMIT_LENGTH.
    fn analysis_printf_settings(&self) -> (&ConnectionMemory, u32);
    fn analysis_sql(&mut self) -> &mut dyn SqlHost;
    fn analysis_oom_fault(&mut self);
}

// SQLite's stat strings are C strings, even when a hand-edited row stores NULs.
fn c_text(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

#[derive(Default)]
struct StatFlags {
    unordered: bool,
    no_skip_scan: bool,
    size: Option<LogEst>,
}

fn decode_int_array(stat: &[u8], estimates: &mut [LogEst]) -> StatFlags {
    let mut rest = c_text(stat);
    for estimate in estimates {
        if rest.is_empty() {
            break;
        }
        let mut count: RowCount = 0;
        while let [digit @ b'0'..=b'9', tail @ ..] = rest {
            count = count
                .wrapping_mul(10)
                .wrapping_add(RowCount::from(digit - b'0'));
            rest = tail;
        }
        *estimate = log_est(count);
        if let Some(tail) = rest.strip_prefix(b" ") {
            rest = tail;
        }
    }
    let mut flags = StatFlags::default();
    for token in rest.split(|&byte| byte == b' ') {
        if token.starts_with(b"unordered") {
            flags.unordered = true;
        } else if token.starts_with(b"noskipscan") {
            flags.no_skip_scan = true;
        } else if let Some(size @ [b'0'..=b'9', ..]) = token.strip_prefix(b"sz=") {
            flags.size = Some(log_est(atoi(size).max(2) as u64));
        }
    }
    flags
}

struct AnalysisInfo {
    db: DbId,
}

impl AnalysisInfo {
    fn analysis_loader(
        &self,
        host: &mut dyn AnalysisHost,
        table_name: &[u8],
        index_name: Option<&[u8]>,
        stat: &[u8],
    ) -> DbResult<()> {
        let schema = host.analysis_schema(self.db)?.1;
        let table_name = c_text(table_name);
        let Some(&table_id) = schema.tables.find(table_name) else {
            return Ok(());
        };
        let mut index_id = None;
        if let Some(name) = index_name.map(c_text) {
            if stricmp(Some(table_name), Some(name)) == 0 {
                let ids = copy_ids(&host.analysis_table(table_id)?.indexes)?;
                for id in ids {
                    if host.analysis_index(id)?.is_primary_key() {
                        index_id = Some(id);
                        break;
                    }
                }
            } else {
                index_id = schema.indexes.find(name).copied();
            }
        }
        if let Some(id) = index_id {
            let index = host.analysis_index(id)?;
            let estimates = index
                .row_estimates
                .get_mut(..=usize::from(index.key_columns))
                .ok_or_else(|| internal("missing index row estimates"))?;
            let flags = decode_int_array(stat, estimates);
            index.unordered = flags.unordered;
            index.no_skip_scan = flags.no_skip_scan;
            if let Some(size) = flags.size {
                index.row_size_estimate = size;
            }
            index.has_stat1 = true;
            if index.predicate.is_none() {
                let estimate = estimates[0];
                let table = host.analysis_table(table_id)?;
                table.row_estimate = estimate;
                table.flags.insert(TableFlags::HAS_STAT1);
            }
        } else {
            let table = host.analysis_table(table_id)?;
            let flags = decode_int_array(stat, std::slice::from_mut(&mut table.row_estimate));
            if let Some(size) = flags.size {
                table.row_size_estimate = size;
            }
            table.flags.insert(TableFlags::HAS_STAT1);
        }
        Ok(())
    }

    fn read_stat1(&self, host: &mut dyn AnalysisHost, table: TableId) -> DbResult<()> {
        if !host.analysis_table(table)?.is_ordinary() {
            return Ok(());
        }
        let (name, _) = host.analysis_schema(self.db)?;
        let (memory, maximum) = host.analysis_printf_settings();
        let sql = sqlite3_vmprintf_for_connection(
            memory,
            maximum,
            b"SELECT tbl,idx,stat FROM %Q.sqlite_stat1",
            &[sql_text(name)],
            &mut PrintfContext::default(),
        )
        .map_err(|error| {
            if error.code == ResultCode::TOOBIG {
                DbError::new(ResultCode::NOMEM, "out of memory")
            } else {
                error
            }
        })?;
        let statement = host
            .analysis_sql()
            .prepare(sql.as_ref(), PrepareFlags::default())?
            .ok_or_else(|| internal("sqlite_stat1 query did not produce a statement"))?;
        let result = self.read_stat1_rows(host, statement);
        let finalized = host.analysis_sql().finalize(statement);
        result.and(finalized)
    }

    fn read_stat1_rows(&self, host: &mut dyn AnalysisHost, statement: StatementId) -> DbResult<()> {
        while host.analysis_sql().step(statement)? == StepOutcome::Row {
            let sql = host.analysis_sql();
            let table = sql.column_text(statement, 0)?.map(copy_bytes).transpose()?;
            let index = sql.column_text(statement, 1)?.map(copy_bytes).transpose()?;
            let stat = sql.column_text(statement, 2)?.map(copy_bytes).transpose()?;
            if let (Some(table), Some(stat)) = (table, stat) {
                self.analysis_loader(host, &table, index.as_deref(), &stat)?;
            }
        }
        Ok(())
    }
}

fn copy_ids<T: Copy>(ids: &[T]) -> DbResult<Vec<T>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(ids.len())?;
    copy.extend_from_slice(ids);
    Ok(copy)
}

fn table_ids(schema: &Schema) -> DbResult<Vec<TableId>> {
    let mut ids = Vec::new();
    ids.try_reserve_exact(schema.tables.count())?;
    ids.extend(schema.tables.iter().map(|entry| *entry.data()));
    Ok(ids)
}

fn analysis_load(host: &mut dyn AnalysisHost, db: DbId) -> DbResult<()> {
    let (_, schema) = host.analysis_schema(db)?;
    let stat1 = schema.tables.find(STAT1).copied();
    let tables = table_ids(schema)?;
    let mut indexes = Vec::new();
    indexes.try_reserve_exact(schema.indexes.count())?;
    indexes.extend(schema.indexes.iter().map(|entry| *entry.data()));
    for table in tables {
        host.analysis_table(table)?
            .flags
            .remove(TableFlags::HAS_STAT1);
    }
    for &index in &indexes {
        host.analysis_index(index)?.has_stat1 = false;
    }
    let info = AnalysisInfo { db };
    // A missing or non-ordinary stat table is normal when opening a database.
    let loaded = stat1.map_or(Ok(()), |table| info.read_stat1(host, table));
    let defaults = (|| {
        for id in indexes {
            let index = host.analysis_index(id)?;
            if !index.has_stat1 {
                let table = index.table;
                let mut estimate = host.analysis_table(table)?.row_estimate;
                default_row_est(host.analysis_index(id)?, &mut estimate)?;
                host.analysis_table(table)?.row_estimate = estimate;
            }
        }
        Ok(())
    })();
    // Apply defaults even after a failed scan, but retain its original error.
    loaded.and(defaults)
}

pub fn sqlite3_analysis_load(host: &mut dyn AnalysisHost, db: DbId) -> DbResult<()> {
    analysis_load(host, db).inspect_err(|error| {
        if error.code.primary() == ResultCode::NOMEM {
            host.analysis_oom_fault();
        }
    })
}

/// Release the catalog's sample allocation, if any. The STAT1-only loader
/// neither creates nor clears sample arrays.
pub fn sqlite3_delete_index_samples(samples: &mut Vec<IndexSample>) {
    drop(std::mem::take(samples));
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        BlobId, BlobMode, ConflictAction, Expr, ExprOp, ExprOrigin, IndexKind, SchemaId,
        SchemaRoot, TableKind, VariableNumber,
    };
    use core::vdbemem::Mem;
    use vm::ProgramLayout;

    fn integer(value: i64) -> Mem<'static> {
        let mut cell = Mem::default();
        cell.set_int64(value);
        cell
    }

    fn init(estimate: i64, limit: i64) -> Mem<'static> {
        let args = [integer(2), integer(1), integer(estimate), integer(limit)];
        let mut state = Mem::default();
        state
            .call_scalar(&STAT_INIT, &args.each_ref().map(Mem::callback_value), None)
            .unwrap();
        state
    }

    fn push(state: &Mem<'_>, changed: i64) -> DbResult<Option<i64>> {
        let mut out = Mem::default();
        let changed = integer(changed);
        out.call_scalar(
            &STAT_PUSH,
            &[state.callback_value(), changed.callback_value()],
            None,
        )?;
        Ok(out.as_integer())
    }

    fn stat1(state: &Mem<'_>) -> Vec<u8> {
        let mut out = Mem::default();
        out.call_scalar(&STAT_GET, &[state.callback_value()], None)
            .unwrap();
        out.value_text(Encoding::Utf8).unwrap().unwrap().to_vec()
    }

    #[test]
    fn stat_functions_handle_empty_and_nearly_unique_indexes() {
        let state = init(99, 0);
        assert_eq!(stat1(&state), b"0 0");
        for changed in [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] {
            assert_eq!(push(&state, changed).unwrap(), None);
        }
        assert_eq!(stat1(&state), b"11 1");
        assert_eq!(push(&state, 2).unwrap_err().code, ResultCode::INTERNAL);
        assert_eq!(stat1(&state), b"11 1");
        push(&state, 1).unwrap();
        assert_eq!(stat1(&state), b"12 2");
    }

    #[test]
    fn limited_analysis_distinguishes_skip_from_stop_and_reports_estimated_total() {
        let state = init(70, 2);
        assert_eq!(push(&state, 0).unwrap(), None);
        assert_eq!(push(&state, 1).unwrap(), None);
        assert_eq!(stat1(&state), b"2 2");
        assert_eq!(push(&state, 1).unwrap(), Some(0));
        assert_eq!(push(&state, 0).unwrap(), None);
        assert_eq!(push(&state, 1).unwrap(), Some(1));
        assert_eq!(stat1(&state), b"70 3");
    }

    #[test]
    fn stat1_writes_only_name_the_table_for_preupdate() {
        let mut code = ProgramBuilder::new(ProgramLayout {
            registers: 2,
            cursors: 1,
            ..Default::default()
        });
        for preupdate in [true, false] {
            emit_stat1_insert(&mut code, CursorId(0), Register(1), Register(2), preupdate).unwrap();
        }
        code.emit_op0(Opcode::Halt).unwrap();
        let program = code.finish().unwrap();
        let ops = program.instructions();
        assert!(matches!(&ops[0].p4, P4::Bytes(name) if name.as_ref() == STAT1));
        assert!(matches!(ops[1].p4, P4::None));
        assert_eq!(ops[0].p5, u16::from(OPFLAG_APPEND));
    }

    #[test]
    fn stat_decoder_preserves_partial_estimates_and_sqlite_integer_rules() {
        let mut numbers = [91, 92, 93];
        let flags = decode_int_array(b"18446744073709551616 10\0 noskipscan", &mut numbers);
        assert_eq!(numbers, [0, log_est(10), 93]);
        assert!(!flags.no_skip_scan);

        let flags = decode_int_array(b"25  1 unordered_suffix sz=1 noskipscan", &mut numbers);
        assert_eq!(numbers, [log_est(25), 0, 0]);
        assert!(flags.unordered && flags.no_skip_scan);
        assert_eq!(flags.size, Some(log_est(2)));
    }

    struct Fixture {
        schema_name: Vec<u8>,
        schema: Schema,
        memory: ConnectionMemory,
        length_limit: u32,
        tables: [Table; 2],
        indexes: [Index; 2],
        rows: Vec<[Option<&'static [u8]>; 3]>,
        next: usize,
        prepared: usize,
        step_error: Option<ResultCode>,
        finalized: bool,
        oom: bool,
    }

    fn fixture(rows: Vec<[Option<&'static [u8]>; 3]>) -> Fixture {
        use crate::build::indexes::allocate_index_object;
        let mut schema = Schema::default();
        schema
            .tables
            .insert(b"p"[..].into(), Some(TableId(0)))
            .unwrap();
        schema
            .tables
            .insert(STAT1.into(), Some(TableId(1)))
            .unwrap();
        schema
            .indexes
            .insert(b"p_pk"[..].into(), Some(IndexId(0)))
            .unwrap();
        schema
            .indexes
            .insert(b"partial_a"[..].into(), Some(IndexId(1)))
            .unwrap();
        let make_table = |name: &[u8], indexes| Table {
            name: name.into(),
            columns: Vec::new(),
            indexes,
            affinities: Vec::new(),
            checks_or_view_column_names: Default::default(),
            root: SchemaRoot::Page(3),
            flags: TableFlags::HAS_STAT1,
            integer_primary_key_column: None,
            non_virtual_columns: 0,
            row_estimate: log_est(1000),
            row_size_estimate: log_est(16),
            key_conflict: ConflictAction::None,
            kind: TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: Vec::new(),
                defaults: Default::default(),
            },
            triggers: Vec::new(),
            schema: SchemaId(0),
            column_hashes: [0; 16],
        };
        let mut primary = allocate_index_object(2).unwrap();
        primary.kind = IndexKind::PrimaryKey;
        let mut partial = allocate_index_object(2).unwrap();
        partial.predicate = Some(Expr::new(
            ExprOp::Token(syntax::parse::TK_INTEGER),
            ExprOrigin::Offset(0),
        ));
        partial.has_stat1 = true;
        Fixture {
            schema_name: b"m'ain".to_vec(),
            schema,
            memory: core::malloc::DbMemory::default().memory(),
            length_limit: core::sqlitelimit::SQLITE_MAX_LENGTH as u32,
            tables: [
                make_table(b"p", vec![IndexId(0), IndexId(1)]),
                make_table(STAT1, vec![]),
            ],
            indexes: [primary, partial],
            rows,
            next: 0,
            prepared: 0,
            step_error: None,
            finalized: false,
            oom: false,
        }
    }

    impl AnalysisHost for Fixture {
        fn analysis_schema(&self, db: DbId) -> DbResult<(&[u8], &Schema)> {
            assert_eq!(db, DbId::MAIN);
            Ok((&self.schema_name, &self.schema))
        }

        fn analysis_table(&mut self, id: TableId) -> DbResult<&mut Table> {
            Ok(&mut self.tables[id.0 as usize])
        }

        fn analysis_index(&mut self, id: IndexId) -> DbResult<&mut Index> {
            Ok(&mut self.indexes[id.0 as usize])
        }

        fn analysis_printf_settings(&self) -> (&ConnectionMemory, u32) {
            (&self.memory, self.length_limit)
        }

        fn analysis_sql(&mut self) -> &mut dyn SqlHost {
            self
        }

        fn analysis_oom_fault(&mut self) {
            self.oom = true;
        }
    }

    macro_rules! unexpected_service {
        ($($name:ident($receiver:ty $(, $arg:ty)*) $(-> $result:ty)?;)*) => {$(
            fn $name(self: $receiver, $(_: $arg),*) $(-> $result)? {
                panic!("unexpected test service: {}", stringify!($name))
            }
        )*};
    }

    impl SqlHost for Fixture {
        fn prepare(&mut self, sql: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            self.prepared += 1;
            assert_eq!(sql, b"SELECT tbl,idx,stat FROM 'm''ain'.sqlite_stat1");
            Ok(Some(StatementId(1)))
        }

        fn step(&mut self, _: StatementId) -> DbResult<StepOutcome> {
            if self.next < self.rows.len() {
                self.next += 1;
                Ok(StepOutcome::Row)
            } else if let Some(error) = self.step_error {
                Err(DbError::new(error, "failed to read sqlite_stat1"))
            } else {
                Ok(StepOutcome::Done)
            }
        }

        fn column_text(&mut self, _: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            Ok(self.rows[self.next - 1][column])
        }

        fn finalize(&mut self, _: StatementId) -> DbResult<()> {
            assert!(!self.finalized);
            self.finalized = true;
            Ok(())
        }

        unexpected_service! {
            bind(&mut Self, StatementId, VariableNumber, &Value) -> DbResult<()>;
            column(&Self, StatementId, usize) -> DbResult<&Value>;
            column_blob(&mut Self, StatementId, usize) -> DbResult<Option<&[u8]>>;
            reset(&mut Self, StatementId) -> DbResult<()>;
            clear_bindings(&mut Self, StatementId) -> DbResult<()>;
            changes(&Self) -> i64;
            last_insert_rowid(&Self) -> i64;
            set_last_insert_rowid(&mut Self, i64) -> ();
            blob_open(&mut Self, &[u8], &[u8], &[u8], i64, BlobMode) -> DbResult<BlobId>;
            blob_reopen(&mut Self, BlobId, i64) -> DbResult<()>;
            blob_size(&Self, BlobId) -> DbResult<usize>;
            blob_read(&mut Self, BlobId, usize, &mut [u8]) -> DbResult<()>;
            blob_write(&mut Self, BlobId, usize, &[u8]) -> DbResult<()>;
            blob_close(&mut Self, BlobId) -> DbResult<()>;
        }
    }

    #[test]
    fn analysis_loader_handles_primary_key_alias_partial_and_unknown_index_rows() {
        let mut host = fixture(vec![
            [Some(b"p"), Some(b"P"), Some(b"200 2 unordered")],
            [Some(b"p"), Some(b"p"), Some(b"180 1 noskipscan")],
            [Some(b"p"), Some(b"missing_index"), Some(b"175 sz=32")],
            [Some(b"p"), Some(b"partial_a"), Some(b"20 3 unordered")],
            [Some(b"missing_table"), Some(b"p_pk"), Some(b"999 999")],
            [Some(b"p"), None, None],
        ]);
        sqlite3_analysis_load(&mut host, DbId::MAIN).unwrap();
        assert!(host.finalized);
        assert_eq!(host.tables[0].row_estimate, log_est(175));
        assert_eq!(host.tables[0].row_size_estimate, log_est(32));
        assert_eq!(host.indexes[0].row_estimates[..2], [log_est(180), 0]);
        assert!(host.indexes[0].has_stat1 && host.indexes[0].no_skip_scan);
        assert!(!host.indexes[0].unordered);
        assert_eq!(
            host.indexes[1].row_estimates[..2],
            [log_est(20), log_est(3)]
        );
        assert!(host.indexes[1].has_stat1 && host.indexes[1].unordered);
        assert!(!host.tables[1].flags.contains(TableFlags::HAS_STAT1));
    }

    #[test]
    fn analysis_loader_finalizes_failed_reads_and_restores_missing_index_defaults() {
        let mut host = fixture(vec![[Some(b"p"), None, Some(b"512")]]);
        host.step_error = Some(ResultCode::NOMEM);
        assert_eq!(
            sqlite3_analysis_load(&mut host, DbId::MAIN)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert!(host.finalized && host.oom);
        assert_eq!(host.tables[0].row_estimate, log_est(1000));
        assert_eq!(host.indexes[1].row_estimates[0], log_est(1000) - 10);
        assert!(!host.indexes[1].has_stat1);

        host.schema.tables.insert(STAT1.into(), None).unwrap();
        host.finalized = false;
        sqlite3_analysis_load(&mut host, DbId::MAIN).unwrap();
        assert!(!host.finalized);
        assert!(!host.tables[0].flags.contains(TableFlags::HAS_STAT1));
    }

    #[test]
    fn analysis_loader_does_not_prepare_an_over_limit_stat1_query() {
        let mut host = fixture(vec![[Some(b"p"), None, Some(b"512")]]);
        host.schema_name = vec![b'\''; 28];
        host.length_limit = 69;

        let error = sqlite3_analysis_load(&mut host, DbId::MAIN).unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(host.oom);
        assert_eq!(host.prepared, 0);
        assert!(!host.tables[0].flags.contains(TableFlags::HAS_STAT1));
        assert_eq!(host.indexes[1].row_estimates[0], log_est(1000) - 10);
    }

    mod lowering {
        use std::cmp::Ordering;

        use core::sqliteint::{
            AuthorizerRequest, CollationHost, CollationRegistry, ConnectionFlags, ConnectionView, DbMask,
            DiagnosticHost, ExprFlags, ExprLiteral, FunctionResolution, IndexedColumn,
            InterruptFlag, Parse, ResolvedCollation, SavepointOp, SortFlags, Trigger, TriggerId, UnpackedRecord,
            VirtualTableId,
        };
        use storage::btmutex::{BtreeGuard, BtreeLocks};
        use storage::btree::{
            cursor::{close_cursor, open_cursor_locked},
            mutation::{self, InsertHint},
            page::IndexRecordOps,
            transaction::{begin_transaction, open, BeginOptions},
            BtCursor, Btree, BtreePayload, CursorPosition, TransactionRequest, BTREE_BLOBKEY,
            BTREE_INTKEY, BTREE_MEMORY, BTREE_WRCSR,
        };
        use syntax::parse::part_01::{Minor, Reduction, Rule, StackEntry};
        use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};
        use vm::exec::sorter_index_schema::{
            DdlActivity, DeferredForeignKeys, IndexAccess, IndexFallback, IndexRecords,
            IndexSourceRun, IntegrityAccess, SchemaObject as VmSchemaObject, SorterIndexSchemaHost,
            SqlExecOptions,
        };
        use vm::vdbe::{
            AdmittedTree, AutocommitChange, BtreeSource, ChangeSite, HaltContext, HaltOutcome,
            LockedRun, PreUpdateInput, PreUpdateRecord, TransactionCursorHost,
            TransactionCursorServices, TransactionState, TriggerCounters,
        };
        use vm::vdbeaux::part_02::{record_compare, record_unpack};
        use vm::{Program, Step, VmHost, VmState};

        use super::*;
        use crate::build::{catalog::finish_coding, indexes::allocate_index_object};
        use crate::delete::tests::{column, Host as Catalog, Services, CHILD, INDEX, PARENT};
        use crate::dispatch::{compile_first, CompileOptions, CompileStatement};
        use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};

        const EMPTY_INDEX: IndexId = IndexId(INDEX.0 + 1);
        const DENIED_TABLE: TableId = TableId(CHILD.0 + 1);
        const STAT_TABLE: TableId = TableId(DENIED_TABLE.0 + 1);

        struct PrepareHost {
            catalog: Catalog,
            empty_index: Index,
            denied_table: Option<Table>,
            authorized: Vec<Vec<u8>>,
            stat1: Option<Table>,
            stat_sql_denial: Option<i32>,
            stat_sql_error: Option<DbError>,
            collations: CollationRegistry,
        }

        impl PrepareHost {
            fn new() -> Self {
                let mut catalog = Catalog::new();
                let index = |name: &[u8], table, root| {
                    let mut index = allocate_index_object(2).unwrap();
                    index.name = name.into();
                    index.table = table;
                    index.root = SchemaRoot::Page(root);
                    index.key_columns = 1;
                    index.columns[1] = IndexedColumn::Rowid;
                    index
                };
                let full_index = index(b"full_idx", PARENT, 3);
                let mut empty_index = index(b"empty_idx", CHILD, 5);
                let mut predicate = Expr::new(
                    ExprOp::Token(syntax::parse::TK_INTEGER),
                    ExprOrigin::Offset(0),
                );
                predicate.flags.insert(ExprFlags::INT_VALUE);
                predicate.literal = ExprLiteral::Integer(0);
                empty_index.predicate = Some(predicate);
                for (id, index) in [(INDEX, &full_index), (EMPTY_INDEX, &empty_index)] {
                    catalog
                        .schema
                        .indexes
                        .insert(index.name.clone(), Some(id))
                        .unwrap();
                }
                for (table, id) in [
                    (&mut catalog.parent, INDEX),
                    (&mut catalog.child, EMPTY_INDEX),
                ] {
                    table.columns.push(column(b"k", Affinity::Integer));
                    table.non_virtual_columns = 1;
                    table.indexes.push(id);
                }
                catalog.index = Some(full_index);
                Self {
                    catalog,
                    empty_index,
                    denied_table: None,
                    authorized: Vec::new(),
                    stat1: None,
                    stat_sql_denial: None,
                    stat_sql_error: None,
                    collations: CollationRegistry::default(),
                }
            }

            fn install_stat1(&mut self) {
                let mut table = Catalog::new().child;
                table.name = STAT1.into();
                table.root = SchemaRoot::Page(6);
                table.columns = [b"tbl".as_slice(), b"idx", b"stat"]
                    .map(|name| column(name, Affinity::Text))
                    .into();
                table.non_virtual_columns = 3;
                self.catalog.schema.tables.insert(table.name.clone(), Some(STAT_TABLE)).unwrap();
                self.stat1 = Some(table);
            }
        }

        fn key_info() -> Arc<KeyInfo> {
            Arc::new(KeyInfo::Index {
                encoding: Encoding::Utf8,
                key_fields: 1,
                fields: (0..2)
                    .map(|_| core::sqliteint::KeyField {
                        collation: KeyCollation::IntrinsicBinary,
                        sort: SortFlags::default(),
                    })
                    .collect(),
            })
        }

        impl CompileHost for PrepareHost {
            fn connection(&self) -> ConnectionView<'_> {
                self.catalog.connection()
            }

            fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
                self.catalog.schema(db)
            }

            fn table(&self, id: TableId) -> DbResult<&Table> {
                match id {
                    DENIED_TABLE => Ok(self.denied_table.as_ref().expect("denied table")),
                    STAT_TABLE => Ok(self.stat1.as_ref().expect("stat1 table")),
                    _ => self.catalog.table(id),
                }
            }

            fn index(&self, id: IndexId) -> DbResult<&Index> {
                if id == EMPTY_INDEX {
                    Ok(&self.empty_index)
                } else {
                    self.catalog.index(id)
                }
            }

            fn index_key_info(
                &mut self,
                _: &mut Parse<'_>,
                db: DbId,
                id: IndexId,
            ) -> DbResult<Arc<KeyInfo>> {
                assert_eq!(db, DbId::MAIN);
                let index = if id == EMPTY_INDEX {
                    &mut self.empty_index
                } else {
                    assert_eq!(id, INDEX);
                    self.catalog.index.as_mut().unwrap()
                };
                let installed = self.catalog.schema.indexes.find(&index.name) == Some(&id);
                index.build_key_info(
                    installed,
                    Encoding::Utf8,
                    &mut self.collations,
                    |_, _, name| {
                        self.catalog.collation_requests.push(name.into());
                        Ok(())
                    },
                ).map(Arc::new)
            }

            fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
                Ok(())
            }

            fn has_preupdate_hook(&self) -> DbResult<bool> {
                Ok(false)
            }

            fn analysis_limit(&mut self, _: Option<u32>) -> DbResult<u32> {
                Ok(0)
            }

            fn authorize(
                &mut self,
                request: AuthorizerRequest<'_>,
            ) -> DbResult<AuthorizerDecision> {
                if let Some(action) = self.stat_sql_denial {
                    if request.action == action && request.detail1 == Some(STAT1) {
                        self.authorized.push(STAT1.to_vec());
                        if let Some(error) = &self.stat_sql_error {
                            return Err(error.clone());
                        }
                        return Ok(AuthorizerDecision::Deny);
                    }
                    if request.action == SQLITE_ANALYZE {
                        self.authorized.push(request.detail1.unwrap().into());
                        if self.stat_sql_error.is_some() {
                            return Ok(AuthorizerDecision::Deny);
                        }
                        return Err(DbError::new(ResultCode::ERROR, "authorizer malfunction"));
                    }
                    return Ok(AuthorizerDecision::Allow);
                }
                assert_eq!(request.action, SQLITE_ANALYZE);
                assert_eq!(request.database, Some(b"main".as_slice()));
                assert_eq!((request.detail2, request.context), (None, None));
                let name = request.detail1.unwrap();
                self.authorized.push(name.into());
                if self
                    .denied_table
                    .as_ref()
                    .is_some_and(|table| name == table.name.as_ref())
                {
                    Ok(AuthorizerDecision::Deny)
                } else {
                    Ok(AuthorizerDecision::Allow)
                }
            }

            fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
                self.catalog.diagnostics()
            }

            fn collations(&mut self) -> &mut dyn CollationHost {
                self.catalog.collations()
            }

            unexpected_service! {
                trigger(&Self, TriggerId) -> DbResult<&Trigger>;
                index_samples(&Self, IndexId) -> DbResult<&[IndexSample]>;
                retained_binding(&Self, StatementId, NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
                find_function(&Self, &[u8], i16, Encoding, bool) -> FunctionResolution<'_>;
                install_schema_object(&mut Self, DbId, SchemaObject) -> DbResult<()>;
                connect_vtab(&mut Self, &mut Parse<'_>, TableId) -> DbResult<VirtualTableId>;
                best_index(&mut Self, VirtualTableId, VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
                open_temp_database(&mut Self, &mut Parse<'_>) -> DbResult<()>;
                set_text_encoding(&mut Self, Encoding) -> DbResult<()>;
                set_connection_flags(&mut Self, ConnectionFlags, ConnectionFlags) -> DbResult<()>;
                sql_host(&mut Self) -> &mut dyn SqlHost;
            }
        }

        struct AnalyzeReductions(i32);

        impl CompileActions for AnalyzeReductions {
            type Value<'sql> = ();

            fn reduce<'sql>(
                &mut self,
                context: &mut Context<'_, 'sql, '_>,
                reduction: Reduction<'sql>,
                _: &mut [StackEntry<'sql, Self::Value<'sql>>],
            ) -> Result<Minor<'sql, Self::Value<'sql>>, ParseError> {
                if reduction.rule == Rule::FINISH_STATEMENT {
                    if context.is_nested() {
                        assert_eq!(
                            context.tail().sql_tail,
                            b"CREATE TABLE 'main'.sqlite_stat1(tbl,idx,stat)"
                        );
                        // Supply the nested DDL's runtime root without a schema-reparse host.
                        let first = context.alloc_registers(NonZeroU32::new(2).unwrap())?;
                        op(
                            context,
                            Opcode::CreateBtree,
                            [
                                Database(DbId::MAIN),
                                Reg(register_at(first, 1)?),
                                Int(i32::from(BTREE_INTKEY)),
                            ],
                        )?;
                    } else {
                        let row_scan_limit = self.0;
                        sqlite3_analyze(
                            context,
                            self,
                            None,
                            None,
                            AnalyzeOptions {
                                row_scan_limit,
                                expire_statements: true,
                            },
                        )?;
                        finish_coding(context, &mut Services::default())?;
                    }
                }
                Ok(Minor::Empty)
            }
        }

        fn compile(host: &mut PrepareHost, limit: i32) -> Result<Arc<Program>, ParseError> {
            let statement = compile_first(
                b"ANALYZE;",
                host,
                CompileOptions::default(),
                &mut AnalyzeReductions(limit),
            )
            .result?;
            let CompileStatement::Program(prepared) = statement else {
                panic!("expected an ANALYZE program");
            };
            Ok(prepared.program)
        }

        #[test]
        fn denied_analysis_continues_authorizing_later_tables_but_cannot_prepare() {
            let mut host = PrepareHost::new();
            let mut denied = Catalog::new().child;
            denied.name = b"denied".as_slice().into();
            denied.root = SchemaRoot::Page(6);
            host.catalog
                .schema
                .tables
                .insert(denied.name.clone(), Some(DENIED_TABLE))
                .unwrap();
            host.denied_table = Some(denied);

            let error = compile(&mut host, 0).err().expect("ANALYZE must fail");
            assert_eq!(error.error.code, ResultCode::AUTH);
            assert_eq!(error.error.message_bytes(), b"not authorized");
            assert_eq!(
                host.authorized,
                [b"denied".to_vec(), b"child".to_vec(), b"p".to_vec()]
            );
        }

        #[test]
        fn missing_index_collation_continues_prefix_lookups_and_authorization() {
            for later_missing in [false, true] {
                let mut host = PrepareHost::new();
                host.empty_index.collations[0] = KeyCollation::Named(b"gone".as_slice().into());
                let mut requests = vec![b"gone".as_slice(), b"gone"];
                let message = if later_missing {
                    host.catalog.index.as_mut().unwrap().collations[0] =
                        KeyCollation::Named(b"later".as_slice().into());
                    requests.push(b"later");
                    b"no such collation sequence: later".as_slice()
                } else {
                    b"no such collation sequence: gone"
                };
                let error = compile(&mut host, 0).err().unwrap().error;
                assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
                assert_eq!(error.message_bytes(), message);
                assert!(host.empty_index.no_query);
                assert!(!host.catalog.index.as_ref().unwrap().no_query);
                assert_eq!(
                    host.catalog.collation_requests.iter().map(AsRef::as_ref).collect::<Vec<&[u8]>>(),
                    requests,
                );
                assert_eq!(host.authorized, [b"child".to_vec(), b"p".to_vec()]);
            }

            let mut host = PrepareHost::new();
            host.empty_index.collations[0] = KeyCollation::Named(b"gone".as_slice().into());
            let mut denied = Catalog::new().parent;
            denied.name = b"p".as_slice().into();
            host.catalog.schema.tables.insert(denied.name.clone(), Some(DENIED_TABLE)).unwrap();
            host.denied_table = Some(denied);
            let error = compile(&mut host, 0).err().unwrap().error;
            assert_eq!(error.code, ResultCode::AUTH);
            assert_eq!(host.authorized, [b"child".to_vec(), b"p".to_vec()]);
            assert_eq!(
                host.catalog.collation_requests.iter().map(AsRef::as_ref).collect::<Vec<&[u8]>>(),
                [b"gone".as_slice(), b"gone"],
            );
        }

        #[test]
        fn stat_sql_authorizer_host_error_stops_analysis() {
            let mut host = PrepareHost::new();
            host.install_stat1();
            host.stat_sql_denial = Some(9); // SQLITE_DELETE
            let failure = DbError::new(ResultCode::ERROR, "authorizer unavailable");
            host.stat_sql_error = Some(failure.clone());
            let error = crate::prepare_first(b"ANALYZE main.p", &mut host, CompileOptions::default())
                .result
                .err()
                .unwrap()
                .error;
            assert_eq!(error, failure);
            assert_eq!(host.authorized, [STAT1.to_vec()]);
        }

        #[test]
        fn stat_table_sql_denial_does_not_skip_analyze_authorization() {
            for existing in [true, false] {
                let mut host = PrepareHost::new();
                if existing {
                    host.install_stat1();
                }
                host.stat_sql_denial = Some(if existing { 9 } else { 2 }); // DELETE / CREATE_TABLE
                let error = crate::prepare_first(b"ANALYZE main.p", &mut host, CompileOptions::default())
                    .result
                    .err()
                    .unwrap()
                    .error;
                assert_eq!(error, DbError::new(ResultCode::ERROR, "authorizer malfunction"));
                assert_eq!(host.authorized, [STAT1.to_vec(), b"p".to_vec()]);
            }
        }

        struct Runtime<'a> {
            tree: &'a mut Btree,
            guard: &'a BtreeGuard<'a>,
            schema: &'a Schema,
            interrupt: InterruptFlag,
            transaction: TransactionState,
            rows: Option<Vec<Vec<Value>>>,
            replace_binary: bool,
        }

        impl VmHost for Runtime<'_> {
            fn interrupt_flag(&self) -> &InterruptFlag {
                &self.interrupt
            }
            fn with_btree_locks(&mut self, _: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
                run(self);
                Ok(())
            }
            fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
                Ok(self)
            }
            fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
                Ok(self)
            }
            fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
                assert_eq!(source, BtreeSource::Database(DbId::MAIN));
                Ok((self.tree, self.guard))
            }
            fn close_btree_cursor(
                &mut self,
                source: BtreeSource,
                cursor: BtCursor,
            ) -> DbResult<()> {
                let (tree, guard) = self.btree(source)?;
                close_cursor(tree, guard, cursor).map(drop)
            }
            fn schema(&self, db: DbId) -> DbResult<&Schema> {
                assert_eq!(db, DbId::MAIN);
                Ok(self.schema)
            }
            fn resolve_collation(&mut self, name: &[u8], encoding: Encoding) -> DbResult<ResolvedCollation<'_>> {
                assert_eq!((name, encoding), (b"BINARY".as_slice(), Encoding::Utf8));
                Ok(ResolvedCollation {
                    name: b"BINARY",
                    encoding,
                    aligned: false,
                    compare: if self.replace_binary {
                        &|left, right| left.iter().map(u8::to_ascii_lowercase)
                            .cmp(right.iter().map(u8::to_ascii_lowercase))
                    } else {
                        &|left, right| left.cmp(right)
                    },
                })
            }
            fn expire_statements(&mut self, current_only: bool, deferred: bool) -> DbResult<()> {
                assert!(!current_only && !deferred);
                Ok(())
            }
            fn trigger_counters(&self) -> TriggerCounters {
                TriggerCounters::default()
            }
            fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
                assert!(halt.statement_journal.is_none());
                HaltOutcome::Complete
            }

            unexpected_service! {
                publish_trigger_changes(&mut Self, i64);
                restore_trigger_counters(&mut Self, TriggerCounters);
            }
        }

        impl TransactionCursorHost for Runtime<'_> {
            fn transaction_cursor_services(
                &mut self,
            ) -> DbResult<&mut dyn TransactionCursorServices> {
                Ok(self)
            }
        }

        impl TransactionCursorServices for Runtime<'_> {
            fn transaction_state(&mut self) -> &mut TransactionState {
                &mut self.transaction
            }
            fn begin_database(
                &mut self,
                db: DbId,
                mode: TransactionRequest,
            ) -> DbResult<Option<i32>> {
                assert_eq!(db, DbId::MAIN);
                let mut cookie = 0;
                begin_transaction(
                    self.tree,
                    self.guard,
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
            fn has_pre_update_hook(&self) -> bool {
                false
            }
            fn has_update_hook(&self) -> bool {
                false
            }
            fn btree_with_interrupt(
                &mut self,
                source: BtreeSource,
            ) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)> {
                assert_eq!(source, BtreeSource::Database(DbId::MAIN));
                Ok(((self.tree, self.guard), &self.interrupt))
            }

            unexpected_service! {
                check_deferred_foreign_keys(&mut Self) -> DbResult<()>;
                rollback_all(&mut Self, ResultCode);
                stage_autocommit(&mut Self, AutocommitChange);
                remember_statement_constraints(&mut Self, NonZeroU32, (i64, i64));
                trip_savepoint_cursors(&mut Self, DbId, ResultCode, bool) -> DbResult<()>;
                apply_savepoint(&mut Self, DbId, SavepointOp, i32) -> DbResult<()>;
                expire_and_reset_schemas(&mut Self) -> DbResult<()>;
                expire_on_schema_mismatch(&mut Self);
                schema_parse_active(&Self) -> bool;
                schema_cookie_written(&mut Self, DbId, i32);
                file_format_written(&mut Self, DbId, u8);
                expire_for_temp_cookie(&mut Self);
                btree_pair(&mut Self, BtreeSource, BtreeSource) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)>;
                trigger_depth(&Self) -> usize;
                pre_update(&mut Self, &ChangeSite, Option<PreUpdateRecord<'_>>, Option<PreUpdateInput<'_>>) -> DbResult<()>;
                post_update(&mut Self, &ChangeSite);
                set_last_insert_rowid(&mut Self, i64);
            }
        }

        impl SorterIndexSchemaHost for Runtime<'_> {
            fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
                let (tree, guard) = self.btree(source)?;
                Ok(IndexAccess {
                    tree,
                    guard,
                    records: &Records,
                })
            }
            fn ddl_activity(&self) -> DdlActivity {
                DdlActivity::default()
            }
            fn load_analysis(&mut self, db: DbId) -> DbResult<()> {
                assert_eq!(db, DbId::MAIN);
                assert!(self.rows.is_none());
                // The freshly allocated sqlite_stat1 is the last page in this small tree.
                let root = self.tree.read_view(self.guard)?.page_count;
                let mut cursor = open_cursor_locked(self.tree, self.guard, root, 0, None)?;
                let key = KeyInfo::PreUpdate {
                    encoding: Encoding::Utf8,
                    key_fields: 3,
                };
                let rows = (|| {
                    let mut rows = Vec::new();
                    let mut pos = cursor.first(self.tree, self.guard)?;
                    while pos == CursorPosition::Row {
                        let mut bytes =
                            vec![0; cursor.payload_size(self.tree, self.guard)? as usize];
                        cursor.read_payload(self.tree, self.guard, 0, &mut bytes)?;
                        let mut row = Vec::new();
                        record_unpack(&key, &bytes, &mut row)?;
                        rows.push(row);
                        pos = cursor.next(self.tree, self.guard, 0, None)?;
                    }
                    Ok::<_, DbError>(rows)
                })();
                let closed = close_cursor(self.tree, self.guard, cursor);
                self.rows = Some(rows?);
                closed.map(drop)
            }

            unexpected_service! {
                with_index_source(&mut Self, BtreeSource, &mut IndexSourceRun<'_>) -> DbResult<()>;
                integrity_access(&mut Self, DbId, i32) -> DbResult<IntegrityAccess<'_>>;
                index_fallback(&Self, IndexId) -> DbResult<IndexFallback>;
                other_writer(&Self, DbId, u32) -> DbResult<bool>;
                root_page_moved(&mut Self, DbId, u32, u32) -> DbResult<()>;
                sql_exec(&mut Self, &[u8], SqlExecOptions) -> DbResult<()>;
                parse_schema(&mut Self, DbId, Option<&[u8]>, u16, Option<u32>) -> DbResult<usize>;
                reset_all_schemas_and_expire(&mut Self);
                unlink_schema_object(&mut Self, DbId, VmSchemaObject, &[u8]) -> DbResult<()>;
                statement_expired(&Self) -> bool;
                writable_schema(&Self) -> bool;
                fk_counters(&mut Self) -> &mut DeferredForeignKeys;
                trigger_depth_limit(&Self) -> usize;
                length_limit(&Self) -> usize;
                result_encoding(&Self) -> Encoding;
            }
        }

        fn compare(packed: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
            record_compare(packed, key, &mut |_, _, _, _| {
                panic!("integer-only fixture does not need collations")
            })
        }

        struct Records;
        impl IndexRecords for Records {
            fn unpack(
                &self,
                key: &KeyInfo,
                bytes: &[u8],
                limit: usize,
                out: &mut Vec<Value>,
            ) -> DbResult<()> {
                record_unpack(key, bytes, out)?;
                out.truncate(limit);
                Ok(())
            }
            fn compare(&self, packed: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
                compare(packed, key)
            }
            unexpected_service! {
                equal_field(&Self, &KeyInfo, usize, &Value, &Value) -> DbResult<bool>;
            }
        }

        fn run_analyze(limit: i32, values: &[u8], text_keys: bool, replace_binary: bool) -> Vec<Vec<Value>> {
            let mut host = PrepareHost::new();
            let program = compile(&mut host, limit).unwrap();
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

            let key = key_info();
            let hint = InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            };
            let mut insert = |root, key: Option<Arc<KeyInfo>>, rows: &[u8]| {
                let flags = if key.is_some() {
                    BTREE_BLOBKEY
                } else {
                    BTREE_INTKEY
                };
                assert_eq!(mutation::create_table(&tree, &guard, flags).unwrap(), root);
                let mut cursor =
                    open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, key.clone()).unwrap();
                for (i, &value) in rows.iter().enumerate() {
                    let rowid = (i + 1) as u8;
                    // The single-byte key field is either an integer or UTF-8 text.
                    let serial = if text_keys { 15 } else { 1 };
                    let data = [2, serial, value];
                    let encoded_key = [3, serial, 1, value, rowid];
                    let field = if text_keys { text(&[value]) } else { Value::Integer(value.into()) };
                    let unpacked_key = [field, Value::Integer(rowid.into())];
                    let (payload, ops) = if key.is_some() {
                        (
                            BtreePayload::Index {
                                encoded_key: &encoded_key,
                                unpacked_key: &unpacked_key,
                            },
                            Some(IndexRecordOps {
                                unpack: &mut record_unpack,
                                compare: &mut compare,
                            }),
                        )
                    } else {
                        (
                            BtreePayload::Table {
                                rowid: rowid.into(),
                                data: &data,
                                zero_tail: 0,
                            },
                            None,
                        )
                    };
                    mutation::insert(&mut tree, &guard, &mut cursor, &payload, hint, ops).unwrap();
                }
                close_cursor(&tree, &guard, cursor).unwrap();
            };
            insert(2, None, values);
            insert(3, Some(Arc::clone(&key)), values);
            insert(4, None, &[1]);
            insert(5, Some(key), &[]);

            let mut runtime = Runtime {
                tree: &mut tree,
                guard: &guard,
                schema: &host.catalog.schema,
                interrupt: InterruptFlag::default(),
                transaction: TransactionState::default(),
                rows: None,
                replace_binary,
            };
            let mut vm = VmState::new(program, &runtime).unwrap();
            assert!(matches!(vm.step(&mut runtime).unwrap(), Step::Done));
            runtime.rows.unwrap()
        }

        fn text(bytes: &[u8]) -> Value {
            Value::Text {
                bytes: bytes.into(),
                encoding: Encoding::Utf8,
            }
        }

        fn assert_stat_rows(rows: Vec<Vec<Value>>, full_index_stat: &[u8]) {
            assert_eq!(
                rows,
                [
                    vec![text(b"child"), text(b"empty_idx"), text(b"0 0")],
                    vec![text(b"child"), Value::Null, text(b"1")],
                    vec![text(b"p"), text(b"full_idx"), text(full_index_stat)],
                ]
            );
        }

        #[test]
        fn first_analyze_writes_stat1_for_a_populated_and_an_empty_partial_index() {
            assert_stat_rows(run_analyze(0, &[1, 1, 1, 1, 1, 1, 1, 1, 2, 2], false, false), b"10 5");
        }

        #[test]
        fn limited_analyze_seeks_past_a_repeated_prefix_then_executes_next() {
            // Three keys from the first group, then SeekGT and Next leave
            // just the final key of the second group to sample.
            assert_stat_rows(run_analyze(2, &[1, 1, 1, 1, 1, 1, 1, 1, 2, 2], false, false), b"10 2");
        }

        #[test]
        fn implicit_binary_index_prefixes_use_the_named_binary_comparator() {
            assert_stat_rows(run_analyze(0, b"Aa", true, false), b"2 1");
            assert_stat_rows(run_analyze(0, b"Aa", true, true), b"2 2");
        }
    }
}
