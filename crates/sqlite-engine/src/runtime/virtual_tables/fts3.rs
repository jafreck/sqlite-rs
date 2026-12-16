use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::legacy::ExecHost;
use crate::vtab::{Constructor, VtabCall, VtabConfig, VtabHost, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::{Mem, ScalarInvocation};
use fts3_fts4::fts3::part_01::{
    fts3_drop_shadow_tables, fts3_function_arg, fts3_optimize_result, Fts3ConnectArgs,
    Fts3Constraint, Fts3ConstraintOp, Fts3CursorId, Fts3VtabHost, FTS3_MODULE,
};
use fts3_fts4::fts3_write::part_01::{fts3_do_optimize, fts3_segments_close};
use fts3_fts4::fts3_write::part_02::fts3_optimize_transaction;
use fts3_fts4::fts3int::{
    Fts3Cursor, Fts3SharedRegistry, Fts3SqlHost, Fts3Step, Fts3Table, PrepareLifetime,
    PrepareVtabs, SegmentBlobId,
};
use std::num::NonZeroU32;
use std::sync::{Arc, Mutex, OnceLock};
use vm::exec::exit::AbortError;
use vm::vdbe::VirtualCursorId;

pub(super) fn registration(
    registry: Fts3SharedRegistry,
) -> VtabRegistration<dyn RuntimeVtabModule> {
    VtabRegistration {
        callbacks: Arc::new(Module(registry)),
        methods: VtabMethods {
            version: i32::from(FTS3_MODULE.version),
            constructor: Constructor::Separate,
            update: true,
            destroy: true,
            begin: true,
            sync: true,
            commit: true,
            rollback: true,
            savepoint: true,
            release: true,
            rollback_to: true,
        },
        destructor: None,
    }
}

struct Module(Fts3SharedRegistry);

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        id: VirtualTableId,
        create: bool,
        argv: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let args = Fts3ConnectArgs {
            connection: host.db.id,
            handle: id,
            argv,
        };
        let construct = if create {
            FTS3_MODULE.create
        } else {
            FTS3_MODULE.connect
        };
        let table = construct(host, &self.0, args)?;
        Ok(Arc::new(Table {
            registry: Arc::clone(&self.0),
            state: Arc::new(TableState(Mutex::new(Some(table)))),
        }))
    }

    fn shadow_name(&self, suffix: &[u8]) -> bool {
        (FTS3_MODULE.shadow_name)(suffix)
    }
}

struct TableState(Mutex<Option<Fts3Table>>);

impl TableState {
    fn with<T>(&self, run: impl FnOnce(&mut Fts3Table) -> DbResult<T>) -> DbResult<T> {
        let poisoned = || DbError::new(ResultCode::INTERNAL, "FTS3 table state lock poisoned");
        let mut table = self
            .0
            .lock()
            .map_err(|_| poisoned())?
            .take()
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "FTS3 content is locked"))?;
        let result = run(&mut table);
        *self.0.lock().map_err(|_| poisoned())? = Some(table);
        result
    }
}

pub(super) struct Table {
    registry: Fts3SharedRegistry,
    state: Arc<TableState>,
}

impl Table {
    pub(super) fn index_descending(&self, database: &[u8], name: &[u8]) -> DbResult<Option<bool>> {
        let state =
            self.state.0.lock().map_err(|_| {
                DbError::new(ResultCode::INTERNAL, "FTS3 table state lock poisoned")
            })?;
        Ok(state
            .as_ref()
            .filter(|table| {
                table.database.eq_ignore_ascii_case(database)
                    && table.name.eq_ignore_ascii_case(name)
            })
            .map(|table| table.descending_index))
    }
}

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(request.constraints.len())?;
        constraints.extend(request.constraints.iter().map(|term| Fts3Constraint {
            column: term.column,
            usable: term.usable,
            op: match term.op {
                2 => Fts3ConstraintOp::Eq,
                4 => Fts3ConstraintOp::Gt,
                8 => Fts3ConstraintOp::Le,
                16 => Fts3ConstraintOp::Lt,
                32 => Fts3ConstraintOp::Ge,
                64 => Fts3ConstraintOp::Match,
                _ => Fts3ConstraintOp::Other,
            },
        }));
        let order = match request.order_by {
            [term] => Some((term.column, term.descending)),
            _ => None,
        };
        let plan = self
            .state
            .with(|table| (FTS3_MODULE.best_index)(table, &constraints, order.as_slice()))?;
        let mut usage = Vec::new();
        usage.try_reserve_exact(constraints.len())?;
        usage.resize(constraints.len(), VtabConstraintUse::default());
        for (i, used) in plan.arguments.into_iter().enumerate() {
            if let Some(used) = used {
                usage[used.constraint] = VtabConstraintUse {
                    argument: NonZeroU32::new(i as u32 + 1),
                    omit: used.omit,
                    all_in: false,
                };
            }
        }
        let index_string = plan
            .order
            .map(|desc| super::copy_bytes(if desc { b"DESC" } else { b"ASC" }))
            .transpose()?
            .map(Vec::into_boxed_slice);
        Ok(VtabPlan {
            usage,
            index_number: plan.index,
            index_string,
            order_consumed: plan.order.is_some(),
            estimated_cost: plan.estimated_cost,
            estimated_rows: plan.estimated_rows.unwrap_or(25),
            unique: plan.unique,
            explain_index_hex: false,
        })
    }

    fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        let cursor = self.state.with(|table| Ok((FTS3_MODULE.open)(table)))?;
        Ok(Box::new(Cursor {
            table: Arc::clone(&self.state),
            cursor,
            handle: None,
        }))
    }

    fn lifecycle(&self, host: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        if call == VtabCall::Destroy {
            let (database, name, owns_content) = self.state.with(|table| {
                Ok((
                    super::copy_bytes(&table.database)?,
                    super::copy_bytes(&table.name)?,
                    table.content_table.is_none(),
                ))
            })?;
            // The shadow DROP statements can call xSavepoint on this table.
            fts3_drop_shadow_tables(host, &database, &name, owns_content)?;
            return self
                .state
                .with(|table| (FTS3_MODULE.disconnect)(host, &self.registry, table));
        }
        if let VtabCall::Savepoint(SavepointOp::Begin, index) = call {
            let Some(sql) = self
                .state
                .with(|table| (FTS3_MODULE.prepare_savepoint)(table, index))?
            else {
                return Ok(());
            };
            let flush = host.exec(Some(&sql), None);
            return self
                .state
                .with(|table| (FTS3_MODULE.finish_savepoint)(table, index, flush));
        }
        self.state.with(|table| {
            match call {
                VtabCall::Disconnect => {
                    return (FTS3_MODULE.disconnect)(host, &self.registry, table)
                }
                VtabCall::Begin => return (FTS3_MODULE.begin)(host, table),
                VtabCall::Sync => return (FTS3_MODULE.sync)(host, table),
                VtabCall::Commit => (FTS3_MODULE.commit)(),
                VtabCall::Rollback => (FTS3_MODULE.rollback)(table),
                VtabCall::Savepoint(SavepointOp::Release, index) => {
                    (FTS3_MODULE.release)(table, index)
                }
                VtabCall::Savepoint(SavepointOp::Rollback, index) => {
                    (FTS3_MODULE.rollback_to)(table, index)
                }
                VtabCall::Destroy | VtabCall::Savepoint(SavepointOp::Begin, _) => unreachable!(),
            }
            Ok(())
        })
    }

    fn update(
        &self,
        host: &mut ConnectionRuntime,
        args: &mut [Mem<'static>],
        conflict: ConflictAction,
    ) -> Result<i64, AbortError> {
        let values = callback_values(args)?;
        self.state
            .with(|table| {
                (FTS3_MODULE.update)(host, table, conflict, &values)
                    .map(|rowid| rowid.unwrap_or_else(|| SqlHost::last_insert_rowid(host)))
            })
            // FTS3 xUpdate returns a result code without setting zErrMsg.
            .map_err(|error| AbortError::Code(error.code))
    }

    fn supports_rename(&self) -> bool {
        true
    }

    fn rename(&self, host: &mut ConnectionRuntime, name: &[u8]) -> DbResult<()> {
        let rename = self
            .state
            .with(|table| (FTS3_MODULE.prepare_rename)(host, table, name))?;
        let result = rename.execute(host);
        self.state.with(|table| {
            rename.finish(table);
            result
        })
    }

    fn supports_integrity(&self) -> bool {
        true
    }

    fn integrity(&self, host: &mut ConnectionRuntime, flags: i32) -> DbResult<Option<Vec<u8>>> {
        self.state.with(|table| {
            let schema = super::copy_bytes(&table.database)?;
            let name = super::copy_bytes(&table.name)?;
            (FTS3_MODULE.integrity)(host, table, &schema, &name, flags != 0)
        })
    }

    fn function(
        &self,
        _: &mut ConnectionRuntime,
        name: &[u8],
        arity: i16,
    ) -> DbResult<Option<FuncDef>> {
        if (FTS3_MODULE.find_function)(name).is_none() {
            return Ok(None);
        }
        Ok(Some(FuncDef {
            name: Arc::from(name),
            arity,
            encoding: Encoding::Utf8,
            flags: SQLITE_FUNC_INTERNAL | Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Scalar(Arc::clone(scoped_scalar())),
            destructor: None,
        }))
    }
}

fn scoped_scalar() -> &'static FunctionStep {
    static CALLBACK: OnceLock<FunctionStep> = OnceLock::new();
    CALLBACK.get_or_init(|| {
        Arc::new(|ctx, _| {
            ctx.set_error(DbError::new(
                ResultCode::INTERNAL,
                "FTS3 scalar requires a live cursor",
            ));
        })
    })
}

pub(super) fn invoke_scalar(
    host: &mut ConnectionRuntime,
    function: &FuncDef,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<Value>> {
    if function.flags & SQLITE_FUNC_EPHEM == 0
        || !matches!(&function.implementation, FunctionImplementation::Scalar(step)
            if Arc::ptr_eq(step, scoped_scalar()))
    {
        return Ok(None);
    }
    let mut name = super::copy_bytes(&function.name)?;
    name.make_ascii_lowercase();
    let callback = (FTS3_MODULE.find_function)(&name)
        .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "unknown scoped FTS3 scalar"))?;
    let id = fts3_function_arg(&name, args.first().copied())?;
    let cursor = VirtualCursorId(id.0);
    let illegal_argument = || fts3_function_arg(&name, None).unwrap_err();
    if !host
        .vtabs
        .cursors
        .iter()
        .any(|slot| slot.id == cursor && slot.cursor.is_some())
    {
        return Err(illegal_argument());
    }
    let mut output =
        Mem::with_connection_encoding(host.value_settings(), host.db.collations.encoding())
            .with_memory(host.db.memory.memory());
    host.with_vtab_cursor(cursor, |cursor, host| {
        let cursor = (cursor as &mut dyn std::any::Any)
            .downcast_mut::<Cursor>()
            .ok_or_else(illegal_argument)?;
        output.call_scoped_callback(
            |ctx, _| {
                if name == b"optimize" {
                    // SAVEPOINT and RELEASE can call back into this table.
                    let result = fts3_optimize_transaction(host, |host| {
                        cursor
                            .table
                            .with(|table| fts3_do_optimize(host, table, true))
                    });
                    let cleanup = cursor.table.with(|table| {
                        fts3_segments_close(host, table);
                        Ok(())
                    });
                    fts3_optimize_result(ctx, result.and_then(|outcome| cleanup.map(|()| outcome)));
                } else {
                    cursor.table.with(|table| {
                        callback(ctx, host, table, &mut cursor.cursor, id, args);
                        Ok(())
                    })?;
                }
                Ok(())
            },
            args,
            None,
            ScalarInvocation::default(),
            None,
            None,
        )
    })?;
    output.into_value().map(Some)
}

struct Cursor {
    table: Arc<TableState>,
    cursor: Fts3Cursor,
    handle: Option<Fts3CursorId>,
}

pub(super) fn callback_values<'a>(args: &'a [Mem<'static>]) -> DbResult<Vec<FunctionValue<'a>>> {
    let mut values = Vec::new();
    values.try_reserve_exact(args.len())?;
    values.extend(args.iter().map(Mem::callback_value));
    Ok(values)
}

impl RuntimeVtabCursor for Cursor {
    fn set_handle(&mut self, id: VirtualCursorId) {
        self.handle = Some(Fts3CursorId(id.0));
    }

    fn filter(
        &mut self,
        host: &mut ConnectionRuntime,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let values = callback_values(args)?;
        let order = plan.map(|order| order == b"DESC");
        self.table.with(|table| {
            (FTS3_MODULE.filter)(host, table, &mut self.cursor, index, order, &values)?;
            (FTS3_MODULE.eof)(host, table, &mut self.cursor).map(|_| ())
        })
    }

    fn next(&mut self, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.table.with(|table| {
            (FTS3_MODULE.next)(host, table, &mut self.cursor)?;
            (FTS3_MODULE.eof)(host, table, &mut self.cursor).map(|_| ())
        })
    }

    fn eof(&self) -> bool {
        self.cursor.eof
    }

    fn column(
        &mut self,
        host: &mut ConnectionRuntime,
        column: i32,
        _: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        let id = self.handle.expect("runtime owns the FTS3 cursor handle");
        self.table.with(|table| {
            output.call_scoped_callback(
                |ctx, _| (FTS3_MODULE.column)(host, table, &mut self.cursor, id, ctx, column),
                &[],
                None,
                ScalarInvocation::default(),
                None,
                None,
            )
        })
    }

    fn rowid(&mut self, _: &mut ConnectionRuntime) -> DbResult<i64> {
        Ok((FTS3_MODULE.rowid)(&self.cursor))
    }

    fn close(self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        let Self { table, cursor, .. } = *self;
        table.with(|table| (FTS3_MODULE.close)(host, table, cursor))
    }
}

fn prepare(host: &mut ConnectionRuntime, sql: &[u8], flags: PrepareFlags) -> DbResult<StatementId> {
    host.prepare_virtual_table_sql(sql, flags)?
        .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "empty FTS3 SQL statement"))
}

fn blob_id(blob: SegmentBlobId) -> DbResult<BlobId> {
    u32::try_from(blob.0)
        .map(BlobId)
        .map_err(|_| DbError::new(ResultCode::MISUSE, "invalid FTS3 segment BLOB handle"))
}

impl Fts3SqlHost for ConnectionRuntime {
    fn prepare_from_ddl(
        &mut self,
        sql: &[u8],
        lifetime: PrepareLifetime,
        vtabs: PrepareVtabs,
    ) -> DbResult<StatementId> {
        let mut flags = PrepareFlags::FROM_DDL;
        if lifetime == PrepareLifetime::Persistent {
            flags.insert(PrepareFlags::PERSISTENT);
        }
        if vtabs == PrepareVtabs::Forbid {
            flags.insert(PrepareFlags::NO_VTAB);
        }
        prepare(self, sql, flags)
    }

    fn bind(&mut self, statement: StatementId, parameter: i32, value: Value) -> DbResult<()> {
        let value = Mem::from_value(value, self.value_settings());
        self.with_statement(statement, |stmt, host| {
            stmt.bind_value(host, parameter, &value)
        })
    }

    fn step(&mut self, statement: StatementId) -> DbResult<Fts3Step> {
        self.with_statement(statement, |stmt, host| match stmt.step(host)? {
            vm::Step::Row(_) => Ok(Fts3Step::Row),
            vm::Step::Done => Ok(Fts3Step::Done),
            vm::Step::Busy(error) | vm::Step::Reprepare(error) => Err(error),
        })
    }

    fn column(&self, statement: StatementId, column: i32) -> DbResult<FunctionValue<'_>> {
        let column = usize::try_from(column)
            .map_err(|_| DbError::new(ResultCode::RANGE, "invalid FTS3 column"))?;
        SqlHost::column_value(self, statement, column)
    }

    fn reset(&mut self, statement: StatementId) -> DbResult<()> {
        SqlHost::reset(self, statement)
    }

    fn finalize(&mut self, statement: StatementId) -> DbResult<()> {
        SqlHost::finalize(self, statement)
    }

    fn last_insert_rowid(&self) -> i64 {
        SqlHost::last_insert_rowid(self)
    }

    fn open_read_blob(
        &mut self,
        db: &[u8],
        table: &[u8],
        column: &[u8],
        rowid: i64,
    ) -> DbResult<SegmentBlobId> {
        SqlHost::blob_open(self, db, table, column, rowid, BlobMode::ReadOnly)
            .map(|id| SegmentBlobId(u64::from(id.0)))
    }

    fn reopen_blob(&mut self, blob: SegmentBlobId, rowid: i64) -> DbResult<()> {
        SqlHost::blob_reopen(self, blob_id(blob)?, rowid)
    }

    fn blob_len(&self, blob: SegmentBlobId) -> DbResult<usize> {
        SqlHost::blob_size(self, blob_id(blob)?)
    }

    fn read_blob(&mut self, blob: SegmentBlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
        SqlHost::blob_read(self, blob_id(blob)?, offset, output)
    }

    fn close_read_blob(&mut self, blob: SegmentBlobId) {
        if let Err(error) = blob_id(blob).and_then(|id| SqlHost::blob_close(self, id)) {
            super::super::super::report(&error);
        }
    }
}

impl Fts3VtabHost for ConnectionRuntime {
    fn prepare_plain(&mut self, sql: &[u8]) -> DbResult<StatementId> {
        prepare(self, sql, PrepareFlags::default())
    }

    fn declare_fts3_vtab(
        &mut self,
        sql: &[u8],
        constraint_support: bool,
        innocuous: bool,
    ) -> DbResult<()> {
        self.declare_virtual_table(sql)?;
        self.configure_virtual_table(VtabConfig::ConstraintSupport(i32::from(constraint_support)))?;
        if innocuous {
            self.configure_virtual_table(VtabConfig::Innocuous)?;
        }
        Ok(())
    }

    fn statement_column_names(&self, statement: StatementId) -> DbResult<Vec<Vec<u8>>> {
        let count = self.exec_column_count(statement);
        let mut names = Vec::new();
        names.try_reserve_exact(count)?;
        for i in 0..count {
            names.push(super::copy_bytes(
                self.statement_column_name(statement, i)?,
            )?);
        }
        Ok(names)
    }

    fn table_exists(&mut self, database: &[u8], table: &[u8]) -> DbResult<bool> {
        let db = self
            .db
            .find_db_name(database)
            .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "unknown FTS3 database"))?;
        Ok(self.find_vtab_table(db, table)?.is_some())
    }

    fn set_last_insert_rowid(&mut self, rowid: i64) {
        SqlHost::set_last_insert_rowid(self, rowid);
    }
}
