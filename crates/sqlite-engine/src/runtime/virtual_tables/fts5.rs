use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{Constructor, VtabCall, VtabConfig, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::Mem;
use fts5::index::format::Fts5Index;
use fts5::table::callbacks::{
    shadow_name, Fts5CallbackTable, Fts5RuntimeRegistry, FTS5_MODULE_VERSION,
};
use fts5::table::cursor::{
    fts5_best_index, fts5_update, Fts5ConnectHost, Fts5Constraint, Fts5ConstraintOp, Fts5Cursor,
    Fts5FullTable, Fts5OrderBy, Fts5Query, FTS5_BI_ORDER_RANK,
};
use fts5::vocab::Fts5VocabHost;
use fts5::{Fts5Config, Fts5TransactionOp};
use std::any::Any;
use std::num::NonZeroU32;
use std::sync::{Arc, Mutex};
use vm::exec::exit::AbortError;

pub(super) fn registration(
    registry: Arc<Fts5RuntimeRegistry>,
) -> VtabRegistration<dyn RuntimeVtabModule> {
    VtabRegistration {
        callbacks: Arc::new(Module(registry)),
        methods: VtabMethods {
            version: FTS5_MODULE_VERSION,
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

struct Module(Arc<Fts5RuntimeRegistry>);

impl Fts5ConnectHost for ConnectionRuntime {
    fn declare_fts5(&mut self, sql: &[u8]) -> DbResult<()> {
        self.declare_virtual_table(sql)
    }

    fn enable_fts5_constraint_support(&mut self) -> DbResult<()> {
        self.configure_virtual_table(VtabConfig::ConstraintSupport(1))
    }

    fn mark_fts5_innocuous(&mut self) -> DbResult<()> {
        self.configure_virtual_table(VtabConfig::Innocuous)
    }
}

impl Fts5VocabHost for ConnectionRuntime {
    fn declare_vocab(&mut self, schema: &[u8]) -> DbResult<()> {
        self.declare_virtual_table(schema)
    }

    fn fts5_table_from_cursor(
        &self,
        statement: StatementId,
        cursor_id: i64,
    ) -> Option<VirtualTableId> {
        self.vtabs.cursors.iter().find_map(|slot| {
            if slot.statement != statement {
                return None;
            }
            let cursor = (slot.cursor.as_deref()? as &dyn Any).downcast_ref::<Cursor>()?;
            (cursor.id == cursor_id).then_some(slot.table)
        })
    }

    fn flush_fts5_table(&mut self, table: VirtualTableId) -> DbResult<()> {
        with_vocab_source(self, table, |table, cursors| {
            table.flush(cursors.iter_mut().map(|cursor| &mut cursor.state))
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
        with_vocab_source(self, table, |table, _| {
            operation(
                &mut table.table.index,
                &mut table.table.config,
                table.encoding,
                table.host,
            )
        })
    }
}

fn with_vocab_source<T>(
    host: &mut ConnectionRuntime,
    id: VirtualTableId,
    run: impl FnOnce(&mut Fts5CallbackTable<'_>, &mut Vec<Fts5Cursor>) -> DbResult<T>,
) -> DbResult<T> {
    let instance = host.vtab_instance(id)?;
    let table = (instance.as_ref() as &dyn Any)
        .downcast_ref::<Table>()
        .ok_or_else(disconnected)?;
    table.0.callbacks(host, run)
}

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        id: VirtualTableId,
        create: bool,
        args: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let encoding = host.db.collations.encoding();
        let mut table = if create {
            Fts5FullTable::create(host, &self.0, args, encoding)?
        } else {
            Fts5FullTable::connect(host, &self.0, args, encoding)?
        };
        table.set_virtual_table_id(id);
        Ok(Arc::new(Table(Arc::new(SharedTable {
            registry: Arc::clone(&self.0),
            state: Mutex::new(Some(State {
                table: Some(table),
                cursors: Vec::new(),
            })),
        }))))
    }

    fn shadow_name(&self, suffix: &[u8]) -> bool {
        shadow_name(suffix)
    }
}

struct State {
    table: Option<Fts5FullTable>,
    cursors: Vec<Fts5Cursor>,
}

struct SharedTable {
    registry: Arc<Fts5RuntimeRegistry>,
    state: Mutex<Option<State>>,
}

impl SharedTable {
    fn with<T>(&self, run: impl FnOnce(&mut State) -> DbResult<T>) -> DbResult<T> {
        let mut state = self
            .state
            .lock()
            .expect("FTS5 table state")
            .take()
            .ok_or_else(|| {
                DbError::new(ResultCode::ERROR, "recursively defined fts5 content table")
            })?;
        let result = run(&mut state);
        *self.state.lock().expect("FTS5 table state") = Some(state);
        result
    }

    fn callbacks<T>(
        &self,
        host: &mut ConnectionRuntime,
        run: impl FnOnce(&mut Fts5CallbackTable<'_>, &mut Vec<Fts5Cursor>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.with(|state| {
            let table = state.table.as_mut().ok_or_else(disconnected)?;
            run(
                &mut table.callbacks(host, &self.registry),
                &mut state.cursors,
            )
        })
    }
}

fn disconnected() -> DbError {
    DbError::new(ResultCode::SCHEMA, "FTS5 table is disconnected")
}

struct Table(Arc<SharedTable>);

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(request.constraints.len())?;
        constraints.extend(request.constraints.iter().map(|term| Fts5Constraint {
            column: term.column,
            usable: term.usable,
            op: match term.op {
                2 => Fts5ConstraintOp::Eq,
                4 => Fts5ConstraintOp::Gt,
                8 => Fts5ConstraintOp::Le,
                16 => Fts5ConstraintOp::Lt,
                32 => Fts5ConstraintOp::Ge,
                64 => Fts5ConstraintOp::Match,
                65 => Fts5ConstraintOp::Like,
                66 => Fts5ConstraintOp::Glob,
                _ => Fts5ConstraintOp::Other,
            },
        }));
        let mut order = Vec::new();
        order.try_reserve_exact(request.order_by.len())?;
        order.extend(request.order_by.iter().map(|term| Fts5OrderBy {
            column: term.column,
            descending: term.descending,
        }));
        let plan = self.0.with(|state| {
            let table = state.table.as_ref().ok_or_else(disconnected)?;
            let plan = fts5_best_index(&table.table.config, &table.state, &constraints, &order)?;
            if plan.idx_num & FTS5_BI_ORDER_RANK != 0 {
                // This host does not lend a scoped cursor to nested sort SQL.
                // Leave rank ordering to the enclosing VM, using xColumn for the key.
                return fts5_best_index(&table.table.config, &table.state, &constraints, &[]);
            }
            Ok(plan)
        })?;
        let mut usage = Vec::new();
        usage.try_reserve_exact(plan.usage.len())?;
        for used in plan.usage {
            let argument = u32::try_from(used.argv_index)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "FTS5 index argument overflow"))?;
            usage.push(VtabConstraintUse {
                argument: NonZeroU32::new(argument),
                omit: used.omit,
                all_in: false,
            });
        }
        Ok(VtabPlan {
            usage,
            index_number: i32::from(plan.idx_num),
            index_string: Some(plan.idx_str.into_boxed_slice()),
            order_consumed: plan.order_by_consumed,
            estimated_cost: plan.estimated_cost,
            estimated_rows: plan.estimated_rows,
            unique: plan.unique,
            explain_index_hex: false,
        })
    }

    fn open(&self, host: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        let id = self.0.callbacks(host, |table, cursors| {
            cursors.try_reserve(1)?;
            let cursor = Fts5Cursor::open(table, cursors.iter_mut().map(|c| &mut c.state))?;
            let id = cursor.id();
            cursors.push(cursor);
            Ok(id)
        })?;
        Ok(Box::new(Cursor {
            table: Arc::clone(&self.0),
            id,
            eof: true,
        }))
    }

    fn lifecycle(&self, host: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        let transaction = match call {
            VtabCall::Disconnect => {
                return self.0.with(|state| {
                    state
                        .table
                        .take()
                        .ok_or_else(disconnected)?
                        .disconnect(host)
                })
            }
            VtabCall::Destroy => {
                return self
                    .0
                    .with(|state| Fts5FullTable::destroy(&mut state.table, host))
            }
            VtabCall::Begin => Fts5TransactionOp::Begin,
            VtabCall::Sync => Fts5TransactionOp::Sync,
            VtabCall::Commit => Fts5TransactionOp::Commit,
            VtabCall::Rollback => Fts5TransactionOp::Rollback,
            VtabCall::Savepoint(SavepointOp::Begin, index) => Fts5TransactionOp::Savepoint {
                index,
                error_scope_active: false,
            },
            VtabCall::Savepoint(SavepointOp::Release, index) => Fts5TransactionOp::Release(index),
            VtabCall::Savepoint(SavepointOp::Rollback, index) => {
                Fts5TransactionOp::RollbackTo(index)
            }
        };
        self.0.callbacks(host, |table, cursors| {
            table.transaction(transaction, cursors.iter_mut().map(|c| &mut c.state))
        })
    }

    fn update(
        &self,
        host: &mut ConnectionRuntime,
        args: &mut [Mem<'static>],
        conflict: ConflictAction,
    ) -> Result<i64, AbortError> {
        let values = callback_values(args)?;
        self.0.callbacks(host, |table, cursors| {
            fts5_update(
                table,
                &values,
                conflict,
                cursors.iter_mut().map(|c| &mut c.state),
            )
            .map(|rowid| rowid.unwrap_or_else(|| table.host.last_insert_rowid()))
        })
        .map_err(Into::into)
    }

    fn supports_rename(&self) -> bool {
        true
    }

    fn rename(&self, host: &mut ConnectionRuntime, name: &[u8]) -> DbResult<()> {
        self.0.callbacks(host, |table, _| table.rename(name))
    }

    fn supports_integrity(&self) -> bool {
        true
    }

    fn integrity(&self, host: &mut ConnectionRuntime, _: i32) -> DbResult<Option<Vec<u8>>> {
        self.0.callbacks(host, |table, _| {
            let schema = super::copy_bytes(&table.table.config.database)?;
            let name = super::copy_bytes(&table.table.config.table)?;
            table.integrity(&schema, &name, |code| {
                super::super::sqlite3_errstr(code).as_bytes()
            })
        })
    }
}

struct Cursor {
    table: Arc<SharedTable>,
    id: i64,
    eof: bool,
}

pub(super) fn callback_values<'a>(args: &'a [Mem<'static>]) -> DbResult<Vec<FunctionValue<'a>>> {
    let mut values = Vec::new();
    values.try_reserve_exact(args.len())?;
    values.extend(args.iter().map(Mem::callback_value));
    Ok(values)
}

impl Cursor {
    fn with<T>(
        &self,
        host: &mut ConnectionRuntime,
        run: impl FnOnce(&mut Fts5Cursor, &mut Fts5CallbackTable<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.table.callbacks(host, |table, cursors| {
            let cursor = cursors
                .iter_mut()
                .find(|c| c.id() == self.id)
                .ok_or_else(disconnected)?;
            run(cursor, table)
        })
    }
}

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        host: &mut ConnectionRuntime,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let index = u8::try_from(index)
            .map_err(|_| DbError::new(ResultCode::MISUSE, "invalid FTS5 index number"))?;
        let values = callback_values(args)?;
        self.eof = self.with(host, |cursor, table| {
            let query =
                Fts5Query::prepare(table, cursor.id(), index, plan.unwrap_or_default(), &values)?;
            cursor.filter(table, &query)?;
            Ok(cursor.eof())
        })?;
        Ok(())
    }

    fn next(&mut self, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.eof = self.with(host, |cursor, table| {
            cursor.next(table)?;
            Ok(cursor.eof())
        })?;
        Ok(())
    }

    fn eof(&self) -> bool {
        self.eof
    }

    fn column(
        &mut self,
        host: &mut ConnectionRuntime,
        column: i32,
        no_change: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        self.with(host, |cursor, table| {
            output.call_virtual_column(|sql| cursor.column(table, sql, column, no_change))
        })
    }

    fn rowid(&mut self, host: &mut ConnectionRuntime) -> DbResult<i64> {
        self.with(host, |cursor, _| cursor.rowid())
    }

    fn close(self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.table.callbacks(host, |table, cursors| {
            let index = cursors
                .iter()
                .position(|c| c.id() == self.id)
                .ok_or_else(disconnected)?;
            cursors.swap_remove(index).close(table)
        })
    }
}
