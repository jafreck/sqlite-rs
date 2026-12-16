use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{Constructor, VtabCall, VtabConfig, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::{Mem, ScalarInvocation};
use fts5::index::format::Fts5Index;
use fts5::table::callbacks::{
    shadow_name, Fts5CallbackTable, Fts5RuntimeRegistry, FTS5_MODULE_VERSION,
};
pub(super) use fts5::table::callbacks::Fts5AuxiliaryId as AuxiliaryId;
use fts5::table::cursor::{
    fts5_best_index, fts5_update, Fts5ConnectHost, Fts5Constraint, Fts5ConstraintOp, Fts5Cursor,
    Fts5FullTable, Fts5IndexPlan, Fts5OrderBy, Fts5Query, Fts5UpdateError, FTS5_BI_ORDER_RANK,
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
    table.0.callbacks(host, ErrorScope::Inactive, run)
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
            sort_plan: Mutex::new(None),
            slot: Mutex::new(Slot {
                state: Some(State {
                    table: Some(table),
                    cursors: Vec::new(),
                }),
                error_scope: ErrorScope::Inactive,
                savepoint_ends: Vec::new(),
            }),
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum ErrorScope {
    Inactive,
    Active,
}

struct Slot {
    state: Option<State>,
    error_scope: ErrorScope,
    savepoint_ends: Vec<Fts5TransactionOp>,
}

struct SharedTable {
    sort_plan: Mutex<Option<Fts5IndexPlan>>,
    registry: Arc<Fts5RuntimeRegistry>,
    slot: Mutex<Slot>,
}

impl SharedTable {
    fn with<T>(&self, run: impl FnOnce(&mut State) -> DbResult<T>) -> DbResult<T> {
        let mut slot = self.slot.lock().expect("FTS5 table state");
        run(slot.state.as_mut().ok_or_else(recursive_content)?)
    }

    fn callbacks<T>(
        &self,
        host: &mut ConnectionRuntime,
        error_scope: ErrorScope,
        run: impl FnOnce(&mut Fts5CallbackTable<'_>, &mut Vec<Fts5Cursor>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.callback_result(host, error_scope, run)
    }

    fn callback_result<T, E: From<DbError>>(
        &self,
        host: &mut ConnectionRuntime,
        error_scope: ErrorScope,
        run: impl FnOnce(&mut Fts5CallbackTable<'_>, &mut Vec<Fts5Cursor>) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut state = {
            let mut slot = self.slot.lock().expect("FTS5 table state");
            let state = slot.state.take().ok_or_else(recursive_content)?;
            slot.error_scope = error_scope;
            state
        };
        let mut result = match state.table.as_mut() {
            Some(table) => run(
                &mut table.callbacks(host, &self.registry),
                &mut state.cursors,
            ),
            None => Err(disconnected().into()),
        };
        let savepoint_ends = {
            let mut slot = self.slot.lock().expect("FTS5 table state");
            slot.error_scope = ErrorScope::Inactive;
            std::mem::take(&mut slot.savepoint_ends)
        };
        for op in savepoint_ends {
            let cleanup = state
                .table
                .as_mut()
                .ok_or_else(disconnected)
                .and_then(|table| {
                    table
                        .callbacks(host, &self.registry)
                        .transaction(op, state.cursors.iter_mut().map(|cursor| &mut cursor.state))
                });
            result = result.and_then(|value| cleanup.map(|()| value).map_err(E::from));
        }
        self.slot.lock().expect("FTS5 table state").state = Some(state);
        result
    }

    fn transaction(&self, host: &mut ConnectionRuntime, op: Fts5TransactionOp) -> DbResult<()> {
        let error_scope = if op == Fts5TransactionOp::Sync {
            ErrorScope::Active
        } else {
            ErrorScope::Inactive
        };
        self.callbacks(host, error_scope, |table, cursors| {
            table.transaction(op, cursors.iter_mut().map(|cursor| &mut cursor.state))
        })
    }

    fn savepoint(&self, host: &mut ConnectionRuntime, op: SavepointOp, index: i32) -> DbResult<()> {
        let mut slot = self.slot.lock().expect("FTS5 table state");
        let error_scope_active = slot.error_scope == ErrorScope::Active;
        let op = match op {
            SavepointOp::Begin if error_scope_active => return Ok(()),
            SavepointOp::Begin => Fts5TransactionOp::Savepoint {
                index,
                error_scope_active,
            },
            SavepointOp::Release => Fts5TransactionOp::Release(index),
            SavepointOp::Rollback => Fts5TransactionOp::RollbackTo(index),
        };
        if error_scope_active {
            // Only xSavepoint is skipped. Apply nested statement-journal
            // closes in order once the callback no longer borrows the table.
            slot.savepoint_ends.try_reserve(1)?;
            slot.savepoint_ends.push(op);
            return Ok(());
        }
        drop(slot);
        self.transaction(host, op)
    }

    fn disconnect(&self, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.with(|state| state.table.take().ok_or_else(disconnected))?
            .disconnect(host)
    }
}

fn recursive_content() -> DbError {
    DbError::new(ResultCode::ERROR, "recursively defined fts5 content table")
}

fn disconnected() -> DbError {
    DbError::new(ResultCode::SCHEMA, "FTS5 table is disconnected")
}

struct Table(Arc<SharedTable>);

fn vtab_plan(plan: &Fts5IndexPlan) -> DbResult<VtabPlan> {
    let mut usage = Vec::new();
    usage.try_reserve_exact(plan.usage.len())?;
    for used in &plan.usage {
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
        index_string: Some(super::copy_bytes(&plan.idx_str)?.into_boxed_slice()),
        order_consumed: plan.order_by_consumed,
        estimated_cost: plan.estimated_cost,
        estimated_rows: plan.estimated_rows,
        unique: plan.unique,
        explain_index_hex: false,
    })
}

impl RuntimeVtabTable for Table {
    fn function(
        &self,
        host: &mut ConnectionRuntime,
        name: &[u8],
        arity: i16,
    ) -> DbResult<Option<FuncDef>> {
        let Some(id) = self.0.registry.find_function(name) else {
            return Ok(None);
        };
        let overloads = &mut host.vtabs.fts5_overloads;
        let step = if let Some((_, step)) = overloads.iter().find(|(aux, _)| *aux == id) {
            Arc::clone(step)
        } else {
            overloads.try_reserve(1)?;
            let step: FunctionStep = Arc::new(|ctx, _| {
                ctx.set_error(DbError::new(ResultCode::INTERNAL, "FTS5 auxiliary requires a live cursor"));
            });
            overloads.push((id, Arc::clone(&step)));
            step
        };
        Ok(Some(FuncDef {
            name: Arc::from(name),
            arity,
            encoding: Encoding::Utf8,
            flags: SQLITE_FUNC_INTERNAL | Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Scalar(step),
            destructor: None,
        }))
    }

    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        if request.constraints.is_empty() && request.order_by.is_empty() {
            if let Some(plan) = &*self.0.sort_plan.lock().expect("FTS5 sort plan") {
                return vtab_plan(plan);
            }
        }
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
        self.0.with(|state| {
            let table = state.table.as_ref().ok_or_else(disconnected)?;
            vtab_plan(&fts5_best_index(&table.table.config, &table.state, &constraints, &order)?)
        })
    }

    fn open(&self, host: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        let id = self.0.callbacks(host, ErrorScope::Inactive, |table, cursors| {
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
            VtabCall::Disconnect => return self.0.disconnect(host),
            VtabCall::Destroy => {
                let ddl = self.0.with(|state| {
                    state
                        .table
                        .as_ref()
                        .ok_or_else(disconnected)?
                        .prepare_destroy()
                })?;
                ddl.execute(host)?;
                return self.0.disconnect(host);
            }
            VtabCall::Begin => Fts5TransactionOp::Begin,
            VtabCall::Sync => Fts5TransactionOp::Sync,
            VtabCall::Commit => Fts5TransactionOp::Commit,
            VtabCall::Rollback => Fts5TransactionOp::Rollback,
            VtabCall::Savepoint(op, index) => return self.0.savepoint(host, op, index),
        };
        self.0.transaction(host, transaction)
    }

    fn update(
        &self,
        host: &mut ConnectionRuntime,
        args: &mut [Mem<'static>],
        conflict: ConflictAction,
    ) -> Result<i64, AbortError> {
        let values = callback_values(args)?;
        self.0
            .callback_result(host, ErrorScope::Active, |table, cursors| {
                fts5_update(
                    table,
                    &values,
                    conflict,
                    cursors.iter_mut().map(|c| &mut c.state),
                )
                .map(|rowid| rowid.unwrap_or_else(|| table.host.last_insert_rowid()))
                .map_err(|error| match error {
                    Fts5UpdateError::Code(code) => AbortError::Code(code),
                    Fts5UpdateError::Diagnostic(error) => AbortError::Diagnostic(error),
                })
            })
    }

    fn supports_rename(&self) -> bool {
        true
    }

    fn rename(&self, host: &mut ConnectionRuntime, name: &[u8]) -> DbResult<()> {
        let ddl = self.0.callbacks(host, ErrorScope::Inactive, |table, _| {
            table.prepare_rename(name)
        })?;
        ddl.execute(host)
    }

    fn supports_integrity(&self) -> bool {
        true
    }

    fn integrity(&self, host: &mut ConnectionRuntime, _: i32) -> DbResult<Option<Vec<u8>>> {
        self.0.callbacks(host, ErrorScope::Active, |table, _| {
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

pub(super) fn invoke_scalar(
    host: &mut ConnectionRuntime,
    statement: StatementId,
    function: &FuncDef,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<Value>> {
    let FunctionImplementation::Scalar(step) = &function.implementation else {
        return Ok(None);
    };
    let Some((auxiliary, _)) = host.vtabs.fts5_overloads.iter().find(|(_, candidate)| {
        Arc::ptr_eq(candidate, step)
    }) else {
        return Ok(None);
    };
    let auxiliary = *auxiliary;
    let id = args.first().map_or(0, |value| value.int_value());
    let slot = host.vtabs.cursors.iter().find_map(|slot| {
        if slot.statement != statement {
            return None;
        }
        let cursor = (slot.cursor.as_deref()? as &dyn Any).downcast_ref::<Cursor>()?;
        (cursor.id == id).then_some(slot.id)
    }).ok_or_else(|| DbError::new(ResultCode::ERROR, format!("no such cursor: {id}")))?;
    let mut output =
        Mem::with_connection_encoding(host.value_settings(), host.db.collations.encoding())
            .with_memory(host.db.memory.memory());
    host.with_vtab_cursor(slot, |cursor, host| {
        let cursor = (cursor as &mut dyn Any).downcast_mut::<Cursor>().ok_or_else(disconnected)?;
        output.call_scoped_callback(
            |context, _| cursor.with(host, ErrorScope::Inactive, |cursor, table| {
                cursor.invoke_auxiliary(table, auxiliary, context, args)
            }),
            args,
            None,
            ScalarInvocation::default(),
            None,
            None,
        )
    })?;
    output.into_value().map(Some)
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
        error_scope: ErrorScope,
        run: impl FnOnce(&mut Fts5Cursor, &mut Fts5CallbackTable<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.table.callbacks(host, error_scope, |table, cursors| {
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
        self.eof = self.with(host, ErrorScope::Active, |cursor, table| {
            let query =
                Fts5Query::prepare(table, cursor.id(), index, plan.unwrap_or_default(), &values)?;
            let sorting = index & FTS5_BI_ORDER_RANK != 0;
            if sorting {
                // The nested rank statement plans a full scan while filter owns the table.
                let plan = fts5_best_index(&table.table.config, table.state, &[], &[])?;
                *self.table.sort_plan.lock().expect("FTS5 sort plan") = Some(plan);
            }
            let result = cursor.filter(table, &query);
            if sorting {
                self.table.sort_plan.lock().expect("FTS5 sort plan").take();
            }
            result?;
            Ok(cursor.eof())
        })?;
        Ok(())
    }

    fn next(&mut self, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.eof = self.with(host, ErrorScope::Inactive, |cursor, table| {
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
        self.with(host, ErrorScope::Active, |cursor, table| {
            output.call_virtual_column(|sql| cursor.column(table, sql, column, no_change))
        })
    }

    fn rowid(&mut self, host: &mut ConnectionRuntime) -> DbResult<i64> {
        self.with(host, ErrorScope::Inactive, |cursor, _| cursor.rowid())
    }

    fn close(self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.table.callbacks(host, ErrorScope::Inactive, |table, cursors| {
            let index = cursors
                .iter()
                .position(|c| c.id() == self.id)
                .ok_or_else(disconnected)?;
            cursors.swap_remove(index).close(table)
        })
    }
}
