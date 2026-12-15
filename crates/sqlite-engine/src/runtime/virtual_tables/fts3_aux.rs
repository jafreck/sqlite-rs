use super::{fts3, ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{Constructor, VtabCall, VtabMethods, VtabRegistration};
use compiler::whereint::VtabPlanAttempt;
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::{Mem, ScalarInvocation};
use fts3_fts4::fts3::part_01::fts3_seg_reader_cursor;
use fts3_fts4::fts3_aux::{
    fts3aux_best_index, Fts3AuxHost, Fts3auxConstraint, Fts3auxCursor, Fts3auxTable,
};
use fts3_fts4::fts3int::Fts3SharedRegistry;
use std::num::NonZeroU32;
use std::sync::{Arc, Mutex};

pub(super) fn registration(
    registry: Fts3SharedRegistry,
) -> VtabRegistration<dyn RuntimeVtabModule> {
    VtabRegistration {
        callbacks: Arc::new(Module(registry)),
        methods: VtabMethods {
            version: 0,
            constructor: Constructor::Shared,
            update: false,
            destroy: true,
            begin: false,
            sync: false,
            commit: false,
            rollback: false,
            savepoint: false,
            release: false,
            rollback_to: false,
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
        _: bool,
        argv: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let [_, database, _, args @ ..] = argv else {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "incomplete fts4aux table definition",
            ));
        };
        let table =
            Fts3auxTable::connect(host.db.id, id, Arc::clone(&self.0), database, args, |sql| {
                host.declare_virtual_table(sql)
            })?;
        Ok(Arc::new(Table(Arc::new(TableState(Mutex::new(Some(
            table,
        )))))))
    }
}

fn state_error() -> DbError {
    DbError::new(ResultCode::INTERNAL, "fts4aux state lock poisoned")
}

fn active() -> DbError {
    DbError::new(
        ResultCode::LOCKED,
        "fts4aux table is active or disconnected",
    )
}

struct TableState(Mutex<Option<Fts3auxTable>>);

impl TableState {
    fn with<T>(&self, run: impl FnOnce(&mut Fts3auxTable) -> DbResult<T>) -> DbResult<T> {
        let mut table = self
            .0
            .lock()
            .map_err(|_| state_error())?
            .take()
            .ok_or_else(active)?;
        let result = run(&mut table);
        *self.0.lock().map_err(|_| state_error())? = Some(table);
        result
    }
}

struct Table(Arc<TableState>);

fn plan<'a>(
    request: &VtabPlanRequest<'_>,
    mut collation: impl FnMut(usize) -> DbResult<&'a [u8]>,
) -> DbResult<VtabPlan> {
    let mut constraints = Vec::new();
    constraints.try_reserve_exact(request.constraints.len())?;
    for (ordinal, term) in request.constraints.iter().enumerate() {
        constraints.push(Fts3auxConstraint {
            column: term.column,
            op: term.op,
            usable: term.usable,
            collation: if term.usable {
                collation(ordinal)?
            } else {
                b""
            },
        });
    }
    let order = match request.order_by {
        [term] => Some((term.column, term.descending)),
        _ => None,
    };
    let plan = fts3aux_best_index(&constraints, order.as_slice());
    let mut usage = Vec::new();
    usage.try_reserve_exact(constraints.len())?;
    usage.resize(constraints.len(), VtabConstraintUse::default());
    for (i, used) in plan.arguments.into_iter().flatten().enumerate() {
        usage[used].argument = NonZeroU32::new(i as u32 + 1);
    }
    Ok(VtabPlan {
        usage,
        index_number: plan.index,
        index_string: None,
        order_consumed: plan.order_consumed,
        estimated_cost: f64::from(plan.estimated_cost),
        estimated_rows: 25,
        unique: false,
        explain_index_hex: false,
    })
}

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        // Without a scoped collation lookup the terms must be rechecked by SQL.
        plan(request, |_| Ok(b""))
    }

    fn best_index_scoped(
        &self,
        host: &mut ConnectionRuntime,
        attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<VtabPlan> {
        plan(attempt.request(), |i| {
            attempt.collation(i, host)?.ok_or_else(|| {
                DbError::new(ResultCode::INTERNAL, "missing fts4aux constraint collation")
            })
        })
    }

    fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        Ok(Box::new(Cursor {
            table: Arc::clone(&self.0),
            cursor: self.0.with(|table| Ok(table.open()))?,
        }))
    }

    fn lifecycle(&self, host: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        match call {
            VtabCall::Disconnect | VtabCall::Destroy => {
                let table = self
                    .0
                     .0
                    .lock()
                    .map_err(|_| state_error())?
                    .take()
                    .ok_or_else(active)?;
                table.disconnect(host);
                Ok(())
            }
            _ => Err(DbError::new(
                ResultCode::INTERNAL,
                "unexpected fts4aux lifecycle event",
            )),
        }
    }
}

struct Cursor {
    table: Arc<TableState>,
    cursor: Fts3auxCursor,
}

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        host: &mut ConnectionRuntime,
        index: i32,
        _: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let values = fts3::callback_values(args)?;
        self.table.with(|table| {
            self.cursor
                .filter(host, table, fts3_seg_reader_cursor, index, &values)
        })
    }

    fn next(&mut self, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.table.with(|table| self.cursor.next(host, table))
    }

    fn eof(&self) -> bool {
        self.cursor.eof()
    }

    fn column(
        &mut self,
        _: &mut ConnectionRuntime,
        column: i32,
        _: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        let value = self.cursor.column(column)?;
        output.call_scoped_callback(
            |ctx, _| {
                ctx.set_result(value);
                Ok(())
            },
            &[],
            None,
            ScalarInvocation::default(),
            None,
            None,
        )
    }

    fn rowid(&mut self, _: &mut ConnectionRuntime) -> DbResult<i64> {
        Ok(self.cursor.rowid())
    }

    fn close(self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        let Self { table, cursor } = *self;
        table.with(|table| {
            cursor.close(host, table);
            Ok(())
        })
    }
}

impl Fts3AuxHost for ConnectionRuntime {
    fn fts3_index_descending(
        &self,
        id: VirtualTableId,
        database: &[u8],
        name: &[u8],
    ) -> DbResult<Option<bool>> {
        let Some(table) = self
            .vtabs
            .instances
            .iter()
            .find_map(|instance| (instance.id == id).then_some(instance.table.as_ref()))
        else {
            return Ok(None);
        };
        match (table as &dyn std::any::Any).downcast_ref::<fts3::Table>() {
            Some(table) => table.index_descending(database, name),
            None => Ok(None),
        }
    }
}
