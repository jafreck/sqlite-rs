use super::{
    fts5::callback_values, ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule,
    RuntimeVtabTable,
};
use crate::vtab::{Constructor, VtabCall, VtabMethods, VtabRegistration};
use compiler::whereint::VtabPlanAttempt;
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::Mem;
use fts5::vocab::{
    Fts5VocabConstraint, Fts5VocabConstraintOp, Fts5VocabCursor, Fts5VocabModule, Fts5VocabTable,
};
use std::num::NonZeroU32;
use std::sync::Arc;

pub(super) const NAME: &[u8] = Fts5VocabModule::NAME;

pub(super) fn registration() -> VtabRegistration<dyn RuntimeVtabModule> {
    VtabRegistration {
        callbacks: Arc::new(Module),
        methods: VtabMethods {
            version: Fts5VocabModule::VERSION,
            constructor: Constructor::Separate,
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

struct Module;

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        _: VirtualTableId,
        create: bool,
        args: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let table = if create {
            Fts5VocabModule::create(host, args)?
        } else {
            Fts5VocabModule::connect(host, args)?
        };
        Ok(Arc::new(Table(table)))
    }
}

struct Table(Fts5VocabTable);

impl Table {
    fn plan<'a>(
        &self,
        request: &VtabPlanRequest<'_>,
        mut collation: impl FnMut(usize) -> DbResult<&'a [u8]>,
    ) -> DbResult<VtabPlan> {
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(request.constraints.len())?;
        for (i, term) in request.constraints.iter().enumerate() {
            let op = match term.op {
                2 => Fts5VocabConstraintOp::Eq,
                4 => Fts5VocabConstraintOp::Gt,
                8 => Fts5VocabConstraintOp::Le,
                16 => Fts5VocabConstraintOp::Lt,
                32 => Fts5VocabConstraintOp::Ge,
                _ => Fts5VocabConstraintOp::Other,
            };
            constraints.push(Fts5VocabConstraint {
                column: term.column,
                op,
                usable: term.usable,
                collation: if term.usable && term.column == 0 {
                    collation(i)?
                } else {
                    b""
                },
            });
        }
        let order = match request.order_by {
            [term] => Some((term.column, term.descending)),
            _ => None,
        };
        let plan = self
            .0
            .best_index(&constraints, order.as_slice(), request.columns_used);
        let mut usage = Vec::new();
        usage.try_reserve_exact(constraints.len())?;
        usage.resize(constraints.len(), VtabConstraintUse::default());
        for (i, constraint) in plan.arguments.into_iter().flatten().enumerate() {
            usage[constraint].argument = NonZeroU32::new(i as u32 + 1);
        }
        Ok(VtabPlan {
            usage,
            index_number: i32::from(plan.index),
            index_string: None,
            order_consumed: plan.order_consumed,
            estimated_cost: f64::from(plan.estimated_cost),
            estimated_rows: 25,
            unique: false,
            explain_index_hex: false,
        })
    }
}

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        self.plan(request, |_| Ok(b""))
    }

    fn best_index_scoped(
        &self,
        host: &mut ConnectionRuntime,
        attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<VtabPlan> {
        self.plan(attempt.request(), |i| {
            attempt.collation(i, host)?.ok_or_else(|| {
                DbError::new(
                    ResultCode::INTERNAL,
                    "missing fts5vocab constraint collation",
                )
            })
        })
    }

    fn open(&self, host: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        Ok(Box::new(Cursor(self.0.open(host)?)))
    }

    fn lifecycle(&self, _: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        match call {
            VtabCall::Disconnect | VtabCall::Destroy => Ok(()),
            _ => Err(DbError::new(
                ResultCode::INTERNAL,
                "unexpected fts5vocab lifecycle event",
            )),
        }
    }
}

struct Cursor(Fts5VocabCursor);

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        host: &mut ConnectionRuntime,
        index: i32,
        _: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let index = u16::try_from(index)
            .map_err(|_| DbError::new(ResultCode::MISUSE, "invalid fts5vocab index number"))?;
        self.0.filter(host, index, &callback_values(args)?)
    }

    fn next(&mut self, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.0.next(host)
    }

    fn eof(&self) -> bool {
        self.0.eof()
    }

    fn column(
        &mut self,
        host: &mut ConnectionRuntime,
        column: i32,
        _: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        let column = usize::try_from(column)
            .map_err(|_| DbError::new(ResultCode::MISUSE, "invalid fts5vocab column"))?;
        output.set_value(self.0.column(host, column)?);
        Ok(())
    }

    fn rowid(&mut self, _: &mut ConnectionRuntime) -> DbResult<i64> {
        Ok(self.0.rowid())
    }

    fn close(self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.0.close(host)
    }
}
