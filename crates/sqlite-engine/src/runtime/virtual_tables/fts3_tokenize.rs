use super::{fts3, ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{Constructor, VtabCall, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::{Mem, ScalarInvocation};
use fts3_fts4::fts3_tokenize_vtab::{
    Fts3TokenizeModule, Fts3tokCursor, Fts3tokTable, TokenizeConnectError, TokenizeConstraint,
};
use std::num::NonZeroU32;
use std::sync::Arc;

pub(super) fn registration(module: Fts3TokenizeModule) -> VtabRegistration<dyn RuntimeVtabModule> {
    VtabRegistration {
        callbacks: Arc::new(Module(module)),
        methods: VtabMethods {
            version: Fts3TokenizeModule::VERSION,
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

struct Module(Fts3TokenizeModule);

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        _: VirtualTableId,
        _: bool,
        argv: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let [_, _, _, args @ ..] = argv else {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "incomplete fts3tokenize table definition",
            ));
        };
        let table = self
            .0
            .connect(|sql| host.declare_virtual_table(sql), args)
            .map_err(|e| match e {
                TokenizeConnectError::Status(code) => DbError::new(code, ""),
                TokenizeConnectError::Diagnostic(error) => error,
            })?;
        Ok(Arc::new(Table(table)))
    }
}

struct Table(Fts3tokTable);

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(request.constraints.len())?;
        constraints.extend(request.constraints.iter().map(|term| TokenizeConstraint {
            column: term.column,
            op: term.op,
            usable: term.usable,
        }));
        let plan = Fts3TokenizeModule::best_index(&constraints);
        let mut usage = Vec::new();
        usage.try_reserve_exact(constraints.len())?;
        usage.resize(constraints.len(), VtabConstraintUse::default());
        if let Some(index) = plan.input_constraint {
            usage[index].argument = NonZeroU32::new(1);
            usage[index].omit = true;
        }
        Ok(VtabPlan {
            usage,
            index_number: plan.idx_num,
            index_string: None,
            order_consumed: false,
            estimated_cost: plan.estimated_cost.unwrap_or(5e98),
            estimated_rows: 25,
            unique: false,
            explain_index_hex: false,
        })
    }

    fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        Ok(Box::new(Cursor(self.0.open())))
    }

    fn lifecycle(&self, _: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        match call {
            VtabCall::Disconnect | VtabCall::Destroy => Ok(()),
            _ => Err(DbError::new(
                ResultCode::INTERNAL,
                "unexpected fts3tokenize lifecycle event",
            )),
        }
    }
}

struct Cursor(Fts3tokCursor);

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        _: &mut ConnectionRuntime,
        index: i32,
        _: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        self.0.filter(index, &fts3::callback_values(args)?)
    }

    fn next(&mut self, _: &mut ConnectionRuntime) -> DbResult<()> {
        self.0.advance()
    }

    fn eof(&self) -> bool {
        self.0.eof()
    }

    fn column(
        &mut self,
        _: &mut ConnectionRuntime,
        column: i32,
        _: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        let column = usize::try_from(column)
            .map_err(|_| DbError::new(ResultCode::RANGE, "invalid fts3tokenize column"))?;
        let value = self.0.column(column)?;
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
        Ok(self.0.rowid())
    }

    fn close(self: Box<Self>, _: &mut ConnectionRuntime) -> DbResult<()> {
        self.0.close();
        Ok(())
    }
}
