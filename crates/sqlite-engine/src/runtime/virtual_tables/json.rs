use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{self, Constructor, VtabCall, VtabConfig, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::{DbError, DbResult, ResultCode, VirtualTableId, SQLITE_BIG_DBL};
use core::vdbemem::Mem;
use functions::json::part_01::NativeJsonCodec;
use functions::json::part_02::{
    sqlite3_json_vtab_register, JsonEachConnection, JsonEachConstraint, JsonEachCursor,
    JsonEachModule, JsonEachOrder, JsonEachRegistry,
};
use std::num::NonZeroU32;
use std::sync::Arc;

const SQLITE_INDEX_CONSTRAINT_EQ: u8 = 2;

pub(super) fn register(host: &mut ConnectionRuntime) -> DbResult<()> {
    let codec = Arc::new(NativeJsonCodec);
    for name in [
        b"json_each".as_slice(),
        b"json_tree",
        b"jsonb_each",
        b"jsonb_tree",
    ] {
        sqlite3_json_vtab_register(host, codec.clone(), name)?;
    }
    Ok(())
}

impl JsonEachRegistry for ConnectionRuntime {
    fn register_json_module(
        &mut self,
        name: &'static [u8],
        module: JsonEachModule,
    ) -> DbResult<()> {
        vtab::sqlite3_vtab_create_module(
            self,
            name,
            Some(VtabRegistration {
                callbacks: Arc::new(Module(module)),
                methods: VtabMethods {
                    version: JsonEachModule::VERSION,
                    constructor: Constructor::ConnectOnly,
                    update: false,
                    destroy: false,
                    begin: false,
                    sync: false,
                    commit: false,
                    rollback: false,
                    savepoint: false,
                    release: false,
                    rollback_to: false,
                },
                destructor: None,
            }),
        )?;
        Ok(())
    }
}

struct Module(JsonEachModule);

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        _: VirtualTableId,
        _: bool,
        _: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        host.declare_virtual_table(JsonEachModule::SCHEMA)?;
        host.configure_virtual_table(VtabConfig::Innocuous)?;
        Ok(Arc::new(Table(self.0.connect())))
    }
}

struct Table(JsonEachConnection);

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(request.constraints.len())?;
        constraints.extend(request.constraints.iter().map(|term| JsonEachConstraint {
            column: usize::try_from(term.column).unwrap_or(usize::MAX),
            usable: term.usable,
            equality: term.op == SQLITE_INDEX_CONSTRAINT_EQ,
        }));
        let order = request.order_by.first().map(|term| JsonEachOrder {
            column: term.column,
            descending: term.descending,
        });
        let plan = self.0.best_index(&constraints, order.as_slice())?;
        let mut usage = Vec::new();
        usage.try_reserve_exact(constraints.len())?;
        usage.resize(constraints.len(), VtabConstraintUse::default());
        for (used, slot) in plan.arguments.into_iter().zip([1, 2]) {
            if let Some(i) = used {
                usage[i].argument = NonZeroU32::new(slot);
                usage[i].omit = true;
            }
        }
        Ok(VtabPlan {
            usage,
            index_number: i32::from(plan.index_number),
            index_string: None,
            order_consumed: plan.order_by_consumed,
            estimated_cost: plan.estimated_cost.unwrap_or(SQLITE_BIG_DBL / 2.0),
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
            VtabCall::Disconnect => Ok(()),
            _ => Err(DbError::new(
                ResultCode::INTERNAL,
                "unexpected JSON virtual table lifecycle event",
            )),
        }
    }
}

struct Cursor(JsonEachCursor);

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        _: &mut ConnectionRuntime,
        index: i32,
        _: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let invalid = || DbError::new(ResultCode::MISUSE, "invalid JSON table scan arguments");
        let index = u8::try_from(index).map_err(|_| invalid())?;
        match args {
            [] => self.0.filter(index, &[]),
            [json] => self.0.filter(index, &[json.callback_value()]),
            [json, root] => self
                .0
                .filter(index, &[json.callback_value(), root.callback_value()]),
            _ => Err(invalid()),
        }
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
            .map_err(|_| DbError::new(ResultCode::RANGE, "invalid JSON virtual table column"))?;
        output.call_virtual_column(|context| self.0.column(context, column))
    }

    fn rowid(&mut self, _: &mut ConnectionRuntime) -> DbResult<i64> {
        Ok(self.0.rowid())
    }

    fn close(self: Box<Self>, _: &mut ConnectionRuntime) -> DbResult<()> {
        Ok(())
    }
}
