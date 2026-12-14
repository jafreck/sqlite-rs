use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{self, Constructor, VtabCall, VtabMethods, VtabRegistration};
use compiler::pragma::descriptors::{pragma_locate, PragmaFlags};
use compiler::pragma::vtab::{
    pragma_vtab_register, PragmaVtab, PragmaVtabCursor, PragmaVtabModule, PragmaVtabSpec,
};
use compiler::{VtabPlan, VtabPlanRequest};
use core::sqliteint::{DbError, DbResult, ModuleId, ResultCode, VirtualTableId};
use core::vdbemem::{Mem, ScalarInvocation};
use std::sync::Arc;

pub(in super::super) fn register(
    host: &mut ConnectionRuntime,
    name: &[u8],
) -> DbResult<Option<ModuleId>> {
    pragma_vtab_register(
        name,
        |suffix| {
            let descriptor = pragma_locate(suffix)?;
            let flags = descriptor.flags;
            Some(PragmaVtabSpec {
                name: descriptor.name,
                result_columns: descriptor.columns,
                result0: flags.contains(PragmaFlags::RESULT0),
                result1: flags.contains(PragmaFlags::RESULT1),
                has_schema: flags.contains(PragmaFlags::SCHEMA_OPT)
                    || flags.contains(PragmaFlags::SCHEMA_REQ),
            })
        },
        |name, module| {
            vtab::sqlite3_vtab_create_module(
                host,
                name,
                Some(VtabRegistration {
                    callbacks: Arc::new(Module(module)),
                    methods: VtabMethods {
                        version: PragmaVtabModule::VERSION,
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
            )
        },
    )
}

struct Module(PragmaVtabModule);

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        _: VirtualTableId,
        _: bool,
        _: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let table = self.0.connect(|sql| host.declare_virtual_table(sql))?;
        Ok(Arc::new(Table(table)))
    }
}

struct Table(PragmaVtab);

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        self.0.best_index(*request)
    }

    fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        Ok(Box::new(Cursor(self.0.open())))
    }

    fn lifecycle(&self, _: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        match call {
            VtabCall::Disconnect => Ok(()),
            _ => Err(DbError::new(
                ResultCode::INTERNAL,
                "unexpected PRAGMA virtual table lifecycle event",
            )),
        }
    }
}

struct Cursor(PragmaVtabCursor);

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        host: &mut ConnectionRuntime,
        _: i32,
        _: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let limit = host.db.limits[crate::prepare::LIMIT_SQL_LENGTH] as u32;
        self.0.filter(host, limit, args)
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
            .map_err(|_| DbError::new(ResultCode::RANGE, "invalid PRAGMA virtual table column"))?;
        output.call_scoped_callback(
            |context, _| self.0.column(host, column, context),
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

    fn close(self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.0.close(host);
        Ok(())
    }
}
