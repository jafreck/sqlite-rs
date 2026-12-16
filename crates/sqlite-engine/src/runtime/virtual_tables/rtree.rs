use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{Constructor, VtabCall, VtabConfig, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::Mem;
use rtree::{FilterArg, IndexConstraint, IndexOperator, Rtree, RtreeCursor, RtreeModule, ScanStep};
use std::num::NonZeroU32;
use std::sync::{Arc, Mutex};
use vm::exec::exit::AbortError;

pub(super) fn registration(
    module: RtreeModule<ConnectionRuntime>,
) -> VtabRegistration<dyn RuntimeVtabModule> {
    VtabRegistration {
        callbacks: Arc::new(Module(module)),
        methods: VtabMethods {
            version: RtreeModule::<ConnectionRuntime>::VERSION,
            constructor: Constructor::Separate,
            update: true,
            destroy: true,
            begin: true,
            sync: true,
            commit: true,
            rollback: true,
            savepoint: true,
            release: false,
            rollback_to: false,
        },
        destructor: None,
    }
}

struct Module(RtreeModule<ConnectionRuntime>);

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        host: &mut ConnectionRuntime,
        _: VirtualTableId,
        create: bool,
        args: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let [_, schema, name, columns @ ..] = args else {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "incomplete R-tree table definition",
            ));
        };
        host.configure_virtual_table(VtabConfig::ConstraintSupport(1))?;
        host.configure_virtual_table(VtabConfig::Innocuous)?;
        let tree = if create {
            self.0.create(host, schema, name, columns)?
        } else {
            self.0.connect(host, schema, name, columns)?
        };
        Ok(Arc::new(Table {
            tree: Arc::new(Tree(Mutex::new(Some(tree)))),
            integrity: self.0.integrity,
        }))
    }

    fn shadow_name(&self, suffix: &[u8]) -> bool {
        rtree::rtree_shadow_name(suffix)
    }
}

type NativeTree = Rtree<ConnectionRuntime>;

struct Tree(Mutex<Option<NativeTree>>);

impl Tree {
    fn with<T>(&self, run: impl FnOnce(&mut NativeTree) -> DbResult<T>) -> DbResult<T> {
        let poisoned = || DbError::new(ResultCode::INTERNAL, "R-tree state lock poisoned");
        let mut tree = self
            .0
            .lock()
            .map_err(|_| poisoned())?
            .take()
            .ok_or_else(|| {
                DbError::new(ResultCode::LOCKED, "R-tree operation is already active")
            })?;
        let result = run(&mut tree);
        *self.0.lock().map_err(|_| poisoned())? = Some(tree);
        result
    }

    fn execute_shadow_ddl(
        &self,
        host: &mut ConnectionRuntime,
        prepare: impl FnOnce(&mut NativeTree, &mut ConnectionRuntime) -> DbResult<Vec<u8>>,
    ) -> DbResult<()> {
        let sql = self.with(|tree| prepare(tree, host))?;
        // Shadow DDL can reenter this tree through xSavepoint.
        rtree::SqlHost::execute_batch(host, &sql)
    }
}

struct Table {
    tree: Arc<Tree>,
    integrity: rtree::IntegrityCallback<ConnectionRuntime>,
}

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(request.constraints.len())?;
        constraints.extend(
            request
                .constraints
                .iter()
                .map(|constraint| IndexConstraint {
                    column: constraint.column,
                    usable: constraint.usable,
                    op: match constraint.op {
                        2 => IndexOperator::Eq,
                        4 => IndexOperator::Gt,
                        8 => IndexOperator::Le,
                        16 => IndexOperator::Lt,
                        32 => IndexOperator::Ge,
                        64 => IndexOperator::Match,
                        _ => IndexOperator::Other,
                    },
                }),
        );
        let plan = self.tree.with(|tree| tree.best_index(&constraints))?;
        let mut usage = Vec::new();
        usage.try_reserve_exact(plan.usage.len())?;
        for used in plan.usage {
            usage.push(VtabConstraintUse {
                argument: NonZeroU32::new(u32::try_from(used.argv_index).map_err(|_| {
                    DbError::new(ResultCode::TOOBIG, "R-tree index argument overflow")
                })?),
                omit: used.omit,
                all_in: false,
            });
        }
        Ok(VtabPlan {
            usage,
            index_number: plan.strategy,
            index_string: Some(plan.index_string.into_boxed_slice()),
            order_consumed: false,
            estimated_cost: plan.estimated_cost,
            estimated_rows: plan.estimated_rows,
            unique: plan.unique,
            explain_index_hex: false,
        })
    }

    fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        let cursor = self.tree.with(|tree| Ok(tree.open()))?;
        Ok(Box::new(Cursor {
            tree: Arc::clone(&self.tree),
            cursor,
        }))
    }

    fn lifecycle(&self, host: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        if call == VtabCall::Destroy {
            self.tree
                .execute_shadow_ddl(host, NativeTree::prepare_destroy)?;
        }
        self.tree.with(|tree| {
            match call {
                VtabCall::Disconnect | VtabCall::Destroy => tree.disconnect(host),
                VtabCall::Begin => tree.begin_transaction(),
                VtabCall::Sync | VtabCall::Commit => tree.end_transaction(host),
                VtabCall::Rollback => tree.rollback(host),
                VtabCall::Savepoint(SavepointOp::Begin, index) => tree.savepoint(host, index),
                _ => {
                    return Err(DbError::new(
                        ResultCode::INTERNAL,
                        "unexpected R-tree lifecycle event",
                    ))
                }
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
        let mut values = Vec::new();
        values.try_reserve_exact(args.len()).map_err(DbError::from)?;
        values.extend(args.iter().map(Mem::callback_value));
        self.tree
            .with(|tree| tree.update(host, &values, conflict))
            .map(|rowid| rowid.unwrap_or(host.db.last_rowid))
            .map_err(Into::into)
    }

    fn supports_rename(&self) -> bool {
        true
    }

    fn rename(&self, host: &mut ConnectionRuntime, name: &[u8]) -> DbResult<()> {
        // SQLite reconnects the virtual table after a schema rename.
        self.tree
            .execute_shadow_ddl(host, |tree, host| tree.prepare_rename(host, name))
    }

    fn supports_integrity(&self) -> bool {
        true
    }

    fn integrity(&self, host: &mut ConnectionRuntime, _: i32) -> DbResult<Option<Vec<u8>>> {
        let (schema, name) = self.tree.with(|tree| {
            Ok((
                super::copy_bytes(tree.schema())?,
                super::copy_bytes(tree.name())?,
            ))
        })?;
        // rtree_check_table queries this virtual table directly, so release the
        // tree lock before invoking the integrity callback.
        (self.integrity)(host, &schema, &name)
    }
}

struct Cursor {
    tree: Arc<Tree>,
    cursor: RtreeCursor<ConnectionRuntime>,
}

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        host: &mut ConnectionRuntime,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        enum Arg {
            Match(rtree::RtreeMatchArg),
            Sql(Value),
        }
        let mut owned = Vec::new();
        owned.try_reserve_exact(args.len())?;
        for arg in args {
            let value = arg.callback_value();
            let arg = match value.with_pointer(rtree::RTREE_MATCH_ARG_TAG, Clone::clone) {
                Some(arg) => Arg::Match(arg),
                None => Arg::Sql(value.copy_cell()?.into_value()?),
            };
            owned.push(arg);
        }
        let mut values = Vec::new();
        values.try_reserve_exact(owned.len())?;
        values.extend(owned.iter().map(|arg| match arg {
            Arg::Match(arg) => FilterArg::Match(arg),
            Arg::Sql(arg) => FilterArg::Sql(arg),
        }));
        self.cursor.cleanup().invoke();
        let mut step = self.tree.with(|tree| {
            tree.filter(
                host,
                &mut self.cursor,
                index,
                plan.unwrap_or_default(),
                &values,
            )
        })?;
        while let ScanStep::Callback(callback) = step {
            callback.invoke();
            step = self.tree.with(|tree| tree.resume(host, &mut self.cursor))?;
        }
        Ok(())
    }
    fn next(&mut self, host: &mut ConnectionRuntime) -> DbResult<()> {
        let mut step = self.tree.with(|tree| tree.next(host, &mut self.cursor))?;
        while let ScanStep::Callback(callback) = step {
            callback.invoke();
            step = self.tree.with(|tree| tree.resume(host, &mut self.cursor))?;
        }
        Ok(())
    }
    fn eof(&self) -> bool {
        self.cursor.eof()
    }
    fn column(
        &mut self,
        host: &mut ConnectionRuntime,
        n: i32,
        no_change: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        let n = usize::try_from(n)
            .map_err(|_| DbError::new(ResultCode::RANGE, "invalid R-tree column"))?;
        let value = self
            .tree
            .with(|tree| tree.column(host, &mut self.cursor, n, no_change))?;
        if !matches!(value, Value::NoChange) {
            output.set_value(value);
        }
        Ok(())
    }
    fn rowid(&mut self, host: &mut ConnectionRuntime) -> DbResult<i64> {
        self.tree.with(|tree| tree.rowid(host, &mut self.cursor))
    }
    fn close(mut self: Box<Self>, host: &mut ConnectionRuntime) -> DbResult<()> {
        self.cursor.cleanup().invoke();
        self.tree.with(|tree| tree.close(host, &mut self.cursor))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::main::part_01::{sqlite3_trace, sqlite3_trace_v2, TRACE_PROFILE, TRACE_STMT};

    const SCAN: &[u8] = b"SELECT id FROM r WHERE lo=0 AND hi=1";

    fn rtree_with_row() -> ConnectionRuntime {
        let mut db = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        db.exec(
            Some(b"CREATE VIRTUAL TABLE r USING rtree(id,lo,hi); INSERT INTO r VALUES(1,0,1);"),
            None,
        )
        .unwrap();
        db
    }

    #[test]
    fn node_reads_bypass_sql_authorization() {
        let mut db = rtree_with_row();
        db.set_authorizer(Some(Arc::new(|request: AuthorizerRequest<'_>| {
            Ok(if request.detail1 == Some(b"r_node") {
                AuthorizerDecision::Deny
            } else {
                AuthorizerDecision::Allow
            })
        })))
        .unwrap();
        assert_eq!(
            db.exec(Some(b"SELECT data FROM r_node"), None)
                .unwrap_err()
                .code,
            ResultCode::AUTH
        );
        let stmt = SqlHost::prepare(&mut db, SCAN, PrepareFlags::default())
            .unwrap()
            .unwrap();
        assert_eq!(SqlHost::step(&mut db, stmt).unwrap(), StepOutcome::Row);
        assert_eq!(SqlHost::column(&db, stmt, 0).unwrap(), &Value::Integer(1));
        assert_eq!(SqlHost::step(&mut db, stmt).unwrap(), StepOutcome::Done);
        db.finalize(stmt).unwrap();
        assert_eq!(db.close(), ResultCode::OK);
    }

    #[test]
    fn node_reads_do_not_trace_or_profile_as_sql() {
        let mut db = rtree_with_row();
        let stmt = SqlHost::prepare(&mut db, SCAN, PrepareFlags::default())
            .unwrap()
            .unwrap();
        let events = Arc::new(Mutex::new(Vec::new()));
        let recorded = Arc::clone(&events);
        sqlite3_trace_v2(
            db.connection_mut(),
            u32::from(TRACE_STMT | TRACE_PROFILE),
            Some(Arc::new(move |event| {
                let entry = match event {
                    TraceEvent::Statement { id, .. } => (id, TRACE_STMT),
                    TraceEvent::Profile { id, .. } => (id, TRACE_PROFILE),
                    _ => return,
                };
                recorded.lock().unwrap().push(entry);
            })),
        );
        assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
        assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
        db.finalize(stmt).unwrap();
        assert_eq!(
            *events.lock().unwrap(),
            [(stmt, TRACE_STMT), (stmt, TRACE_PROFILE)]
        );

        let sql = Arc::new(Mutex::new(Vec::new()));
        let recorded = Arc::clone(&sql);
        sqlite3_trace(
            db.connection_mut(),
            Some(Arc::new(move |text| {
                recorded.lock().unwrap().push(text.to_vec());
            })),
        );
        db.exec(Some(SCAN), None).unwrap();
        assert_eq!(*sql.lock().unwrap(), [SCAN]);
        assert_eq!(db.close(), ResultCode::OK);
    }

    #[test]
    fn null_and_numeric_node_data_report_corrupt_vtab() {
        let mut db = rtree_with_row();
        db.connection_mut().set_extended_results(true);
        for update in [
            b"UPDATE r_node SET data=NULL WHERE nodeno=1".as_slice(),
            b"UPDATE r_node SET data=123 WHERE nodeno=1",
            b"UPDATE r_node SET data=1.5 WHERE nodeno=1",
        ] {
            db.exec(Some(update), None).unwrap();
            assert_eq!(
                db.exec(Some(SCAN), None).unwrap_err().code,
                rtree::CORRUPT_VTAB
            );
        }
        assert_eq!(db.close(), ResultCode::OK);
    }

    fn ddl_results(sql: &[u8]) -> Vec<Vec<u8>> {
        let mut db = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        let mut results = Vec::new();
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                let [Some(value)] = row.unwrap() else {
                    panic!("expected one non-NULL column");
                };
                results.push(value.clone());
                false
            }),
        )
        .unwrap();
        assert_eq!(db.close(), ResultCode::OK);
        results
    }

    // The upstream rtreeSavepoint comment documents this transactional DROP.
    #[test]
    fn shadow_ddl_drop_after_uncommitted_write() {
        let results = ddl_results(
            b"CREATE VIRTUAL TABLE r USING rtree(id,lo,hi);
              BEGIN;
              INSERT INTO r VALUES(1,0,1);
              DROP TABLE r;
              COMMIT;
              SELECT count(*) FROM sqlite_schema WHERE name IN ('r', 'r_node', 'r_parent', 'r_rowid');",
        );
        assert_eq!(results, [b"0".as_slice()]);
    }

    #[test]
    fn shadow_ddl_rename_after_uncommitted_write() {
        let results = ddl_results(
            b"CREATE VIRTUAL TABLE r USING rtree(id,lo,hi);
              BEGIN;
              INSERT INTO r VALUES(1,0,1);
              ALTER TABLE r RENAME TO r2;
              COMMIT;
              SELECT name FROM sqlite_schema ORDER BY name;
              SELECT id FROM r2 WHERE lo=0 AND hi=1;
              SELECT rtreecheck('r2');",
        );
        assert_eq!(
            results,
            [
                b"r2".as_slice(),
                b"r2_node",
                b"r2_parent",
                b"r2_rowid",
                b"1",
                b"ok",
            ],
        );
    }

    #[test]
    fn pragma_integrity_check_succeeds_on_rtree_and_rtree_i32() {
        let results = ddl_results(
            b"CREATE VIRTUAL TABLE r USING rtree(id, lo, hi);
              INSERT INTO r VALUES(1, 0.0, 10.0), (2, 20.0, 30.0);
              CREATE VIRTUAL TABLE ri USING rtree_i32(id, lo, hi);
              INSERT INTO ri VALUES(1, 0, 10);
              PRAGMA integrity_check;",
        );
        assert_eq!(results, [b"ok".as_slice()]);
    }

    #[test]
    fn pragma_integrity_check_reports_corrupt_rtree_shadow_table() {
        let results = ddl_results(
            b"CREATE VIRTUAL TABLE r USING rtree(id, lo, hi);
              INSERT INTO r VALUES(1, 0.0, 10.0);
              DELETE FROM r_rowid;
              PRAGMA integrity_check;",
        );
        assert_eq!(results.len(), 1);
        let report = std::str::from_utf8(&results[0]).unwrap();
        assert!(
            report.starts_with("In RTree main.r:\n"),
            "unexpected report: {report}"
        );
        assert!(
            report.contains("_rowid"),
            "expected _rowid mismatch in report: {report}"
        );
    }
}
