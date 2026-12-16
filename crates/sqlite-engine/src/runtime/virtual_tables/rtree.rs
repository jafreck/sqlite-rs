use super::{ConnectionRuntime, RuntimeVtabCursor, RuntimeVtabModule, RuntimeVtabTable};
use crate::vtab::{Constructor, VtabCall, VtabConfig, VtabMethods, VtabRegistration};
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::printf::{sqlite3_mprintf, PrintfArg, PrintfContext};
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
        self.tree.with(|tree| (self.integrity)(host, tree))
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

pub(in super::super) struct NodeBlob {
    pub statement: StatementId,
    pub bytes: Vec<u8>,
}

impl NodeBlob {
    pub fn prepare(
        host: &mut ConnectionRuntime,
        schema: &[u8],
        table: &[u8],
    ) -> DbResult<StatementId> {
        let sql = sqlite3_mprintf(
            b"SELECT data FROM \"%w\".\"%w\" WHERE nodeno=?1",
            &[PrintfArg::Text(Some(schema)), PrintfArg::Text(Some(table))],
            &mut PrintfContext::default(),
        )?;
        rtree::SqlHost::prepare(host, sql.as_ref(), rtree::Prepare::PersistentNoVtab)
    }

    // R-tree only needs a read-only node payload; the enclosing VM owns the transaction.
    pub fn read(
        host: &mut ConnectionRuntime,
        statement: StatementId,
        rowid: i64,
    ) -> DbResult<Vec<u8>> {
        let result = (|| {
            SqlHost::bind(host, statement, 1, &Value::Integer(rowid))?;
            if SqlHost::step(host, statement)? != StepOutcome::Row {
                return Err(DbError::new(ResultCode::ERROR, "R-tree node is missing"));
            }
            let bytes = SqlHost::column_blob(host, statement, 0)?
                .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "R-tree node has no payload"))?;
            super::copy_bytes(bytes)
        })();
        let reset = SqlHost::reset(host, statement);
        result.and_then(|bytes| reset.map(|()| bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
