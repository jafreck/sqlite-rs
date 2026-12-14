use super::{invalid_stmt, ConnectionRuntime};
use crate::vdbeblob::{BlobHost, BlobPreUpdate};
use core::sqliteint::{DbError, DbId, DbResult, ResultCode, StatementId, TableId};
use storage::btmutex::BtreeGuard;
use storage::btree::Btree;
use vm::vdbeapi::Statement;
use vm::vdbeaux::part_01::PreparedCode;
use vm::{Pc, Step};

impl BlobHost for ConnectionRuntime {
    fn register_blob_statement(&mut self, code: PreparedCode) -> DbResult<StatementId> {
        self.register_statement(code)
    }

    fn seek_blob_statement(&mut self, id: StatementId, pc: Pc, rowid: i64) -> DbResult<bool> {
        self.with_statement(id, |stmt, host| {
            match stmt.seek_blob_row(host, pc, rowid)? {
                Step::Row(_) => Ok(true),
                Step::Done => Ok(false),
                Step::Busy(error) | Step::Reprepare(error) => Err(error),
            }
        })
    }

    fn with_blob_statement<T>(
        &mut self,
        id: StatementId,
        run: impl FnOnce(&mut Self, &mut Statement) -> DbResult<T>,
    ) -> DbResult<T> {
        let i = self.slot(id).ok_or_else(invalid_stmt)?;
        let mut stmt = self.statements[i]
            .statement
            .take()
            .ok_or_else(invalid_stmt)?;
        let result = run(self, &mut stmt);
        let i = self
            .slot(id)
            .expect("active BLOB retains its statement slot");
        self.statements[i].statement = Some(stmt);
        result
    }

    fn finalize_blob_statement(&mut self, id: StatementId) -> DbResult<()> {
        self.operate(id, false, |stmt, host| (None, stmt.finalize(host)))
    }

    fn retire_blob_statement(&mut self, id: StatementId) {
        if let Some(i) = self.slot(id) {
            self.retire_statement(i);
        }
    }

    fn set_blob_result(&mut self, code: ResultCode, cause: Option<&DbError>) {
        self.db.set_error(code, cause.map(DbError::message_bytes));
    }

    fn with_blob_tree<T>(
        &mut self,
        database: DbId,
        write_table: Option<TableId>,
        run: impl FnOnce(&mut Btree, &BtreeGuard<'_>, Option<BlobPreUpdate<'_>>) -> DbResult<T>,
    ) -> DbResult<T> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        let preupdate = match (write_table, self.db.hooks.pre_update.clone()) {
            (Some(table), Some(hook)) => Some(BlobPreUpdate {
                hook,
                database: &self.db.databases[database.index()].schema_name,
                table: self.catalog.table(table)?,
                encoding: self.db.collations.encoding(),
                memory: Some(self.db.memory.memory()),
                value_settings: self.value_settings(),
            }),
            _ => None,
        };
        let tree = self
            .db
            .trees
            .get_mut(database.index())
            .and_then(Option::as_mut)
            .ok_or_else(|| {
                DbError::new(ResultCode::SCHEMA, "BLOB database is no longer available")
            })?;
        run(tree, &guard, preupdate)
    }

    fn blob_api_exit(&mut self, code: ResultCode) -> ResultCode {
        self.db.api_exit(code)
    }
}
