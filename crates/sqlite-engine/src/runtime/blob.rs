use super::{invalid_blob, invalid_stmt, ConnectionRuntime};
use crate::vdbeblob::{self, BlobHost, BlobPreUpdate, Incrblob};
use core::sqliteint::{
    BlobId, BlobMode, DbError, DbId, DbResult, ResultCode, StatementId, TableId,
};
use std::sync::Arc;
use storage::btmutex::BtreeGuard;
use storage::btree::Btree;
use vm::vdbeapi::Statement;
use vm::vdbeaux::part_01::PreparedCode;
use vm::{Pc, Step};

#[derive(Default)]
pub(super) struct SqlBlobs {
    slots: Vec<(BlobId, Option<Incrblob>)>,
    next: u32,
}

pub(super) fn io_range(offset: usize, count: usize) -> DbResult<(i32, i32)> {
    let invalid = |_| DbError::new(ResultCode::ERROR, "BLOB offset or count is out of range");
    Ok((
        i32::try_from(offset).map_err(invalid)?,
        i32::try_from(count).map_err(invalid)?,
    ))
}

impl ConnectionRuntime {
    pub(super) fn open_sql_blob(
        &mut self,
        db: &[u8],
        table: &[u8],
        column: &[u8],
        rowid: i64,
        mode: BlobMode,
    ) -> DbResult<BlobId> {
        self.sql_blobs.slots.try_reserve(1)?;
        let id = BlobId(self.sql_blobs.next);
        self.sql_blobs.next = id
            .0
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "BLOB handle identifiers exhausted"))?;
        self.sql_blobs.slots.push((id, None));
        let result = vdbeblob::sqlite3_blob_open(
            self,
            Some(db),
            table,
            column,
            rowid,
            i32::from(mode == BlobMode::ReadWrite),
        );
        let slot = self.sql_blob_slot(id)?;
        match result {
            Ok(blob) => {
                self.sql_blobs.slots[slot].1 = Some(blob);
                Ok(id)
            }
            Err(error) => {
                self.sql_blobs.slots.swap_remove(slot);
                Err(error)
            }
        }
    }

    fn sql_blob_slot(&self, id: BlobId) -> DbResult<usize> {
        self.sql_blobs
            .slots
            .iter()
            .position(|(key, _)| *key == id)
            .ok_or_else(invalid_blob)
    }

    pub(super) fn sql_blob_size(&self, id: BlobId) -> DbResult<usize> {
        let blob = self.sql_blobs.slots[self.sql_blob_slot(id)?]
            .1
            .as_ref()
            .ok_or_else(invalid_blob)?;
        Ok(vdbeblob::sqlite3_blob_bytes(Some(blob)) as usize)
    }

    pub(super) fn with_sql_blob<T>(
        &mut self,
        id: BlobId,
        run: impl FnOnce(&mut Self, &mut Option<Incrblob>) -> DbResult<T>,
    ) -> DbResult<T> {
        let slot = self.sql_blob_slot(id)?;
        let mut blob = Some(
            self.sql_blobs.slots[slot]
                .1
                .take()
                .ok_or_else(invalid_blob)?,
        );
        let result = run(self, &mut blob);
        let slot = self.sql_blob_slot(id)?;
        if let Some(blob) = blob {
            self.sql_blobs.slots[slot].1 = Some(blob);
        } else {
            self.sql_blobs.slots.swap_remove(slot);
        }
        result
    }
}

impl BlobHost for ConnectionRuntime {
    fn register_blob_statement(&mut self, code: PreparedCode) -> DbResult<StatementId> {
        let id = self.register_statement(code)?;
        if self.vtabs.callback_depth != 0 {
            let i = self.slot(id).expect("registered BLOB statement has a slot");
            self.statements[i].vtab_internal = true;
        }
        Ok(id)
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
        let hook = self.db.hooks.pre_update.clone();
        let scoped = hook.as_ref().filter(|hook| self.is_scoped_preupdate(hook));
        let captured = scoped.map(|_| Arc::new(std::sync::Mutex::new(None)));
        let preupdate = match (write_table, hook.as_ref()) {
            (Some(table), Some(hook)) => Some(BlobPreUpdate {
                hook: captured.as_ref().map_or_else(|| Arc::clone(hook), |captured| {
                    let captured = Arc::clone(captured);
                    Arc::new(move |event| {
                        *captured.lock().expect("BLOB preupdate snapshot") =
                            Some(super::session::OwnedPreUpdate::copy(event));
                    })
                }),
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
        let result = run(tree, &guard, preupdate);
        if let Some((hook, captured)) = scoped.zip(captured) {
            let event = captured.lock().expect("BLOB preupdate snapshot").take();
            if let Some(event) = event {
                let delivered = event.and_then(|event| self.invoke_scoped_preupdate(hook, event));
                return result.and_then(|value| delivered.map(|()| value));
            }
        }
        result
    }

    fn blob_api_exit(&mut self, code: ResultCode) -> ResultCode {
        self.db.api_exit(code)
    }
}
