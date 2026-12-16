use super::{ConnectionRuntime, ExecHost};
use crate::attach::{open_private_memdb, AttachmentAction};
use crate::callback::{close_btree_with_schema, sqlite3_schema_get};
use crate::prepare::PrepareHost;
use core::printf::{sqlite3_mprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    AuthorizerDecision, AuthorizerRequest, BtreeId, ConnectionFlags, DbError, DbId, DbResult,
    ResultCode, SchemaId, StepOutcome,
};
use storage::btree::{mutation, transaction, TransactionState};
use storage::memdb::{self, MemImage, SerializeMode, SerializedBytes};
use storage::pager::ClosePolicy;
use vm::vdbeaux::part_02::StatementExpiration;

impl ConnectionRuntime {
    pub fn serialize(
        &mut self,
        schema: Option<&[u8]>,
        mode: SerializeMode,
        size: &mut i64,
    ) -> DbResult<Option<SerializedBytes>> {
        *size = -1;
        self.admit(|runtime| runtime.serialize_inner(schema, mode, size))
    }

    fn serialize_inner(
        &mut self,
        schema: Option<&[u8]>,
        mode: SerializeMode,
        size: &mut i64,
    ) -> DbResult<Option<SerializedBytes>> {
        self.check_exec_connection()?;
        let schema = schema.unwrap_or(&self.db.databases[0].schema_name);
        let Some(id) = self.db.find_db_name(schema) else {
            return Ok(None);
        };
        let Some(tree) = self.db.trees[id.index()].as_ref() else {
            return Ok(None);
        };
        let guard = tree.enter(&self.db.locks)?;
        let (private, image) = memdb::serialize_private(tree, &guard, mode, size)?;
        drop(guard);
        if private {
            return Ok(image);
        }

        let sql = sqlite3_mprintf(
            b"PRAGMA \"%w\".page_count",
            &[PrintfArg::Text(Some(schema))],
            &mut PrintfContext::default(),
        )?;
        let prepared = self
            .prepare_v2(Some(&sql), -1)
            .map_err(|error| error.error)?;
        let Some(stmt) = prepared.statement else {
            return Ok(None);
        };
        let result = (|| {
            if self.step(stmt)? != StepOutcome::Row {
                return Ok(None);
            }
            let mut count = self.with_statement(stmt, |stmt, host| stmt.column_int64(host, 0))?;
            if count == 0 {
                self.reset(stmt)?;
                // This is an opportunistic attempt. Like SQLite, retry the
                // page_count query even if the empty database cannot be initialized.
                let _ = self.exec(Some(b"BEGIN IMMEDIATE; COMMIT;"), None);
                if self.step(stmt)? == StepOutcome::Row {
                    count = self.with_statement(stmt, |stmt, host| stmt.column_int64(host, 0))?;
                }
            }
            let count = u32::try_from(count)
                .map_err(|_| DbError::new(ResultCode::CORRUPT, "invalid serialized page count"))?;
            let tree = self.tree(id)?;
            let guard = tree.enter(&self.db.locks)?;
            let page_size = transaction::page_size(tree);
            *size = i64::from(count) * i64::from(page_size);
            memdb::serialize_pages(tree, &guard, count, page_size as usize, mode)
        })();
        let finalize = self.finalize(stmt);
        result.and_then(|image| finalize.map(|()| image))
    }

    pub fn deserialize(&mut self, schema: Option<&[u8]>, image: MemImage) -> DbResult<()> {
        self.admit(|runtime| {
            let result = runtime.deserialize_inner(schema, image);
            let rc = runtime.publish_result(result.as_ref().err(), None);
            result.map_err(|mut error| {
                error.code = rc;
                error
            })
        })
    }

    fn deserialize_inner(&mut self, schema: Option<&[u8]>, image: MemImage) -> DbResult<()> {
        self.check_exec_connection()?;
        let id = self
            .db
            .find_db_name(schema.unwrap_or(&self.db.databases[0].schema_name))
            .filter(|&id| id != DbId::TEMP)
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "invalid deserialize schema"))?;
        if let Some(authorize) = self.db.hooks.authorizer.clone() {
            let decision = authorize(AuthorizerRequest {
                action: AttachmentAction::Attach as i32,
                detail1: Some(b"x"),
                detail2: None,
                database: None,
                context: None,
            })?;
            match decision {
                AuthorizerDecision::Allow => {}
                AuthorizerDecision::Deny => {
                    return Err(DbError::new(ResultCode::AUTH, "not authorized"))
                }
                AuthorizerDecision::Ignore => {
                    return Err(DbError::new(ResultCode::ERROR, "deserialize was ignored"))
                }
            }
        }

        let old = self.tree(id)?;
        if mutation::transaction_state(Some(old)) != TransactionState::None
            || mutation::is_in_backup(old)
        {
            return Err(DbError::new(ResultCode::BUSY, "database is locked"));
        }
        let schema = self.db.next_schema_id;
        let next = schema
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "schema ID space exhausted"))?;
        let replacement = open_private_memdb(&mut self.db.locks)?
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "memdb VFS is not available"))?;
        let policy = if self
            .db
            .flags
            .contains(ConnectionFlags::NO_CHECKPOINT_ON_CLOSE)
        {
            ClosePolicy::NoCheckpoint
        } else {
            ClosePolicy::Checkpoint
        };
        let prepare = (|| {
            let guard = replacement.enter(&self.db.locks)?;
            sqlite3_schema_get(&replacement, &guard, |_| ())?;
            memdb::deserialize(&replacement, &guard, image)?;
            drop(guard);
            self.reset_schema(Some(id))
        })();
        if let Err(error) = prepare {
            if let Err(close) = close_btree_with_schema(
                &mut self.db.locks,
                replacement,
                policy,
                &self.db.interrupt,
                &mut self.catalog,
            ) {
                super::super::report(&close);
            }
            return Err(error);
        }
        self.db.next_schema_id = next;
        let database = &mut self.db.databases[id.index()];
        database.schema = SchemaId(schema);
        database.btree = Some(BtreeId(schema));
        self.catalog.set_attachment_schema_id(id, database.schema);
        let old = self.db.trees[id.index()]
            .replace(replacement)
            .expect("existing schema B-tree");
        let eponymous = if id == DbId::MAIN {
            // Eponymous tables still refer to the replaced main schema.
            // As with schema reset, the next prepare drains queued disconnects.
            crate::vtab::sqlite3_vtab_eponymous_table_clear_all(self)
        } else {
            Ok(())
        };
        StatementExpiration::expire_all(&mut self.db.statements, true);
        if let Err(error) = close_btree_with_schema(
            &mut self.db.locks,
            old,
            policy,
            &self.db.interrupt,
            &mut self.catalog,
        ) {
            super::super::report(&error);
        }
        eponymous.and_then(|()| self.configure_attached_database(id))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use storage::memdb::DeserializeFlags;

    fn read_only_image(runtime: &mut ConnectionRuntime, schema: Option<&[u8]>) -> MemImage {
        let mut size = -1;
        let Some(SerializedBytes::Owned(bytes)) = runtime
            .serialize(schema, SerializeMode::Copy, &mut size)
            .unwrap()
        else {
            panic!("expected serialized database image");
        };
        MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap()
    }

    #[test]
    fn deserializing_attached_database_applies_connection_pager_defaults() {
        let mut runtime = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        runtime
            .exec(
                Some(
                    b"ATTACH ':memory:' AS aux; CREATE TABLE aux.payload(x);\
                      PRAGMA aux.synchronous=OFF; PRAGMA main.secure_delete=FAST;\
                      PRAGMA aux.secure_delete=OFF; PRAGMA locking_mode=EXCLUSIVE;",
                ),
                None,
            )
            .unwrap();
        let image = read_only_image(&mut runtime, Some(b"aux"));
        runtime.deserialize(Some(b"aux"), image).unwrap();

        let mut rows = Vec::new();
        runtime
            .exec(
                Some(b"PRAGMA aux.synchronous; PRAGMA aux.locking_mode; PRAGMA aux.secure_delete;"),
                Some(&mut |_, _, row| {
                    rows.push(row.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
        assert_eq!(rows, [b"2".as_slice(), b"exclusive", b"2"]);
        assert_eq!(runtime.close(), ResultCode::OK);
    }

    #[test]
    fn deserializing_main_reconnects_eponymous_virtual_tables() {
        let mut runtime = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        runtime
            .exec(
                Some(b"CREATE TABLE documents(body); INSERT INTO documents VALUES('[42]');"),
                None,
            )
            .unwrap();
        let image = read_only_image(&mut runtime, None);
        runtime
            .exec(Some(b"UPDATE documents SET body = '[7]'"), None)
            .unwrap();

        let read_values = |runtime: &mut ConnectionRuntime| {
            let mut rows = Vec::new();
            runtime
                .exec(
                    Some(b"SELECT j.value FROM documents AS d, json_each(d.body) AS j"),
                    Some(&mut |_, _, row| {
                        rows.push(row.unwrap()[0].clone().unwrap());
                        false
                    }),
                )
                .unwrap();
            rows
        };
        assert_eq!(read_values(&mut runtime), [b"7"]);
        runtime.deserialize(None, image).unwrap();
        assert_eq!(read_values(&mut runtime), [b"42"]);
        assert_eq!(runtime.close(), ResultCode::OK);
    }

    #[test]
    fn serialization_obeys_the_page_count_pragma_authorizer() {
        const SQLITE_PRAGMA: i32 = 19;
        let mut runtime = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        runtime
            .exec(Some(b"CREATE TABLE t(a); INSERT INTO t VALUES(42);"), None)
            .unwrap();
        for decision in [AuthorizerDecision::Deny, AuthorizerDecision::Ignore] {
            runtime
                .set_authorizer(Some(Arc::new(move |request: AuthorizerRequest<'_>| {
                    if request.action == SQLITE_PRAGMA && request.detail1 == Some(b"page_count") {
                        Ok(decision)
                    } else {
                        Ok(AuthorizerDecision::Allow)
                    }
                })))
                .unwrap();
            let mut size = 0;
            let image = runtime.serialize(Some(b"main"), SerializeMode::Copy, &mut size);
            match decision {
                AuthorizerDecision::Deny => {
                    assert!(matches!(image, Err(error) if error.code == ResultCode::AUTH));
                }
                AuthorizerDecision::Ignore => assert!(matches!(image, Ok(None))),
                AuthorizerDecision::Allow => unreachable!(),
            }
            assert_eq!(size, -1);
        }
        runtime.set_authorizer(None).unwrap();
        let mut size = -1;
        assert!(matches!(
            runtime.serialize(Some(b"main"), SerializeMode::Copy, &mut size),
            Ok(Some(SerializedBytes::Owned(bytes))) if bytes.len() as i64 == size && size > 0
        ));
        assert_eq!(runtime.close(), ResultCode::OK);
    }
}
