//! Connection services for session capture, changeset apply and schema-aware changegroups.

use crate::connection::Handle;
use crate::library::log;
use crate::sqlite3::sqlite3;
use core::printf::{sqlite3_mprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    ConnectionFlags, DbError, DbResult, PreUpdateHook, PrepareFlags, ResultCode, SqlHost,
    StatementId, Value,
};
use core::vdbemem::Mem;
use engine::main::part_01 as main;
use session::sqlite3session::part_01::{
    SessionColumn, SessionHooks, SessionHost, SessionStatement,
};
use session::sqlite3session::part_02::SessionApplyHost;
use std::sync::{Arc, Mutex};
use vm::vdbe::Step;
use vm::vdbeaux::part_02::StatementExpiration;

pub(super) struct SessionConnection {
    db: Arc<Handle>,
    filter_error: Mutex<Option<DbError>>,
    apply_error: Mutex<ApplyError>,
}

#[derive(Default)]
enum ApplyError {
    #[default]
    Immediate,
    Deferred(Option<DbError>),
}

impl SessionConnection {
    pub(super) unsafe fn new(db: *mut sqlite3) -> DbResult<Self> {
        let invalid = || DbError::new(ResultCode::MISUSE, "session requires an open connection");
        let handle = unsafe { Handle::get(db) }.ok_or_else(invalid)?;
        handle.lock().runtime.with_session_scope(|_| Ok(()))?;
        Ok(Self {
            db: unsafe { Handle::retain(db) },
            filter_error: Mutex::default(),
            apply_error: Mutex::default(),
        })
    }

    pub(super) fn with_capture_admission<T>(&self, work: impl FnOnce() -> T) -> T {
        let _admission = self.db.admit();
        work()
    }

    pub(super) fn capture_filter_result(&self) -> DbResult<()> {
        match &*self.filter_error.lock().expect("session table filter error") {
            Some(error) => Err(error.clone()),
            None => Ok(()),
        }
    }

    pub(super) fn with_rebase_savepoint<T>(&self, apply: impl FnOnce() -> DbResult<T>) -> DbResult<T> {
        const RELEASE: &[u8] = b"RELEASE changeset_apply";
        let _admission = self.db.admit();
        *self.apply_error.lock().expect("changeset apply error") = ApplyError::Deferred(None);
        let result = match self.execute(b"SAVEPOINT changeset_apply") {
            Ok(()) => apply(),
            Err(error) => {
                let _ = self.execute(b"PRAGMA defer_foreign_keys = 0");
                Err(error)
            }
        };
        let result = result.and_then(|output| {
            self.execute(RELEASE)?;
            Ok(output)
        });
        if result.is_err() {
            for sql in [b"ROLLBACK TO changeset_apply".as_slice(), RELEASE] {
                let _ = self.execute(sql);
            }
        }
        let ApplyError::Deferred(error) =
            std::mem::take(&mut *self.apply_error.lock().expect("changeset apply error"))
        else {
            unreachable!("rebase apply owns its error publication");
        };
        self.set_apply_error(error.as_ref().or_else(|| result.as_ref().err()));
        result
    }

    fn execute(&self, sql: &[u8]) -> DbResult<()> {
        let mut stmt = self.prepare(sql)?;
        let result = (|| {
            while stmt.step()?.is_some() {}
            Ok(())
        })();
        session::sqlite3session::part_01::session_finalize_stmt(stmt, result)
    }

    pub(super) fn record_filter_error(&self, error: DbError) {
        self.filter_error
            .lock()
            .expect("changeset table filter error")
            .get_or_insert(error);
    }

    pub(super) fn filter_failed(&self) -> bool {
        self.filter_error
            .lock()
            .expect("changeset table filter error")
            .is_some()
    }

    fn set_fk_no_action(&self, enabled: bool) -> bool {
        let mut state = self.db.lock();
        let db = state.runtime.connection_mut();
        let was_enabled = db.flags.contains(ConnectionFlags::FK_NO_ACTION);
        if was_enabled != enabled {
            if enabled {
                db.flags.insert(ConnectionFlags::FK_NO_ACTION);
            } else {
                db.flags.remove(ConnectionFlags::FK_NO_ACTION);
            }
            StatementExpiration::expire_all(&mut db.statements, false);
        }
        was_enabled
    }
}

struct NativeStatement<'a> {
    db: &'a Handle,
    id: Option<StatementId>,
    row: Vec<Value>,
}

impl NativeStatement<'_> {
    fn id(&self) -> StatementId {
        self.id.expect("active session statement")
    }

    fn fetch(&mut self, integer: Option<usize>) -> DbResult<Option<i64>> {
        self.row.clear();
        let id = self.id();
        self.db
            .lock()
            .runtime
            .with_statement(id, |stmt, host| match stmt.step(host)? {
                Step::Row(cells) => {
                    let integer = match integer {
                        Some(column) => cells
                            .get(column)
                            .ok_or_else(|| {
                                DbError::new(
                                    ResultCode::RANGE,
                                    "session integer column is out of range",
                                )
                            })?
                            .int_value(),
                        None => 0,
                    };
                    self.row.try_reserve_exact(cells.len())?;
                    for cell in cells {
                        self.row
                            .push(cell.callback_value().copy_cell()?.into_value()?);
                    }
                    Ok(Some(integer))
                }
                Step::Done => Ok(None),
                Step::Busy(error) | Step::Reprepare(error) => Err(error),
            })
    }
}

impl Drop for NativeStatement<'_> {
    fn drop(&mut self) {
        if let Some(id) = self.id.take() {
            if let Err(error) = SqlHost::finalize(&mut *self.db.lock().runtime, id) {
                log(error.code, error.message_bytes());
            }
        }
    }
}

impl SessionStatement for NativeStatement<'_> {
    fn bind(&mut self, parameter: usize, value: &Value) -> DbResult<()> {
        let parameter = parameter
            .try_into()
            .map_err(|_| DbError::new(ResultCode::RANGE, "session parameter out of range"))?;
        SqlHost::bind(&mut *self.db.lock().runtime, self.id(), parameter, value)
    }

    fn step(&mut self) -> DbResult<Option<&[Value]>> {
        Ok(self.fetch(None)?.map(|_| self.row.as_slice()))
    }

    fn step_with_int64(&mut self, column: usize) -> DbResult<Option<(&[Value], i64)>> {
        Ok(self
            .fetch(Some(column))?
            .map(|value| (self.row.as_slice(), value)))
    }

    fn reset(&mut self) -> DbResult<()> {
        self.row.clear();
        SqlHost::reset(&mut *self.db.lock().runtime, self.id())
    }

    fn finalize(mut self: Box<Self>) -> DbResult<()> {
        let id = self.id.take().expect("active session statement");
        SqlHost::finalize(&mut *self.db.lock().runtime, id)
    }
}

fn copy_text(value: &Value) -> DbResult<Option<Vec<u8>>> {
    let mut cell = Mem::try_from_value(value, Default::default())?;
    let Some(text) = cell.value_text(core::sqliteint::Encoding::Utf8)? else {
        return Ok(None);
    };
    let mut copy = Vec::new();
    copy.try_reserve_exact(text.len())?;
    copy.extend_from_slice(text);
    Ok(Some(copy))
}

impl SessionHost for SessionConnection {
    fn with_session_scope(&self, work: &mut dyn FnMut()) {
        let _admission = self.db.admit();
        work();
    }

    fn session_hooks(&self) -> &Arc<SessionHooks> {
        self.db.session_hooks.get_or_init(Arc::default)
    }

    fn set_preupdate_hook(&self, hook: Option<PreUpdateHook>) {
        if let Err(error) = self.db.lock().runtime.with_session_scope(|scope| {
            scope.replace_scoped_preupdate_hook(hook);
            Ok(())
        }) {
            log(error.code, error.message_bytes());
        }
    }

    fn table_xinfo(&self, database: &[u8], table: &[u8]) -> DbResult<Option<Vec<SessionColumn>>> {
        let sql = sqlite3_mprintf(
            b"PRAGMA \"%w\".table_xinfo(%Q)",
            &[
                PrintfArg::Text(Some(database)),
                PrintfArg::Text(Some(table)),
            ],
            &mut PrintfContext::default(),
        )?;
        let mut statement = self.prepare(&sql)?;
        let result = (|| {
            let invalid = || DbError::new(ResultCode::SCHEMA, "invalid table_xinfo metadata");
            let mut columns = Vec::new();
            while let Some(row) = statement.step()? {
                let [Value::Integer(index), name, _, _, default, Value::Integer(key), Value::Integer(hidden)] =
                    row
                else {
                    return Err(invalid());
                };
                columns.try_reserve(1)?;
                columns.push(SessionColumn {
                    name: copy_text(name)?.ok_or_else(invalid)?,
                    default_sql: copy_text(default)?,
                    index: u16::try_from(*index).map_err(|_| invalid())?,
                    primary_key: u8::try_from(*key).map_err(|_| invalid())?,
                    hidden: *hidden != 0,
                });
            }
            Ok((!columns.is_empty()).then_some(columns))
        })();
        let finalized = statement.finalize();
        result.and_then(|columns| finalized.map(|()| columns))
    }

    fn table_exists(&self, database: &[u8], table: &[u8]) -> DbResult<bool> {
        self.db
            .lock()
            .runtime
            .with_session_scope(|scope| scope.table_exists(database, table))
    }

    fn prepare(&self, sql: &[u8]) -> DbResult<Box<dyn SessionStatement + '_>> {
        let id = self
            .db
            .lock()
            .runtime
            .with_session_scope(|scope| scope.sql().prepare(sql, PrepareFlags::default()))?
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "empty session SQL statement"))?;
        Ok(Box::new(NativeStatement {
            db: &self.db,
            id: Some(id),
            row: Vec::new(),
        }))
    }
}

impl SessionApplyHost for SessionConnection {
    fn changes(&self) -> i64 {
        main::sqlite3_changes64(self.db.lock().runtime.connection())
    }

    fn deferred_foreign_keys(&self) -> DbResult<i32> {
        // A table-filter callback cannot return an error. Report a failed
        // marshalling allocation here, before apply releases its savepoint.
        if let Some(error) = self
            .filter_error
            .lock()
            .expect("changeset table filter error")
            .take()
        {
            return Err(error);
        }
        let state = self.db.lock();
        let db = state.runtime.connection();
        Ok((db.deferred_constraints > 0 || db.deferred_immediate_constraints > 0).into())
    }

    fn enter_fk_no_action(&self) -> DbResult<bool> {
        Ok(self.set_fk_no_action(true))
    }

    fn leave_fk_no_action(&self, was_enabled: bool) -> DbResult<()> {
        self.set_fk_no_action(was_enabled);
        Ok(())
    }

    fn log_schema_mismatch(&self, error: &DbError) {
        log(error.code, error.message_bytes());
    }

    fn set_apply_error(&self, error: Option<&DbError>) {
        {
            let mut publication = self.apply_error.lock().expect("changeset apply error");
            if let ApplyError::Deferred(pending) = &mut *publication {
                *pending = error.cloned();
                return;
            }
        }
        let (code, message) = error.map_or((ResultCode::OK, None), |error| {
            (error.code, Some(error.message_bytes()))
        });
        main::sqlite3_set_errmsg(self.db.lock().runtime.connection_mut(), code, message);
    }
}
