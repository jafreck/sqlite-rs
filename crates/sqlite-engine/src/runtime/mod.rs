//! Owned native connection and statement admission for API adapters.

mod catalog;
mod blob;
mod execution;
mod extensions;
mod image;
mod session;
pub mod virtual_tables;
#[cfg(test)]
mod tests;

use super::{
    auto_extension_error, begin_open_database, close_after_trace, finish_open, finish_open16,
    open16_filename, sqlite3_builtin_extensions, sqlite3_db_mutex, sqlite3_errstr,
    sqlite3_leave_mutex_and_close_zombie, sqlite3_open, sqlite3_open16, sqlite3_open_v2,
    Connection, ConnectionBackup, OpenDefaults, OpenOutcome,
};
use crate::legacy::{copy_bytes, out_of_memory, sqlite3_exec, ExecCallback, ExecHost};
use crate::main::part_01::sqlite3_wal_default_hook;
use crate::main::part_02::{sqlite3_test_control, ExpirableStatement, ImposterHost, TestControl};
use crate::prepare::{self, PrepareError, PrepareHost, Prepared};
use crate::vdbeblob;
use catalog::Catalog;
use core::malloc::AllocationMeasure;
use core::mutex::MutexHandle;
use core::printf::ErrorOffset;
use core::sqliteint::{
    Authorizer, BlobId, BlobMode, ConnectionFlags, Db, DbError, DbId, DbMask, DbResult, Encoding,
    OpenState, PrepareFlags, ResultCode, SchemaInitInfo, ScopedVtabSource, SqlHost, StatementId,
    StepOutcome, TraceEvent, Value, VariableNumber, VirtualTableId,
};
use core::status::{self, ConnectionStatus, LookasideEvent, PagerStatus};
use core::util;
use core::vdbemem::{Mem, ValueFloatDigits, ValueSettings};
use execution::{NativeVm, TreeScope};
use extensions::Lifecycle;
use fts3_fts4::fts3_tokenizer::TokenizerSqlHost;
pub use session::RuntimeSessionScope;
use std::num::NonZeroU32;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Arc;
use storage::btmutex::BtreeLocks;
use storage::btree::Btree;
use storage::btree::{mutation, transaction};
use vm::vdbeapi::Statement;
use vm::vdbeaux::part_01::PreparedCode;
use vm::vdbeaux::part_02::StatementExpiration;
use vm::vdbeint::ColumnNameSlot;
use vm::Step;
use virtual_tables::RuntimeVtabs;

/// Open may return a sick (but closeable) handle alongside a non-OK code.
pub struct RuntimeOpenOutcome {
    pub code: ResultCode,
    pub connection: Option<ConnectionRuntime>,
}

/// Open after built-ins and native auto-extensions, but before final defaults
/// and UTF-16 initialization. Adapters can publish this as their opening
/// handle, run auto-extensions without borrowing it, then complete the open.
#[must_use]
pub struct RuntimeOpening {
    outcome: RuntimeOpenOutcome,
    defaults: Option<OpenDefaults>,
    utf16: bool,
}

impl RuntimeOpening {
    fn new(outcome: RuntimeOpenOutcome, defaults: Option<OpenDefaults>) -> Self {
        let defaults = defaults.filter(|_| outcome.code == ResultCode::OK);
        Self {
            outcome,
            defaults,
            utf16: false,
        }
    }

    /// Only available when open reached the adapter initialization phase.
    pub fn connection_mut(&mut self) -> Option<&mut ConnectionRuntime> {
        self.defaults.as_ref()?;
        self.outcome.connection.as_mut()
    }

    pub fn complete(mut self, initialization: DbResult<()>) -> RuntimeOpenOutcome {
        if let (Some(defaults), Some(runtime)) = (self.defaults, &mut self.outcome.connection) {
            self.outcome.code = runtime.admit(|runtime| {
                if runtime.db.state != OpenState::Open {
                    let error = DbError::new(ResultCode::MISUSE, "opening connection was closed");
                    super::report(&error);
                    return error.code;
                }
                if let Err(error) = initialization {
                    auto_extension_error(&mut runtime.db, &error);
                }
                if super::sqlite3_errcode(Some(&runtime.db)) == ResultCode::OK {
                    defaults.configure(&mut runtime.db);
                }
                let code = finish_open(&mut runtime.db, &mut runtime.lifecycle);
                if code == ResultCode::OK && self.utf16 {
                    finish_open16(&mut runtime.db)
                } else {
                    code
                }
            });
            if runtime.is_closed()
                || (self.outcome.code.primary() == ResultCode::NOMEM
                    && runtime.db.state == OpenState::Zombie)
            {
                self.outcome.connection = None;
            }
        }
        if self.utf16 {
            self.outcome.code = self.outcome.code.primary();
        }
        self.outcome
    }
}

pub struct RuntimePrepared {
    pub statement: Option<StatementId>,
    /// Byte offset in the supplied SQL, including for the UTF-16 variants.
    pub tail: usize,
}

#[must_use = "the finalized statement must be retired"]
pub struct FinalizedStatement(StatementId);

/// Typed argument for the runtime's `SQLITE_FCNTL_PRAGMA` VFS dispatch.
pub struct PragmaFileControl {
    pub name: Box<[u8]>,
    pub argument: Option<Box<[u8]>>,
    pub result: Option<Box<[u8]>>,
}

struct StatementSlot {
    id: StatementId,
    // Schema reloads can expire a statement while its continuation is checked out.
    databases: DbMask,
    active: bool,
    statement: Option<Statement>,
    // Keep an estimate available while the VM is borrowed by an executing callback.
    checked_out_memory: u32,
    sql_row: Option<Vec<Value>>,
    vtab_internal: bool,
    journal_deferred: Option<(i64, i64)>,
    scoped_scan: Option<ScopedScan>,
}

struct ScopedScan {
    table: VirtualTableId,
    cursor: Option<(vm::vdbe::VirtualCursorId, bool)>,
}

type ScopedProgress = Arc<dyn Fn(&mut ConnectionRuntime) -> bool + Send + Sync>;
type ScopedFunction = Arc<
    dyn Fn(&mut ConnectionRuntime, &mut dyn FnMut() -> DbResult<()>) -> DbResult<()> + Send + Sync,
>;
type ScopedExtension = Arc<
    dyn Fn(&mut ConnectionRuntime, crate::loadext::PendingExtension) -> crate::loadext::ExtensionCompletion
        + Send
        + Sync,
>;

/// One connection and its native statement continuations. Keep the handle
/// alive while `close_v2` is pending, and dispose of it once `is_closed()` is true.
pub struct ConnectionRuntime {
    db: Connection,
    lifecycle: Lifecycle,
    catalog: Catalog,
    statements: Vec<StatementSlot>,
    next_statement: u32,
    column_bytes: Vec<u8>,
    reprepare: Option<(StatementId, Vec<Mem<'static>>)>,
    execution_depth: u32,
    active_writers: u32,
    internal_sql_exec: bool,
    scoped_progress: Option<(NonZeroU32, ScopedProgress)>,
    scoped_function: Option<ScopedFunction>,
    scoped_preupdate: Option<core::sqliteint::PreUpdateHook>,
    scoped_extension: Option<ScopedExtension>,
    prepare_admission_error: Option<DbError>,
    vtabs: RuntimeVtabs,
    sql_blobs: blob::SqlBlobs,
    transient_locks: BtreeLocks,
    transient_trees: Vec<Btree>,
    temp_spill: Arc<AtomicU64>,
}

impl ConnectionRuntime {
    fn open_with(run: impl FnOnce(&mut Lifecycle) -> OpenOutcome) -> RuntimeOpenOutcome {
        let mut lifecycle = Lifecycle::default();
        let outcome = run(&mut lifecycle);
        Self::from_open(outcome, lifecycle)
    }

    fn from_open(outcome: OpenOutcome, lifecycle: Lifecycle) -> RuntimeOpenOutcome {
        let mut opened = RuntimeOpenOutcome {
            code: outcome.code,
            connection: outcome.connection.map(|db| Self {
                catalog: Catalog::with_memory(db.memory.memory()),
                db,
                lifecycle,
                statements: Vec::new(),
                next_statement: 0,
                column_bytes: Vec::new(),
                reprepare: None,
                execution_depth: 0,
                active_writers: 0,
                internal_sql_exec: false,
                scoped_progress: None,
                scoped_function: None,
                scoped_preupdate: None,
                scoped_extension: None,
                prepare_admission_error: None,
                vtabs: RuntimeVtabs::default(),
                sql_blobs: blob::SqlBlobs::default(),
                transient_locks: BtreeLocks::default(),
                transient_trees: Vec::new(),
                temp_spill: Arc::default(),
            }),
        };
        if opened.code == ResultCode::OK {
            if let Some(runtime) = &mut opened.connection {
                if let Err(error) = runtime.install_runtime_modules() {
                    auto_extension_error(&mut runtime.db, &error);
                    opened.code = finish_open(&mut runtime.db, &mut runtime.lifecycle);
                }
            }
        }
        if opened.connection.as_ref().is_some_and(Self::is_closed) {
            opened.connection = None;
        }
        opened
    }

    /// Install a progress handler that can borrow the live connection during
    /// invocation. The C adapter uses this to admit nested API calls.
    pub fn set_scoped_progress_handler(
        &mut self,
        instructions: i32,
        callback: Option<impl Fn(&mut Self) -> bool + Send + Sync + 'static>,
    ) {
        self.db.hooks.progress_interrupt = None;
        self.scoped_progress = u32::try_from(instructions)
            .ok()
            .and_then(NonZeroU32::new)
            .zip(callback)
            .map(|(interval, callback)| (interval, Arc::new(callback) as ScopedProgress));
    }

    pub fn set_scoped_function_invoker(
        &mut self,
        invoke: impl Fn(&mut Self, &mut dyn FnMut() -> DbResult<()>) -> DbResult<()>
            + Send
            + Sync
            + 'static,
    ) {
        self.scoped_function = Some(Arc::new(invoke));
    }

    pub fn set_scoped_extension_invoker(
        &mut self,
        invoke: impl Fn(&mut Self, crate::loadext::PendingExtension) -> crate::loadext::ExtensionCompletion
            + Send
            + Sync
            + 'static,
    ) {
        self.scoped_extension = Some(Arc::new(invoke));
    }

    fn progress_interval(&self) -> Option<NonZeroU32> {
        if let Some((interval, _)) = &self.scoped_progress {
            return Some(*interval);
        }
        NonZeroU32::new(self.db.hooks.progress_interrupt.as_ref()?.0)
    }

    fn invoke_progress(&mut self) -> bool {
        if let Some((_, callback)) = &self.scoped_progress {
            let callback = Arc::clone(callback);
            return callback(self);
        }
        self.db
            .hooks
            .progress_interrupt
            .as_ref()
            .is_some_and(|(_, callback)| callback())
    }

    pub fn open(filename: Option<&[u8]>) -> RuntimeOpenOutcome {
        Self::open_with(|host| sqlite3_open(filename, host))
    }

    pub fn open_v2(filename: Option<&[u8]>, flags: u32, vfs: Option<&[u8]>) -> RuntimeOpenOutcome {
        Self::open_with(|host| sqlite3_open_v2(filename, flags, vfs, host))
    }

    pub fn open16(filename: Option<&[u8]>) -> RuntimeOpenOutcome {
        Self::open_with(|host| sqlite3_open16(filename, host))
    }

    pub fn begin_open_v2(
        filename: Option<&[u8]>,
        flags: u32,
        vfs: Option<&[u8]>,
        tokenizer: Option<Arc<dyn TokenizerSqlHost>>,
    ) -> RuntimeOpening {
        let mut lifecycle = Lifecycle::with_tokenizer(tokenizer);
        let (opened, defaults) = begin_open_database(
            filename,
            flags,
            vfs,
            &mut lifecycle,
            sqlite3_builtin_extensions,
        );
        RuntimeOpening::new(Self::from_open(opened, lifecycle), defaults)
    }

    pub fn begin_open16(
        filename: Option<&[u8]>,
        tokenizer: Option<Arc<dyn TokenizerSqlHost>>,
    ) -> RuntimeOpening {
        match open16_filename(filename) {
            Ok(filename) => RuntimeOpening {
                utf16: true,
                ..Self::begin_open_v2(Some(&filename), 6, None, tokenizer)
            },
            Err(error) => RuntimeOpening {
                outcome: RuntimeOpenOutcome {
                    code: error.code,
                    connection: None,
                },
                defaults: None,
                utf16: false,
            },
        }
    }

    pub fn connection(&self) -> &Connection {
        &self.db
    }

    /// Access connection configuration, diagnostics and registrations through
    /// the existing engine APIs. Close the runtime using its own close methods.
    pub fn connection_mut(&mut self) -> &mut Connection {
        &mut self.db
    }

    pub fn float_digits(&self) -> &ValueFloatDigits {
        &self.db.value_float_digits
    }

    pub fn main_schema_cookie(&self) -> i32 {
        self.catalog.main_schema_cookie()
    }

    fn expirable_statements(&mut self) -> impl Iterator<Item = ExpirableStatement<'_>> {
        self.statements
            .iter()
            .zip(&mut self.db.statements)
            .map(|(slot, state)| (slot.id, slot.databases, state))
    }

    pub fn test_expire_statements(&mut self, index: i32) -> DbResult<i32> {
        self.admit(|runtime| {
            let database_count = runtime.db.databases.len();
            sqlite3_test_control(TestControl::ExpireStatements {
                statements: &mut runtime.expirable_statements(),
                database_count,
                index,
            })
        })
    }

    pub fn db_status64(&mut self, op: i32, reset: bool) -> DbResult<(i64, i64)> {
        self.admit(|runtime| status::sqlite3_db_status64(runtime, op, reset))
    }

    pub fn set_authorizer(&mut self, callback: Option<Authorizer>) -> DbResult<()> {
        self.admit(|runtime| {
            runtime.check_exec_connection()?;
            let db = &mut runtime.db;
            compiler::auth::set_authorizer(&mut db.hooks, callback, |deferred| {
                StatementExpiration::expire_all(&mut db.statements, deferred);
            });
            Ok(())
        })
    }

    /// The caller must retain logical connection admission across all three
    /// stages, without retaining its runtime data guard during `initialize`.
    pub fn begin_extension_load(
        &mut self,
        file: &[u8],
        entry: Option<&[u8]>,
    ) -> DbResult<crate::loadext::PendingExtension> {
        self.admit(|runtime| crate::loadext::begin_adapter_load(&mut runtime.db, file, entry))
    }

    pub fn finish_extension_load(
        &mut self,
        completed: crate::loadext::ExtensionCompletion,
    ) -> DbResult<()> {
        self.admit(|runtime| crate::loadext::complete_adapter_load(&mut runtime.db, completed))
    }

    pub fn is_closed(&self) -> bool {
        self.db.view().open_state == OpenState::Closed
    }

    pub fn close(&mut self) -> ResultCode {
        self.close_runtime(false)
    }

    pub fn close_v2(&mut self) -> ResultCode {
        self.close_runtime(true)
    }

    pub fn backup_step(
        &mut self,
        source: &mut Self,
        backup: &mut ConnectionBackup,
        pages: i32,
    ) -> DbResult<storage::backup::BackupStep> {
        let mut reset = false;
        let result = backup.step_with_schema_reset(
            &mut self.db,
            &mut source.db,
            pages,
            &mut self.lifecycle,
            &mut reset,
        );
        if reset {
            self.admit(|runtime| {
                if let Err(error) = runtime
                    .reset_schema(None)
                    .and_then(|()| runtime.drain_vtab_disconnects())
                {
                    super::report(&error);
                }
            });
        }
        result
    }

    pub fn backup_finish(
        &mut self,
        source: &mut Self,
        backup: &mut Option<ConnectionBackup>,
    ) -> DbResult<()> {
        let live = backup.is_some();
        let result = ConnectionBackup::release(backup, &mut self.db, &mut source.db);
        if live && backup.is_none() {
            self.close_zombie();
            source.close_zombie();
        }
        result
    }

    fn close_runtime(&mut self, deferred: bool) -> ResultCode {
        self.admit(|runtime| {
            if !util::safety_check_sick_or_ok(runtime.db.state) {
                return ResultCode::MISUSE;
            }
            if runtime.vtabs.callback_depth != 0 && !runtime.has_external_statements() {
                runtime.db.set_error(ResultCode::BUSY, Some(b"virtual table callback is active"));
                return ResultCode::BUSY;
            }
            runtime.db.emit_trace(TraceEvent::Close(runtime.db.id), None);
            if runtime.vtabs.callback_depth == 0 {
                runtime.close_runtime_vtabs();
                if !super::connection_is_busy(&runtime.db) {
                    runtime.lifecycle.closing_vtabs = std::mem::take(&mut runtime.vtabs.registry);
                }
            }
            let code = close_after_trace(&mut runtime.db, &mut runtime.lifecycle, deferred);
            runtime.clear_closed_catalog();
            code
        })
    }

    fn clear_closed_catalog(&mut self) {
        if self.is_closed() {
            self.vtabs.release_modules();
            self.catalog = Catalog::default();
        }
    }

    fn close_zombie(&mut self) {
        if self.vtabs.callback_depth != 0 {
            return;
        }
        if self.db.state == OpenState::Zombie && !self.has_external_statements() {
            self.close_runtime_vtabs();
            if !super::connection_is_busy(&self.db) {
                self.lifecycle.closing_vtabs = std::mem::take(&mut self.vtabs.registry);
            }
        }
        sqlite3_leave_mutex_and_close_zombie(&mut self.db, &mut self.lifecycle);
        self.clear_closed_catalog();
    }

    fn has_external_statements(&self) -> bool {
        self.statements.iter().any(|slot| !slot.vtab_internal)
    }

    pub fn prepare(
        &mut self,
        sql: Option<&[u8]>,
        n_bytes: i32,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.prepare_with(|host| prepare::sqlite3_prepare(host, sql, n_bytes))
    }

    pub fn prepare_v2(
        &mut self,
        sql: Option<&[u8]>,
        n_bytes: i32,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.prepare_v3(sql, n_bytes, 0)
    }

    pub fn prepare_v3(
        &mut self,
        sql: Option<&[u8]>,
        n_bytes: i32,
        flags: u32,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.prepare_with(|host| prepare::sqlite3_prepare_v3(host, sql, n_bytes, flags))
    }

    pub fn prepare16(
        &mut self,
        sql: Option<&[u8]>,
        n_bytes: i32,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.prepare_with(|host| prepare::sqlite3_prepare16(host, sql, n_bytes))
    }

    pub fn prepare16_v3(
        &mut self,
        sql: Option<&[u8]>,
        n_bytes: i32,
        flags: u32,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.prepare_with(|host| prepare::sqlite3_prepare16_v3(host, sql, n_bytes, flags))
    }

    pub fn prepare16_v2(
        &mut self,
        sql: Option<&[u8]>,
        n_bytes: i32,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.prepare16_v3(sql, n_bytes, 0)
    }

    fn prepare_with(
        &mut self,
        compile: impl FnOnce(&mut Self) -> prepare::PrepareResult,
    ) -> Result<RuntimePrepared, PrepareError> {
        self.admit(|host| {
            let Prepared { code, tail } = compile(host)?;
            let statement = code.map(|code| host.register_statement(code)).transpose();
            match statement {
                Ok(statement) => Ok(RuntimePrepared { statement, tail }),
                Err(mut error) => {
                    error.code = host.publish_result(Some(&error), None);
                    Err(PrepareError {
                        error,
                        tail: Some(tail),
                        error_offset: None,
                    })
                }
            }
        })
    }

    fn new_statement(&mut self, code: PreparedCode) -> DbResult<Statement> {
        let next = self
            .next_statement
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "statement ID space exhausted"))?;
        self.db.statements.try_reserve(1)?;
        let id = StatementId(self.next_statement);
        let connection = self.db.id;
        let admission = self.db.locks.admission_handle();
        let transient = self.transient_locks.admission_handle();
        let scope = TreeScope::enter(&admission, &transient, self, DbMask::default())?;
        let metadata = code.metadata;
        let ready = code.into_ready(&NativeVm::new(
            self, scope, id, false, false, false, metadata,
        ))?;
        self.next_statement = next;
        self.db.statements.push(StatementExpiration::Current);
        Ok(Statement::new(id, connection, ready))
    }

    fn register_statement(&mut self, code: PreparedCode) -> DbResult<StatementId> {
        self.statements.try_reserve(1)?;
        let statement = self.new_statement(code)?;
        let id = statement.id;
        self.statements.push(StatementSlot {
            id,
            databases: statement.code.vm.program().metadata().databases,
            active: false,
            statement: Some(statement),
            checked_out_memory: 0,
            sql_row: None,
            vtab_internal: false,
            journal_deferred: None,
            scoped_scan: None,
        });
        Ok(id)
    }

    pub fn statement(&self, id: StatementId) -> DbResult<&Statement> {
        self.slot(id)
            .and_then(|i| self.statements[i].statement.as_ref())
            .ok_or_else(invalid_stmt)
    }

    /// Access a native statement with its scoped VM host. Return an owned
    /// result; the continuation is not borrowed while a callback runs.
    pub fn with_statement<T>(
        &mut self,
        id: StatementId,
        run: impl FnOnce(&mut Statement, &mut dyn vm::vdbeapi::StatementHost) -> DbResult<T>,
    ) -> DbResult<T> {
        self.operate(id, true, |mut statement, host| {
            let result = run(&mut statement, host);
            (Some(statement), result)
        })
    }

    fn slot(&self, id: StatementId) -> Option<usize> {
        self.statements
            .binary_search_by_key(&id.0, |slot| slot.id.0)
            .ok()
    }

    fn operate<T>(
        &mut self,
        id: StatementId,
        retire_on_finalize: bool,
        run: impl FnOnce(Statement, &mut NativeVm<'_, '_>) -> (Option<Statement>, DbResult<T>),
    ) -> DbResult<T> {
        self.operate_with_source(id, retire_on_finalize, None, run)
    }

    fn operate_with_source<T>(
        &mut self,
        id: StatementId,
        retire_on_finalize: bool,
        source: Option<(VirtualTableId, &mut dyn ScopedVtabSource)>,
        run: impl FnOnce(Statement, &mut NativeVm<'_, '_>) -> (Option<Statement>, DbResult<T>),
    ) -> DbResult<T> {
        let mut source = source;
        self.admit(|host| {
            let admission = host.db.locks.admission_handle();
            let transient = host.transient_locks.admission_handle();
            let i = host.slot(id).ok_or_else(invalid_stmt)?;
            let program = host.statement(id)?.code.vm.program();
            if let Some((table, _)) = &source {
                if let Some(scan) = &host.statements[i].scoped_scan {
                    if scan.table != *table {
                        return Err(invalid_stmt());
                    }
                } else {
                    execution::validate_scoped_scan(program, *table)?;
                }
            }
            let mask = program.metadata().lock_mask;
            let scope = TreeScope::enter(&admission, &transient, host, mask)?;
            if let Some((table, _)) = &source {
                host.statements[i].scoped_scan.get_or_insert(ScopedScan { table: *table, cursor: None });
            }
            let mut statement = host.statements[i]
                .statement
                .take()
                .ok_or_else(invalid_stmt)?;
            merge_expiration(&mut statement.expiration, host.db.statements[i]);
            let program = statement.code.vm.program();
            host.statements[i].checked_out_memory = statement.code.vm.statement_memory();
            let (journal, reader, writer, metadata) = (
                statement.code.uses_statement_journal,
                program.is_reader(),
                !program.read_only(),
                statement.code.metadata,
            );
            let was_active = statement.code.vm.is_active();
            let expiration_on_entry = statement.expiration;
            host.db.statements[i] = expiration_on_entry;
            let mut context = NativeVm::new(host, scope, id, journal, reader, writer, metadata);
            if let Some((_, source)) = &mut source {
                context.scoped_source = Some(&mut **source);
            }
            context.was_active = was_active;
            let (restored, result) = run(statement, &mut context);
            let active_flags = restored.as_ref().and_then(|statement| {
                let vm = &statement.code.vm;
                vm.is_active()
                    .then(|| (vm.program().is_reader(), !vm.program().read_only()))
            });
            context.account_continuation(active_flags);
            let metadata = context.metadata;
            drop(context);
            let i = host.slot(id).expect("active continuation retains its slot");
            if let Some(mut statement) = restored {
                if statement.expiration == expiration_on_entry {
                    // The running program may have explicitly cleared expiry (VRename).
                    statement.expiration = host.db.statements[i];
                }
                merge_expiration(&mut statement.expiration, host.db.statements[i]);
                host.db.statements[i] = statement.expiration;
                statement.code.metadata = metadata;
                host.statements[i].databases = statement.code.vm.program().metadata().databases;
                host.statements[i].statement = Some(statement);
            } else if retire_on_finalize {
                host.retire_statement(i);
            }
            let drained = host.drain_schema_resets(None);
            result.and_then(|value| drained.map(|()| value))
        })
        .inspect_err(|error| {
            if error.code == ResultCode::MISUSE {
                super::report(error);
            }
        })
    }

    pub fn step(&mut self, id: StatementId) -> DbResult<StepOutcome> {
        let result = self.with_statement(id, |statement, host| match statement.step(host)? {
            Step::Row(_) => Ok(StepOutcome::Row),
            Step::Done => Ok(StepOutcome::Done),
            Step::Busy(error) | Step::Reprepare(error) => Err(error),
        });
        self.clear_sql_row(id);
        self.mask_result(result)
    }

    /// C callbacks can enter this connection again, so leave a completed
    /// statement in its slot before handing a registered WAL hook to C.
    pub fn step_before_wal(&mut self, id: StatementId) -> DbResult<Option<StepOutcome>> {
        let result = self.operate(id, true, |mut statement, host| {
            let result = (|| match statement.step_before_wal(host)? {
                Some(Step::Row(_)) => Ok(Some(StepOutcome::Row)),
                Some(Step::Done) => Ok(Some(StepOutcome::Done)),
                Some(Step::Busy(error) | Step::Reprepare(error)) => Err(error),
                // An execution callback may have changed the WAL registration.
                None if !host.has_wal_hook() => {
                    statement.finish_wal_step_inline(host)?;
                    Ok(Some(StepOutcome::Done))
                }
                None => Ok(None),
            })();
            (Some(statement), result)
        });
        self.clear_sql_row(id);
        self.mask_result(result)
    }

    /// Drain committed frame counts in attachment order, reading the current
    /// registration each time because a previous callback may have changed it.
    pub fn next_step_wal_callback(
        &mut self,
        index: &mut usize,
        call_hook: bool,
    ) -> DbResult<Option<impl FnOnce() -> DbResult<()>>> {
        while *index < self.db.databases.len() {
            let current = *index;
            *index += 1;
            let Some(tree) = self.db.trees.get(current).and_then(Option::as_ref) else {
                continue;
            };
            let frames = transaction::take_wal_hook_frames(tree, &tree.enter(&self.db.locks)?)
                .unwrap_or_else(|error| {
                    super::report(&error);
                    0
                });
            if frames == 0 || !call_hook {
                continue;
            }
            let schema = &self.db.databases[current].schema_name;
            if let Some(hook) = self.db.hooks.wal.clone() {
                let schema = copy_bytes(schema)?;
                let db = self.db.id;
                return Ok(Some(move || hook(db, &schema, frames as i32)));
            }
            if let Some(threshold) = self.db.wal_auto_checkpoint {
                let schema = copy_bytes(schema)?;
                sqlite3_wal_default_hook(&mut self.db, &schema, frames as i32, threshold);
            }
        }
        Ok(None)
    }

    pub fn finish_step_wal(&mut self, id: StatementId, failure: Option<ResultCode>) -> DbResult<()> {
        let result = self.with_statement(id, |statement, host| {
            statement.finish_wal_step(host, failure)
        });
        self.mask_result(result)
    }

    pub fn reset(&mut self, id: StatementId) -> DbResult<()> {
        let result = self.with_statement(id, |statement, host| statement.reset(host));
        self.clear_sql_row(id);
        self.mask_result(result)
    }

    pub fn finalize(&mut self, id: StatementId) -> DbResult<()> {
        let result = self.finalize_statement(id);
        self.mask_result(result)
    }

    fn finalize_statement(&mut self, id: StatementId) -> DbResult<()> {
        self.finalize_unscoped(id, None)
    }

    /// Keep the statement registered until the caller has run any releases
    /// deferred by finalization. A zombie connection must not close before then.
    pub fn finalize_before_retire(
        &mut self,
        id: StatementId,
    ) -> (DbResult<()>, Option<FinalizedStatement>) {
        let mut finalized = None;
        let result = self.finalize_unscoped(id, Some(&mut finalized));
        (self.mask_result(result), finalized)
    }

    fn finalize_unscoped(
        &mut self,
        id: StatementId,
        finalized: Option<&mut Option<FinalizedStatement>>,
    ) -> DbResult<()> {
        self.check_unscoped_sql_cursor(id)?;
        self.operate(id, finalized.is_none(), |statement, host| {
            let result = statement.finalize(host);
            if let Some(finalized) = finalized {
                *finalized = Some(FinalizedStatement(id));
            }
            (None, result)
        })
    }

    pub fn retire_finalized(&mut self, finalized: FinalizedStatement) {
        self.admit(|runtime| {
            let slot = runtime.slot(finalized.0).expect("finalized statement retains its slot");
            debug_assert!(runtime.statements[slot].statement.is_none());
            runtime.retire_statement(slot);
        });
    }

    fn step_sql(
        &mut self,
        id: StatementId,
        source: Option<(VirtualTableId, &mut dyn ScopedVtabSource)>,
    ) -> DbResult<StepOutcome> {
        let mut row = Vec::new();
        let result = self.operate_with_source(id, true, source, |mut statement, host| {
            let result = (|| match statement.step(host)? {
                Step::Row(cells) => {
                    row.try_reserve_exact(cells.len())?;
                    for cell in cells {
                        row.push(cell.callback_value().copy_cell()?.into_value()?);
                    }
                    Ok(StepOutcome::Row)
                }
                Step::Done => Ok(StepOutcome::Done),
                Step::Busy(error) | Step::Reprepare(error) => Err(error),
            })();
            (Some(statement), result)
        });
        if let Some(slot) = self.slot(id) {
            self.statements[slot].sql_row = matches!(result, Ok(StepOutcome::Row)).then_some(row);
        }
        result
    }

    fn check_unscoped_sql_cursor(&self, id: StatementId) -> DbResult<()> {
        if self.slot(id).and_then(|i| self.statements[i].scoped_scan.as_ref())
            .is_some_and(|scan| scan.cursor.is_some())
        {
            return Err(DbError::new(ResultCode::MISUSE, "statement requires its scoped virtual-table source"));
        }
        Ok(())
    }

    fn retire_statement(&mut self, slot: usize) {
        self.statements.remove(slot);
        self.db.statements.remove(slot);
        self.close_zombie();
    }

    fn clear_sql_row(&mut self, id: StatementId) {
        if let Some(i) = self.slot(id) {
            self.statements[i].sql_row = None;
        }
    }

    fn mask_result<T>(&self, result: DbResult<T>) -> DbResult<T> {
        result.map_err(|mut error| {
            if !self.db.extended_results {
                error.code = error.code.primary();
            }
            error
        })
    }

    pub fn exec(
        &mut self,
        sql: Option<&[u8]>,
        callback: Option<&mut ExecCallback<'_, Self>>,
    ) -> DbResult<()> {
        sqlite3_exec(self, sql, callback)
    }

    fn statement_column_name(&self, statement: StatementId, column: usize) -> DbResult<&[u8]> {
        self.statement(statement)?
            .column_name(
                i32::try_from(column).map_err(|_| invalid_column())?,
                ColumnNameSlot::Name,
            )
            .ok_or_else(invalid_column)
    }

    fn admit<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let admission = sqlite3_db_mutex(&self.db).cloned();
        let _admission = admission.as_ref().map(MutexHandle::lock);
        run(self)
    }

    fn publish_result(&mut self, error: Option<&DbError>, offset: Option<usize>) -> ResultCode {
        let code = error.map_or(ResultCode::OK, |error| error.code);
        if let Some(error) = error {
            self.db.set_error(code, Some(error.message_bytes()));
        } else {
            util::error_clear(&mut self.db.error);
        }
        let code = self.db.api_exit(code);
        self.db.error.byte_offset = if error.is_none() || code == ResultCode::NOMEM {
            ErrorOffset::Unknown
        } else {
            offset.map_or(ErrorOffset::Unknown, ErrorOffset::Located)
        };
        code
    }

    fn column_bytes(
        &mut self,
        id: StatementId,
        column: usize,
        blob: bool,
    ) -> DbResult<Option<&[u8]>> {
        let column = i32::try_from(column).map_err(|_| invalid_column())?;
        let result = self.with_statement(id, |stmt, host| {
            let bytes = if blob {
                stmt.column_blob(host, column)?
            } else {
                stmt.column_text(host, column, Encoding::Utf8)?
            };
            bytes.map(copy_bytes).transpose()
        });
        match result {
            Ok(Some(bytes)) => {
                self.column_bytes = bytes;
                Ok(Some(&self.column_bytes))
            }
            Ok(None) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

impl Drop for ConnectionRuntime {
    fn drop(&mut self) {
        while let Some(slot) = self.statements.iter().rfind(|slot| !slot.vtab_internal) {
            let id = slot.id;
            if let Err(error) = self.finalize(id) {
                super::report(&error);
            }
            if self.slot(id).is_some() {
                break;
            }
        }
        if matches!(self.db.view().open_state, OpenState::Open | OpenState::Sick) {
            let code = self.close_v2();
            if code != ResultCode::OK {
                super::report(&DbError::new(code, sqlite3_errstr(code)));
            }
        }
    }
}

fn invalid_stmt() -> DbError {
    DbError::new(ResultCode::MISUSE, "invalid or active prepared statement")
}

fn merge_expiration(state: &mut StatementExpiration, incoming: StatementExpiration) {
    if incoming == StatementExpiration::Immediate
        || (*state == StatementExpiration::Current
            && incoming == StatementExpiration::BeforeRestart)
    {
        *state = incoming;
    }
}

fn invalid_column() -> DbError {
    DbError::new(ResultCode::RANGE, "column index out of range")
}

fn unsupported(effect: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, effect)
}

impl ConnectionStatus for ConnectionRuntime {
    fn lookaside_status(&mut self, reset: bool) -> (u32, u32) {
        self.db.memory().lookaside_status(reset)
    }

    fn lookaside_event(&mut self, event: LookasideEvent, reset: bool) -> u32 {
        self.db.memory().lookaside_event(event, reset)
    }

    fn visit_pagers(
        &mut self,
        temp_only: bool,
        mut visit: impl FnMut(&mut dyn PagerStatus),
    ) -> DbResult<()> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        let trees = if temp_only {
            let temp = DbId::TEMP.index();
            self.db.trees.get(temp..=temp).unwrap_or_default()
        } else {
            self.db.trees.as_slice()
        };
        for tree in trees.iter().flatten() {
            mutation::with_pager_status(tree, &guard, &mut visit)?;
        }
        Ok(())
    }

    fn schema_allocations(&self, measure: &mut AllocationMeasure<'_>) -> DbResult<()> {
        let admission = self.db.locks.admission_handle();
        let _guard = admission.enter_all()?;
        self.catalog.measure_allocations(measure);
        Ok(())
    }

    fn statement_allocations(&self, measure: &mut AllocationMeasure<'_>) {
        for slot in &self.statements {
            let bytes = slot.statement.as_ref().map_or(slot.checked_out_memory, |statement| {
                statement.code.vm.statement_memory()
            });
            measure.add_bytes(bytes as i32);
        }
    }

    fn deferred_fk_counts(&self) -> (i64, i64) {
        (self.db.deferred_constraints, self.db.deferred_immediate_constraints)
    }

    fn temp_spill_bytes(&mut self, reset: bool) -> u64 {
        if reset {
            self.temp_spill.swap(0, Relaxed)
        } else {
            self.temp_spill.load(Relaxed)
        }
    }
}

impl ExecHost for ConnectionRuntime {
    fn with_exec<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.admit(run)
    }

    fn check_exec_connection(&self) -> DbResult<()> {
        if self.db.view().open_state == OpenState::Open {
            Ok(())
        } else {
            let error = DbError::new(ResultCode::MISUSE, "connection is not open");
            super::report(&error);
            Err(error)
        }
    }

    fn clear_exec_error(&mut self) {
        util::error_clear(&mut self.db.error);
    }

    fn exec_api_exit(&mut self, error: Option<DbError>) -> DbResult<()> {
        let offset = match self.db.error.byte_offset {
            ErrorOffset::Located(n) => Some(n),
            _ => None,
        };
        let code = self.publish_result(error.as_ref(), offset);
        if code == ResultCode::NOMEM {
            Err(out_of_memory())
        } else {
            error.map_or(Ok(()), |mut error| {
                error.code = code;
                Err(error)
            })
        }
    }

    fn set_exec_code(&mut self, code: ResultCode) {
        self.db.error.code = code;
    }

    fn prepare_exec(&mut self, sql: &[u8]) -> DbResult<(Option<StatementId>, usize)> {
        // Legacy exec uses saved SQL so the VM can reprepare a stale program.
        self.prepare_v2(Some(sql), -1)
            .map(|p| (p.statement, p.tail))
            .map_err(|error| error.error)
    }

    fn step_exec(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
        self.step(statement)
    }

    fn finish_exec(&mut self, statement: StatementId) -> DbResult<()> {
        // exec applies the public error mask after publishing the detailed result.
        self.finalize_statement(statement)
    }

    fn exec_column_count(&self, statement: StatementId) -> usize {
        self.statement(statement)
            .map_or(0, |stmt| stmt.column_count() as usize)
    }

    fn exec_column_name(&mut self, statement: StatementId, column: usize) -> DbResult<&[u8]> {
        self.statement_column_name(statement, column)
    }

    fn exec_column_text(
        &mut self,
        statement: StatementId,
        column: usize,
    ) -> DbResult<Option<&[u8]>> {
        self.column_bytes(statement, column, false)
    }

    fn empty_result_callbacks(&self) -> bool {
        self.db.flags.contains(ConnectionFlags::NULL_CALLBACK)
    }
}

impl SqlHost for ConnectionRuntime {
    fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
        if self.vtabs.callback_depth != 0 {
            return self.prepare_virtual_table_sql(sql, flags);
        }
        self.prepare_v3(Some(sql), -1, flags.0)
            .map(|p| p.statement)
            .map_err(|e| e.error)
    }

    fn bind(
        &mut self,
        statement: StatementId,
        parameter: VariableNumber,
        value: &Value,
    ) -> DbResult<()> {
        let value = Mem::from_value(value.clone(), self.value_settings());
        self.with_statement(statement, |stmt, host| {
            stmt.bind_value(host, i32::from(parameter), &value)
        })
    }

    fn step(&mut self, id: StatementId) -> DbResult<StepOutcome> {
        self.check_unscoped_sql_cursor(id)?;
        self.step_sql(id, None)
    }

    fn step_with_vtab_source(
        &mut self,
        id: StatementId,
        table: VirtualTableId,
        source: &mut dyn ScopedVtabSource,
    ) -> DbResult<StepOutcome> {
        self.step_sql(id, Some((table, source)))
    }

    fn finalize_with_vtab_source(
        &mut self,
        id: StatementId,
        table: VirtualTableId,
        source: &mut dyn ScopedVtabSource,
    ) -> DbResult<()> {
        self.operate_with_source(id, true, Some((table, source)), |statement, host| (None, statement.finalize(host)))
    }

    fn column(&self, id: StatementId, column: usize) -> DbResult<&Value> {
        self.slot(id)
            .and_then(|i| self.statements[i].sql_row.as_ref())
            .and_then(|row| row.get(column))
            .ok_or_else(invalid_column)
    }

    fn column_value(
        &self,
        id: StatementId,
        column: usize,
    ) -> DbResult<core::sqliteint::FunctionValue<'_>> {
        self.statement(id)?.borrow_column_value(column)
    }

    fn column_blob(&mut self, id: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
        self.column_bytes(id, column, true)
    }

    fn column_text(&mut self, id: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
        self.column_bytes(id, column, false)
    }

    fn reset(&mut self, id: StatementId) -> DbResult<()> {
        let result = self.with_statement(id, |statement, host| statement.reset(host));
        self.clear_sql_row(id);
        result
    }

    fn clear_bindings(&mut self, id: StatementId) -> DbResult<()> {
        self.with_statement(id, |stmt, _| stmt.clear_bindings())
    }

    fn finalize(&mut self, id: StatementId) -> DbResult<()> {
        self.finalize_statement(id)
    }

    fn changes(&self) -> i64 {
        self.db.changes.get()
    }
    fn last_insert_rowid(&self) -> i64 {
        self.db.last_rowid
    }
    fn set_last_insert_rowid(&mut self, rowid: i64) {
        self.db.last_rowid = rowid;
    }

    fn blob_open(
        &mut self,
        db: &[u8],
        table: &[u8],
        column: &[u8],
        rowid: i64,
        mode: BlobMode,
    ) -> DbResult<BlobId> {
        self.open_sql_blob(db, table, column, rowid, mode)
    }
    fn blob_reopen(&mut self, id: BlobId, rowid: i64) -> DbResult<()> {
        self.with_sql_blob(id, |runtime, blob| {
            vdbeblob::sqlite3_blob_reopen(runtime, blob.as_mut(), rowid)
        })
    }
    fn blob_size(&self, id: BlobId) -> DbResult<usize> {
        self.sql_blob_size(id)
    }
    fn blob_read(&mut self, id: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
        let (offset, count) = blob::io_range(offset, output.len())?;
        self.with_sql_blob(id, |runtime, blob| {
            vdbeblob::sqlite3_blob_read(runtime, blob.as_mut(), output, count, offset)
        })
    }
    fn blob_write(&mut self, id: BlobId, offset: usize, input: &[u8]) -> DbResult<()> {
        let (offset, count) = blob::io_range(offset, input.len())?;
        self.with_sql_blob(id, |runtime, blob| {
            vdbeblob::sqlite3_blob_write(runtime, blob.as_mut(), input, count, offset)
        })
    }
    fn blob_close(&mut self, id: BlobId) -> DbResult<()> {
        self.with_sql_blob(id, vdbeblob::sqlite3_blob_close)
    }
}

fn invalid_blob() -> DbError {
    DbError::new(ResultCode::MISUSE, "invalid incremental BLOB handle")
}

impl ImposterHost for ConnectionRuntime {
    fn databases(&self) -> &[Db] {
        &self.db.databases
    }

    fn schema_init(&mut self) -> &mut SchemaInitInfo {
        &mut self.db.schema_load
    }

    fn reset_all_schemas(&mut self) -> DbResult<()> {
        self.request_schema_reset(None, None)
    }
}

impl ConnectionRuntime {
    fn value_settings(&self) -> ValueSettings {
        ValueSettings {
            length_limit: self.db.limits[0] as usize,
            float_digits: self.float_digits().get(),
        }
    }

    fn reprepare_statement(
        &mut self,
        id: StatementId,
        input: vm::vdbeaux::part_02::ReprepareInput<'_>,
        bindings: &[Mem<'static>],
        explain: Option<vm::vdbeint::ExplainMode>,
    ) -> DbResult<PreparedCode> {
        let mut retained = Vec::new();
        retained.try_reserve_exact(bindings.len())?;
        for binding in bindings {
            let mut cell = Mem::default();
            cell.copy_from(binding)?;
            retained.push(cell);
        }
        let prior = self.reprepare.replace((id, retained));
        let result = prepare::sqlite3_reprepare(self, id, input, explain);
        self.reprepare = prior;
        result
    }
}
