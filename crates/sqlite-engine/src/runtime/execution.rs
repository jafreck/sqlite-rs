use super::virtual_tables::RuntimeVtabFilterHost;
use super::{copy_bytes, unsupported, ConnectionRuntime};
use crate::attach::is_attachment_scalar;
use crate::callback::{ConnectionCollations, OwnedCollation};
use crate::main::part_01::{report, rollback_all_before_hook, run_wal_hook, sqlite3_close_savepoints};
use crate::prepare::{self, PrepareHost, SchemaLoadHost};
use crate::vtab;
use crate::vtab::VtabHost;
use compiler::alter::{invoke_alter_scalar, AlterRuntime};
use compiler::CompileHost;
use core::malloc::ConnectionMemory;
use core::sqliteint::*;
use core::vdbemem::{FunctionHost, Mem, ScalarInvocation};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::ffi::OsStr;
use std::num::{NonZeroU16, NonZeroU32};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::Arc;
use storage::btmutex::{BtreeAdmission, BtreeGuard, BtreeId};
use storage::btree::{mutation, transaction, BtCursor, Btree, BtreePayload, TransactionRequest};
use storage::pager::{ClosePolicy, PagerFilenames, PAGER_SYNCHRONOUS_OFF};
use vfs::os::{self, Access, OpenFlags, OsFile, SyncFlags, Vfs};
use vm::exec::exit::AbortError;
use vm::exec::sorter_index_schema::{
    DdlActivity, DeferredForeignKeys, IndexAccess, IndexFallback, IndexRecords, IndexSourceRun,
    IntegrityAccess, SchemaObject, SorterIndexSchemaHost, SqlExecOptions,
};
use vm::exec::transaction_cursor::{
    AdmittedTree, AutocommitChange, ChangeSite, PreUpdateInput, PreUpdateInsert, PreUpdateRecord,
    TransactionCursorServices, TransactionState,
};
use vm::vdbe::VmFinalizationHost;
use vm::vdbe::{
    BtreeSource, FinalizationRun, FunctionServices, HaltContext, HaltOutcome, LockedRun,
    Trace, TransactionCursorHost, TriggerCounters, VirtualCursorId, VirtualInRun,
    VirtualTransaction, VmHost, VmSite, VmState,
};
use vm::vdbeapi::StatementHost;
use vm::vdbeaux::part_01::{
    self as vdbeaux, CommitDatabase, CommitServices, PreparedCode, ReadyStatement, SuperJournalCollision,
    SuperJournalFile,
};
use vm::vdbeaux::part_02::{
    compare_collated_text, ReprepareInput, StatementExpiration, StatementMetadata,
};
use vm::vdbeint::{ExplainMode, IndexSorterCursor, SorterHost};
use vm::P4;

pub(super) struct NativeVm<'a, 'guard> {
    runtime: &'a mut ConnectionRuntime,
    scope: TreeScope<'guard>,
    id: StatementId,
    journal: bool,
    reader: bool,
    writer: bool,
    pub(super) metadata: StatementMetadata,
    pub(super) was_active: bool,
    entering: bool,
    transaction: Option<TransactionState>,
    auto_commit: Option<AutocommitChange>,
    clock: Option<Box<dyn FnMut() -> Option<i64>>>,
    pub(super) scoped_source: Option<&'a mut dyn ScopedVtabSource>,
}

pub(super) fn validate_scoped_scan(program: &vm::Program, table: VirtualTableId) -> DbResult<()> {
    if program.read_only() && program.instructions().iter().filter(|op| {
        op.opcode == vm::Opcode::VOpen && matches!(op.p4, P4::VirtualTable(id) if id == table)
    }).count() == 1 {
        Ok(())
    } else {
        Err(DbError::new(ResultCode::MISUSE, "statement does not scan the scoped virtual table once"))
    }
}

struct VtabFilterScope<'a, 'run, 'runtime, 'guard> {
    host: &'a mut NativeVm<'runtime, 'guard>,
    read: &'a mut VirtualInRun<'run>,
}

impl RuntimeVtabFilterHost for VtabFilterScope<'_, '_, '_, '_> {
    fn runtime(&mut self) -> &mut ConnectionRuntime {
        self.host.runtime
    }

    fn in_value(
        &mut self,
        argument: &Mem<'static>,
        first: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<bool> {
        (self.read)(self.host, argument, first, output)
    }
}

pub(super) struct TreeScope<'a> {
    admission: &'a BtreeAdmission,
    guard: Option<BtreeGuard<'a>>,
    mask: DbMask,
    transient: &'a BtreeAdmission,
    transient_guard: Option<BtreeGuard<'a>>,
}

impl<'a> TreeScope<'a> {
    pub(super) fn enter(
        admission: &'a BtreeAdmission,
        transient: &'a BtreeAdmission,
        runtime: &ConnectionRuntime,
        mask: DbMask,
    ) -> DbResult<Self> {
        Ok(Self {
            admission,
            guard: Some(Self::selected(admission, runtime, mask)?),
            mask,
            transient,
            transient_guard: None,
        })
    }

    fn selected(
        admission: &'a BtreeAdmission,
        runtime: &ConnectionRuntime,
        mask: DbMask,
    ) -> DbResult<BtreeGuard<'a>> {
        let mut trees = Vec::new();
        trees.try_reserve_exact(runtime.db.trees.len())?;
        for (index, tree) in runtime.db.trees.iter().enumerate() {
            if let Some(tree) = tree {
                let db = DbId::new(index as u8).expect("installed database slot");
                if mask.test(db) || !mutation::is_sharable(tree) {
                    trees.push(tree);
                }
            }
        }
        admission.enter(&trees)
    }

    fn guard(&self) -> &BtreeGuard<'a> {
        self.guard
            .as_ref()
            .expect("B-tree operations require native VM admission")
    }

    fn transient_guard(&self) -> DbResult<&BtreeGuard<'a>> {
        self.transient_guard.as_ref().ok_or_else(|| {
            DbError::new(ResultCode::INTERNAL, "transient B-tree is not admitted")
        })
    }
}

fn missing_transient() -> DbError {
    DbError::new(ResultCode::INTERNAL, "transient B-tree is not installed")
}

impl<'a, 'guard> NativeVm<'a, 'guard> {
    pub(super) fn has_wal_hook(&self) -> bool {
        self.runtime.db.hooks.wal.is_some()
    }

    fn with_released_btrees<T>(
        &mut self,
        run: impl FnOnce(&mut ConnectionRuntime) -> DbResult<T>,
    ) -> DbResult<T> {
        drop(self.scope.guard.take());
        let result = run(self.runtime);
        // Connection admission remains held while the operation changes the tree set.
        let reopened = TreeScope::selected(self.scope.admission, self.runtime, self.scope.mask);
        match reopened {
            Ok(guard) => {
                self.scope.guard = Some(guard);
                result
            }
            Err(error) => {
                // Leave a valid admission for error cleanup even if selecting the set ran out of memory.
                self.scope.guard = Some(self.scope.admission.enter_all().expect("connection remains admitted"));
                Err(result.err().unwrap_or(error))
            }
        }
    }

    pub(super) fn new(
        runtime: &'a mut ConnectionRuntime,
        scope: TreeScope<'guard>,
        id: StatementId,
        journal: bool,
        reader: bool,
        writer: bool,
        metadata: StatementMetadata,
    ) -> Self {
        let clock = runtime.db.vfs.clone().map(|vfs| {
            Box::new(move || vfs::os::os_current_time_int64(vfs.as_ref()).ok())
                as Box<dyn FnMut() -> _>
        });
        Self {
            runtime,
            scope,
            id,
            journal,
            reader,
            writer,
            metadata,
            was_active: false,
            entering: false,
            transaction: None,
            auto_commit: None,
            clock,
            scoped_source: None,
        }
    }

    fn scoped_scan(&self) -> Option<&super::ScopedScan> {
        self.runtime.statements[self.runtime.slot(self.id)?].scoped_scan.as_ref()
    }

    fn scoped_cursor(&self, id: VirtualCursorId) -> Option<bool> {
        let (cursor, eof) = self.scoped_scan()?.cursor?;
        (id == cursor).then_some(eof)
    }

    fn update_scoped_cursor(&mut self, id: VirtualCursorId, eof: bool) {
        let i = self.runtime.slot(self.id).expect("executing statement");
        self.runtime.statements[i].scoped_scan.as_mut().expect("scoped scan").cursor = Some((id, eof));
    }

    fn sync_transaction(&mut self) {
        let db = &mut self.runtime.db;
        if let Some(state) = self.transaction.take() {
            db.auto_commit = state.autocommit;
            db.transaction_savepoint = state.transaction_savepoint;
            db.savepoints = state.savepoints;
            db.statement_savepoints = state.statements;
            (db.deferred_constraints, db.deferred_immediate_constraints) =
                state.foreign_keys.counts();
            if state.schema_changed {
                db.db_flags.insert(DbFlags::SCHEMA_CHANGE);
            }
        }
    }

    fn other_reader(&self) -> bool {
        self.runtime.db.read_statements
            > u32::from(self.reader && (self.was_active || self.entering))
    }

    fn count_execution(&mut self, active: bool) {
        if let Some(slot) = self.runtime.slot(self.id) {
            self.runtime.statements[slot].active = active;
        }
        let db = &mut self.runtime.db;
        if active {
            db.active_statements += 1;
            db.read_statements += u32::from(self.reader);
            self.runtime.active_writers += u32::from(self.writer);
        } else {
            db.active_statements -= 1;
            db.read_statements -= u32::from(self.reader);
            self.runtime.active_writers -= u32::from(self.writer);
        }
    }

    pub(super) fn account_continuation(&mut self, flags: Option<(bool, bool)>) {
        if flags == self.was_active.then_some((self.reader, self.writer)) {
            return;
        }
        if self.was_active {
            self.count_execution(false);
        }
        self.was_active = flags.is_some();
        if let Some((reader, writer)) = flags {
            self.reader = reader;
            self.writer = writer;
            self.count_execution(true);
        }
    }

    fn admitted_tree(&self, source: BtreeSource) -> DbResult<AdmittedTree<'_>> {
        match source {
            BtreeSource::Database(db) => Ok((self.runtime.tree(db)?, self.scope.guard())),
            BtreeSource::Transient(id) => {
                let tree = self.runtime.transient_trees.iter().find(|tree| tree.id() == id)
                    .ok_or_else(missing_transient)?;
                Ok((tree, self.scope.transient_guard()?))
            }
        }
    }

    fn close_journal(&mut self, token: NonZeroU32, rollback: bool) -> DbResult<()> {
        self.sync_transaction();
        let db = &mut self.runtime.db;
        let index = i32::try_from(token.get() - 1)
            .map_err(|_| unsupported("invalid statement savepoint"))?;
        let mut trees = Vec::new();
        trees.try_reserve_exact(db.trees.len())?;
        trees.extend(db.trees.iter().flatten().filter(|tree| {
            mutation::transaction_state(Some(tree)) == storage::btree::TransactionState::Write
        }));
        let guard = self.scope.admission.enter(&trees)?;
        let mut result = Ok(());
        for tree in trees {
            let status = (|| {
                if rollback {
                    transaction::savepoint(tree, &guard, SavepointOp::Rollback, index)?;
                }
                transaction::savepoint(tree, &guard, SavepointOp::Release, index)
            })();
            result = result.and(status);
        }
        db.statement_savepoints = db.statement_savepoints.saturating_sub(1);
        if result.is_ok() {
            if rollback {
                result = vtab::sqlite3_vtab_savepoint(self.runtime, SavepointOp::Rollback, index);
            }
            result = result.and_then(|()| {
                vtab::sqlite3_vtab_savepoint(self.runtime, SavepointOp::Release, index)
            });
        }
        let saved = self
            .runtime
            .slot(self.id)
            .and_then(|i| self.runtime.statements[i].journal_deferred.take());
        if let Some(counts) = saved.filter(|_| rollback) {
            let db = &mut self.runtime.db;
            (db.deferred_constraints, db.deferred_immediate_constraints) = counts;
        }
        result
    }

    fn commit(&mut self, keep_read: bool, message: &mut Option<Cow<'static, [u8]>>) -> DbResult<()> {
        if self.runtime.db.flags.contains(ConnectionFlags::CORRUPT_READONLY) {
            return Err(DbError::new(ResultCode::CORRUPT, "database disk image is malformed"));
        }
        vdbeaux::commit_with_statement_message(
            &mut LiveCommit {
                runtime: self.runtime,
                admission: self.scope.admission,
                guard: None,
                statement: self.id,
                keep_read,
                databases: std::array::from_fn(|_| None),
                main: None,
                random_error: None,
            },
            message,
        )?;
        let db = &mut self.runtime.db;
        db.deferred_constraints = 0;
        db.deferred_immediate_constraints = 0;
        db.flags.remove(ConnectionFlags::DEFER_FOREIGN_KEYS);
        Ok(())
    }

    fn rollback(&mut self, code: ResultCode) {
        self.sync_transaction();
        let runtime = &mut *self.runtime;
        let changed = runtime.db.db_flags.contains(DbFlags::SCHEMA_CHANGE);
        let run_hook = rollback_all_before_hook(&mut runtime.db, code, &mut runtime.lifecycle);
        if let Err(error) = vtab::sqlite3_vtab_rollback(runtime) {
            report(&error);
        }
        if changed {
            if let Err(error) = runtime.reset_schema(None) {
                report(&error);
            }
        }
        if run_hook {
            if let Some(callback) = runtime.db.hooks.rollback.clone() {
                callback();
            }
        }
    }

    fn rollback_and_close_savepoints(&mut self) {
        self.rollback(ResultCode(ResultCode::ABORT.0 | (2 << 8)));
        sqlite3_close_savepoints(&mut self.runtime.db);
        self.runtime.db.auto_commit = true;
    }
}

struct LiveCommit<'a, 'guard> {
    runtime: &'a mut ConnectionRuntime,
    admission: &'guard BtreeAdmission,
    guard: Option<BtreeGuard<'guard>>,
    statement: StatementId,
    keep_read: bool,
    databases: [Option<(CommitDatabase, Arc<PagerFilenames>)>; SQLITE_MAX_DB],
    main: Option<Arc<PagerFilenames>>,
    random_error: Option<DbError>,
}

impl LiveCommit<'_, '_> {
    fn vfs(&self) -> DbResult<&dyn Vfs> {
        self.runtime.db.vfs.as_deref().ok_or_else(|| {
            DbError::new(ResultCode::INTERNAL, "connection has no VFS for super-journal")
        })
    }
}

struct LiveSuperJournal(OsFile);

impl SuperJournalFile for LiveSuperJournal {
    fn write(&mut self, offset: u64, data: &[u8]) -> DbResult<()> {
        self.0.write(offset, data)
    }

    fn is_sequential(&self) -> bool {
        const IOCAP_SEQUENTIAL: u32 = 0x0400;
        self.0.device_characteristics() & IOCAP_SEQUENTIAL != 0
    }

    fn sync_normal(&mut self) -> DbResult<()> {
        self.0.sync(SyncFlags::NORMAL)
    }

    fn close(self) -> DbResult<()> {
        self.0.close_free();
        Ok(())
    }
}

impl CommitServices for LiveCommit<'_, '_> {
    type Journal = LiveSuperJournal;

    fn virtual_sync(&mut self, message: &mut Option<Cow<'static, [u8]>>) -> DbResult<()> {
        vtab::sqlite3_vtab_sync_with_message(self.runtime, self.statement, message)?;
        // xSync may attach a database that was not in the VM's original admission.
        let db = &self.runtime.db;
        self.main = db.trees[DbId::MAIN.index()].as_ref().map(Btree::pager_filenames).transpose()?;
        let mut trees = Vec::new();
        trees.try_reserve_exact(db.trees.len())?;
        trees.extend(db.trees.iter().flatten().filter(|tree| {
            mutation::transaction_state(Some(tree)) != storage::btree::TransactionState::None
        }));
        let guard = self.admission.enter(&trees)?;
        for (index, tree) in db.trees.iter().enumerate() {
            if let Some(tree) = tree.as_ref().filter(|tree| {
                mutation::transaction_state(Some(tree)) != storage::btree::TransactionState::None
            }) {
                let pager = mutation::pager_diagnostics(tree, &guard)?;
                self.databases[index] = Some((
                    CommitDatabase {
                        transaction: mutation::transaction_state(Some(tree)),
                        journal_mode: pager.journal_mode,
                        synchronous: db.databases[index].safety_level != PAGER_SYNCHRONOUS_OFF,
                        in_memory: pager.is_memdb,
                    },
                    tree.pager_filenames()?,
                ));
            }
        }
        self.guard = Some(guard);
        Ok(())
    }

    fn virtual_commit(&mut self) {
        if let Err(error) = vtab::sqlite3_vtab_commit(self.runtime) {
            report(&error);
        }
    }

    fn database(&self, db: DbId) -> Option<CommitDatabase> {
        self.databases[db.index()].as_ref().map(|(state, _)| *state)
    }

    fn exclusive_lock(&mut self, db: DbId) -> DbResult<()> {
        let connection = &mut self.runtime.db;
        let tree = connection.trees[db.index()].as_ref().expect("commit participant");
        let guard = self.guard.as_ref().expect("commit admission established by xSync");
        transaction::exclusive_lock(tree, guard, Some(&mut connection.busy))
    }

    fn commit_hook_vetoed(&mut self) -> bool {
        self.runtime.db.hooks.commit_veto.as_ref().is_some_and(|hook| hook())
    }

    fn phase_one(&mut self, db: DbId, super_journal: Option<&FileName>) -> DbResult<()> {
        let connection = &mut self.runtime.db;
        let tree = connection.trees[db.index()].as_ref().expect("commit participant");
        let guard = self.guard.as_ref().expect("commit admission established by xSync");
        let mut options = transaction::CommitOptions {
            busy: Some(&mut connection.busy),
            keep_read: self.keep_read,
            ..Default::default()
        };
        transaction::commit_phase_one(tree, guard, super_journal, &mut options)
    }

    fn phase_two(&mut self, db: DbId, cleanup: bool) -> DbResult<()> {
        let tree = self.runtime.db.trees[db.index()].as_mut().expect("commit participant");
        let guard = self.guard.as_ref().expect("commit admission established by xSync");
        transaction::commit_phase_two(tree, guard, cleanup, self.keep_read)
    }

    fn main_filename(&self) -> Option<&FileName> {
        self.main.as_ref()?.database()
    }

    fn journal_filename(&self, db: DbId) -> Option<&FileName> {
        self.databases[db.index()].as_ref()?.1.journal()
    }

    fn random_u32(&mut self) -> u32 {
        let mut random = [0; 4];
        self.random_error = self.vfs().and_then(|vfs| {
            core::random::sqlite3_randomness(Some(&os::VfsEntropy(vfs)), Some(&mut random))
        }).err();
        u32::from_ne_bytes(random)
    }

    fn adjust_super_journal_suffix(&self, _: &mut Vec<u8>) {
        // The default Unix build does not enable SQLITE_ENABLE_8_3_NAMES.
    }

    fn super_journal_exists(&mut self, name: &FileName) -> DbResult<bool> {
        if let Some(error) = self.random_error.take() {
            return Err(error);
        }
        os::os_access(self.vfs()?, Path::new(OsStr::from_bytes(&name.path)), Access::Exists)
    }

    fn open_super_journal(&mut self, name: &FileName) -> DbResult<Self::Journal> {
        let (file, _) = os::os_open(
            self.vfs()?,
            Some(name),
            OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE | OpenFlags::SUPER_JOURNAL,
        )?;
        Ok(LiveSuperJournal(file))
    }

    fn delete_super_journal(&mut self, name: &FileName, sync_directory: bool) -> DbResult<()> {
        os::os_delete(self.vfs()?, Path::new(OsStr::from_bytes(&name.path)), sync_directory)
    }

    fn report_super_journal_collision(&mut self, path: &FileName, action: SuperJournalCollision) {
        let format = match action {
            SuperJournalCollision::Retry => b"MJ collide: %s".as_slice(),
            SuperJournalCollision::Remove => b"MJ delete: %s".as_slice(),
        };
        let _ = core::printf::sqlite3_log(
            ResultCode::FULL,
            format,
            &[core::printf::PrintfArg::Text(Some(&path.path))],
            &mut core::printf::PrintfContext::default(),
        );
    }

    fn report_cleanup_error(&mut self, error: &DbError) {
        report(error);
    }
}

impl Drop for NativeVm<'_, '_> {
    fn drop(&mut self) {
        self.sync_transaction();
    }
}

impl AlterRuntime for NativeVm<'_, '_> {
    fn with_authorizer_suspended_schema<T>(
        &mut self,
        lock_all: bool,
        inspect: impl FnOnce(&mut dyn CompileHost) -> DbResult<T>,
    ) -> DbResult<T> {
        let _all_trees = if lock_all {
            Some(self.scope.admission.enter_all()?)
        } else {
            None
        };
        self.runtime
            .with_schema_authorizer_disabled(|runtime| inspect(runtime))
    }

    fn with_authorizer_suspended_sql<T>(
        &mut self,
        execute: impl FnOnce(&mut dyn SqlHost) -> DbResult<T>,
    ) -> DbResult<T> {
        self.runtime
            .with_schema_authorizer_disabled(|runtime| execute(runtime))
    }

    fn has_deferred_foreign_key_violations(&self) -> bool {
        let db = &self.runtime.db;
        vm::vdbeaux::part_01::check_fk_deferred((
            db.deferred_constraints,
            db.deferred_immediate_constraints,
        ))
        .is_err()
    }
}

impl VmHost for NativeVm<'_, '_> {
    fn interrupt_flag(&self) -> &InterruptFlag {
        &self.runtime.db.interrupt
    }
    fn once_reset_threshold(&self) -> i32 {
        core::global::SQLITE3_CONFIG
            .read()
            .expect("SQLite configuration lock")
            .once_reset_threshold
    }
    fn connection_memory(&self) -> Option<ConnectionMemory> {
        Some(self.runtime.db.memory.memory())
    }
    fn capture_system_error(&mut self, code: ResultCode) {
        self.runtime.system_error(code);
    }
    fn report_corrupt_filesystem(&mut self) {
        crate::main::part_02::corrupt_error(line!() as i32);
    }
    fn protect_corrupt_transaction(&mut self) {
        self.sync_transaction();
        if !self.runtime.db.auto_commit {
            self.runtime.db.flags.insert(ConnectionFlags::CORRUPT_READONLY);
        }
    }
    fn make_cell(&self) -> Mem<'static> {
        Mem::with_connection_length_limit(
            self.runtime.value_settings(),
            self.register_encoding(),
            self.runtime.db.value_length_limit.clone(),
        )
        .with_live_float_digits(self.runtime.float_digits().clone())
        .with_memory(self.runtime.db.memory.memory())
    }
    fn register_encoding(&self) -> Encoding {
        self.runtime.db.collations.encoding()
    }
    fn typecheck_expired(&self) -> bool {
        self.expired()
    }
    fn strict_table(&self, id: TableId) -> DbResult<&Table> {
        self.runtime.table(id)
    }
    fn resolve_collation(
        &mut self,
        name: &[u8],
        encoding: Encoding,
    ) -> DbResult<ResolvedCollation<'_>> {
        let (registry, mut context) = self.runtime.collation_context();
        registry.sqlite3_get_coll_seq(&mut Parse::default(), &mut context, encoding, name)
    }
    fn reset_busy_count(&mut self) {
        self.runtime.db.busy.count = 0;
    }
    fn progress_interval(&mut self) -> Option<NonZeroU32> {
        self.runtime.progress_interval()
    }
    fn invoke_progress(&mut self) -> Option<(NonZeroU32, bool)> {
        let interval = self.runtime.progress_interval()?;
        if self.runtime.scoped_progress.is_some() {
            self.sync_transaction();
        }
        Some((interval, self.runtime.invoke_progress()))
    }
    fn with_btree_locks(&mut self, mask: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
        let previous_mask = self.scope.mask;
        let mut combined = previous_mask;
        combined.union(mask);
        if combined == previous_mask {
            run(self);
            return Ok(());
        }
        let guard = TreeScope::selected(self.scope.admission, self.runtime, combined)?;
        let previous = self.scope.guard.replace(guard);
        self.scope.mask = combined;
        run(self);
        self.scope.guard = previous;
        self.scope.mask = previous_mask;
        Ok(())
    }
    fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
        Ok(self)
    }
    fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
        Ok(self)
    }
    fn sorter_host(&mut self) -> DbResult<&mut dyn SorterHost> {
        Ok(self)
    }
    fn checkpoint_database(
        &mut self,
        db: Option<DbId>,
        mode: CheckpointMode,
    ) -> DbResult<CheckpointOutcome> {
        self.with_released_btrees(|runtime| runtime.db.checkpoint(db, mode))
    }

    fn vacuum_database(&mut self, db: DbId, destination: Option<&Mem<'static>>) -> DbResult<()> {
        self.with_released_btrees(|runtime| {
            crate::vacuum::sqlite3_run_vacuum(runtime, db, destination)
        })
    }

    fn open_transient_btree(&mut self, flags: u8) -> DbResult<BtreeId> {
        self.runtime.transient_trees.try_reserve(1)?;
        let db = &self.runtime.db;
        let vfs = db.vfs.clone().ok_or_else(|| unsupported("connection has no VFS"))?;
        let mut tree = transaction::open_with_options(
            &mut self.runtime.transient_locks, vfs, None, flags,
            OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE
                | OpenFlags::DELETE_ON_CLOSE | OpenFlags::TRANSIENT_DB,
            super::super::sqlite3_temp_in_memory(db.temp_store), 0,
        )?;
        let result = self.scope.transient.enter(&[&tree]).and_then(|guard| {
            transaction::begin_transaction(&mut tree, &guard, TransactionRequest::Write, None, Default::default())
        });
        if let Err(error) = result {
            if let Err(cleanup) = transaction::close(
                &mut self.runtime.transient_locks, tree, ClosePolicy::NoCheckpoint, &db.interrupt,
            ) {
                report(&cleanup);
            }
            return Err(error);
        }
        let id = tree.id();
        self.runtime.transient_trees.push(tree);
        Ok(id)
    }

    fn with_btree_source(&mut self, source: BtreeSource, run: &mut LockedRun<'_>) -> DbResult<()> {
        match source {
            BtreeSource::Database(_) => run(self),
            BtreeSource::Transient(_) => {
                let guard = self.scope.transient.enter_all()?;
                let prior = self.scope.transient_guard.replace(guard);
                run(self);
                self.scope.transient_guard = prior;
            }
        }
        Ok(())
    }

    fn close_transient_btree(&mut self, id: BtreeId) -> DbResult<()> {
        let i = self.runtime.transient_trees.iter().position(|tree| tree.id() == id)
            .ok_or_else(missing_transient)?;
        let tree = self.runtime.transient_trees.remove(i);
        transaction::close(
            &mut self.runtime.transient_locks, tree, ClosePolicy::NoCheckpoint, &self.runtime.db.interrupt,
        )
    }

    fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
        match source {
            BtreeSource::Database(db) => {
                let tree = self.runtime.db.tree_mut(db).ok_or_else(|| unsupported("database has no B-tree"))?;
                Ok((tree, self.scope.guard()))
            }
            BtreeSource::Transient(id) => {
                let tree = self.runtime.transient_trees.iter_mut().find(|tree| tree.id() == id)
                    .ok_or_else(missing_transient)?;
                Ok((tree, self.scope.transient_guard()?))
            }
        }
    }
    fn btree_with_busy(
        &mut self,
        source: BtreeSource,
    ) -> DbResult<(&mut Btree, &BtreeGuard<'_>, Option<&mut BusyHandler>)> {
        let BtreeSource::Database(db) = source else {
            return self.btree(source).map(|(tree, guard)| (tree, guard, None));
        };
        let conn = &mut self.runtime.db;
        let tree = conn
            .trees
            .get_mut(db.index())
            .and_then(Option::as_mut)
            .ok_or_else(|| unsupported("database has no B-tree"))?;
        Ok((tree, self.scope.guard(), Some(&mut conn.busy)))
    }

    fn insert_table_row(
        &mut self,
        source: BtreeSource,
        cursor: &mut BtCursor,
        payload: &BtreePayload<'_>,
        hint: mutation::InsertHint,
    ) -> DbResult<()> {
        let (tree, guard, busy) = self.btree_with_busy(source)?;
        mutation::insert_with_busy(tree, guard, cursor, payload, hint, None, busy)
    }

    fn delete_table_row(
        &mut self,
        source: BtreeSource,
        cursor: &mut BtCursor,
        flags: u8,
    ) -> DbResult<()> {
        let (tree, guard, busy) = self.btree_with_busy(source)?;
        mutation::delete_with_busy(tree, guard, cursor, flags, None, busy)
    }

    fn set_journal_file_version(&mut self, db: DbId, version: u8) -> DbResult<()> {
        let state = self.transaction_state();
        let savepoints = state.savepoints.len() - usize::from(state.transaction_savepoint);
        let flags = self.runtime.db.flags;
        let journal_in_memory = super::super::sqlite3_temp_in_memory(self.runtime.db.temp_store);
        let (tree, guard, mut busy) = self.btree_with_busy(BtreeSource::Database(db))?;
        mutation::set_version(tree, guard, version, |tree, mode| {
            transaction::begin_transaction(
                tree,
                guard,
                mode,
                None,
                transaction::BeginOptions {
                    savepoints,
                    journal_in_memory,
                    reset_database: flags.contains(ConnectionFlags::RESET_DATABASE),
                    writable_schema: flags.contains(ConnectionFlags::WRITE_SCHEMA),
                    busy: busy.as_deref_mut(),
                    ..Default::default()
                },
            )
        })
    }

    fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
        if let BtreeSource::Transient(id) = source {
            let tree = self.runtime.transient_trees.iter().find(|tree| tree.id() == id)
                .ok_or_else(missing_transient)?;
            let last = {
                let guard = self.scope.transient.enter(&[tree])?;
                storage::btree::cursor::close_cursor(tree, &guard, cursor)?
            };
            if last {
                self.close_transient_btree(id)?;
            }
            Ok(())
        } else {
            let (tree, guard) = self.btree(source)?;
            storage::btree::cursor::close_cursor(tree, guard, cursor).map(drop)
        }
    }

    fn read_uncommitted(&self) -> bool {
        self.runtime
            .db
            .flags
            .contains(ConnectionFlags::READ_UNCOMMITTED)
    }

    fn expire_statements(&mut self, current_only: bool, deferred: bool) -> DbResult<()> {
        let i = self.runtime.slot(self.id);
        let statements = &mut self.runtime.db.statements;
        if current_only {
            let i = i.ok_or_else(super::invalid_stmt)?;
            StatementExpiration::expire_all(&mut statements[i..=i], deferred);
        } else {
            StatementExpiration::expire_all(statements, deferred);
        }
        Ok(())
    }

    fn trigger_counters(&self) -> TriggerCounters {
        TriggerCounters {
            last_rowid: self.runtime.db.last_rowid,
            changes: self.runtime.db.changes.get(),
        }
    }
    fn publish_trigger_changes(&mut self, changes: i64) {
        self.runtime.db.changes.set(changes);
        self.runtime.db.total_changes = self.runtime.db.total_changes.wrapping_add(changes);
    }
    fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
        self.runtime.db.last_rowid = counters.last_rowid;
        self.runtime.db.changes.set(counters.changes);
    }

    fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
        self.sync_transaction();
        let autocommit_change = self.auto_commit.take();
        if !halt.program.is_reader() {
            return HaltOutcome::Complete;
        }
        let primary = halt.error.map_or(ResultCode::OK, |error| error.code.primary());
        let special = matches!(
            primary,
            ResultCode::NOMEM | ResultCode::IOERR | ResultCode::INTERRUPT | ResultCode::FULL
                | ResultCode::TOOBIG
        );
        let read_only = halt.program.read_only();
        let try_commit = halt.error.is_none() || (halt.action == ConflictAction::Fail && !special);
        let mut outcome = HaltOutcome::Complete;
        let mut rolled_back = false;
        let mut rollback_statement = false;
        let mut closed_savepoints = false;
        if special && (!read_only || !matches!(primary, ResultCode::INTERRUPT | ResultCode::TOOBIG)) {
            if self.journal && matches!(primary, ResultCode::NOMEM | ResultCode::FULL | ResultCode::TOOBIG) {
                rollback_statement = true;
            } else {
                self.rollback_and_close_savepoints();
                closed_savepoints = true;
                rolled_back = true;
            }
        }
        if !closed_savepoints {
            let can_commit = self.runtime.db.auto_commit
                && self.runtime.db.schema_load.busy == SchemaLoadState::Idle
                && !self.runtime.vtabs.registry.in_sync()
                // Reentrant shadow SQL participates in the enclosing VM's transaction.
                && (self.runtime.vtabs.callback_depth == 0 || self.runtime.execution_depth <= 1)
                && self.runtime.active_writers == u32::from(!read_only);
            if can_commit {
                if try_commit {
                    let mut message = None;
                    let db = &self.runtime.db;
                    let deferred_fk = vdbeaux::check_fk_deferred((
                        db.deferred_constraints,
                        db.deferred_immediate_constraints,
                    ));
                    let preserve_message = deferred_fk.is_ok();
                    match deferred_fk.and_then(|()| self.commit(self.other_reader(), &mut message)) {
                        Err(error) if error.code == ResultCode::BUSY && read_only => {
                            let retry = if let Some(message) = message {
                                HaltOutcome::RetryWithMessage(DbError::from_bytes(
                                    error.code, message,
                                ))
                            } else {
                                HaltOutcome::Retry(error)
                            };
                            if let Some(change) = autocommit_change {
                                change.finish(self.transaction_state(), &retry, true);
                                self.sync_transaction();
                            }
                            return retry;
                        }
                        Err(error) => {
                            DiagnosticHost::system_error(self.runtime, error.code);
                            self.rollback(ResultCode::OK);
                            rolled_back = true;
                            outcome = if let Some(message) = message {
                                HaltOutcome::ReplaceError(DbError::from_bytes(error.code, message))
                            } else if preserve_message {
                                HaltOutcome::ReplaceErrorPreservingMessage(error)
                            } else {
                                HaltOutcome::ReplaceError(error)
                            };
                        }
                        Ok(()) => {
                            self.runtime.db.db_flags.remove(DbFlags::SCHEMA_CHANGE);
                            if let Some(message) = message {
                                outcome = HaltOutcome::ReplaceMessage(message);
                            }
                        }
                    }
                } else {
                    if !halt.error.is_some_and(|error| error.code == ResultCode::SCHEMA)
                        || self.runtime.db.active_statements <= 1
                    {
                        self.rollback(ResultCode::OK);
                    }
                    rolled_back = true;
                }
                self.runtime.db.statement_savepoints = 0;
            } else if !rollback_statement && halt.error.is_some() {
                match halt.action {
                    ConflictAction::Fail => {}
                    ConflictAction::Abort => rollback_statement = true,
                    _ => {
                        self.rollback_and_close_savepoints();
                        closed_savepoints = true;
                        rolled_back = true;
                    }
                }
            }
        }
        if let Some(token) = halt.statement_journal {
            if self.runtime.db.statement_savepoints != 0 {
                if let Err(error) = self.close_journal(token, rollback_statement) {
                    outcome = if matches!(primary, ResultCode::OK | ResultCode::CONSTRAINT) {
                        HaltOutcome::ReplaceError(DbError::new(error.code, super::sqlite3_errstr(error.code)))
                    } else {
                        HaltOutcome::CleanupError(error)
                    };
                    self.rollback_and_close_savepoints();
                    closed_savepoints = true;
                    rolled_back = true;
                }
            } else if let Some(slot) = self.runtime.slot(self.id) {
                self.runtime.statements[slot].journal_deferred = None;
            }
        }
        rolled_back |= rollback_statement;
        if !closed_savepoints {
            if let Some(change) = autocommit_change {
                change.finish(
                    self.transaction_state(),
                    &HaltOutcome::Complete,
                    halt.error.is_some() || rolled_back,
                );
                self.sync_transaction();
            }
        }
        if let Some(changes) = self
            .metadata
            .changes_to_publish(&halt, rolled_back)
        {
            self.publish_trigger_changes(changes);
        }
        outcome
    }
    fn release_statement_journal(&mut self, token: NonZeroU32) -> DbResult<()> {
        self.close_journal(token, false)
    }

    fn schema(&self, db: DbId) -> DbResult<&Schema> {
        CompileHost::schema(self.runtime, db).map(|s| s.schema)
    }
    fn reset_schema(&mut self, db: DbId) -> DbResult<()> {
        self.runtime.request_schema_reset(Some(db), Some(self.id))
    }
    fn nested_sql(&mut self, _: DbId, sql: &[u8]) -> DbResult<()> {
        self.runtime.exec(Some(sql), None)
    }

    fn function_services(
        &mut self,
        collation: Option<(&[u8], Encoding)>,
    ) -> DbResult<FunctionServices<'_>> {
        let db = &mut self.runtime.db;
        let clock = self
            .clock
            .as_deref_mut()
            .map(|clock| clock as &mut dyn FnMut() -> Option<i64>);
        if let Some((name, encoding)) = collation {
            let CollationContextParts {
                registry,
                mut context,
            } = CollationContextParts::new(db);
            let resolved = registry.function_collation(&mut context, encoding, name)?;
            return Ok((resolved, None, clock));
        }
        Ok((None, Some(db as &mut dyn FunctionHost), clock))
    }

    fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()> {
        self.runtime.db.random_bytes(output)
    }

    fn invoke_internal_scalar(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        self.sync_transaction();
        if self.scoped_scan().is_some_and(|scan| scan.cursor.is_some())
            && self.runtime.is_fts5_overload(function)
        {
            let mut output = self.make_cell();
            let source = self.scoped_source.as_deref_mut().ok_or_else(super::invalid_stmt)?;
            let args = args.get(1..).ok_or_else(super::invalid_stmt)?;
            output.call_scoped_callback(
                |context, _| source.call_auxiliary(self.runtime, &function.name, context, args),
                args,
                None,
                ScalarInvocation::default(),
                None,
                None,
            )?;
            return output.into_value().map(Some);
        }
        if is_attachment_scalar(function) {
            return self.with_released_btrees(|runtime| {
                runtime.invoke_attachment_function(function, args)
            });
        }
        if let Some(result) = self.runtime.invoke_fts3_scalar(function, args)? {
            return Ok(Some(result));
        }
        if let Some(result) = self.runtime.invoke_fts5_scalar(self.id, function, args)? {
            return Ok(Some(result));
        }
        if let Some(result) = self.runtime.invoke_rtree_scalar(function, args)? {
            return Ok(Some(result));
        }
        let interrupt = self.runtime.prepare_interrupt();
        let options = prepare::parser_options(self.runtime, 0, interrupt.as_deref());
        invoke_alter_scalar(self, options, function, args)
    }

    fn invoke_scoped_function(&mut self, call: &mut dyn FnMut() -> DbResult<()>) -> DbResult<()> {
        let invoke = self
            .runtime
            .scoped_function
            .clone()
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "scoped function adapter is not installed"))?;
        self.sync_transaction();
        invoke(self.runtime, call)
    }

    fn invoke_load_extension(&mut self, args: &[FunctionValue<'_>]) -> DbResult<()> {
        self.sync_transaction();
        self.with_released_btrees(|runtime| {
            functions::func::load_extension_with(
                args,
                runtime.db.extension_loading_allowed(),
                |file, entry| match runtime.scoped_extension.clone() {
                    Some(invoke) => {
                        let pending = runtime.begin_extension_load(file, entry)?;
                        let completed = invoke(runtime, pending);
                        runtime.finish_extension_load(completed)
                    }
                    None => runtime.db.load_extension(file, entry),
                },
            )
        })
    }

    fn virtual_transaction(&mut self, effect: VirtualTransaction) -> DbResult<()> {
        self.sync_transaction();
        match effect {
            VirtualTransaction::Begin(table) => vtab::sqlite3_vtab_begin(self.runtime, table),
            VirtualTransaction::Sync => vtab::sqlite3_vtab_sync(self.runtime, self.id),
            VirtualTransaction::Commit => vtab::sqlite3_vtab_commit(self.runtime),
            VirtualTransaction::Rollback => vtab::sqlite3_vtab_rollback(self.runtime),
            VirtualTransaction::Savepoint { operation, index } => vtab::sqlite3_vtab_savepoint(self.runtime, operation, index),
        }
    }

    fn virtual_create(&mut self, db: DbId, name: &[u8]) -> DbResult<()> {
        let table = self.runtime.find_vtab_table(db, name)?
            .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "virtual table schema row is missing"))?;
        self.sync_transaction();
        vtab::sqlite3_vtab_call_create(self.runtime, table)?;
        self.runtime.mark_vtab_shadows(table)
    }

    fn virtual_destroy(&mut self, db: DbId, name: &[u8]) -> DbResult<()> {
        if self.schema_parse_active() {
            return Err(DbError::new(ResultCode::LOCKED, "virtual table schema is being parsed"));
        }
        self.sync_transaction();
        vtab::sqlite3_vtab_call_destroy(self.runtime, db, name)
    }

    fn virtual_rename(&mut self, id: VirtualTableId, name: &[u8]) -> DbResult<()> {
        self.sync_transaction();
        let instance = self.runtime.vtab_instance(id)?;
        // Shadow-table DDL can drain schema disconnects while xRename still owns the instance state.
        vtab::sqlite3_vtab_lock(self.runtime, id)?;
        let legacy = self.runtime.db.flags.contains(ConnectionFlags::LEGACY_ALTER);
        self.runtime.db.flags.insert(ConnectionFlags::LEGACY_ALTER);
        let result = self.runtime.with_vtab_callback(|runtime| instance.rename(runtime, name));
        if !legacy {
            self.runtime.db.flags.remove(ConnectionFlags::LEGACY_ALTER);
        }
        if let Some(i) = self.runtime.slot(self.id) {
            self.runtime.db.statements[i] = StatementExpiration::Current;
        }
        let unlocked = vtab::sqlite3_vtab_unlock(self.runtime, id);
        result.and(unlocked)
    }

    fn virtual_integrity(&mut self, _: DbId, table: TableId, flags: i32) -> DbResult<Option<Vec<u8>>> {
        self.sync_transaction();
        let Some(id) = vtab::sqlite3_get_vtable(self.runtime, table) else {
            return Ok(None);
        };
        let instance = self.runtime.vtab_instance(id)?;
        vtab::sqlite3_vtab_lock(self.runtime, id)?;
        let result = self.runtime.with_vtab_callback(|runtime| instance.integrity(runtime, flags));
        let released = vtab::sqlite3_vtab_unlock(self.runtime, id);
        result.and_then(|report| released.map(|()| report))
    }

    fn virtual_update(
        &mut self,
        table: VirtualTableId,
        args: &mut [Mem<'static>],
        conflict: ConflictAction,
    ) -> DbResult<(bool, Result<i64, AbortError>)> {
        self.sync_transaction();
        self.runtime.update_vtab(table, args, conflict)
    }

    fn open_virtual_cursor(&mut self, table: VirtualTableId) -> DbResult<VirtualCursorId> {
        self.sync_transaction();
        if self.scoped_scan().is_some_and(|scan| scan.table == table) {
            if self.scoped_scan().is_some_and(|scan| scan.cursor.is_some()) {
                return Err(super::invalid_stmt());
            }
            let source = self.scoped_source.as_deref_mut().ok_or_else(super::invalid_stmt)?;
            let id = self.runtime.next_virtual_cursor_id()?;
            self.runtime.vtabs.registry.cursor_opened(table)?;
            let result = self.runtime.with_vtab_callback(|runtime| source.open(runtime));
            if let Err(error) = result {
                if let Err(cleanup) = vtab::vtab_cursor_closed(self.runtime, table) {
                    report(&cleanup);
                }
                return Err(error);
            }
            self.update_scoped_cursor(id, true);
            return Ok(id);
        }
        self.runtime.open_vtab_cursor(table, self.id)
    }

    fn virtual_filter(&mut self, id: VirtualCursorId, index: i32, plan: Option<&[u8]>, args: &mut [Mem<'static>]) -> DbResult<()> {
        self.sync_transaction();
        if self.scoped_cursor(id).is_some() {
            let source = self.scoped_source.as_deref_mut().ok_or_else(super::invalid_stmt)?;
            let step = self.runtime.with_vtab_callback(|runtime| source.rewind(runtime))?;
            self.update_scoped_cursor(id, step == StepOutcome::Done);
            return Ok(());
        }
        self.runtime.with_vtab_cursor(id, |cursor, host| cursor.filter(host, index, plan, args))
    }

    fn virtual_filter_with_in(
        &mut self,
        id: VirtualCursorId,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
        read: &mut VirtualInRun<'_>,
    ) -> DbResult<()> {
        self.sync_transaction();
        let mut cursor = self.runtime.take_vtab_cursor(id)?;
        let result =
            cursor.filter_with_in(&mut VtabFilterScope { host: self, read }, index, plan, args);
        self.runtime.restore_vtab_cursor(id, cursor)?;
        result
    }

    fn virtual_next(&mut self, id: VirtualCursorId) -> DbResult<()> {
        self.sync_transaction();
        if self.scoped_cursor(id).is_some() {
            let source = self.scoped_source.as_deref_mut().ok_or_else(super::invalid_stmt)?;
            let step = self.runtime.with_vtab_callback(|runtime| source.next(runtime))?;
            self.update_scoped_cursor(id, step == StepOutcome::Done);
            return Ok(());
        }
        self.runtime.with_vtab_cursor(id, |cursor, host| cursor.next(host))
    }

    fn virtual_eof(&mut self, id: VirtualCursorId) -> DbResult<bool> {
        self.sync_transaction();
        if let Some(eof) = self.scoped_cursor(id) {
            return Ok(eof);
        }
        self.runtime.with_vtab_cursor(id, |cursor, _| Ok(cursor.eof()))
    }

    fn virtual_rowid(&mut self, id: VirtualCursorId) -> DbResult<i64> {
        self.sync_transaction();
        if self.scoped_cursor(id).is_some() {
            return self.scoped_source.as_deref().ok_or_else(super::invalid_stmt)?.rowid();
        }
        self.runtime.with_vtab_cursor(id, |cursor, host| cursor.rowid(host))
    }

    fn virtual_column(&mut self, id: VirtualCursorId, column: i32, no_change: bool, output: &mut Mem<'static>) -> DbResult<()> {
        self.sync_transaction();
        if self.scoped_cursor(id).is_some() {
            let column = usize::try_from(column).map_err(|_| super::invalid_column())?;
            let source = self.scoped_source.as_deref_mut().ok_or_else(super::invalid_stmt)?;
            return self.runtime.with_vtab_callback(|runtime| {
                output.call_virtual_column(|context| source.column(runtime, column, context))
            });
        }
        self.runtime.with_vtab_cursor(id, |cursor, host| cursor.column(host, column, no_change, output))
    }

    fn close_virtual_cursor_with_status(&mut self, id: VirtualCursorId) -> DbResult<ResultCode> {
        self.sync_transaction();
        if self.scoped_cursor(id).is_some() {
            let source = self.scoped_source.as_deref_mut().ok_or_else(super::invalid_stmt)?;
            let i = self.runtime.slot(self.id).expect("executing statement");
            let scan = self.runtime.statements[i].scoped_scan.as_mut().expect("scoped scan");
            scan.cursor = None;
            let table = scan.table;
            self.runtime.with_vtab_callback(|runtime| source.close(runtime));
            vtab::vtab_cursor_closed(self.runtime, table)?;
            return Ok(ResultCode::OK);
        }
        self.runtime.close_vtab_cursor(id)
    }

    fn trace_statement(&mut self, vm: &VmState, sql: &[u8]) -> DbResult<()> {
        let db = &self.runtime.db;
        let depth = self.runtime.execution_depth as usize;
        if db.trace_mask & SQLITE_TRACE_LEGACY != 0 {
            match vm.expand_trace_sql(sql, depth, db.limits[0] as u32) {
                Ok(expanded) => self.trace(Trace::Statement(&expanded)),
                Err(error) if error.code == ResultCode::TOOBIG => report(&error),
                Err(error) => return Err(error),
            }
        } else if db.trace_mask & super::super::TRACE_STMT != 0 {
            if depth > 1 {
                let mut text = Vec::new();
                text.try_reserve_exact(3 + sql.len())?;
                text.extend_from_slice(b"-- ");
                text.extend_from_slice(sql);
                self.trace(Trace::Statement(&text));
            } else {
                self.trace(Trace::Statement(sql));
            }
        }
        Ok(())
    }

    fn trace(&mut self, trace: Trace<'_>) {
        let db = &self.runtime.db;
        let event = match trace {
            Trace::Statement(text) => TraceEvent::Statement { id: self.id, text },
            Trace::Row(_) => TraceEvent::Row(self.id),
        };
        db.emit_trace(event, None);
    }
    fn report_abort(&mut self, _: VmSite, error: &DbError) {
        report(error);
    }
}

struct CollationContextParts<'a> {
    registry: &'a mut crate::callback::ConnectionCollations,
    context: crate::callback::CollationContext<'a>,
}

impl<'a> CollationContextParts<'a> {
    fn new(db: &'a mut super::Connection) -> Self {
        Self {
            registry: &mut db.collations,
            context: crate::callback::CollationContext {
                memory: &db.memory,
                error: &mut db.error,
                suppress_errors: false,
                max_length: db.limits[0] as u32,
                active_statements: db.active_statements != 0,
                statements: &mut db.statements,
            },
        }
    }
}

impl VmFinalizationHost for NativeVm<'_, '_> {
    fn with_finalization_locks(&mut self, _: DbMask, run: &mut FinalizationRun<'_>) {
        run(self);
    }
    fn dispose_virtual_cursor(&mut self, id: VirtualCursorId) {
        if let Err(error) = self.close_virtual_cursor_with_status(id) {
            report(&error);
        }
    }
    fn discard_statement(&mut self, halt: HaltContext<'_>) -> DbResult<()> {
        if let Some(token) = halt.statement_journal {
            self.close_journal(token, true)
        } else if self.runtime.db.auto_commit && !self.other_reader() {
            self.rollback(ResultCode::ABORT);
            Ok(())
        } else {
            Ok(())
        }
    }
}

impl StatementHost for NativeVm<'_, '_> {
    fn set_api_result(&mut self, code: ResultCode, error: Option<&DbError>) {
        if error.is_some() || code == ResultCode::OK {
            self.runtime.publish_result(error, None);
        } else {
            self.runtime.db.set_error(code, None);
            self.runtime.db.api_exit(code);
        }
    }
    fn set_api_code(&mut self, code: ResultCode) {
        self.runtime.db.error.code = code;
    }
    fn trigger_eqp(&self) -> bool {
        self.runtime.db.flags.contains(ConnectionFlags::TRIGGER_EQP)
    }
    fn log_misuse(&mut self, error: &DbError, _: Option<&[u8]>) {
        report(error);
    }
    fn active_statement_count(&self) -> usize {
        self.runtime.db.active_statements as usize
    }
    fn enter_execution(&mut self) {
        self.entering = true;
        self.runtime.execution_depth += 1;
        let db = &mut self.runtime.db;
        db.memory.set_vm_depth(self.runtime.execution_depth);
        if !self.was_active {
            self.count_execution(true);
        }
    }
    fn leave_execution(&mut self) {
        self.sync_transaction();
        self.entering = false;
        self.runtime.execution_depth -= 1;
        let db = &mut self.runtime.db;
        db.memory.set_vm_depth(self.runtime.execution_depth);
        if !self.was_active {
            self.count_execution(false);
        }
    }
    fn profile_enabled(&self) -> bool {
        self.runtime.db.trace_mask & (super::super::TRACE_PROFILE | SQLITE_TRACE_XPROFILE) != 0
    }
    fn profile_clock(&mut self) -> Option<i64> {
        self.clock.as_mut().and_then(|clock| clock())
    }
    fn legacy_profile(&mut self, sql: &[u8], elapsed_ns: i64) {
        if let Some(callback) = self.runtime.db.profile.clone() {
            callback(sql, elapsed_ns as u64);
        }
    }
    fn trace_profile(&mut self, id: StatementId, elapsed_ns: i64) {
        self.runtime.db.emit_trace(
            TraceEvent::Profile {
                id,
                elapsed_ns: elapsed_ns as u64,
            },
            None,
        );
    }
    fn autocommit(&self) -> bool {
        self.runtime.db.auto_commit
    }
    fn wal_database_count(&self) -> usize {
        self.runtime.db.databases.len()
    }
    fn take_wal_frames(&mut self, index: usize) -> u32 {
        let Some(tree) = self.runtime.db.trees.get(index).and_then(Option::as_ref) else {
            return 0;
        };
        transaction::take_wal_hook_frames(tree, self.scope.guard()).unwrap_or_else(|error| {
            report(&error);
            0
        })
    }
    fn wal_callback(&mut self, index: usize, frames: u32) -> DbResult<()> {
        let name = copy_bytes(&self.runtime.db.databases[index].schema_name)?;
        self.with_released_btrees(|runtime| run_wal_hook(&mut runtime.db, &name, frames as i32))
    }
    fn reprepare(
        &mut self,
        input: ReprepareInput<'_>,
        bindings: &[Mem<'static>],
        explain: Option<ExplainMode>,
    ) -> DbResult<PreparedCode> {
        let compiled = self
            .runtime
            .reprepare_statement(self.id, input, bindings, explain)?;
        if let Some(scan) = self.scoped_scan() {
            validate_scoped_scan(&compiled.program, scan.table)?;
        }
        let mask = compiled.program.metadata().lock_mask;
        let guard = TreeScope::selected(self.scope.admission, self.runtime, mask)?;
        self.scope.guard = Some(guard);
        self.scope.mask = mask;
        Ok(compiled)
    }

    fn program_replaced(&mut self, code: &ReadyStatement) {
        let program = code.vm.program();
        if let Some(i) = self.runtime.slot(self.id) {
            self.runtime.db.statements[i] = StatementExpiration::Current;
            self.runtime.statements[i].databases = program.metadata().databases;
            self.runtime.statements[i].checked_out_memory = code.vm.statement_memory();
        }
        // Retire the halted program's counts before using the replacement's flags.
        self.account_continuation(None);
        self.reader = program.is_reader();
        self.writer = !program.read_only();
        self.metadata = code.metadata;
        self.journal = code.uses_statement_journal;
    }
    fn display_p4(&mut self, operand: &P4) -> DbResult<Option<Vec<u8>>> {
        match operand {
            P4::Table(table) => copy_bytes(&self.runtime.table(*table)?.name).map(Some),
            P4::Index(index) => copy_bytes(&self.runtime.index(*index)?.name).map(Some),
            _ => Ok(None),
        }
    }
    fn column_malloc_failure(&mut self) {
        self.runtime.db.memory.memory().oom_fault();
        self.runtime.db.api_exit(ResultCode::NOMEM);
    }
}

impl TransactionCursorHost for NativeVm<'_, '_> {
    fn transaction_cursor_services(&mut self) -> DbResult<&mut dyn TransactionCursorServices> {
        Ok(self)
    }
}

impl TransactionCursorServices for NativeVm<'_, '_> {
    fn transaction_state(&mut self) -> &mut TransactionState {
        let db = &mut self.runtime.db;
        self.transaction.get_or_insert_with(|| {
            let mut databases = DbMask::default();
            for (index, tree) in db.trees.iter().enumerate() {
                if tree.is_some() {
                    databases
                        .set(DbId::new(index as u8).expect("installed database has a valid slot"));
                }
            }
            TransactionState {
                autocommit: db.auto_commit,
                transaction_savepoint: db.transaction_savepoint,
                savepoints: std::mem::take(&mut db.savepoints),
                statements: db.statement_savepoints,
                active_readers: db.read_statements,
                active_writers: self.runtime.active_writers,
                foreign_keys: DeferredForeignKeys {
                    defer_immediate: db.flags.contains(ConnectionFlags::DEFER_FOREIGN_KEYS),
                    deferred: db.deferred_constraints,
                    deferred_immediate: db.deferred_immediate_constraints,
                },
                query_only: db.flags.contains(ConnectionFlags::QUERY_ONLY),
                corrupt_readonly: db.flags.contains(ConnectionFlags::CORRUPT_READONLY),
                schema_changed: db.db_flags.contains(DbFlags::SCHEMA_CHANGE),
                databases,
            }
        })
    }

    fn check_deferred_foreign_keys(&mut self) -> DbResult<()> {
        vm::vdbeaux::part_01::check_fk_deferred(self.transaction_state().foreign_keys.counts())
    }
    fn rollback_all(&mut self, reason: ResultCode) {
        self.rollback(reason);
    }
    fn stage_autocommit(&mut self, change: AutocommitChange) {
        change.stage(self.transaction_state());
        self.auto_commit = Some(change);
    }
    fn begin_database(&mut self, db: DbId, mode: TransactionRequest) -> DbResult<Option<i32>> {
        let state = self.transaction_state();
        let savepoints = state.savepoints.len() - usize::from(state.transaction_savepoint);
        let connection = &mut self.runtime.db;
        let Some(tree) = connection
            .trees
            .get_mut(db.index())
            .and_then(Option::as_mut)
        else {
            return if db == DbId::TEMP {
                Ok(None)
            } else {
                Err(unsupported("database has no B-tree"))
            };
        };
        let mut cookie = 0;
        transaction::begin_transaction(
            tree,
            self.scope.guard(),
            mode,
            Some(&mut cookie),
            transaction::BeginOptions {
                savepoints,
                journal_in_memory: super::super::sqlite3_temp_in_memory(connection.temp_store),
                reset_database: connection.flags.contains(ConnectionFlags::RESET_DATABASE),
                writable_schema: connection.flags.contains(ConnectionFlags::WRITE_SCHEMA),
                busy: Some(&mut connection.busy),
                ..Default::default()
            },
        )?;
        Ok(Some(cookie as i32))
    }
    fn uses_statement_journal(&self) -> bool {
        self.journal
    }
    fn remember_statement_constraints(&mut self, _: NonZeroU32, deferred: (i64, i64)) {
        let i = self
            .runtime
            .slot(self.id)
            .expect("executing statement retains its slot");
        self.runtime.statements[i].journal_deferred = Some(deferred);
    }
    fn trip_savepoint_cursors(
        &mut self,
        db: DbId,
        code: ResultCode,
        write_only: bool,
    ) -> DbResult<()> {
        transaction::trip_all_cursors(self.runtime.tree(db)?, self.scope.guard(), code, write_only)
    }
    fn apply_savepoint(&mut self, db: DbId, op: SavepointOp, index: i32) -> DbResult<()> {
        transaction::savepoint(self.runtime.tree(db)?, self.scope.guard(), op, index)
    }
    fn expire_and_reset_schemas(&mut self) -> DbResult<()> {
        self.expire_statements(false, false)?;
        self.runtime.reset_schema(None)
    }
    fn expired(&self) -> bool {
        self.runtime
            .slot(self.id)
            .is_some_and(|i| self.runtime.db.statements[i] == StatementExpiration::Immediate)
    }
    fn expire_on_schema_mismatch(&mut self) {
        self.metadata.clear_count_changes();
        if let Err(error) = self.expire_statements(true, false) {
            report(&error);
        }
    }
    fn schema_parse_active(&self) -> bool {
        self.runtime.db.schema_load.busy != SchemaLoadState::Idle
    }
    fn schema_cookie_written(&mut self, db: DbId, cookie: i32) {
        if let Err(error) = self.runtime.set_schema_cookie(db, cookie) {
            report(&error);
        }
        if let Some(state) = &mut self.transaction {
            state.schema_changed = true;
        }
    }
    fn file_format_written(&mut self, db: DbId, format: u8) {
        if let Err(error) = self.runtime.set_schema_format(db, format) {
            report(&error);
        }
    }
    fn expire_for_temp_cookie(&mut self) {
        let current = self.runtime.slot(self.id);
        for (i, state) in self.runtime.db.statements.iter_mut().enumerate() {
            if Some(i) != current {
                *state = StatementExpiration::Immediate;
            }
        }
    }
    fn btree_with_interrupt(
        &mut self,
        source: BtreeSource,
    ) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)> {
        Ok((self.admitted_tree(source)?, &self.runtime.db.interrupt))
    }
    fn btree_pair(
        &mut self,
        dest: BtreeSource,
        source: BtreeSource,
    ) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)> {
        Ok((self.admitted_tree(dest)?, self.admitted_tree(source)?))
    }
    fn has_pre_update_hook(&self) -> bool {
        self.runtime.db.hooks.pre_update.is_some()
    }
    fn has_update_hook(&self) -> bool {
        self.runtime.db.hooks.update.is_some()
    }
    fn trigger_depth(&self) -> usize {
        0
    }
    fn pre_update(
        &mut self,
        site: &ChangeSite,
        old: Option<PreUpdateRecord<'_>>,
        new: Option<PreUpdateInput<'_>>,
    ) -> DbResult<()> {
        self.sync_transaction();
        self.runtime
            .emit_preupdate(site, self.scope.guard(), old, new)
    }
    fn pre_update_insert(&mut self, insert: &PreUpdateInsert<'_>) -> DbResult<()> {
        self.sync_transaction();
        self.runtime.emit_preupdate_insert(insert)
    }
    fn post_update(&mut self, site: &ChangeSite) {
        if let (Some(hook), Ok(table), Some(rowid)) = (
            self.runtime.db.hooks.update.clone(),
            self.runtime.table(site.table),
            site.new_rowid.or(site.old_rowid),
        ) {
            hook(UpdateEvent {
                op: site.operation,
                database: &self.runtime.db.databases[site.database.index()].schema_name,
                table: &table.name,
                rowid,
            });
        }
    }
    fn set_last_insert_rowid(&mut self, rowid: i64) {
        self.runtime.db.last_rowid = rowid;
    }
}

impl SorterHost for NativeVm<'_, '_> {
    fn open_sorter(
        &mut self,
        key: Arc<KeyInfo>,
        prefix: Option<NonZeroU16>,
    ) -> DbResult<Box<dyn IndexSorterCursor>> {
        let vfs = self
            .runtime
            .db
            .vfs
            .clone()
            .ok_or_else(|| unsupported("connection has no VFS"))?;
        let config = {
            let page_size = transaction::page_size(self.runtime.tree(DbId::MAIN)?);
            let cache_size = CompileHost::schema(self.runtime, DbId::MAIN)?
                .schema
                .cache_size;
            let global = core::global::SQLITE3_CONFIG
                .read()
                .expect("SQLite configuration lock");
            vm::vdbesort::SorterConfig {
                page_size,
                cache_size,
                pma_pages: global.sorter_pma_size,
                temp_in_memory: super::super::sqlite3_temp_in_memory(self.runtime.db.temp_store),
                small_malloc: global.small_malloc,
                core_mutex: global.core_mutex,
                worker_threads: self.runtime.db.limits[11] as u32,
                mmap_limit: self.runtime.db.sorter_mmap_limit.max(0) as u64,
                spill_counter: Some(self.runtime.temp_spill.clone()),
            }
        };
        let mut collations = Vec::new();
        collations.try_reserve_exact(self.runtime.db.collations.comparators().len())?;
        collations.extend_from_slice(self.runtime.db.collations.comparators());
        let compare: Arc<vm::vdbesort::SorterCollation> =
            Arc::new(move |name, encoding, left, right| {
                compare_collated_text(
                    left,
                    right,
                    OwnedCollation::lookup(&collations, name, encoding)?,
                )
            });
        let sorter = vm::vdbesort::VdbeSorter::new(key, prefix, config, vfs, Some(compare))?;
        Ok(Box::new(sorter))
    }
}

impl IndexRecords for ConnectionCollations {
    fn unpack(
        &self,
        key: &KeyInfo,
        record: &[u8],
        limit: usize,
        out: &mut Vec<Value>,
    ) -> DbResult<()> {
        let mut fields = Vec::new();
        vm::vdbeaux::part_02::record_unpack(key, record, &mut fields)?;
        fields.truncate(limit);
        out.try_reserve(fields.len())?;
        out.extend(fields);
        Ok(())
    }

    fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
        vm::vdbeaux::part_02::record_compare(record, key, &mut |name, encoding, left, right| {
            compare_collated_text(
                left,
                right,
                OwnedCollation::lookup(self.comparators(), name, encoding)?,
            )
        })
    }
    fn equal_field(&self, key: &KeyInfo, field: usize, lhs: &Value, rhs: &Value) -> DbResult<bool> {
        let KeyInfo::Index {
            fields, encoding, ..
        } = key
        else {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "index comparison needs index metadata",
            ));
        };
        let field = fields.get(field).ok_or_else(super::invalid_column)?;
        let collation = match &field.collation {
            KeyCollation::IntrinsicBinary => None,
            KeyCollation::Named(name) => {
                Some(OwnedCollation::lookup(self.comparators(), name, *encoding)?)
            }
        };
        vm::vdbeaux::part_02::value_compare(lhs, rhs, collation).map(|cmp| cmp == Ordering::Equal)
    }
}

impl SorterIndexSchemaHost for NativeVm<'_, '_> {
    fn with_index_source(&mut self, source: BtreeSource, run: &mut IndexSourceRun<'_>) -> DbResult<()> {
        self.with_btree_source(source, &mut |host| {
            run(host.sorter_index_schema_host().expect("native host supplies index services"));
        })
    }
    fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
        self.index_insert_access(source).map(|(access, _)| access)
    }
    fn index_insert_access(
        &mut self,
        source: BtreeSource,
    ) -> DbResult<(IndexAccess<'_>, Option<&mut BusyHandler>)> {
        if let BtreeSource::Transient(id) = source {
            let tree = self.runtime.transient_trees.iter_mut().find(|tree| tree.id() == id)
                .ok_or_else(missing_transient)?;
            return Ok((
                IndexAccess {
                    tree,
                    guard: self.scope.transient_guard()?,
                    records: &self.runtime.db.collations,
                },
                None,
            ));
        }
        let BtreeSource::Database(db) = source else {
            return Err(missing_transient());
        };
        let conn = &mut self.runtime.db;
        let tree = conn
            .trees
            .get_mut(db.index())
            .and_then(Option::as_mut)
            .ok_or_else(|| unsupported("database has no B-tree"))?;
        Ok((
            IndexAccess {
                tree,
                guard: self.scope.guard(),
                records: &conn.collations,
            },
            Some(&mut conn.busy),
        ))
    }
    fn integrity_access(&mut self, db: DbId, max_errors: i32) -> DbResult<IntegrityAccess<'_>> {
        Ok(IntegrityAccess {
            tree: self.runtime.tree(db)?,
            guard: self.scope.guard(),
            options: mutation::IntegrityOptions::new(max_errors, &self.runtime.db.interrupt),
        })
    }
    fn index_fallback(&self, id: IndexId) -> DbResult<IndexFallback> {
        let index = self.runtime.index(id)?;
        let table = self.runtime.table(index.table)?;
        Ok(IndexFallback {
            columns: index.columns.len(),
            approximate: vm::vdbeaux::part_02::index_expression_mask(index, table)?,
        })
    }
    fn ddl_activity(&self) -> DdlActivity {
        DdlActivity {
            preparing: self.schema_parse_active(),
            readers: self.runtime.db.read_statements as usize,
            destroy_exemptions: self.runtime.vtabs.destroy_depth,
        }
    }
    fn other_writer(&self, db: DbId, root: u32) -> DbResult<bool> {
        Ok(vm::vdbeaux::part_02::other_writer(
            self.runtime
                .statements
                .iter()
                .filter_map(|slot| slot.statement.as_ref().map(|stmt| (slot.id, &stmt.code.vm))),
            Some(self.id),
            db,
            root,
        ))
    }
    fn root_page_moved(&mut self, db: DbId, old: u32, new: u32) -> DbResult<()> {
        self.runtime.relocate_catalog_root(db, old, new)
    }
    fn sql_exec(&mut self, sql: &[u8], options: SqlExecOptions) -> DbResult<()> {
        self.sync_transaction();
        let analysis_limit = self.runtime.db.analysis_limit;
        if let Some(limit) = options.analysis_limit {
            self.runtime.db.analysis_limit = u32::try_from(limit)
                .map_err(|_| DbError::new(ResultCode::INTERNAL, "negative analysis limit"))?;
        }
        let authorizer = options
            .suppress_authorizer_and_trace
            .then(|| self.runtime.db.hooks.authorizer.take());
        let trace_mask = self.runtime.db.trace_mask;
        if options.suppress_authorizer_and_trace {
            self.runtime.db.trace_mask = 0;
        }
        let internal_sql_exec = std::mem::replace(&mut self.runtime.internal_sql_exec, true);
        let result = self.runtime.exec(Some(sql), None);
        self.runtime.internal_sql_exec = internal_sql_exec;
        self.runtime.db.analysis_limit = analysis_limit;
        self.runtime.db.trace_mask = trace_mask;
        if let Some(authorizer) = authorizer {
            self.runtime.db.hooks.authorizer = authorizer;
        }
        result
    }
    fn parse_schema(
        &mut self,
        db: DbId,
        filter: Option<&[u8]>,
        flags: u16,
        max_page: Option<u32>,
    ) -> DbResult<usize> {
        self.sync_transaction();
        self.runtime.parse_schema_rows(self.id, db, filter, flags, max_page)
    }
    fn reset_all_schemas_and_expire(&mut self) {
        if let Err(error) = self.expire_and_reset_schemas() {
            report(&error);
        }
    }
    fn load_analysis(&mut self, db: DbId) -> DbResult<()> {
        SchemaLoadHost::load_analysis(self.runtime, db)
    }
    fn unlink_schema_object(&mut self, db: DbId, object: SchemaObject, name: &[u8]) -> DbResult<()> {
        match object {
            SchemaObject::Table => self.runtime.unlink_catalog_table(db, name),
            SchemaObject::Index => self.runtime.unlink_catalog_index(db, name),
            SchemaObject::Trigger => self.runtime.unlink_catalog_trigger(db, name),
        }
    }
    fn statement_expired(&self) -> bool {
        self.expired()
    }
    fn writable_schema(&self) -> bool {
        self.runtime
            .db
            .flags
            .contains(ConnectionFlags::WRITE_SCHEMA)
    }
    fn fk_counters(&mut self) -> &mut DeferredForeignKeys {
        &mut self.transaction_state().foreign_keys
    }
    fn trigger_depth_limit(&self) -> usize {
        self.runtime.db.limits[10] as usize
    }
    fn length_limit(&self) -> usize {
        self.runtime.db.limits[0] as usize
    }
    fn result_encoding(&self) -> Encoding {
        self.register_encoding()
    }
}

#[cfg(test)]
mod tests {
    use super::super::virtual_tables::{RuntimeVtabModule, RuntimeVtabTable};
    use super::*;
    use crate::vtab::{Constructor, VtabMethods, VtabRegistration};

    struct RenameProbe(BtreeId);

    const PROBE_ERROR: &str = "rename probe stopped schema inspection";

    impl RuntimeVtabModule for RenameProbe {
        fn construct(
            &self,
            runtime: &mut ConnectionRuntime,
            _: VirtualTableId,
            _: bool,
            _: &[&[u8]],
        ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
            assert!(runtime.db.locks.is_admitted(self.0)?);
            Err(DbError::new(ResultCode::ERROR, PROBE_ERROR))
        }
    }

    #[test]
    fn rename_inspection_admits_an_unused_shared_tree_until_error() {
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::URI;
        let mut runtime = ConnectionRuntime::open_v2(Some(b":memory:"), flags.bits(), None)
            .connection.unwrap();
        runtime.exec(
            Some(b"ATTACH 'file:rename-admission?mode=memory&cache=shared' AS aux;
                   CREATE TABLE t(x);
                   CREATE TEMP VIEW v AS SELECT x FROM t, rename_probe;"),
            None,
        ).unwrap();
        let aux = DbId::new(2).unwrap();
        let tree = runtime.tree(aux).unwrap();
        assert!(mutation::is_sharable(tree));
        let aux_id = tree.id();
        runtime.register_virtual_table_module(
            b"rename_probe",
            Some(VtabRegistration {
                callbacks: Arc::new(RenameProbe(aux_id)),
                methods: VtabMethods {
                    version: 1,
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
        ).unwrap();
        // Call the rename scalar without ALTER's later OP_ParseSchema, which
        // adds all shared attachments to the outer statement's lock mask.
        runtime.db.db_flags.insert(DbFlags::INTERNAL_FUNC);
        let stmt = runtime.prepare_v2(
            Some(b"SELECT sqlite_rename_column(sql, type, name, 'main', 't', 0, 'y', 0, 1)
                   FROM sqlite_temp_schema WHERE name='v'"),
            -1,
        )
            .unwrap().statement.unwrap();
        let program = runtime.statement(stmt).unwrap().code.vm.program();
        assert!(!program.metadata().lock_mask.test(aux));
        let error = runtime.step(stmt).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert!(error.to_string().contains(PROBE_ERROR), "{error}");
        assert!(!runtime.db.locks.is_admitted(aux_id).unwrap());
        assert_eq!(runtime.finalize(stmt).unwrap_err().code, ResultCode::ERROR);
        assert_eq!(runtime.close(), ResultCode::OK);
    }
}
