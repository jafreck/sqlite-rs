//! Connection-local virtual-table registration and callback dispatch.

mod fts3;
mod fts3_aux;
mod fts3_tokenize;
mod fts5;
mod fts5_vocab;
mod json;
pub(super) mod pragma;
mod rtree;
pub(super) use rtree::NodeBlob;

use super::{copy_bytes, unsupported, ConnectionRuntime};
use crate::prepare::{parser_options, PrepareHost};
use crate::vtab::{
    self, VtabCall, VtabConfig, VtabDefinition, VtabHost, VtabRegistration, VtabRegistry,
};
use compiler::whereint::VtabPlanAttempt;
use compiler::{CompileHost, CompileOptions, VtabPlan, VtabPlanRequest};
use core::sqliteint::*;
use core::vdbemem::Mem;
use std::borrow::Cow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Weak};
use storage::btmutex::BtreeId;
use vm::exec::exit::AbortError;
use vm::vdbe::VirtualCursorId;
use vm::vdbeaux::part_02::StatementExpiration;

/// A native module or an adapter for foreign callbacks. All handles and values
/// crossing into the engine are typed; the adapter owns any foreign state.
pub trait RuntimeVtabModule: Send + Sync {
    /// Call `declare_virtual_table` before returning an instance. The first
    /// three arguments are the module, database and table names.
    fn construct(
        &self,
        runtime: &mut ConnectionRuntime,
        id: VirtualTableId,
        create: bool,
        arguments: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>>;

    fn shadow_name(&self, _suffix: &[u8]) -> bool {
        false
    }
}

/// Instance callbacks run with connection admission, not with registry guards.
pub trait RuntimeVtabTable: Send + Sync + std::any::Any {
    fn best_index(
        &self,
        runtime: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan>;

    fn best_index_scoped(
        &self,
        runtime: &mut ConnectionRuntime,
        attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<VtabPlan> {
        self.best_index(runtime, attempt.request())
    }

    fn open(&self, runtime: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>>;

    fn lifecycle(&self, runtime: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()>;

    /// xSync can return a diagnostic independently of its result code.
    fn sync(&self, runtime: &mut ConnectionRuntime) -> (DbResult<()>, Option<Cow<'static, [u8]>>) {
        (self.lifecycle(runtime, VtabCall::Sync), None)
    }

    fn supports_rename(&self) -> bool {
        false
    }

    fn rename(&self, _runtime: &mut ConnectionRuntime, _name: &[u8]) -> DbResult<()> {
        Err(unsupported("virtual table does not support rename"))
    }

    fn supports_integrity(&self) -> bool {
        false
    }

    fn integrity(
        &self,
        _runtime: &mut ConnectionRuntime,
        _flags: i32,
    ) -> DbResult<Option<Vec<u8>>> {
        Err(unsupported(
            "virtual table does not support integrity checks",
        ))
    }

    fn update(
        &self,
        _runtime: &mut ConnectionRuntime,
        _args: &mut [Mem<'static>],
        _conflict: ConflictAction,
    ) -> Result<i64, AbortError> {
        Err(DbError::new(
            ResultCode::READONLY,
            "virtual table is read-only",
        )
        .into())
    }

    fn function(
        &self,
        _runtime: &mut ConnectionRuntime,
        _name: &[u8],
        _arity: i16,
    ) -> DbResult<Option<FuncDef>> {
        Ok(None)
    }

    fn function_constraint(
        &self,
        _runtime: &mut ConnectionRuntime,
        _name: &[u8],
        _arity: i16,
    ) -> DbResult<i32> {
        Ok(0)
    }
}

pub trait RuntimeVtabCursor: Send + std::any::Any {
    /// The identity used by cursors that return connection-local typed handles.
    fn set_handle(&mut self, _id: VirtualCursorId) {}

    fn filter(
        &mut self,
        runtime: &mut ConnectionRuntime,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()>;

    /// xFilter when at least one argument was selected for all-at-once IN.
    fn filter_with_in(
        &mut self,
        _host: &mut dyn RuntimeVtabFilterHost,
        _index: i32,
        _plan: Option<&[u8]>,
        _args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        Err(unsupported(
            "virtual cursor does not support all-at-once IN filtering",
        ))
    }

    fn next(&mut self, runtime: &mut ConnectionRuntime) -> DbResult<()>;
    fn eof(&self) -> bool;
    fn column(
        &mut self,
        runtime: &mut ConnectionRuntime,
        column: i32,
        no_change: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()>;
    fn rowid(&mut self, runtime: &mut ConnectionRuntime) -> DbResult<i64>;
    fn close(self: Box<Self>, runtime: &mut ConnectionRuntime) -> DbResult<()>;
}

/// Services available only during an xFilter with all-at-once IN arguments.
pub trait RuntimeVtabFilterHost {
    fn runtime(&mut self) -> &mut ConnectionRuntime;

    /// Rewind (`first = true`) or advance a list argument into `output`.
    /// `false` means end of list; a SQL NULL is a value, not exhaustion.
    fn in_value(
        &mut self,
        argument: &Mem<'static>,
        first: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<bool>;
}

struct CursorSlot {
    id: VirtualCursorId,
    table: VirtualTableId,
    statement: StatementId,
    cursor: Option<Box<dyn RuntimeVtabCursor>>,
    shared: Option<SharedCursor>,
}

struct SharedVtab {
    tree: BtreeId,
    connection: ConnectionId,
    name: Box<[u8]>,
    cursors: AtomicUsize,
    disconnect: AtomicBool,
}

// Only the owning connection can invoke callbacks. Peers mark instances while
// holding logical B-tree admission, then the owner drains them at its next entry.
static SHARED_VTABS: Mutex<Vec<Weak<SharedVtab>>> = Mutex::new(Vec::new());

struct SharedCursor(Arc<SharedVtab>);

impl Drop for SharedCursor {
    fn drop(&mut self) {
        self.0.cursors.fetch_sub(1, Ordering::Relaxed);
    }
}

struct RuntimeInstance {
    id: VirtualTableId,
    table: Arc<dyn RuntimeVtabTable>,
    shared: Option<Arc<SharedVtab>>,
}

#[derive(Default)]
pub(super) struct RuntimeVtabs {
    pub(super) registry: VtabRegistry<dyn RuntimeVtabModule>,
    instances: Vec<RuntimeInstance>,
    cursors: Vec<CursorSlot>,
    next_cursor: u64,
    pub(super) callback_depth: usize,
    pub(super) schema_lock: usize,
    pub(super) destroy_depth: usize,
    conflict: Option<ConflictAction>,
    pub(super) node_blobs: Vec<(BlobId, NodeBlob)>,
    pub(super) next_node_blob: u32,
    fts5_overloads: Vec<(fts5::AuxiliaryId, FunctionStep)>,
}

impl RuntimeVtabs {
    pub(super) fn release_modules(&mut self) {
        self.registry = VtabRegistry::default();
    }
}

fn missing_cursor() -> DbError {
    DbError::new(ResultCode::MISUSE, "unknown or active virtual cursor")
}

fn missing_instance() -> DbError {
    DbError::new(
        ResultCode::SCHEMA,
        "virtual table instance is no longer available",
    )
}

impl ConnectionRuntime {
    pub(super) fn invoke_fts3_scalar(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        fts3::invoke_scalar(self, function, args)
    }

    pub(super) fn invoke_fts5_scalar(
        &mut self,
        statement: StatementId,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        fts5::invoke_scalar(self, statement, function, args)
    }

    pub(super) fn is_fts5_overload(&self, function: &FuncDef) -> bool {
        matches!(&function.implementation, FunctionImplementation::Scalar(step)
            if self.vtabs.fts5_overloads.iter().any(|(_, candidate)| Arc::ptr_eq(candidate, step)))
    }

    pub fn register_virtual_table_module(
        &mut self,
        name: &[u8],
        registration: Option<VtabRegistration<dyn RuntimeVtabModule>>,
    ) -> DbResult<()> {
        self.admit(|runtime| {
            if runtime.db.state != OpenState::Open {
                let error = DbError::new(ResultCode::MISUSE, "connection is not open");
                super::super::report(&error);
                return Err(error);
            }
            vtab::sqlite3_create_module_v2(runtime, name, registration)?;
            StatementExpiration::expire_all(&mut runtime.db.statements, false);
            vtab::sqlite3_vtab_unlock_list(runtime)
        })
    }

    pub fn declare_virtual_table(&mut self, sql: &[u8]) -> DbResult<()> {
        let interrupt = self.prepare_interrupt();
        let parser = parser_options(self, 0, interrupt.as_deref());
        vtab::sqlite3_declare_vtab(self, sql, CompileOptions { parser, ..CompileOptions::default() })
    }

    pub fn configure_virtual_table(&mut self, request: VtabConfig) -> DbResult<()> {
        vtab::sqlite3_vtab_config(self, request)
    }

    /// Prepare a shadow-table statement owned by a module instance or cursor.
    /// The module must finalize it during disconnect or cursor close. These
    /// statements do not prevent the connection from starting virtual-table teardown.
    pub fn prepare_virtual_table_sql(
        &mut self,
        sql: &[u8],
        flags: PrepareFlags,
    ) -> DbResult<Option<StatementId>> {
        if self.vtabs.callback_depth == 0 {
            let error = DbError::new(ResultCode::MISUSE, "virtual table callback required");
            super::super::report(&error);
            return Err(error);
        }
        let statement = self
            .prepare_v3(Some(sql), -1, flags.0)
            .map_err(|error| error.error)?
            .statement;
        if let Some(id) = statement {
            let i = self.slot(id).expect("prepared statement has a slot");
            self.statements[i].vtab_internal = true;
        }
        Ok(statement)
    }

    pub(super) fn install_runtime_modules(&mut self) -> DbResult<()> {
        for name in [b"fts3".as_slice(), b"fts4"] {
            if let Some(registry) = self.lifecycle.fts3_registry(name) {
                vtab::sqlite3_vtab_create_module(self, name, Some(fts3::registration(registry)))?;
            }
            if let Some(registry) = self.lifecycle.fts3_registry(b"fts4aux") {
                vtab::sqlite3_vtab_create_module(self, b"fts4aux", Some(fts3_aux::registration(registry)))?;
            }
            if let Some(module) = self.lifecycle.fts3_tokenize_module() {
                vtab::sqlite3_vtab_create_module(
                    self,
                    fts3_fts4::fts3_tokenize_vtab::Fts3TokenizeModule::NAME,
                    Some(fts3_tokenize::registration(module)),
                )?;
            }
        }
        if let Some(registry) = &self.db.fts5 {
            vtab::sqlite3_vtab_create_module(
                self,
                b"fts5",
                Some(fts5::registration(registry.runtime_registry())),
            )?;
            vtab::sqlite3_vtab_create_module(
                self,
                fts5_vocab::NAME,
                Some(fts5_vocab::registration()),
            )?;
        }
        for name in [b"rtree".as_slice(), b"rtree_i32"] {
            if let Some(module) = self.lifecycle.rtree_module(name) {
                vtab::sqlite3_vtab_create_module(self, name, Some(rtree::registration(module)))?;
            }
        }
        json::register(self)
    }

    pub(super) fn close_runtime_vtabs(&mut self) {
        if self.vtabs.instances.is_empty() {
            return;
        }
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all();
        let result = guard.and_then(|_guard| {
            let eponymous = if self.has_external_statements() {
                Ok(())
            } else {
                vtab::sqlite3_vtab_eponymous_table_clear_all(self)
            };
            // A legacy close may return BUSY, and a zombie can still have
            // prepared statements. Their P4 operands need the live instance.
            self.vtabs.registry.queue_disconnects(|id| {
                self.statements.iter().filter(|slot| !slot.vtab_internal).any(|slot| {
                    let Some(stmt) = &slot.statement else {
                        return true;
                    };
                    let root = stmt.code.vm.program();
                    std::iter::once(root)
                        .chain(root.metadata().subprograms.iter().map(|sub| sub.program.as_ref()))
                        .any(|program| program.instructions().iter().any(|op| {
                            matches!(op.p4, vm::P4::VirtualTable(table) if table == id)
                        }))
                })
            });
            eponymous
                .and(vtab::sqlite3_vtab_unlock_list(self))
                .and(vtab::sqlite3_vtab_rollback(self))
        });
        if let Err(error) = result {
            super::super::report(&error);
        }
    }

    pub(super) fn with_vtab_callback<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.vtabs.callback_depth += 1;
        let result = run(self);
        self.vtabs.callback_depth -= 1;
        result
    }

    pub(super) fn vtab_instance(&self, id: VirtualTableId) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        self.runtime_instance(id).map(|instance| Arc::clone(&instance.table))
    }

    fn runtime_instance(&self, id: VirtualTableId) -> DbResult<&RuntimeInstance> {
        self.vtabs
            .instances
            .iter()
            .find(|instance| instance.id == id)
            .ok_or_else(missing_instance)
    }

    pub(super) fn drain_runtime_vtab_disconnects(&mut self) -> DbResult<()> {
        let admission = self.db.locks.admission_handle();
        let _guard = admission.enter_all()?;
        for instance in &self.vtabs.instances {
            if instance.shared.as_ref().is_some_and(|shared| {
                shared.disconnect.load(Ordering::Relaxed)
            }) {
                self.vtabs.registry.queue_disconnect_instance(instance.id);
            }
        }
        vtab::sqlite3_vtab_unlock_list(self)
    }

    fn mark_peer_disconnects(&self, table: TableId, reject_open: bool) -> DbResult<()> {
        let table = self.table(table)?;
        let Some(tree) = self.db.databases.iter().zip(&self.db.trees).find_map(|(db, tree)| {
            tree.as_ref().filter(|tree| {
                db.schema == table.schema && storage::btree::mutation::is_sharable(tree)
            })
        }) else {
            return Ok(());
        };
        let _guard = tree.enter(&self.db.locks)?;
        let mut registry = SHARED_VTABS.lock().expect("shared virtual table registry");
        registry.retain(|entry| entry.strong_count() != 0);
        let peers = || registry.iter().filter_map(Weak::upgrade).filter(|peer| {
            peer.tree == tree.id() && peer.connection != self.db.id
                && peer.name.eq_ignore_ascii_case(&table.name)
        });
        if reject_open && peers().any(|peer| peer.cursors.load(Ordering::Relaxed) != 0) {
            return Err(DbError::new(ResultCode::LOCKED, "virtual table has open cursors"));
        }
        for peer in peers() {
            peer.disconnect.store(true, Ordering::Relaxed);
        }
        Ok(())
    }

    fn register_shared_vtab(&self, database: &[u8], name: &[u8]) -> DbResult<Option<Arc<SharedVtab>>> {
        let Some(db) = self.db.find_db_name(database) else {
            return Ok(None);
        };
        let Some(tree) = self.db.trees[db.index()].as_ref()
            .filter(|tree| storage::btree::mutation::is_sharable(tree))
        else {
            return Ok(None);
        };
        let _guard = tree.enter(&self.db.locks)?;
        let table = self.find_vtab_table(db, name)?;
        if table.is_none() || table != self.vtabs.registry.constructing_table() {
            return Ok(None);
        }
        let entry = Arc::new(SharedVtab {
            tree: tree.id(),
            connection: self.db.id,
            name: copy_bytes(name)?.into_boxed_slice(),
            cursors: AtomicUsize::new(0),
            disconnect: AtomicBool::new(false),
        });
        let mut registry = SHARED_VTABS.lock().expect("shared virtual table registry");
        registry.retain(|entry| entry.strong_count() != 0);
        registry.try_reserve(1)?;
        registry.push(Arc::downgrade(&entry));
        Ok(Some(entry))
    }

    pub(super) fn next_virtual_cursor_id(&mut self) -> DbResult<VirtualCursorId> {
        let id = VirtualCursorId(self.vtabs.next_cursor);
        self.vtabs.next_cursor = id.0.checked_add(1).ok_or_else(|| {
            DbError::new(ResultCode::FULL, "virtual cursor identifiers exhausted")
        })?;
        Ok(id)
    }

    pub(super) fn open_vtab_cursor(
        &mut self,
        table: VirtualTableId,
        statement: StatementId,
    ) -> DbResult<VirtualCursorId> {
        let id = self.next_virtual_cursor_id()?;
        self.vtabs.cursors.try_reserve(1)?;
        let instance = self.runtime_instance(table)?;
        let shared = if let Some(shared) = &instance.shared {
            if shared.disconnect.load(Ordering::Relaxed) {
                return Err(missing_instance());
            }
            shared.cursors.fetch_add(1, Ordering::Relaxed);
            Some(SharedCursor(Arc::clone(shared)))
        } else {
            None
        };
        let instance = Arc::clone(&instance.table);
        self.vtabs.registry.cursor_opened(table)?;
        self.vtabs.cursors.push(CursorSlot {
            id,
            table,
            statement,
            cursor: None,
            shared,
        });
        let result = self.with_vtab_callback(|runtime| instance.open(runtime));
        let i = self.vtab_cursor_slot(id)?;
        match result {
            Ok(mut cursor) => {
                cursor.set_handle(id);
                self.vtabs.cursors[i].cursor = Some(cursor);
                Ok(id)
            }
            Err(error) => {
                self.vtabs.cursors.remove(i);
                if let Err(cleanup) = vtab::vtab_cursor_closed(self, table) {
                    super::super::report(&cleanup);
                }
                Err(error)
            }
        }
    }

    fn vtab_cursor_slot(&self, id: VirtualCursorId) -> DbResult<usize> {
        self.vtabs
            .cursors
            .iter()
            .position(|slot| slot.id == id)
            .ok_or_else(missing_cursor)
    }

    pub(super) fn with_vtab_cursor<T>(
        &mut self,
        id: VirtualCursorId,
        run: impl FnOnce(&mut dyn RuntimeVtabCursor, &mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let mut cursor = self.take_vtab_cursor(id)?;
        let result = run(cursor.as_mut(), self);
        self.restore_vtab_cursor(id, cursor)?;
        result
    }

    /// Enter the callback scope and check out the cursor until it is restored.
    pub(super) fn take_vtab_cursor(
        &mut self,
        id: VirtualCursorId,
    ) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        let i = self.vtab_cursor_slot(id)?;
        let cursor = self.vtabs.cursors[i]
            .cursor
            .take()
            .ok_or_else(missing_cursor)?;
        self.vtabs.callback_depth += 1;
        Ok(cursor)
    }

    pub(super) fn restore_vtab_cursor(
        &mut self,
        id: VirtualCursorId,
        cursor: Box<dyn RuntimeVtabCursor>,
    ) -> DbResult<()> {
        self.vtabs.callback_depth -= 1;
        let i = self.vtab_cursor_slot(id)?;
        self.vtabs.cursors[i].cursor = Some(cursor);
        Ok(())
    }

    pub(super) fn close_vtab_cursor(&mut self, id: VirtualCursorId) -> DbResult<ResultCode> {
        let i = self.vtab_cursor_slot(id)?;
        if self.vtabs.cursors[i].cursor.is_none() {
            return Err(missing_cursor());
        }
        let slot = self.vtabs.cursors.remove(i);
        let cursor = slot.cursor.expect("checked before removal");
        let closed = self.with_vtab_callback(|runtime| cursor.close(runtime));
        drop(slot.shared);
        let released = vtab::vtab_cursor_closed(self, slot.table);
        Ok(closed
            .and(released)
            .map_or_else(|error| error.code, |()| ResultCode::OK))
    }

    pub(super) fn update_vtab(
        &mut self,
        id: VirtualTableId,
        args: &mut [Mem<'static>],
        conflict: ConflictAction,
    ) -> DbResult<(bool, Result<i64, AbortError>)> {
        let supports_conflict = self
            .vtabs
            .registry
            .instance(id)
            .ok_or_else(missing_instance)?
            .supports_constraints;
        let table = self.vtab_instance(id)?;
        let previous = self.vtabs.conflict.replace(conflict);
        let result = self.with_vtab_callback(|runtime| table.update(runtime, args, conflict));
        self.vtabs.conflict = previous;
        Ok((supports_conflict, result))
    }

    pub(super) fn module_shadow_name(&self, name: &[u8], suffix: &[u8]) -> bool {
        self.vtabs
            .registry
            .module_callbacks(name)
            .is_some_and(|(version, module)| version >= 3 && module.shadow_name(suffix))
    }
}

impl VtabHost for ConnectionRuntime {
    type Callbacks = dyn RuntimeVtabModule;

    fn vtabs(&mut self) -> &mut VtabRegistry<Self::Callbacks> {
        &mut self.vtabs.registry
    }
    fn connection_id(&self) -> ConnectionId {
        self.db.id
    }
    fn with_vtab_admission<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.admit(run)
    }
    fn record_vtab_error(&mut self, error: &DbError) {
        self.publish_result(Some(error), None);
    }
    fn record_vtab_error_code(&mut self, code: ResultCode) {
        self.db.set_error(code, None);
    }
    fn vtab_definition(&self, table: TableId) -> DbResult<VtabDefinition> {
        let table = self.table(table)?;
        let TableKind::Virtual { arguments } = &table.kind else {
            return Err(missing_instance());
        };
        let [module, database, _, arguments @ ..] = arguments.as_slice() else {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "incomplete virtual table definition",
            ));
        };
        let mut copied = Vec::new();
        copied.try_reserve_exact(arguments.len())?;
        for arg in arguments {
            copied.push(copy_bytes(arg)?.into_boxed_slice());
        }
        Ok(VtabDefinition {
            name: copy_bytes(&table.name)?.into_boxed_slice(),
            module: copy_bytes(module)?.into_boxed_slice(),
            database: copy_bytes(database)?.into_boxed_slice(),
            arguments: copied,
            schema_declared: !table.columns.is_empty(),
        })
    }
    fn find_vtab_table(&self, db: DbId, name: &[u8]) -> DbResult<Option<TableId>> {
        Ok(self.schema(db)?.schema.tables.find(name).copied())
    }
    fn install_vtab_declaration(
        &mut self,
        table: TableId,
        declaration: Table,
        primary: Option<Index>,
    ) -> DbResult<()> {
        self.catalog
            .install_vtab_declaration(table, declaration, primary)
    }
    fn with_vtab_declared_table<T>(
        &mut self,
        table: TableId,
        run: impl FnOnce(&mut Table) -> DbResult<T>,
    ) -> DbResult<T> {
        self.catalog.with_table_mut(table, run)
    }
    fn mark_vtab_shadows(&mut self, table: TableId) -> DbResult<()> {
        let definition = self.vtab_definition(table)?;
        let module = self.vtabs.registry.module_callbacks(&definition.module);
        self.catalog.mark_vtab_shadows(table, |suffix| {
            Ok(module
                .as_ref()
                .is_some_and(|(version, module)| *version >= 3 && module.shadow_name(suffix)))
        })
    }
    fn retire_peer_vtab_instances(&mut self, table: TableId) -> DbResult<()> {
        self.mark_peer_disconnects(table, true)
    }
    fn queue_peer_vtab_disconnects(&mut self, table: TableId) -> DbResult<()> {
        self.mark_peer_disconnects(table, false)
    }
    fn create_eponymous_table(&mut self, name: &[u8]) -> DbResult<TableId> {
        self.catalog
            .create_eponymous_table(name, self.db.databases[DbId::MAIN.index()].schema)
    }
    fn erase_eponymous_table(&mut self, table: TableId) {
        self.catalog.erase_eponymous_table(table);
    }
    fn vtab_schema_lock(&mut self, acquire: bool) {
        if acquire {
            self.vtabs.schema_lock += 1;
        } else {
            self.vtabs.schema_lock -= 1;
        }
    }
    fn vtab_construct(
        &mut self,
        module: &Self::Callbacks,
        id: VirtualTableId,
        create: bool,
        args: &[&[u8]],
    ) -> DbResult<()> {
        let [_, database, name, ..] = args else {
            return Err(DbError::new(ResultCode::MISUSE, "incomplete virtual table arguments"));
        };
        let shared = self.register_shared_vtab(database, name)?;
        let instance =
            self.with_vtab_callback(|runtime| module.construct(runtime, id, create, args))?;
        if let Err(error) = self.vtabs.instances.try_reserve(1) {
            if let Err(cleanup) =
                self.with_vtab_callback(|runtime| instance.lifecycle(runtime, VtabCall::Disconnect))
            {
                super::super::report(&cleanup);
            }
            return Err(error.into());
        }
        self.vtabs.instances.push(RuntimeInstance { id, table: instance, shared });
        Ok(())
    }
    fn invoke_vtab(
        &mut self,
        _: &Self::Callbacks,
        id: VirtualTableId,
        call: VtabCall,
    ) -> DbResult<()> {
        let table = self.vtab_instance(id)?;
        self.vtabs.destroy_depth += usize::from(call == VtabCall::Destroy);
        let result = self.with_vtab_callback(|runtime| table.lifecycle(runtime, call));
        self.vtabs.destroy_depth -= usize::from(call == VtabCall::Destroy);
        if call == VtabCall::Disconnect || (call == VtabCall::Destroy && result.is_ok()) {
            self.vtabs.instances.retain(|instance| instance.id != id);
        }
        result
    }
    fn invoke_vtab_sync(
        &mut self,
        _: &Self::Callbacks,
        id: VirtualTableId,
        _: StatementId,
        message: &mut Option<Cow<'static, [u8]>>,
    ) -> DbResult<()> {
        let table = self.vtab_instance(id)?;
        let (result, diagnostic) = self.with_vtab_callback(|runtime| table.sync(runtime));
        if diagnostic.is_some() {
            *message = diagnostic;
        }
        result
    }
    fn vtab_savepoint_depth(&self) -> i32 {
        (self.db.savepoints.len() as i32) + self.db.statement_savepoints as i32
    }
    fn vtab_defensive(&self) -> bool {
        self.db.flags.contains(ConnectionFlags::DEFENSIVE)
    }
    fn set_vtab_defensive(&mut self, enabled: bool) {
        if enabled {
            self.db.flags.insert(ConnectionFlags::DEFENSIVE);
        } else {
            self.db.flags.remove(ConnectionFlags::DEFENSIVE);
        }
    }
    fn vtab_conflict(&self) -> ConflictAction {
        self.vtabs.conflict.unwrap_or(ConflictAction::Abort)
    }
    fn vtab_column_table(&self, expr: &Expr) -> DbResult<Option<TableId>> {
        Ok(match expr.detail {
            ExprDetail::Table(table) => table,
            _ => None,
        })
    }
    fn vtab_find_function(
        &mut self,
        _: &Self::Callbacks,
        id: VirtualTableId,
        name: &[u8],
        arity: i16,
    ) -> DbResult<Option<FuncDef>> {
        let table = self.vtab_instance(id)?;
        self.with_vtab_callback(|runtime| table.function(runtime, name, arity))
    }
}
