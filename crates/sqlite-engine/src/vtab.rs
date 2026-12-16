#![forbid(unsafe_code)]

use std::{borrow::Cow, sync::Arc};

use compiler::{parse_vtab_declaration, CompileHost, CompileOptions};
use core::sqliteint::{
    ColumnFlags, ConflictAction, ConnectionId, DbError, DbResult, Expr, ExprOp, FuncDef,
    FuncDestructor, Index, ModuleId, Parse, ResultCode, SavepointOp, Table, TableFlags, TableId,
    VTable, VirtualTableId, VtabCtx, VtabRisk, SQLITE_FUNC_EPHEM, SQLITE_FUNC_INTERNAL,
};
use syntax::parse::TokenKind;
use syntax::tokenize::sqlite3_get_token;

use super::legacy::{c_string, copy_bytes};
use super::main::part_01::{report, sqlite3_errstr};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Constructor {
    ConnectOnly,
    Shared,
    Separate,
}

#[derive(Clone, Copy)]
pub struct VtabMethods {
    pub version: i32,
    pub constructor: Constructor,
    pub update: bool,
    pub destroy: bool,
    pub begin: bool,
    pub sync: bool,
    pub commit: bool,
    pub rollback: bool,
    pub savepoint: bool,
    pub release: bool,
    pub rollback_to: bool,
}

pub struct VtabRegistration<C: ?Sized> {
    pub callbacks: Arc<C>,
    pub methods: VtabMethods,
    pub destructor: Option<FuncDestructor>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VtabCall {
    Disconnect,
    Destroy,
    Begin,
    Sync,
    Commit,
    Rollback,
    Savepoint(SavepointOp, i32),
}

struct Module<C: ?Sized> {
    id: ModuleId,
    name: Box<[u8]>,
    callbacks: Arc<C>,
    methods: VtabMethods,
    _destructor: Option<FuncDestructor>,
}

struct Instance<C: ?Sized> {
    module: Arc<Module<C>>,
    vtable: VTable,
    references: usize,
    open_cursors: usize,
    live: bool,
    attachment: Attachment,
    disconnect_next: Option<VirtualTableId>,
}

#[derive(PartialEq, Eq)]
enum Attachment {
    // Visible to reentrant lookups, but the marking frame owns the initial reference.
    MarkingShadows,
    Attached,
    Detached,
}

impl Attachment {
    /// Unlink and report whether the catalog reference needs to be released.
    fn unlink(&mut self) -> bool {
        std::mem::replace(self, Self::Detached) == Self::Attached
    }
}

struct Construction {
    context: VtabCtx,
    writable: bool,
    schema_declared: bool,
}

/// Connection-local state. References from statements and transactions can
/// outlive a schema entry or a replaced module registration.
pub struct VtabRegistry<C: ?Sized> {
    modules: Vec<Arc<Module<C>>>,
    instances: Vec<Instance<C>>,
    disconnect: Option<VirtualTableId>,
    eponymous: Vec<(ModuleId, TableId)>,
    contexts: Vec<Construction>,
    transactions: Vec<VirtualTableId>,
    suspended_transactions: usize,
    next_module: u32,
    next_instance: u32,
}

impl<C: ?Sized> Default for VtabRegistry<C> {
    fn default() -> Self {
        Self {
            modules: Vec::new(),
            instances: Vec::new(),
            disconnect: None,
            eponymous: Vec::new(),
            contexts: Vec::new(),
            transactions: Vec::new(),
            suspended_transactions: 0,
            next_module: 0,
            next_instance: 0,
        }
    }
}

impl<C: ?Sized> VtabRegistry<C> {
    pub(crate) fn module_names(&self) -> impl Iterator<Item = &[u8]> {
        self.modules.iter().map(|module| module.name.as_ref())
    }

    pub(crate) fn methods(&self, id: VirtualTableId) -> DbResult<VtabMethods> {
        self.instances
            .iter()
            .find(|instance| instance.live && instance.vtable.handle == id)
            .map(|instance| instance.module.methods)
            .ok_or_else(missing_instance)
    }

    pub(crate) fn module_callbacks(&self, name: &[u8]) -> Option<(i32, Arc<C>)> {
        self.modules
            .iter()
            .find(|module| module.name.eq_ignore_ascii_case(name))
            .map(|module| (module.methods.version, Arc::clone(&module.callbacks)))
    }

    pub(crate) fn queue_disconnects(&mut self, mut retain: impl FnMut(VirtualTableId) -> bool) {
        for instance in &mut self.instances {
            if !retain(instance.vtable.handle) && instance.attachment.unlink() {
                instance.disconnect_next = self.disconnect;
                self.disconnect = Some(instance.vtable.handle);
            }
        }
    }

    pub fn instance(&self, id: VirtualTableId) -> Option<&VTable> {
        self.instances
            .iter()
            .find(|instance| instance.vtable.handle == id && instance.live)
            .map(|instance| &instance.vtable)
    }

    fn instance_mut(&mut self, id: VirtualTableId) -> Option<&mut Instance<C>> {
        self.instances
            .iter_mut()
            .find(|instance| instance.vtable.handle == id)
    }

    pub fn in_sync(&self) -> bool {
        self.suspended_transactions != 0
    }

    pub fn cursor_opened(&mut self, id: VirtualTableId) -> DbResult<()> {
        let instance = self
            .instance_mut(id)
            .filter(|instance| instance.live)
            .ok_or_else(missing_instance)?;
        instance.open_cursors += 1;
        instance.references += 1;
        Ok(())
    }

    /// Unlink this connection's catalog reference without running callbacks
    /// or releasing references owned by statements, cursors or transactions.
    /// The caller holds admission for the table's shared schema.
    pub fn queue_disconnect(&mut self, table: TableId) {
        let Some(instance) = self.instances.iter().find(|instance| {
            instance.attachment != Attachment::Detached && instance.vtable.table == table
        }) else {
            return;
        };
        self.queue_disconnect_instance(instance.vtable.handle);
    }

    pub(crate) fn queue_disconnect_instance(&mut self, id: VirtualTableId) {
        let Some(instance) = self.instances.iter_mut().find(|item| item.vtable.handle == id) else {
            return;
        };
        if instance.attachment.unlink() {
            instance.disconnect_next = self.disconnect;
            self.disconnect = Some(instance.vtable.handle);
        }
    }

    pub(crate) fn constructing_table(&self) -> Option<TableId> {
        self.contexts.last().map(|frame| frame.context.table)
    }
}

pub struct VtabDefinition {
    pub name: Box<[u8]>,
    pub module: Box<[u8]>,
    pub database: Box<[u8]>,
    pub arguments: Vec<Box<[u8]>>,
    pub schema_declared: bool,
}

pub trait VtabHost {
    type Callbacks: ?Sized;

    fn vtabs(&mut self) -> &mut VtabRegistry<Self::Callbacks>;
    fn connection_id(&self) -> ConnectionId;
    fn with_vtab_admission<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T;
    fn record_vtab_error(&mut self, error: &DbError);
    fn record_vtab_error_code(&mut self, code: ResultCode);
    fn vtab_definition(&self, table: TableId) -> DbResult<VtabDefinition>;
    fn find_vtab_table(&self, db: core::sqliteint::DbId, name: &[u8]) -> DbResult<Option<TableId>>;
    /// Install the declaration's columns, rowid flags and primary key on
    /// the existing virtual descriptor, without callbacks or a schema-version
    /// change. Leave the descriptor installed if the constructor later fails.
    fn install_vtab_declaration(
        &mut self,
        table: TableId,
        declaration: Table,
        primary_key: Option<Index>,
    ) -> DbResult<()>;
    /// Borrow the installed descriptor for catalog-only work, without callbacks.
    fn with_vtab_declared_table<T>(
        &mut self,
        table: TableId,
        run: impl FnOnce(&mut Table) -> DbResult<T>,
    ) -> DbResult<T>;
    /// Shadow marks must be safe to repeat after a failed marking pass.
    fn mark_vtab_shadows(&mut self, table: TableId) -> DbResult<()>;
    /// With shared-cache admission held, reject open cursors on the other
    /// connections, then unlink their instances for deferred disconnect.
    fn retire_peer_vtab_instances(&mut self, table: TableId) -> DbResult<()>;
    /// Queue the owning connections' shared-schema instances using
    /// `VtabRegistry::queue_disconnect`. The caller holds shared B-tree
    /// admission; do not reject open cursors or run callbacks here. If
    /// admission fails, leave all of the peer registries unchanged.
    fn queue_peer_vtab_disconnects(&mut self, table: TableId) -> DbResult<()>;
    fn create_eponymous_table(&mut self, name: &[u8]) -> DbResult<TableId>;
    fn erase_eponymous_table(&mut self, table: TableId);
    fn vtab_schema_lock(&mut self, acquire: bool);
    fn vtab_construct(
        &mut self,
        module: &Self::Callbacks,
        id: VirtualTableId,
        create: bool,
        arguments: &[&[u8]],
    ) -> DbResult<()>;
    fn invoke_vtab(
        &mut self,
        module: &Self::Callbacks,
        id: VirtualTableId,
        call: VtabCall,
    ) -> DbResult<()>;
    fn import_vtab_sync_error(
        &mut self,
        _statement: core::sqliteint::StatementId,
        _id: VirtualTableId,
    ) {
    }
    fn invoke_vtab_sync(
        &mut self,
        module: &Self::Callbacks,
        id: VirtualTableId,
        statement: core::sqliteint::StatementId,
        _message: &mut Option<Cow<'static, [u8]>>,
    ) -> DbResult<()> {
        let result = self.invoke_vtab(module, id, VtabCall::Sync);
        self.import_vtab_sync_error(statement, id);
        result
    }
    fn vtab_savepoint_depth(&self) -> i32;
    fn vtab_defensive(&self) -> bool;
    fn set_vtab_defensive(&mut self, enabled: bool);
    fn vtab_conflict(&self) -> ConflictAction;
    fn vtab_column_table(&self, expression: &Expr) -> DbResult<Option<TableId>>;
    fn vtab_find_function(
        &mut self,
        module: &Self::Callbacks,
        id: VirtualTableId,
        name: &[u8],
        arity: i16,
    ) -> DbResult<Option<FuncDef>>;
}

fn missing_instance() -> DbError {
    DbError::new(ResultCode::INTERNAL, "unknown virtual table instance")
}

fn module_error(name: &[u8]) -> DbResult<DbError> {
    diagnostic(ResultCode::ERROR, b"no such module: ", name)
}

fn diagnostic(code: ResultCode, prefix: &[u8], name: &[u8]) -> DbResult<DbError> {
    let mut message = copy_bytes(prefix)?;
    message.try_reserve_exact(name.len())?;
    message.extend_from_slice(name);
    Ok(DbError::from_bytes(code, message))
}

fn allocate_id(next: &mut u32) -> DbResult<u32> {
    let id = *next;
    *next = id
        .checked_add(1)
        .ok_or_else(|| DbError::new(ResultCode::FULL, "virtual table identifiers exhausted"))?;
    Ok(id)
}

pub fn sqlite3_vtab_create_module<H: VtabHost>(
    host: &mut H,
    name: &[u8],
    definition: Option<VtabRegistration<H::Callbacks>>,
) -> DbResult<Option<ModuleId>> {
    let name = c_string(name);
    let previous = host
        .vtabs()
        .modules
        .iter()
        .position(|m| m.name.eq_ignore_ascii_case(name));
    let inserted = if let Some(VtabRegistration {
        callbacks,
        methods,
        destructor,
    }) = definition
    {
        let registry = host.vtabs();
        if previous.is_none() {
            registry.modules.try_reserve(1)?;
        }
        let name = copy_bytes(name)?.into_boxed_slice();
        let id = ModuleId(allocate_id(&mut registry.next_module)?);
        Some(Arc::new(Module {
            name,
            id,
            callbacks,
            methods,
            _destructor: destructor,
        }))
    } else {
        None
    };
    let id = inserted.as_ref().map(|module| module.id);
    let removed = match (previous, inserted) {
        (Some(index), Some(module)) => {
            Some(std::mem::replace(&mut host.vtabs().modules[index], module))
        }
        (Some(index), None) => Some(host.vtabs().modules.remove(index)),
        (None, Some(module)) => {
            host.vtabs().modules.insert(0, module);
            None
        }
        (None, None) => None,
    };
    if let Some(removed) = removed {
        sqlite3_vtab_eponymous_table_clear(host, removed.id)?;
        sqlite3_vtab_module_unref(removed);
    }
    Ok(id)
}

fn sqlite3_vtab_module_unref<C: ?Sized>(module: Arc<Module<C>>) {
    drop(module);
}

pub fn sqlite3_create_module<H: VtabHost>(
    host: &mut H,
    name: &[u8],
    definition: Option<(Arc<H::Callbacks>, VtabMethods)>,
) -> DbResult<()> {
    sqlite3_create_module_v2(
        host,
        name,
        definition.map(|(callbacks, methods)| VtabRegistration {
            callbacks,
            methods,
            destructor: None,
        }),
    )
}

pub fn sqlite3_create_module_v2<H: VtabHost>(
    host: &mut H,
    name: &[u8],
    definition: Option<VtabRegistration<H::Callbacks>>,
) -> DbResult<()> {
    host.with_vtab_admission(|host| {
        sqlite3_vtab_create_module(host, name, definition)
            .map(|_| ())
            .inspect_err(|error| host.record_vtab_error(error))
    })
}

pub fn sqlite3_drop_modules(host: &mut impl VtabHost, keep: &[&[u8]]) -> DbResult<()> {
    host.with_vtab_admission(|host| {
        let mut removed = Vec::new();
        removed.try_reserve_exact(host.vtabs().modules.len())?;
        for module in &host.vtabs().modules {
            if !keep
                .iter()
                .any(|&name| c_string(name) == module.name.as_ref())
            {
                removed.push(Arc::clone(module));
            }
        }
        for module in removed {
            if let Some(index) = host
                .vtabs()
                .modules
                .iter()
                .position(|entry| entry.id == module.id)
            {
                host.vtabs().modules.remove(index);
                sqlite3_vtab_eponymous_table_clear(host, module.id)?;
            }
            sqlite3_vtab_module_unref(module);
        }
        Ok(())
    })
}

pub fn sqlite3_get_vtable(host: &mut impl VtabHost, table: TableId) -> Option<VirtualTableId> {
    host.vtabs()
        .instances
        .iter()
        .find(|instance| {
            instance.attachment != Attachment::Detached && instance.vtable.table == table
        })
        .map(|instance| instance.vtable.handle)
}

pub fn sqlite3_vtab_lock(host: &mut impl VtabHost, id: VirtualTableId) -> DbResult<()> {
    host.vtabs()
        .instance_mut(id)
        .ok_or_else(missing_instance)?
        .references += 1;
    Ok(())
}

pub fn sqlite3_vtab_unlock(host: &mut impl VtabHost, id: VirtualTableId) -> DbResult<()> {
    let Some(index) = host
        .vtabs()
        .instances
        .iter()
        .position(|item| item.vtable.handle == id)
    else {
        return Err(missing_instance());
    };
    let instance = &mut host.vtabs().instances[index];
    instance.references -= 1;
    if instance.references == 0 {
        let instance = host.vtabs().instances.remove(index);
        if instance.live {
            let _result = host.invoke_vtab(&instance.module.callbacks, id, VtabCall::Disconnect);
        }
        sqlite3_vtab_module_unref(instance.module);
    }
    Ok(())
}

pub fn vtab_cursor_closed(host: &mut impl VtabHost, id: VirtualTableId) -> DbResult<()> {
    let instance = host.vtabs().instance_mut(id).ok_or_else(missing_instance)?;
    instance.open_cursors = instance
        .open_cursors
        .checked_sub(1)
        .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "virtual cursor was not open"))?;
    sqlite3_vtab_unlock(host, id)
}

pub fn sqlite3_vtab_disconnect(host: &mut impl VtabHost, table: TableId) -> DbResult<()> {
    if let Some(id) = sqlite3_get_vtable(host, table) {
        let instance = host.vtabs().instance_mut(id).ok_or_else(missing_instance)?;
        if instance.attachment.unlink() {
            sqlite3_vtab_unlock(host, id)?;
        }
    }
    Ok(())
}

/// With shared B-tree admission held, queue every owning connection's
/// instance. Disconnect callbacks run on each connection at its own drain.
pub fn sqlite3_vtab_clear(host: &mut impl VtabHost, table: TableId) -> DbResult<()> {
    host.queue_peer_vtab_disconnects(table)?;
    host.vtabs().queue_disconnect(table);
    Ok(())
}

pub fn sqlite3_vtab_unlock_list(host: &mut impl VtabHost) -> DbResult<()> {
    let mut retired = host.vtabs().disconnect.take();
    let mut result = Ok(());
    while let Some(id) = retired {
        retired = host
            .vtabs()
            .instance_mut(id)
            .ok_or_else(missing_instance)?
            .disconnect_next
            .take();
        result = result.and(sqlite3_vtab_unlock(host, id));
    }
    result
}

fn take_hidden(declared: &mut Option<Box<[u8]>>) -> DbResult<bool> {
    let Some(ty) = declared.as_deref() else {
        return Ok(false);
    };
    let hidden = ty.windows(6).enumerate().find_map(|(i, word)| {
        (word.eq_ignore_ascii_case(b"hidden")
            && (i == 0 || ty[i - 1] == b' ')
            && ty.get(i + 6).is_none_or(|&b| b == b' '))
        .then_some(i)
    });
    let Some(index) = hidden else {
        return Ok(false);
    };
    let end = index + 6;
    let mut text = copy_bytes(&ty[..index])?;
    if end == ty.len() {
        if index != 0 {
            text.pop();
        }
    } else {
        text.try_reserve_exact(ty.len() - end - 1)?;
        text.extend_from_slice(&ty[end + 1..]);
        if end + 1 == ty.len() && index != 0 {
            text.pop();
        }
    }
    *declared = Some(text.into_boxed_slice());
    Ok(true)
}

fn mark_hidden_columns(table: &mut Table) -> DbResult<()> {
    let mut saw_hidden = false;
    for column in &mut table.columns {
        if column.is_hidden() || take_hidden(&mut column.declared_type)? {
            column.flags.insert(ColumnFlags::HIDDEN);
            table.flags.insert(TableFlags::HAS_HIDDEN);
            saw_hidden = true;
        } else if saw_hidden {
            table.flags.insert(TableFlags::OUT_OF_ORDER_HIDDEN);
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstructionKind {
    Connect,
    Create,
    Eponymous,
}

fn vtab_call_constructor<H: VtabHost>(
    host: &mut H,
    table: TableId,
    definition: &VtabDefinition,
    module: Arc<Module<H::Callbacks>>,
    kind: ConstructionKind,
) -> DbResult<VirtualTableId> {
    let registry = host.vtabs();
    if registry
        .contexts
        .iter()
        .any(|frame| frame.context.table == table)
        || registry.instances.iter().any(|instance| {
            instance.attachment == Attachment::MarkingShadows && instance.vtable.table == table
        })
    {
        return Err(diagnostic(
            ResultCode::LOCKED,
            b"vtable constructor called recursively: ",
            &definition.name,
        )?);
    }
    let mut args = Vec::new();
    args.try_reserve_exact(definition.arguments.len() + 3)?;
    args.extend([
        definition.module.as_ref(),
        definition.database.as_ref(),
        definition.name.as_ref(),
    ]);
    args.extend(definition.arguments.iter().map(AsRef::as_ref));
    let connection = host.connection_id();
    let registry = host.vtabs();
    registry.contexts.try_reserve(1)?;
    let id = VirtualTableId(allocate_id(&mut registry.next_instance)?);
    registry.contexts.push(Construction {
        context: VtabCtx {
            table,
            instance: id,
            declared: false,
            supports_constraints: false,
            uses_all_schemas: false,
            risk: VtabRisk::Normal,
        },
        writable: module.methods.update,
        schema_declared: definition.schema_declared,
    });
    let result = host.vtab_construct(
        &module.callbacks,
        id,
        kind == ConstructionKind::Create,
        &args,
    );
    let frame = host
        .vtabs()
        .contexts
        .pop()
        .expect("virtual constructor must retain its admitted context");
    if let Err(error) = result {
        return if error.message_bytes().is_empty() {
            Err(diagnostic(
                error.code,
                b"vtable constructor failed: ",
                &definition.name,
            )?)
        } else {
            Err(error)
        };
    }
    let result = (|| {
        if !frame.context.declared {
            return Err(diagnostic(
                ResultCode::ERROR,
                b"vtable constructor did not declare schema: ",
                &definition.name,
            )?);
        }
        host.with_vtab_declared_table(table, mark_hidden_columns)?;
        host.vtabs().instances.try_reserve(1)?;
        Ok(())
    })();
    if let Err(error) = result {
        let _result = host.invoke_vtab(&module.callbacks, id, VtabCall::Disconnect);
        return Err(error);
    }
    host.vtabs().instances.push(Instance {
        module: Arc::clone(&module),
        vtable: VTable {
            connection,
            table,
            module: module.id,
            handle: id,
            savepoint: 0,
            supports_constraints: frame.context.supports_constraints,
            uses_all_schemas: frame.context.uses_all_schemas,
            risk: frame.context.risk,
        },
        references: 1,
        open_cursors: 0,
        live: true,
        attachment: if kind == ConstructionKind::Connect {
            Attachment::MarkingShadows
        } else {
            Attachment::Attached
        },
        disconnect_next: None,
    });
    if kind == ConstructionKind::Connect {
        let marked = host.mark_vtab_shadows(table);
        let instance = host.vtabs().instance_mut(id).ok_or_else(missing_instance)?;
        let connected = marked.and_then(|()| {
            if instance.attachment == Attachment::MarkingShadows {
                instance.attachment = Attachment::Attached;
                Ok(())
            } else {
                Err(DbError::new(
                    ResultCode::SCHEMA,
                    "virtual table schema changed during connect",
                ))
            }
        });
        if let Err(error) = connected {
            instance.attachment = Attachment::Detached;
            sqlite3_vtab_unlock(host, id)?;
            return Err(error);
        }
    }
    Ok(id)
}

fn lookup_module<H: VtabHost>(host: &mut H, name: &[u8]) -> Option<Arc<Module<H::Callbacks>>> {
    host.vtabs()
        .modules
        .iter()
        .find(|m| m.name.eq_ignore_ascii_case(name))
        .cloned()
}

pub fn sqlite3_vtab_call_connect(
    host: &mut impl VtabHost,
    table: TableId,
) -> DbResult<VirtualTableId> {
    if let Some(id) = sqlite3_get_vtable(host, table) {
        return Ok(id);
    }
    let definition = host.vtab_definition(table)?;
    let Some(module) = lookup_module(host, &definition.module) else {
        return Err(module_error(&definition.module)?);
    };
    vtab_call_constructor(host, table, &definition, module, ConstructionKind::Connect)
}

pub fn sqlite3_vtab_call_create(
    host: &mut impl VtabHost,
    table: TableId,
) -> DbResult<VirtualTableId> {
    let definition = host.vtab_definition(table)?;
    let Some(module) = lookup_module(host, &definition.module).filter(|module| {
        module.methods.constructor != Constructor::ConnectOnly && module.methods.destroy
    }) else {
        return Err(module_error(&definition.module)?);
    };
    if host.vtabs().in_sync() {
        return Err(DbError::new(
            ResultCode::LOCKED,
            "virtual table transaction is being finalized",
        ));
    }
    host.vtab_schema_lock(true);
    let id = vtab_call_constructor(
        host,
        table,
        &definition,
        Arc::clone(&module),
        ConstructionKind::Create,
    );
    host.vtab_schema_lock(false);
    let id = id?;
    grow_vtrans(host)?;
    add_to_vtrans(host, id)?;
    if module.methods.version >= 2 {
        open_current_savepoint(host, &module, id)?;
    }
    Ok(id)
}

pub fn sqlite3_vtab_call_destroy(
    host: &mut impl VtabHost,
    db: core::sqliteint::DbId,
    name: &[u8],
) -> DbResult<()> {
    let Some(table) = host.find_vtab_table(db, name)? else {
        return Ok(());
    };
    let Some(id) = sqlite3_get_vtable(host, table) else {
        return Ok(());
    };
    let item = host.vtabs().instance_mut(id).ok_or_else(missing_instance)?;
    if item.open_cursors != 0 {
        return Err(DbError::new(
            ResultCode::LOCKED,
            "virtual table has open cursors",
        ));
    }
    let module = Arc::clone(&item.module);
    let call = if module.methods.destroy {
        VtabCall::Destroy
    } else {
        VtabCall::Disconnect
    };
    host.retire_peer_vtab_instances(table)?;
    host.invoke_vtab(&module.callbacks, id, call)?;
    let item = host.vtabs().instance_mut(id).ok_or_else(missing_instance)?;
    item.live = false;
    if item.attachment.unlink() {
        sqlite3_vtab_unlock(host, id)?;
    }
    Ok(())
}

pub fn sqlite3_declare_vtab<H: VtabHost + CompileHost>(
    host: &mut H,
    sql: &[u8],
    options: CompileOptions<'_>,
) -> DbResult<()> {
    // The parser's keyword check precedes the context check in SQLite.
    let mut sql_prefix = c_string(sql);
    for expected in [TokenKind::Create, TokenKind::Table] {
        loop {
            let (kind, len) = sqlite3_get_token(sql_prefix);
            sql_prefix = &sql_prefix[len..];
            match kind {
                TokenKind::Space | TokenKind::Comment => {}
                _ if kind == expected => break,
                _ => {
                    let error = DbError::new(ResultCode::ERROR, "syntax error");
                    host.record_vtab_error(&error);
                    return Err(error);
                }
            }
        }
    }
    let context = host
        .vtabs()
        .contexts
        .last()
        .filter(|frame| !frame.context.declared)
        .map(|frame| frame.context.instance);
    let result = if let Some(context) = context {
        parse_vtab_declaration(c_string(sql), host, options)
            .map_err(|mut error| {
                if !matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
                    error.code = ResultCode::ERROR;
                }
                error
            })
            .and_then(|(mut table, primary)| {
                let frame = host
                    .vtabs()
                    .contexts
                    .last()
                    .filter(|frame| frame.context.instance == context)
                    .ok_or_else(missing_context)?;
                let target = frame.context.table;
                let first = !frame.schema_declared;
                let invalid = first
                    && frame.writable
                    && !table.has_rowid()
                    && primary.as_ref().is_none_or(|key| key.key_columns != 1);
                if first {
                    for column in &mut table.columns {
                        column.default_index = None;
                    }
                    host.install_vtab_declaration(target, table, primary)?;
                }
                let frame = host
                    .vtabs()
                    .contexts
                    .last_mut()
                    .filter(|frame| frame.context.instance == context)
                    .ok_or_else(missing_context)?;
                frame.context.declared = true;
                if invalid {
                    return Err(DbError::new(
                        ResultCode::ERROR,
                        "writable WITHOUT ROWID virtual table requires a single-column primary key",
                    ));
                }
                Ok(())
            })
    } else {
        Err(missing_context())
    };
    result.inspect_err(|error| host.record_vtab_error(error))
}

#[derive(Clone, Copy)]
pub enum VtabConfig {
    ConstraintSupport(i32),
    Innocuous,
    DirectOnly,
    UsesAllSchemas,
    Unknown,
}

fn missing_context() -> DbError {
    DbError::new(ResultCode::MISUSE, "no active virtual table constructor")
}

pub fn sqlite3_vtab_config(host: &mut impl VtabHost, request: VtabConfig) -> DbResult<()> {
    match (host.vtabs().contexts.last_mut(), request) {
        (Some(frame), VtabConfig::ConstraintSupport(value)) => {
            frame.context.supports_constraints = value as u8 != 0
        }
        (Some(frame), VtabConfig::Innocuous) => frame.context.risk = VtabRisk::Low,
        (Some(frame), VtabConfig::DirectOnly) => frame.context.risk = VtabRisk::High,
        (Some(frame), VtabConfig::UsesAllSchemas) => frame.context.uses_all_schemas = true,
        (None, _) | (_, VtabConfig::Unknown) => {
            let code = ResultCode::MISUSE;
            let error = DbError::new(code, sqlite3_errstr(code));
            report(&error);
            host.record_vtab_error_code(code);
            return Err(error);
        }
    }
    Ok(())
}

pub fn sqlite3_vtab_on_conflict(host: &impl VtabHost) -> DbResult<i32> {
    match host.vtab_conflict() {
        ConflictAction::Rollback => Ok(1),
        ConflictAction::Abort => Ok(4),
        ConflictAction::Fail => Ok(3),
        ConflictAction::Ignore => Ok(2),
        ConflictAction::Replace => Ok(5),
        _ => Err(DbError::new(
            ResultCode::MISUSE,
            "no active virtual table update",
        )),
    }
}

fn grow_vtrans(host: &mut impl VtabHost) -> DbResult<()> {
    let entries = &mut host.vtabs().transactions;
    if entries.len() == entries.capacity() {
        entries.try_reserve_exact(5)?;
    }
    Ok(())
}

fn add_to_vtrans(host: &mut impl VtabHost, id: VirtualTableId) -> DbResult<()> {
    // A reentrant xBegin callback can use the capacity reserved by its caller.
    grow_vtrans(host)?;
    sqlite3_vtab_lock(host, id)?;
    host.vtabs().transactions.push(id);
    Ok(())
}

fn open_current_savepoint<H: VtabHost>(
    host: &mut H,
    module: &Module<H::Callbacks>,
    id: VirtualTableId,
) -> DbResult<()> {
    let depth = host.vtab_savepoint_depth();
    if depth > 0 && module.methods.savepoint {
        host.vtabs()
            .instance_mut(id)
            .ok_or_else(missing_instance)?
            .vtable
            .savepoint = depth;
        host.invoke_vtab(
            &module.callbacks,
            id,
            VtabCall::Savepoint(SavepointOp::Begin, depth - 1),
        )?;
    }
    Ok(())
}

fn live_module<H: VtabHost>(host: &mut H, id: VirtualTableId) -> Option<Arc<Module<H::Callbacks>>> {
    host.vtabs()
        .instance_mut(id)
        .filter(|item| item.live)
        .map(|item| Arc::clone(&item.module))
}

pub fn sqlite3_vtab_begin(host: &mut impl VtabHost, id: Option<VirtualTableId>) -> DbResult<()> {
    if host.vtabs().in_sync() {
        return Err(DbError::new(
            ResultCode::LOCKED,
            "virtual table transaction is being finalized",
        ));
    }
    let Some(id) = id else { return Ok(()) };
    let module = live_module(host, id).ok_or_else(missing_instance)?;
    if !module.methods.begin || host.vtabs().transactions.contains(&id) {
        return Ok(());
    }
    grow_vtrans(host)?;
    host.invoke_vtab(&module.callbacks, id, VtabCall::Begin)?;
    add_to_vtrans(host, id)?;
    open_current_savepoint(host, &module, id)
}

pub fn sqlite3_vtab_sync(
    host: &mut impl VtabHost,
    stmt: core::sqliteint::StatementId,
) -> DbResult<()> {
    sqlite3_vtab_sync_with_message(host, stmt, &mut None)
}

pub(crate) fn sqlite3_vtab_sync_with_message(
    host: &mut impl VtabHost,
    stmt: core::sqliteint::StatementId,
    message: &mut Option<Cow<'static, [u8]>>,
) -> DbResult<()> {
    if host.vtabs().in_sync() {
        return Err(DbError::new(
            ResultCode::LOCKED,
            "virtual table transaction is being finalized",
        ));
    }
    let transaction = std::mem::take(&mut host.vtabs().transactions);
    host.vtabs().suspended_transactions = transaction.len();
    let result = transaction.iter().try_for_each(|&id| {
        if let Some(module) = live_module(host, id).filter(|module| module.methods.sync) {
            host.invoke_vtab_sync(&module.callbacks, id, stmt, message)?;
        }
        Ok(())
    });
    host.vtabs().suspended_transactions = 0;
    host.vtabs().transactions = transaction;
    result
}

fn call_finaliser(host: &mut impl VtabHost, call: VtabCall) -> DbResult<()> {
    if host.vtabs().in_sync() {
        return Ok(());
    }
    let transaction = std::mem::take(&mut host.vtabs().transactions);
    host.vtabs().suspended_transactions = transaction.len();
    let mut result = Ok(());
    for id in transaction {
        if let Some(module) = live_module(host, id).filter(|module| match call {
            VtabCall::Commit => module.methods.commit,
            VtabCall::Rollback => module.methods.rollback,
            _ => false,
        }) {
            // SQLite ignores xCommit/xRollback return codes.
            let _result = host.invoke_vtab(&module.callbacks, id, call);
        }
        if let Some(item) = host.vtabs().instance_mut(id) {
            item.vtable.savepoint = 0;
        }
        result = result.and(sqlite3_vtab_unlock(host, id));
    }
    host.vtabs().suspended_transactions = 0;
    result
}

pub fn sqlite3_vtab_commit(host: &mut impl VtabHost) -> DbResult<()> {
    call_finaliser(host, VtabCall::Commit)
}

pub fn sqlite3_vtab_rollback(host: &mut impl VtabHost) -> DbResult<()> {
    call_finaliser(host, VtabCall::Rollback)
}

pub fn sqlite3_vtab_savepoint(
    host: &mut impl VtabHost,
    op: SavepointOp,
    index: i32,
) -> DbResult<()> {
    if index < -1 || index == i32::MAX {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "invalid virtual table savepoint index",
        ));
    }
    let mut current = 0;
    while let Some(&id) = host.vtabs().transactions.get(current) {
        current += 1;
        let Some(module) = live_module(host, id).filter(|module| module.methods.version >= 2)
        else {
            continue;
        };
        let item = host.vtabs().instance_mut(id).ok_or_else(missing_instance)?;
        let supported = match op {
            SavepointOp::Begin => {
                item.vtable.savepoint = index + 1;
                module.methods.savepoint
            }
            SavepointOp::Release => module.methods.release,
            SavepointOp::Rollback => module.methods.rollback_to,
        };
        if supported && item.vtable.savepoint > index {
            sqlite3_vtab_lock(host, id)?;
            let defensive = host.vtab_defensive();
            host.set_vtab_defensive(false);
            let result = host.invoke_vtab(&module.callbacks, id, VtabCall::Savepoint(op, index));
            if defensive {
                host.set_vtab_defensive(true);
            }
            let unlocked = sqlite3_vtab_unlock(host, id);
            result.and(unlocked)?;
        }
    }
    Ok(())
}

pub fn sqlite3_vtab_eponymous_table_init(
    host: &mut impl VtabHost,
    module_name: &[u8],
) -> DbResult<Option<TableId>> {
    let Some(module) = lookup_module(host, module_name)
        .filter(|module| module.methods.constructor != Constructor::Separate)
    else {
        return Ok(None);
    };
    if let Some((_, table)) = host
        .vtabs()
        .eponymous
        .iter()
        .find(|(id, _)| *id == module.id)
    {
        return Ok(Some(*table));
    }
    host.vtabs().eponymous.try_reserve(1)?;
    let table = host.create_eponymous_table(&module.name)?;
    host.vtabs().eponymous.push((module.id, table));
    let result = (|| {
        let definition = host.vtab_definition(table)?;
        host.vtab_schema_lock(true);
        let result = vtab_call_constructor(
            host,
            table,
            &definition,
            Arc::clone(&module),
            ConstructionKind::Eponymous,
        );
        host.vtab_schema_lock(false);
        result
    })();
    if let Err(error) = result {
        let _clear = sqlite3_vtab_eponymous_table_clear(host, module.id);
        return Err(error);
    }
    Ok(Some(table))
}

pub fn sqlite3_vtab_eponymous_table_clear(
    host: &mut impl VtabHost,
    module: ModuleId,
) -> DbResult<()> {
    if let Some(index) = host
        .vtabs()
        .eponymous
        .iter()
        .position(|(id, _)| *id == module)
    {
        let table = host.vtabs().eponymous[index].1;
        host.vtabs().queue_disconnect(table);
        host.vtabs().eponymous.remove(index);
        host.erase_eponymous_table(table);
    }
    Ok(())
}

pub fn sqlite3_vtab_eponymous_table_clear_all(host: &mut impl VtabHost) -> DbResult<()> {
    while let Some(&(id, _)) = host.vtabs().eponymous.first() {
        sqlite3_vtab_eponymous_table_clear(host, id)?;
    }
    Ok(())
}

pub fn sqlite3_vtab_overload_function(
    host: &mut impl VtabHost,
    original: &FuncDef,
    arity: i16,
    expr: &Expr,
) -> DbResult<Option<FuncDef>> {
    if expr.op != ExprOp::Column {
        return Ok(None);
    }
    let Some(table) = host.vtab_column_table(expr)? else {
        return Ok(None);
    };
    let Some(id) = sqlite3_get_vtable(host, table) else {
        return Ok(None);
    };
    let module = live_module(host, id).ok_or_else(missing_instance)?;
    let mut name = copy_bytes(&original.name)?;
    name.make_ascii_lowercase();
    if let Some(mut function) = host.vtab_find_function(&module.callbacks, id, &name, arity)? {
        function.name = Arc::clone(&original.name);
        function.arity = original.arity;
        function.encoding = original.encoding;
        function.flags = original.flags | SQLITE_FUNC_EPHEM | (function.flags & SQLITE_FUNC_INTERNAL);
        return Ok(Some(function));
    }
    Ok(None)
}

/// Register write intent after planning the shadow-table locks. Compiler
/// lowering owns the CREATE arguments and OP_Expire/OP_VCreate emission.
pub fn sqlite3_vtab_make_writable(
    parse: &mut Parse<'_>,
    table: TableId,
    lock_shadows: impl FnOnce(&mut Parse<'_>) -> DbResult<()>,
) -> DbResult<()> {
    if !parse.tail.virtual_table_locks.contains(&table) {
        lock_shadows(parse)?;
        parse.tail.virtual_table_locks.try_reserve(1)?;
        parse.tail.virtual_table_locks.push(table);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prepare::tests::PrepareFixture;
    use compiler::{CatalogSchema, SchemaObject, VtabPlan, VtabPlanRequest};
    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, CollationHost, ConnectionFlags, ConnectionView, Db,
        DbId, DiagnosticHost, Encoding, FunctionResolution, IndexId, IndexSample, SchemaId,
        SqlHost, StatementId, Trigger, TriggerId,
    };
    use core::vdbemem::Mem;
    use std::num::NonZeroU32;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::LazyLock;

    const TABLE: TableId = TableId(8);
    const METHODS: VtabMethods = VtabMethods {
        version: 2,
        constructor: Constructor::Separate,
        update: true,
        destroy: true,
        begin: true,
        sync: true,
        commit: true,
        rollback: true,
        savepoint: true,
        release: true,
        rollback_to: true,
    };

    type ShadowRetirement = fn(&mut Host, TableId) -> DbResult<()>;

    #[derive(Default)]
    struct Host {
        registry: VtabRegistry<()>,
        compiler: PrepareFixture,
        connection: u32,
        peer: Option<Box<Host>>,
        events: Vec<VtabCall>,
        declare: bool,
        declaration: Option<Table>,
        retry_declares_different_columns: bool,
        fail_construct: bool,
        constructions: usize,
        fail_shadow_mark: bool,
        retain_during_shadow_mark: bool,
        retire_during_shadow_mark: Option<ShadowRetirement>,
        shadow_marks: usize,
        shadow_lookup: Option<VirtualTableId>,
        depth: i32,
        defensive: bool,
        fail_sync: bool,
        imported: Vec<VirtualTableId>,
        diagnostics: Vec<ResultCode>,
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            static MAIN: LazyLock<[Db; 1]> = LazyLock::new(|| {
                [Db {
                    schema_name: b"main".as_slice().into(),
                    btree: None,
                    safety_level: 0,
                    explicit_synchronous: false,
                    schema: SchemaId(0),
                }]
            });
            ConnectionView {
                id: self.connection_id(),
                databases: MAIN.as_slice(),
                ..self.compiler.connection()
            }
        }
        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            self.compiler.schema(db)
        }
        fn table(&self, _: TableId) -> DbResult<&Table> {
            Ok(self.declaration.as_ref().unwrap())
        }
        fn index(&self, id: IndexId) -> DbResult<&Index> {
            self.compiler.index(id)
        }
        fn trigger(&self, id: TriggerId) -> DbResult<&Trigger> {
            self.compiler.trigger(id)
        }
        fn index_samples(&self, id: IndexId) -> DbResult<&[IndexSample]> {
            self.compiler.index_samples(id)
        }
        fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()> {
            self.compiler.install_schema_object(db, object)
        }
        fn retained_binding(
            &self,
            statement: StatementId,
            index: NonZeroU32,
        ) -> DbResult<Option<&Mem<'_>>> {
            self.compiler.retained_binding(statement, index)
        }
        fn find_function(
            &self,
            name: &[u8],
            arity: i16,
            encoding: Encoding,
            builtin: bool,
        ) -> FunctionResolution<'_> {
            self.compiler.find_function(name, arity, encoding, builtin)
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            self.compiler.collations()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self.compiler.diagnostics()
        }
        fn has_authorizer(&self) -> bool {
            self.compiler.has_authorizer()
        }
        fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            self.compiler.authorize(request)
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, table: TableId) -> DbResult<VirtualTableId> {
            sqlite3_vtab_call_connect(self, table)
        }
        fn best_index(
            &mut self,
            id: VirtualTableId,
            request: VtabPlanRequest<'_>,
        ) -> DbResult<VtabPlan> {
            self.compiler.best_index(id, request)
        }
        fn read_schema(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
            self.compiler.read_schema(parse)
        }
        fn open_temp_database(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
            self.compiler.open_temp_database(parse)
        }
        fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
            self.compiler.set_text_encoding(encoding)
        }
        fn set_connection_flags(
            &mut self,
            set: ConnectionFlags,
            clear: ConnectionFlags,
        ) -> DbResult<()> {
            self.compiler.set_connection_flags(set, clear)
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            self.compiler.sql_host()
        }
    }

    impl VtabHost for Host {
        type Callbacks = ();

        fn vtabs(&mut self) -> &mut VtabRegistry<()> {
            &mut self.registry
        }
        fn connection_id(&self) -> ConnectionId {
            ConnectionId(self.connection)
        }
        fn with_vtab_admission<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            run(self)
        }
        fn record_vtab_error(&mut self, error: &DbError) {
            self.diagnostics.push(error.code);
        }
        fn record_vtab_error_code(&mut self, code: ResultCode) {
            self.diagnostics.push(code);
        }
        fn vtab_definition(&self, table: TableId) -> DbResult<VtabDefinition> {
            assert_eq!(table, TABLE);
            Ok(VtabDefinition {
                name: b"tab".as_slice().into(),
                module: b"TeSt".as_slice().into(),
                database: b"main".as_slice().into(),
                arguments: vec![b"arg".as_slice().into()],
                schema_declared: self.declaration.is_some(),
            })
        }
        fn find_vtab_table(&self, db: DbId, name: &[u8]) -> DbResult<Option<TableId>> {
            Ok((db == DbId::MAIN && name == b"tab").then_some(TABLE))
        }
        fn install_vtab_declaration(
            &mut self,
            table: TableId,
            declaration: Table,
            primary: Option<Index>,
        ) -> DbResult<()> {
            assert_eq!(table, TABLE);
            assert!(primary.is_none());
            assert!(self.declaration.replace(declaration).is_none());
            Ok(())
        }
        fn with_vtab_declared_table<T>(
            &mut self,
            table: TableId,
            run: impl FnOnce(&mut Table) -> DbResult<T>,
        ) -> DbResult<T> {
            assert_eq!(table, TABLE);
            run(self.declaration.as_mut().unwrap())
        }
        fn mark_vtab_shadows(&mut self, table: TableId) -> DbResult<()> {
            self.shadow_marks += 1;
            let id = sqlite3_vtab_call_connect(self, table)?;
            assert_eq!(sqlite3_get_vtable(self, table), Some(id));
            self.shadow_lookup = Some(id);
            if std::mem::take(&mut self.retain_during_shadow_mark) {
                sqlite3_vtab_lock(self, id)?;
                self.registry.cursor_opened(id)?;
            }
            if std::mem::take(&mut self.fail_shadow_mark) {
                return Err(DbError::new(ResultCode::NOMEM, "shadow marking failed"));
            }
            if let Some(retire) = self.retire_during_shadow_mark.take() {
                retire(self, table)?;
                assert!(sqlite3_get_vtable(self, table).is_none());
            }
            Ok(())
        }
        fn retire_peer_vtab_instances(&mut self, table: TableId) -> DbResult<()> {
            if let Some(peer) = &mut self.peer {
                if peer
                    .registry
                    .instances
                    .iter()
                    .any(|instance| instance.vtable.table == table && instance.open_cursors != 0)
                {
                    return Err(DbError::new(ResultCode::LOCKED, "peer has open cursors"));
                }
                peer.registry.queue_disconnect(table);
            }
            Ok(())
        }
        fn queue_peer_vtab_disconnects(&mut self, table: TableId) -> DbResult<()> {
            if let Some(peer) = &mut self.peer {
                peer.registry.queue_disconnect(table);
            }
            Ok(())
        }
        fn create_eponymous_table(&mut self, _: &[u8]) -> DbResult<TableId> {
            panic!("this module has distinct create and connect callbacks")
        }
        fn erase_eponymous_table(&mut self, _: TableId) {
            panic!("test tables are not eponymous")
        }
        fn vtab_schema_lock(&mut self, _: bool) {}
        fn vtab_construct(
            &mut self,
            _: &(),
            _: VirtualTableId,
            _: bool,
            args: &[&[u8]],
        ) -> DbResult<()> {
            self.constructions += 1;
            assert_eq!(args, [b"TeSt".as_slice(), b"main", b"tab", b"arg"]);
            let recursive = sqlite3_vtab_call_connect(self, TABLE).unwrap_err();
            assert_eq!(recursive.code, ResultCode::LOCKED);
            sqlite3_vtab_config(self, VtabConfig::DirectOnly)?;
            if self.declare {
                let sql = if self.retry_declares_different_columns && self.constructions > 1 {
                    b"CREATE TABLE x(replacement INT)".as_slice()
                } else {
                    b"CREATE TABLE x(original TEXT HIDDEN, visible INT)".as_slice()
                };
                sqlite3_declare_vtab(self, sql, CompileOptions::default())?;
                assert_eq!(
                    self.declaration.as_ref().unwrap().columns[0].name.as_ref(),
                    b"original"
                );
            }
            if std::mem::take(&mut self.fail_construct) {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "xConnect failed after declaring schema",
                ));
            }
            Ok(())
        }
        fn invoke_vtab(&mut self, _: &(), _: VirtualTableId, call: VtabCall) -> DbResult<()> {
            self.events.push(call);
            if call == VtabCall::Sync {
                assert_eq!(
                    sqlite3_vtab_begin(self, None).unwrap_err().code,
                    ResultCode::LOCKED
                );
                if self.fail_sync {
                    return Err(DbError::new(ResultCode::BUSY, "module is busy"));
                }
            }
            if call == VtabCall::Savepoint(SavepointOp::Rollback, 0) {
                assert!(!self.defensive);
            }
            Ok(())
        }
        fn import_vtab_sync_error(&mut self, _: StatementId, id: VirtualTableId) {
            self.imported.push(id);
        }
        fn vtab_savepoint_depth(&self) -> i32 {
            self.depth
        }
        fn vtab_defensive(&self) -> bool {
            self.defensive
        }
        fn set_vtab_defensive(&mut self, value: bool) {
            self.defensive = value;
        }
        fn vtab_conflict(&self) -> ConflictAction {
            ConflictAction::Abort
        }
        fn vtab_column_table(&self, _: &Expr) -> DbResult<Option<TableId>> {
            Ok(None)
        }
        fn vtab_find_function(
            &mut self,
            _: &(),
            _: VirtualTableId,
            _: &[u8],
            _: i16,
        ) -> DbResult<Option<FuncDef>> {
            Ok(None)
        }
    }

    #[test]
    fn shadow_marking_reuses_the_constructed_instance_for_reentrant_connect() {
        let mut host = Host {
            declare: true,
            ..Host::default()
        };
        sqlite3_create_module(&mut host, b"test", Some((Arc::new(()), METHODS))).unwrap();
        let id = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap();
        assert_eq!(host.shadow_lookup, Some(id));
        assert_eq!((host.constructions, host.shadow_marks), (1, 1));
    }

    #[test]
    fn shadow_marking_failure_unlinks_the_instance_but_preserves_reentrant_references() {
        let mut host = Host {
            declare: true,
            fail_shadow_mark: true,
            retain_during_shadow_mark: true,
            ..Host::default()
        };
        sqlite3_create_module(&mut host, b"test", Some((Arc::new(()), METHODS))).unwrap();
        let failure = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap_err();
        assert_eq!(failure.code, ResultCode::NOMEM);
        assert_eq!(failure.message_bytes(), b"shadow marking failed");
        let old = host.shadow_lookup.unwrap();
        assert!(sqlite3_get_vtable(&mut host, TABLE).is_none());
        assert!(host.events.is_empty());

        let id = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap();
        assert_ne!(id, old);
        assert_eq!(sqlite3_vtab_call_connect(&mut host, TABLE).unwrap(), id);
        assert_eq!((host.constructions, host.shadow_marks), (2, 2));
        sqlite3_vtab_unlock(&mut host, old).unwrap();
        assert!(host.registry.instance(old).is_some());
        assert!(host.events.is_empty());
        vtab_cursor_closed(&mut host, old).unwrap();
        assert!(host.registry.instance(old).is_none());
        assert_eq!(host.events, [VtabCall::Disconnect]);
        assert_eq!(sqlite3_get_vtable(&mut host, TABLE), Some(id));
    }

    #[test]
    fn retiring_during_shadow_marking_cannot_return_the_retired_instance() {
        let clear: ShadowRetirement = |host, table| {
            sqlite3_vtab_clear(host, table)?;
            sqlite3_vtab_unlock_list(host)?;
            assert!(host.events.is_empty());
            Ok(())
        };
        let disconnect: ShadowRetirement = sqlite3_vtab_disconnect;
        let destroy: ShadowRetirement =
            |host, _| sqlite3_vtab_call_destroy(host, DbId::MAIN, b"tab");
        for (retire, cleanup) in [
            (clear, VtabCall::Disconnect),
            (disconnect, VtabCall::Disconnect),
            (destroy, VtabCall::Destroy),
        ] {
            let mut host = Host {
                declare: true,
                retire_during_shadow_mark: Some(retire),
                ..Host::default()
            };
            sqlite3_create_module(&mut host, b"test", Some((Arc::new(()), METHODS))).unwrap();
            let error = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap_err();
            assert_eq!(error.code, ResultCode::SCHEMA);
            assert_eq!(host.events, [cleanup]);
            assert!(host.registry.instances.is_empty());
        }
    }

    #[test]
    fn first_vtab_declaration_survives_a_failed_constructor() {
        let mut host = Host {
            declare: true,
            fail_construct: true,
            retry_declares_different_columns: true,
            ..Host::default()
        };
        sqlite3_create_module(&mut host, b"test", Some((Arc::new(()), METHODS))).unwrap();
        let failure = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap_err();
        assert_eq!(
            failure.message_bytes(),
            b"xConnect failed after declaring schema"
        );
        assert!(sqlite3_get_vtable(&mut host, TABLE).is_none());
        let column = &host.declaration.as_ref().unwrap().columns[0];
        assert_eq!(column.name.as_ref(), b"original");
        assert_eq!(
            column.declared_type.as_deref(),
            Some(b"TEXT HIDDEN".as_slice())
        );

        sqlite3_vtab_call_connect(&mut host, TABLE).unwrap();
        let table = host.declaration.as_ref().unwrap();
        assert_eq!(table.columns.len(), 2);
        assert_eq!(table.columns[0].name.as_ref(), b"original");
        assert_eq!(
            table.columns[0].declared_type.as_deref(),
            Some(b"TEXT".as_slice())
        );
        assert!(table.columns[0].is_hidden());
        assert!(table.flags.contains(TableFlags::OUT_OF_ORDER_HIDDEN));
    }

    #[test]
    fn shared_schema_clear_defers_disconnect_on_both_connections() {
        let mut main = Host {
            connection: 1,
            declare: true,
            ..Host::default()
        };
        let mut peer = Host {
            connection: 2,
            declare: true,
            ..Host::default()
        };
        for host in [&mut main, &mut peer] {
            sqlite3_create_module(host, b"test", Some((Arc::new(()), METHODS))).unwrap();
        }
        let local_id = sqlite3_vtab_call_connect(&mut main, TABLE).unwrap();
        let peer_id = sqlite3_vtab_call_connect(&mut peer, TABLE).unwrap();
        sqlite3_vtab_lock(&mut main, local_id).unwrap();
        peer.registry.cursor_opened(peer_id).unwrap();
        main.peer = Some(Box::new(peer));
        assert_eq!(
            sqlite3_vtab_call_destroy(&mut main, DbId::MAIN, b"tab")
                .unwrap_err()
                .code,
            ResultCode::LOCKED
        );
        sqlite3_vtab_clear(&mut main, TABLE).unwrap();
        assert!(sqlite3_get_vtable(&mut main, TABLE).is_none());
        let mut peer = main.peer.take().unwrap();
        assert!(sqlite3_get_vtable(peer.as_mut(), TABLE).is_none());
        assert!(main.events.is_empty() && peer.events.is_empty());

        sqlite3_vtab_unlock_list(&mut main).unwrap();
        sqlite3_vtab_unlock_list(peer.as_mut()).unwrap();
        assert_eq!(
            main.registry.instance(local_id).unwrap().connection,
            ConnectionId(1)
        );
        assert_eq!(
            peer.registry.instance(peer_id).unwrap().connection,
            ConnectionId(2)
        );
        assert!(main.events.is_empty() && peer.events.is_empty());
        sqlite3_vtab_unlock(&mut main, local_id).unwrap();
        vtab_cursor_closed(peer.as_mut(), peer_id).unwrap();
        assert_eq!(main.events, [VtabCall::Disconnect]);
        assert_eq!(peer.events, [VtabCall::Disconnect]);
    }

    #[test]
    fn sync_failure_keeps_transaction_and_pins_replaced_module_until_rollback() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&destroyed);
        let mut host = Host {
            declare: true,
            depth: 2,
            fail_sync: true,
            defensive: true,
            ..Host::default()
        };
        sqlite3_create_module_v2(
            &mut host,
            b"test",
            Some(VtabRegistration {
                callbacks: Arc::new(()),
                methods: METHODS,
                destructor: Some(FuncDestructor::new(move || {
                    count.fetch_add(1, Ordering::SeqCst);
                })),
            }),
        )
        .unwrap();
        let id = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap();
        assert_eq!(host.registry.instance(id).unwrap().risk, VtabRisk::High);
        sqlite3_vtab_begin(&mut host, Some(id)).unwrap();
        sqlite3_vtab_begin(&mut host, Some(id)).unwrap();
        let error = sqlite3_vtab_sync(&mut host, StatementId(9)).unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        assert_eq!(host.imported, [id]);
        assert!(!host.registry.in_sync());
        sqlite3_vtab_savepoint(&mut host, SavepointOp::Rollback, 0).unwrap();
        assert!(host.defensive);

        sqlite3_drop_modules(&mut host, &[b"TEST"]).unwrap();
        sqlite3_vtab_clear(&mut host, TABLE).unwrap();
        sqlite3_vtab_unlock_list(&mut host).unwrap();
        assert_eq!(destroyed.load(Ordering::SeqCst), 0);
        sqlite3_vtab_rollback(&mut host).unwrap();
        assert_eq!(destroyed.load(Ordering::SeqCst), 1);
        assert!(host.registry.instance(id).is_none());
        assert_eq!(
            host.events,
            [
                VtabCall::Begin,
                VtabCall::Savepoint(SavepointOp::Begin, 1),
                VtabCall::Sync,
                VtabCall::Savepoint(SavepointOp::Rollback, 0),
                VtabCall::Rollback,
                VtabCall::Disconnect,
            ]
        );
    }

    #[test]
    fn missing_declaration_disconnects_and_open_cursor_blocks_destroy() {
        let mut host = Host::default();
        sqlite3_create_module(&mut host, b"test", Some((Arc::new(()), METHODS))).unwrap();
        let error = sqlite3_vtab_call_connect(&mut host, TABLE).unwrap_err();
        assert!(error
            .message_bytes()
            .starts_with(b"vtable constructor did not declare schema"));
        assert_eq!(host.events, [VtabCall::Disconnect]);
        assert!(sqlite3_get_vtable(&mut host, TABLE).is_none());
        let error = sqlite3_vtab_config(&mut host, VtabConfig::Innocuous).unwrap_err();
        assert_eq!(error.code, ResultCode::MISUSE);
        assert_eq!(host.diagnostics, [ResultCode::MISUSE]);

        host.declare = true;
        let id = sqlite3_vtab_call_create(&mut host, TABLE).unwrap();
        host.vtabs().cursor_opened(id).unwrap();
        let error = sqlite3_vtab_call_destroy(&mut host, DbId::MAIN, b"tab").unwrap_err();
        assert_eq!(error.code, ResultCode::LOCKED);
        vtab_cursor_closed(&mut host, id).unwrap();
        sqlite3_vtab_call_destroy(&mut host, DbId::MAIN, b"tab").unwrap();
        sqlite3_vtab_commit(&mut host).unwrap();
        assert_eq!(host.events, [VtabCall::Disconnect, VtabCall::Destroy]);
        assert!(host.registry.instance(id).is_none());
    }

    #[test]
    fn hidden_marker_must_be_a_space_delimited_word() {
        for (text, expected) in [
            (
                b"INT HiDdEn NOT NULL".as_slice(),
                b"INT NOT NULL".as_slice(),
            ),
            (b"TEXT hidden".as_slice(), b"TEXT".as_slice()),
            (b"hidden".as_slice(), b"".as_slice()),
        ] {
            let mut ty = Some(Box::from(text));
            assert!(take_hidden(&mut ty).unwrap());
            assert_eq!(ty.as_deref(), Some(expected));
        }
        let mut ty = Some(Box::from(b"hidden_type".as_slice()));
        assert!(!take_hidden(&mut ty).unwrap());
    }
}
