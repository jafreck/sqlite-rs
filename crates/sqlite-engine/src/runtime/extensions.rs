use super::{copy_bytes, unsupported, ConnectionRuntime};
use crate::callback::SchemaCleanup;
use crate::legacy::ExecHost;
use compiler::build::catalog::SchemaObjects;
use core::sqliteint::*;
use fts3_fts4::fts3::part_02::Fts3ModuleRegistry;
use fts3_fts4::fts3_tokenize_vtab::Fts3TokenizeModule;
use fts3_fts4::fts3_tokenizer::{
    Fts3Registry, TokenizerModuleRef, TokenizerRegistry, TokenizerSqlHost,
};
use fts3_fts4::fts3int::{Fts3AuxRegistry, Fts3SharedRegistry};
use fts5::table::callbacks::{Fts5ApiHandle, Fts5AuxiliaryId, Fts5InitHost, Fts5RegistrationApi};
use fts5::vocab::{Fts5VocabModule, Fts5VocabRegistry};
use std::any::Any;
use std::sync::{Arc, OnceLock};
use storage::btmutex::BtreeGuard;
use storage::btree::Btree;
use vm::vdbeaux::part_02::StatementExpiration;

use super::super::{
    sqlite3_create_func, sqlite3_overload_function, Connection, ConnectionLifecycle,
    FunctionRegistrations, OpenHost,
};

#[derive(Default)]
pub(super) struct Lifecycle {
    modules: Vec<ModuleRegistration>,
    pub(super) schema_cleanup: super::catalog::Catalog,
    pub(super) closing_vtabs: crate::vtab::VtabRegistry<dyn super::virtual_tables::RuntimeVtabModule>,
    tokenizer: Option<Arc<dyn TokenizerSqlHost>>,
}

struct ModuleRegistration {
    name: Box<[u8]>,
    module: Box<dyn Any + Send + Sync>,
}

impl Lifecycle {
    pub(super) fn with_tokenizer(tokenizer: Option<Arc<dyn TokenizerSqlHost>>) -> Self {
        Self {
            tokenizer,
            ..Self::default()
        }
    }

    pub(super) fn module_names(&self) -> impl Iterator<Item = &[u8]> {
        self.modules
            .iter()
            .map(|registration| registration.name.as_ref())
    }

    pub(super) fn fts3_registry(&self, name: &[u8]) -> Option<Fts3SharedRegistry> {
        self.modules
            .iter()
            .find(|registration| registration.name.as_ref() == name)?
            .module
            .downcast_ref::<Fts3SharedRegistry>()
            .cloned()
    }

    pub(super) fn fts3_tokenize_module(&self) -> Option<Fts3TokenizeModule> {
        self.modules
            .iter()
            .find(|registration| registration.name.as_ref() == Fts3TokenizeModule::NAME)?
            .module
            .downcast_ref::<Fts3TokenizeModule>()
            .cloned()
    }

    pub(super) fn rtree_module(&self, name: &[u8]) -> Option<rtree::RtreeModule<ConnectionRuntime>> {
        let module = self.modules.iter().find(|module| module.name.as_ref() == name)?
            .module.downcast_ref::<rtree::RtreeModule<ConnectionRuntime>>()?;
        Some(rtree::RtreeModule {
            coordinate_type: module.coordinate_type,
            integrity: module.integrity,
        })
    }
}

impl ConnectionRuntime {
    pub(super) fn invoke_rtree_scalar(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        if matches!(&function.implementation, FunctionImplementation::Scalar(step)
            if Arc::ptr_eq(step, rtree_check_step()))
        {
            rtree::rtreecheck(self, args).map(Some)
        } else {
            Ok(None)
        }
    }

    /// The same registry used by `fts3_tokenizer()` and the FTS3/4 modules.
    pub fn fts3_tokenizers(&self) -> DbResult<Arc<TokenizerRegistry>> {
        let wrapper = self
            .lifecycle
            .fts3_registry(b"fts3")
            .ok_or_else(|| unsupported("FTS3 is not initialized"))?;
        let wrapper = wrapper
            .read()
            .map_err(|_| DbError::new(ResultCode::INTERNAL, "FTS3 registry lock poisoned"))?;
        Ok(Arc::clone(&wrapper.tokenizers))
    }

    pub fn fts5_handle(&self) -> DbResult<Fts5ApiHandle> {
        self.db
            .fts5
            .as_ref()
            .map(|registry| registry.handle())
            .ok_or_else(no_fts5)
    }

    /// Stable identifier usable with `Fts5Cursor::invoke_auxiliary` in a
    /// cursor callback. This does not open or retain a cursor.
    pub fn fts5_auxiliary(&self, name: &[u8]) -> DbResult<Option<Fts5AuxiliaryId>> {
        Ok(self
            .db
            .fts5
            .as_ref()
            .ok_or_else(no_fts5)?
            .find_function(name))
    }

    /// A registration-only scope. Return owned results before invoking an
    /// adapter callback that may reenter the connection.
    pub fn with_fts5_registration<T>(
        &mut self,
        run: impl FnOnce(&mut Fts5RegistrationApi<'_>) -> T,
    ) -> DbResult<T> {
        self.admit(|runtime| {
            let db = &mut runtime.db;
            let registry = db.fts5.as_mut().ok_or_else(no_fts5)?;
            let mut functions = FunctionRegistrations {
                functions: &mut db.functions,
                statements: &mut db.statements,
                active: db.active_statements != 0,
                prefer_builtin: db.db_flags.contains(DbFlags::PREFER_BUILTIN),
            };
            let mut overload = |name: &[u8]| functions.overload(name, -1);
            Ok(run(&mut registry.registration_api(&mut overload)))
        })
    }

    pub fn register_rtree_geometry(
        &mut self,
        name: &[u8],
        callback: Arc<rtree::GeometryCallback>,
    ) -> DbResult<()> {
        self.admit(|runtime| {
            rtree::sqlite3_rtree_geometry_callback(
                &mut runtime.lifecycle.extension_registrations(&mut runtime.db),
                name,
                callback,
            )
        })
    }

    pub fn register_rtree_query(
        &mut self,
        name: &[u8],
        callback: Arc<rtree::QueryCallback>,
        destructor: Option<FuncDestructor>,
    ) -> DbResult<()> {
        self.admit(|runtime| {
            rtree::sqlite3_rtree_query_callback(
                &mut runtime.lifecycle.extension_registrations(&mut runtime.db),
                name,
                callback,
                destructor,
            )
        })
    }
}

fn no_fts5() -> DbError {
    unsupported("FTS5 is not initialized")
}

fn rtree_check_step() -> &'static FunctionStep {
    static STEP: OnceLock<FunctionStep> = OnceLock::new();
    STEP.get_or_init(|| Arc::new(|context, _| {
        context.set_error(DbError::new(ResultCode::INTERNAL, "rtreecheck requires a live connection"));
    }))
}

struct NativeTokenizer;

impl TokenizerSqlHost for NativeTokenizer {
    fn tokenizer_enabled(&self) -> bool {
        false
    }
    fn pointer_blob_size(&self) -> usize {
        std::mem::size_of::<usize>()
    }
    fn decode_pointer_blob(&self, _: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
        Err(unsupported(
            "tokenizer pointer blobs require a C-ABI adapter",
        ))
    }
    fn encode_pointer_blob(&self, _: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
        Err(unsupported(
            "tokenizer pointer blobs require a C-ABI adapter",
        ))
    }
}

pub(super) struct Registrations<'a> {
    host: &'a mut Lifecycle,
    db: &'a mut Connection,
}

impl Registrations<'_> {
    fn install(&mut self, name: &[u8], module: impl Any + Send + Sync) -> DbResult<()> {
        let name = copy_bytes(name)?.into_boxed_slice();
        self.host.modules.try_reserve(1)?;
        self.host.modules.push(ModuleRegistration {
            name,
            module: Box::new(module),
        });
        Ok(())
    }

    fn scalar(&mut self, definition: FuncDef) -> DbResult<()> {
        sqlite3_create_func(
            self.db,
            &definition.name,
            i32::from(definition.arity),
            definition.flags,
            definition.implementation,
            definition.destructor,
        )
    }

    fn overload(&mut self, name: &[u8], arity: i16) -> DbResult<()> {
        let code = sqlite3_overload_function(self.db, name, i32::from(arity));
        if code == ResultCode::OK {
            Ok(())
        } else {
            Err(DbError::new(code, super::sqlite3_errstr(code)))
        }
    }
}

impl OpenHost for Lifecycle {
    type Extensions<'a> = Registrations<'a>;

    fn tokenizer_host(&mut self, _: &Connection) -> Arc<dyn TokenizerSqlHost> {
        self.tokenizer
            .take()
            .unwrap_or_else(|| Arc::new(NativeTokenizer))
    }

    fn extension_registrations<'a>(&'a mut self, db: &'a mut Connection) -> Self::Extensions<'a> {
        Registrations { host: self, db }
    }
}

impl SchemaObjects for Lifecycle {
    fn release_table(&mut self, id: TableId) -> DbResult<Option<Table>> {
        self.schema_cleanup.release_table(id)
    }
    fn table_mut(&mut self, id: TableId) -> DbResult<&mut Table> {
        self.schema_cleanup.table_mut(id)
    }
    fn take_index(&mut self, id: IndexId) -> DbResult<Index> {
        self.schema_cleanup.take_index(id)
    }
    fn unlink_foreign_keys(&mut self, schema: &mut Schema, table: TableId, keys: &[FKey]) {
        self.schema_cleanup.unlink_foreign_keys(schema, table, keys);
    }
    fn clear_vtab(&mut self, table: TableId) {
        self.schema_cleanup.clear_vtab(table);
    }
    fn reset_views(&mut self, schema: &mut Schema) {
        self.schema_cleanup.reset_views(schema);
    }
}

impl SchemaCleanup for Lifecycle {
    fn release_trigger(&mut self, id: TriggerId) -> DbResult<()> {
        self.schema_cleanup.release_trigger(id)
    }
}

impl ConnectionLifecycle for Lifecycle {
    // Runtime disconnect/rollback callbacks need the scoped SQL host and are
    // dispatched by ConnectionRuntime before its raw connection is closed.
    fn disconnect_all_vtabs(
        &mut self,
        _: &[Db],
        _: &[Option<Btree>],
        _: &BtreeGuard<'_>,
        _: &mut Vec<StatementExpiration>,
    ) {
    }
    fn rollback_vtabs(&mut self, _: &mut Vec<StatementExpiration>) {}
    fn schema_reset_deferred(&self) -> bool {
        false
    }
    fn unlock_pending_vtabs(&mut self) {}
    fn connection_closed(&mut self, _: ConnectionId) {}
    fn release_modules(&mut self) {
        self.closing_vtabs = crate::vtab::VtabRegistry::default();
        self.modules.clear();
    }
    fn close_extensions(&mut self) {
        // Native and foreign loader handles live in Connection::extension_libraries.
    }
}

impl Fts3Registry for Registrations<'_> {
    fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()> {
        self.scalar(definition)
    }
    fn register_tokenize_module(&mut self, module: Fts3TokenizeModule) -> DbResult<()> {
        self.install(b"fts3tokenize", module)
    }
}

impl Fts3AuxRegistry for Registrations<'_> {
    fn register_aux_module(&mut self, wrapper: Fts3SharedRegistry) -> DbResult<()> {
        self.install(b"fts4aux", wrapper)
    }
}

impl Fts3ModuleRegistry for Registrations<'_> {
    fn overload_function(&mut self, name: &[u8], arity: i16) -> DbResult<()> {
        self.overload(name, arity)
    }
    fn register_fts_module(&mut self, name: &[u8], wrapper: Fts3SharedRegistry) -> DbResult<()> {
        self.install(name, wrapper)
    }
    fn unregister_module(&mut self, name: &[u8]) {
        self.host
            .modules
            .retain(|module| module.name.as_ref() != name);
    }
    fn unregister_scalar(&mut self, name: &[u8], arity: i16) {
        if let Err(error) = sqlite3_create_func(
            self.db,
            name,
            i32::from(arity),
            Encoding::Utf8 as u32,
            FunctionImplementation::Disabled,
            None,
        ) {
            super::super::report(&error);
        }
    }
}

impl Fts5VocabRegistry for Registrations<'_> {
    fn register_vocab(&mut self, module: Fts5VocabModule) -> DbResult<()> {
        self.install(b"fts5vocab", module)
    }
}

impl Fts5InitHost for Registrations<'_> {
    fn register_fts5_module(&mut self, version: i32, handle: Fts5ApiHandle) -> DbResult<()> {
        self.install(b"fts5", (version, handle))
    }
    fn overload_function(&mut self, name: &[u8], arity: i16) -> DbResult<()> {
        self.overload(name, arity)
    }
    fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()> {
        self.scalar(definition)
    }
}

impl rtree::Registry for Registrations<'_> {
    type Host = ConnectionRuntime;

    fn register_scalar(
        &mut self,
        name: &[u8],
        arity: i16,
        encoding: FunctionEncoding,
        scalar: rtree::RtreeScalar,
        destructor: Option<Arc<FuncDestructor>>,
    ) -> DbResult<()> {
        if matches!(scalar, rtree::RtreeScalar::Check) {
            let registrations = self.db.function_registrations();
            let statements = registrations.statements;
            return registrations.functions.create_builtin_override(
                super::super::builtins(),
                FuncDef {
                    name: Arc::from(copy_bytes(name)?),
                    arity,
                    encoding: Encoding::Utf8,
                    flags: SQLITE_FUNC_NATIVE_SCOPED,
                    implementation: FunctionImplementation::Scalar(Arc::clone(rtree_check_step())),
                    destructor,
                },
                encoding,
                registrations.active,
                registrations.prefer_builtin,
                || StatementExpiration::expire_all(statements.iter_mut(), false),
            );
        }
        let encoding = match encoding {
            FunctionEncoding::Any => 5,
            FunctionEncoding::One(enc) => enc as u32,
        };
        let step: FunctionStep = Arc::new(move |context, args| {
            let result = match (&scalar, args) {
                (rtree::RtreeScalar::Node, [dim, data]) => data
                    .copy_cell()
                    .and_then(|cell| cell.into_value())
                    .and_then(|value| rtree::rtreenode(*dim, &value)),
                (rtree::RtreeScalar::Depth, [data]) => data
                    .copy_cell()
                    .and_then(|cell| cell.into_value())
                    .and_then(|value| rtree::rtreedepth(&value))
                    .map(Value::Integer),
                (rtree::RtreeScalar::Match(callback), args) => {
                    match rtree::RtreeMatchArg::new(callback.clone(), args) {
                        Ok(argument) => context.set_result_pointer(
                            Box::new(argument),
                            rtree::RTREE_MATCH_ARG_TAG,
                            None,
                        ),
                        Err(error) if error.code == ResultCode::NOMEM => context.set_error_nomem(),
                        Err(error) => context.set_error(error),
                    }
                    return;
                }
                _ => Err(unsupported(
                    "R-tree function requires the connection SQL callback",
                )),
            };
            match result {
                Ok(value) => context.set_result(value),
                Err(error) if error.code == ResultCode::NOMEM => context.set_error_nomem(),
                Err(error) => context.set_error(error),
            }
        });
        sqlite3_create_func(
            self.db,
            name,
            i32::from(arity),
            encoding,
            FunctionImplementation::Scalar(step),
            destructor,
        )
    }

    fn register_module(
        &mut self,
        name: &[u8],
        module: rtree::RtreeModule<Self::Host>,
    ) -> DbResult<()> {
        self.install(name, module)
    }
}

impl rtree::SqlHost for ConnectionRuntime {
    type Statement = StatementId;
    type Blob = BlobId;

    fn token_length(&self, sql: &[u8]) -> usize {
        syntax::tokenize::sqlite3_get_token(sql).1
    }
    fn declare_rtree(&mut self, sql: &[u8]) -> DbResult<()> {
        self.declare_virtual_table(sql)
    }
    fn execute_batch(&mut self, sql: &[u8]) -> DbResult<()> {
        self.exec(Some(sql), None)
    }
    fn prepare(&mut self, sql: &[u8], mode: rtree::Prepare) -> DbResult<StatementId> {
        let flags = match mode {
            rtree::Prepare::Normal => PrepareFlags::default(),
            rtree::Prepare::PersistentNoVtab => {
                PrepareFlags(PrepareFlags::PERSISTENT.0 | PrepareFlags::NO_VTAB.0)
            }
        };
        let statement = if self.vtabs.callback_depth == 0 {
            SqlHost::prepare(self, sql, flags)?
        } else {
            self.prepare_virtual_table_sql(sql, flags)?
        };
        statement.ok_or_else(|| unsupported("empty R-tree SQL statement"))
    }
    fn step(
        &mut self,
        stmt: &mut StatementId,
        params: &[rtree::SqlParam<'_>],
    ) -> DbResult<Option<Vec<Value>>> {
        for (index, param) in params.iter().enumerate() {
            let value = match param {
                rtree::SqlParam::Null => Value::Null,
                rtree::SqlParam::Integer(n) => Value::Integer(*n),
                rtree::SqlParam::Text(s) => Value::Text {
                    bytes: copy_bytes(s)?,
                    encoding: Encoding::Utf8,
                },
                rtree::SqlParam::Value(value) => (*value).clone(),
                rtree::SqlParam::Cell(cell) => cell.copy_cell()?.into_value()?,
                rtree::SqlParam::Blob(bytes) => Value::Blob(copy_bytes(bytes)?),
            };
            SqlHost::bind(self, *stmt, (index + 1) as VariableNumber, &value)?;
        }
        match SqlHost::step(self, *stmt)? {
            StepOutcome::Done => Ok(None),
            StepOutcome::Row => {
                let i = self.slot(*stmt).ok_or_else(super::invalid_stmt)?;
                Ok(self.statements[i].sql_row.take())
            }
        }
    }
    fn reset(&mut self, stmt: &mut StatementId) -> DbResult<()> {
        SqlHost::reset(self, *stmt)
    }
    fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
        self.finalize(stmt)
    }
    fn mask_statement_code(&self, code: ResultCode) -> ResultCode {
        if self.db.extended_results {
            code
        } else {
            code.primary()
        }
    }
    fn database_encoding(&self) -> Encoding {
        self.db.collations.encoding()
    }
    fn column_count(&self, stmt: &StatementId) -> usize {
        self.exec_column_count(*stmt)
    }
    fn column_name<'a>(
        &'a self,
        stmt: &'a StatementId,
        column: usize,
    ) -> DbResult<Option<&'a [u8]>> {
        self.statement_column_name(*stmt, column).map(Some)
    }
    fn last_insert_rowid(&self) -> i64 {
        self.db.last_rowid
    }
    fn has_table(&mut self, schema: &[u8], table: &[u8]) -> DbResult<bool> {
        let db = self
            .db
            .find_db_name(schema)
            .ok_or_else(|| unsupported("unknown R-tree database"))?;
        Ok(compiler::CompileHost::schema(self, db)?
            .schema
            .tables
            .find(table)
            .is_some())
    }
    fn open_node_blob(&mut self, schema: &[u8], table: &[u8], rowid: i64) -> DbResult<BlobId> {
        use super::virtual_tables::NodeBlob;
        let mut id = BlobId(self.vtabs.next_node_blob);
        self.vtabs.next_node_blob = id.0.checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "R-tree node blob identifiers exhausted"))?;
        self.vtabs.node_blobs.try_reserve(1)?;
        let statement = NodeBlob::prepare(self, schema, table)?;
        self.vtabs.node_blobs.push((id, NodeBlob { statement, bytes: Vec::new() }));
        if let Err(error) = self.reopen_node_blob(&mut id, rowid) {
            self.close_blob(id);
            return Err(error);
        }
        Ok(id)
    }
    fn reopen_node_blob(&mut self, blob: &mut BlobId, rowid: i64) -> DbResult<()> {
        let statement = self.vtabs.node_blobs.iter().find(|(id, _)| id == blob)
            .map(|(_, blob)| blob.statement).ok_or_else(super::invalid_blob)?;
        let bytes = super::virtual_tables::NodeBlob::read(self, statement, rowid)?;
        self.vtabs.node_blobs.iter_mut().find(|(id, _)| id == blob)
            .ok_or_else(super::invalid_blob)?.1.bytes = bytes;
        Ok(())
    }
    fn blob_len(&self, blob: &BlobId) -> usize {
        match self.vtabs.node_blobs.iter().find(|(id, _)| id == blob) {
            Some((_, blob)) => blob.bytes.len(),
            None => {
                super::super::report(&super::invalid_blob());
                0
            }
        }
    }
    fn read_blob(&mut self, blob: &mut BlobId, out: &mut [u8]) -> DbResult<()> {
        let bytes = &self.vtabs.node_blobs.iter().find(|(id, _)| id == blob)
            .ok_or_else(super::invalid_blob)?.1.bytes;
        if bytes.len() != out.len() {
            return Err(DbError::new(ResultCode::CORRUPT, "invalid R-tree node payload size"));
        }
        out.copy_from_slice(bytes);
        Ok(())
    }
    fn close_blob(&mut self, blob: BlobId) {
        let result = self.vtabs.node_blobs.iter().position(|(id, _)| *id == blob)
            .ok_or_else(super::invalid_blob).and_then(|i| {
                let (_, blob) = self.vtabs.node_blobs.remove(i);
                self.finalize(blob.statement)
            });
        if let Err(error) = result {
            super::super::report(&error);
        }
    }
}
