use std::num::NonZeroU32;
use std::ops::ControlFlow;
use std::sync::Arc;

use core::malloc::ConnectionMemory;
use core::sqliteint::{
    AuthorizerDecision, AuthorizerRequest, Bitmask, CollationHost, Column, ConnectionFlags,
    ConnectionView, DbError, DbId, DbResult, DiagnosticHost, Encoding, Expr, FKey, ForeignKeyId,
    FuncDef, FunctionId, FunctionResolution, FunctionValue, Index, IndexId, IndexSample, KeyInfo,
    LogEst, Parse, ResultCode, Schema, SchemaId, SqlHost, StatementId, Table, TableFlags, TableId,
    Trigger, TriggerId, TriggerOp, VirtualTableId, VtabRisk,
};
use core::vdbemem::Mem;
use storage::btree::TransactionState;
use storage::pager::LockingMode;

use crate::build::SchemaLoadRow;
use crate::whereint::{ComparisonCollation, VtabPlanAttempt};

/// One attached schema, borrowed under the connection's prepare admission.
pub struct CatalogSchema<'a> {
    pub id: SchemaId,
    pub schema: &'a Schema,
    pub shared_cache: bool,
}

/// An object decoded from a stored schema statement, not a pending SQL write.
pub enum SchemaObject {
    Table(Table),
    Index(Index),
    Trigger(Trigger),
}

impl SchemaObject {
    pub(crate) fn schema(&self) -> SchemaId {
        match self {
            Self::Table(table) => table.schema,
            Self::Index(index) => index.schema,
            Self::Trigger(trigger) => trigger.schema,
        }
    }
}

pub struct VtabConstraint<'a> {
    /// -1 denotes the rowid.
    pub column: i32,
    /// A SQLITE_INDEX_CONSTRAINT_* code, including module-defined operators.
    pub op: u8,
    pub usable: bool,
    pub rhs: Option<FunctionValue<'a>>,
    pub supports_in: bool,
}

pub struct VtabOrderTerm {
    pub column: i32,
    pub descending: bool,
}

/// Required ordering and permitted deduplication for `sqlite3_vtab_distinct`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum VtabDistinct {
    Ordered = 0,
    Grouped = 1,
    Distinct = 2,
    OrderedDistinct = 3,
}

#[derive(Clone, Copy)]
pub struct VtabPlanRequest<'a> {
    pub constraints: &'a [VtabConstraint<'a>],
    pub order_by: &'a [VtabOrderTerm],
    pub columns_used: Bitmask,
    pub distinct: VtabDistinct,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct VtabConstraintUse {
    /// One-based slot in the arguments delivered to xFilter.
    pub argument: Option<NonZeroU32>,
    pub omit: bool,
    pub all_in: bool,
}

pub struct VtabPlan {
    /// Entries are in the same order as the constraints in the request.
    pub usage: Vec<VtabConstraintUse>,
    pub index_number: i32,
    pub index_string: Option<Box<[u8]>>,
    pub order_consumed: bool,
    pub estimated_cost: f64,
    pub estimated_rows: i64,
    pub unique: bool,
    pub explain_index_hex: bool,
}

/// Connection-owned services used under the caller's existing prepare
/// admission. Borrowed descriptors must not be retained across a callback
/// which may reenter the connection.
pub trait CompileHost {
    fn connection(&self) -> ConnectionView<'_>;
    fn connection_memory(&self) -> Option<&ConnectionMemory> {
        None
    }
    /// A database detached during prepare is a schema change, not an empty schema.
    fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>>;
    /// Compare the live B-tree schema cookie with `expected`, using the current
    /// transaction or a temporary read transaction closed before returning.
    /// On mismatch, invalidate the database and TEMP schema as in a one-schema reset.
    fn probe_schema_cookie(&mut self, _db: DbId, _expected: i32) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply a live schema-cookie probe",
        ))
    }
    /// Query the live B-tree's read-only flag for an open database slot.
    /// Callers must only query slots with a B-tree.
    fn database_is_read_only(&self, _db: DbId) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply B-tree read-only state",
        ))
    }
    fn table(&self, id: TableId) -> DbResult<&Table>;
    /// Publish derived columns under the existing catalog view ID. Set
    /// `Table::non_virtual_columns` to the column count, merge `propagated_flags`
    /// into the view's flags, and set [`core::sqliteint::SchemaFlags::UNRESET_VIEWS`]
    /// on its schema. Leave the catalog unchanged on error. Do not invoke
    /// callbacks or change the schema version.
    fn cache_view_columns(
        &mut self,
        _db: DbId,
        _view: TableId,
        _columns: Vec<Column>,
        _propagated_flags: TableFlags,
    ) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support caching view columns",
        ))
    }
    /// Raise the live table's row estimate to `minimum` if it is lower.
    /// Do not invoke callbacks or advance the schema version.
    fn raise_table_row_estimate(
        &mut self,
        _db: DbId,
        _table: TableId,
        _minimum: LogEst,
    ) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support table row-estimate updates",
        ))
    }
    fn index(&self, id: IndexId) -> DbResult<&Index>;
    /// Resolve the catalog index's key, including collation-needed callbacks.
    /// If a comparator is still missing, mark an installed, unmarked index
    /// `no_query` in the live catalog without advancing the schema version and
    /// return `ERROR_RETRY`. Otherwise, propagate `ERROR_MISSING_COLLSEQ`.
    fn index_key_info(
        &mut self,
        _parse: &mut Parse<'_>,
        _db: DbId,
        _index: IndexId,
    ) -> DbResult<Arc<KeyInfo>> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply catalog index key descriptors",
        ))
    }
    fn trigger(&self, id: TriggerId) -> DbResult<&Trigger>;
    /// Resolve an outgoing key's ordinal in the live child's foreign-key list.
    fn foreign_key_id(
        &self,
        _db: DbId,
        _child: TableId,
        _ordinal: usize,
    ) -> DbResult<ForeignKeyId> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply foreign-key IDs",
        ))
    }
    fn foreign_key(&self, _db: DbId, _key: ForeignKeyId) -> DbResult<&FKey> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply live foreign keys",
        ))
    }
    /// Retain the action definition so lowering can borrow it across callbacks.
    fn foreign_key_action_trigger(&self, _db: DbId, _trigger: TriggerId) -> DbResult<Arc<Trigger>> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply cached foreign-key action triggers",
        ))
    }
    /// Install a synthetic trigger and its `FKey::action_triggers` slot together
    /// (DELETE at 0, UPDATE at 1). Do not invoke callbacks or advance the schema
    /// version. The host retains both for this schema generation, including
    /// across prepares, and allocates an ID distinct from other live triggers.
    fn cache_foreign_key_action(
        &mut self,
        _db: DbId,
        _key: ForeignKeyId,
        _event: TriggerOp,
        _trigger: Trigger,
    ) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support caching foreign-key actions",
        ))
    }
    fn index_samples(&self, id: IndexId) -> DbResult<&[IndexSample]>;
    /// Set MAYBE_REANALYZE on the live table without changing its schema version.
    fn mark_table_for_reanalysis(&mut self, _table: TableId) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support table reanalysis marks",
        ))
    }
    /// Borrow the row whose stored DDL is being parsed, not the parsed object.
    fn schema_load_row(&self) -> DbResult<SchemaLoadRow<'_>> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply the current schema row",
        ))
    }
    /// Publish an object during the current schema load without advancing the
    /// schema version; the host manages versions for resets and reloads.
    fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()>;
    /// Publish a loaded table and its automatic indexes and foreign keys as
    /// one catalog update, without callbacks or a schema version change.
    /// Allocate stable catalog IDs, populate `Table::indexes` in the supplied
    /// index order, replace draft table references (including `Index::table`,
    /// `FKey::child` and bound table expressions), and link foreign-key IDs by
    /// child ordinal and parent name. If the stored name is exactly
    /// `sqlite_sequence`, also set the owning schema's `sequence_table` to the
    /// new live ID in the same update.
    /// Return the live table ID with its transient bit clear. On error leave
    /// the catalog unchanged.
    fn install_schema_table_with_indexes(
        &mut self,
        _db: DbId,
        _draft_id: TableId,
        _table: Table,
        _indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support bundled schema table installation",
        ))
    }
    /// Under the current schema-load admission, atomically publish a virtual
    /// table and set `TableFlags::SHADOW` on the supplied ordinary table IDs in
    /// the same schema. Do not invoke callbacks or advance the schema version.
    /// On error, leave the catalog unchanged.
    fn install_schema_virtual_table(
        &mut self,
        db: DbId,
        table: Table,
        shadows: &[TableId],
    ) -> DbResult<()> {
        if !shadows.is_empty() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "compile host does not support bundled shadow-table installation",
            ));
        }
        self.install_schema_object(db, SchemaObject::Table(table))
    }
    /// Mark the current TEMP schema row as an orphaned trigger so the schema
    /// loader can handle it without treating the TEMP schema as corrupt.
    fn mark_orphaned_temp_trigger(&mut self) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support orphaned TEMP trigger marks",
        ))
    }
    /// Read a one-based binding from the old statement without coercing its SQL type.
    fn retained_binding(
        &self,
        statement: StatementId,
        parameter: NonZeroU32,
    ) -> DbResult<Option<&Mem<'_>>>;
    fn find_function(
        &self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
        prefer_builtin: bool,
    ) -> FunctionResolution<'_>;
    /// Optionally keep the exact selected definition alive across prepare
    /// callbacks. Its ID must remain available through `function_id` while
    /// retained. Otherwise the compiler takes the ID at lookup time.
    fn retain_function(&self, _function: &FuncDef) -> Option<Arc<FuncDef>> {
        None
    }
    /// Return the connection-owned internal scalar for ATTACH (three arguments)
    /// or DETACH (one argument). These scalars are not visible to SQL lookup.
    fn attachment_function(&self, _attach: bool) -> DbResult<Arc<FuncDef>> {
        Err(DbError::new(ResultCode::INTERNAL, "compile host did not supply the attachment function"))
    }
    /// Identify the exact overload returned by `find_function`, not a new lookup by name.
    fn function_id(&self, _function: &FuncDef) -> DbResult<FunctionId> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply function IDs",
        ))
    }
    fn collations(&mut self) -> &mut dyn CollationHost;
    /// Inspect comparator identity without resolving a collation or invoking a factory.
    /// `Some` is the encoding of an already resolved BINARY comparator; `None`
    /// inspects the connection's current default slot, which may be unregistered.
    fn binary_collation_is_builtin(&self, _resolved_encoding: Option<Encoding>) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply BINARY collation identity",
        ))
    }
    /// Resolve the comparison using the active parse, including operand
    /// precedence and commutation. Classify the selected comparator, not
    /// the collation name: a user replacement of BINARY is not built-in.
    fn comparison_collation(
        &mut self,
        _parse: &mut Parse<'_>,
        _expr: &Expr,
    ) -> DbResult<ComparisonCollation<'_>> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply comparison collation identity",
        ))
    }
    fn diagnostics(&mut self) -> &mut dyn DiagnosticHost;
    /// Return `false` only when no authorizer is registered. By default, callers
    /// keep dispatching authorization requests.
    fn has_authorizer(&self) -> bool {
        true
    }
    fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
    /// Report whether a preupdate callback is registered on this connection.
    fn has_preupdate_hook(&self) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply preupdate-hook state",
        ))
    }
    /// Find or initialize the named module's eponymous table and expose it
    /// through `table`. Return `Ok(None)` for a miss, not for a callback error.
    fn locate_eponymous_table(&mut self, _name: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support eponymous-table lookup",
        ))
    }
    /// Return the existing connection-local instance or run xConnect and
    /// make the declared columns available through `table` on success.
    fn connect_vtab(&mut self, parse: &mut Parse<'_>, table: TableId) -> DbResult<VirtualTableId>;
    /// Read the connected instance's effective risk without invoking module callbacks.
    fn vtab_risk(&self, _instance: VirtualTableId) -> DbResult<VtabRisk> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply virtual-table risk",
        ))
    }
    /// Check the connected instance's module for an xUpdate method without invoking it.
    fn vtab_has_update(&self, _instance: VirtualTableId) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply virtual-table write capability",
        ))
    }
    /// Report whether the connected instance's module supplies xRename.
    /// Inspect the module without invoking a callback.
    fn vtab_has_rename(&self, _instance: VirtualTableId) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply virtual-table rename capability",
        ))
    }
    /// Check that the connected instance has a version 4 or later module
    /// with xIntegrity installed. Do not invoke the callback during prepare.
    fn vtab_has_integrity(&self, _instance: VirtualTableId) -> DbResult<bool> {
        missing_pragma_service("compile host did not supply virtual-table integrity capability")
    }
    /// Ask this virtual table's module about a suffix after `<table>_`.
    /// Return false if the module does not support xShadowName.
    fn vtab_shadow_name(&mut self, _db: DbId, _table: TableId, _suffix: &[u8]) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply virtual-table shadow-name matching",
        ))
    }
    /// During schema load, consult the named module for an as-yet unpublished
    /// virtual table. Return false for an absent module, a version below 3,
    /// or an absent xShadowName. Do not connect or create a virtual table.
    fn vtab_module_shadow_name(&mut self, _module: &[u8], _suffix: &[u8]) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply module shadow-name matching",
        ))
    }
    /// Report whether shadow tables are read-only in the live connection context,
    /// including virtual-table and VM execution state, not just defensive mode.
    fn read_only_shadow_tables(&self) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply shadow-table access policy",
        ))
    }
    /// Check whether `name` is reserved by a virtual table's shadow-name
    /// callback in `db`, even if no table with that name exists.
    fn shadow_table_name(&mut self, _db: DbId, _name: &[u8]) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply shadow-table name resolution",
        ))
    }
    /// Invoke xBestIndex on an already-connected instance without reconnecting.
    fn best_index(
        &mut self,
        instance: VirtualTableId,
        request: VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan>;
    /// Invoke xBestIndex with callback-scoped collation, RHS and IN access.
    fn best_index_scoped(
        &mut self,
        _instance: VirtualTableId,
        _attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<VtabPlan> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support scoped xBestIndex",
        ))
    }
    /// Invoke xFindFunction for a resolved column of an already-connected
    /// virtual table, preserving the SQL spelling of `name`. Return the raw
    /// callback result (zero if no callback is registered), not a scalar overload.
    fn vtab_function_constraint(
        &mut self,
        _name: &[u8],
        _arity: i16,
        _column: &Expr,
    ) -> DbResult<i32> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply virtual-table function constraints",
        ))
    }
    /// Dispatch through [`core::sqliteint::VirtualTableHost::vtab_overload_function`]
    /// on this connection. Return `Ok(None)` for no override, not for a missing host service.
    fn vtab_overload_function(
        &mut self,
        _original: &FuncDef,
        _arity: i16,
        _argument: &Expr,
    ) -> DbResult<Option<FuncDef>> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply virtual-table scalar overload resolution",
        ))
    }
    fn read_schema(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn open_temp_database(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    /// Return the configured TEMP store: 0 (build default), 1 (file), or 2 (memory).
    /// Hosts that support changing the setting must override this and `set_temp_store`.
    fn temp_store(&self) -> u8 {
        0
    }
    /// Return the live transaction state of the open TEMP B-tree.
    fn temp_transaction(&self) -> DbResult<TransactionState> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply TEMP transaction state",
        ))
    }
    /// Report whether the open TEMP B-tree is in use by a backup.
    fn temp_in_backup(&self) -> DbResult<bool> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host did not supply TEMP backup state",
        ))
    }
    /// Close the TEMP B-tree and clear its handle from the TEMP database slot.
    /// The caller checks transaction and backup state and resets schemas separately.
    fn close_temp_database(&mut self) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support closing the TEMP database",
        ))
    }
    /// Invalidate all schemas on this connection so they are reloaded as needed.
    fn reset_all_schemas(&mut self) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support resetting all schemas",
        ))
    }
    /// Store the new TEMP setting after any required invalidation has succeeded.
    fn set_temp_store(&mut self, _store: u8) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support changing TEMP storage",
        ))
    }
    /// Reset the busy-handler attempt count and dispatch SQLITE_FCNTL_PRAGMA
    /// on the selected database file after authorization. The name and
    /// argument are dequoted SQL bytes; `None` is an omitted argument.
    /// `Continue(())` is SQLITE_NOTFOUND (continue built-in lookup).
    /// `Break(text)` is SQLITE_OK (including success with no text or row).
    /// Preserve any other result code and any VFS error text in `Err`.
    /// A selected slot with no B-tree returns SQLITE_ERROR, not SQLITE_NOTFOUND.
    fn pragma_file_control(
        &mut self,
        _db: DbId,
        _name: &[u8],
        _argument: Option<&[u8]>,
    ) -> DbResult<ControlFlow<Option<Box<[u8]>>>> {
        missing_pragma_service("compile host does not support PRAGMA file control")
    }
    /// Return the pager filename bytes for an open database, as used by
    /// `database_list`. A missing filename and an empty filename are distinct.
    fn database_filename(&self, _db: DbId) -> DbResult<Option<Box<[u8]>>> {
        missing_pragma_service("compile host did not supply database filenames")
    }
    /// Snapshot the configured process-wide TEMP directory, not a fallback path.
    fn temp_store_directory(&self) -> DbResult<Option<Box<[u8]>>> {
        missing_pragma_service("compile host did not supply the TEMP directory")
    }
    /// Serialize the TEMP path update with other directory operations. Validate
    /// a supplied path through the connection's VFS before invalidating any
    /// affected TEMP storage. `None` restores the default directory search.
    /// If TEMP invalidation fails, still publish the new path and return the
    /// invalidation error, as SQLite does.
    fn set_temp_store_directory(&mut self, _path: Option<&[u8]>) -> DbResult<()> {
        missing_pragma_service("compile host does not support changing the TEMP directory")
    }
    fn database_page_size(&self, _db: DbId) -> DbResult<u32> {
        missing_pragma_service("compile host did not supply the database page size")
    }
    /// Record the request for VACUUM even when it cannot be applied to the
    /// current B-tree. Preserve the result of the immediate B-tree operation.
    fn set_database_page_size(&mut self, _db: DbId, _requested: i32) -> DbResult<()> {
        missing_pragma_service("compile host does not support setting the database page size")
    }
    /// Apply the signed cache size to both the live schema and its B-tree.
    fn set_database_cache_size(&mut self, _db: DbId, _pages_or_kib: i32) -> DbResult<()> {
        missing_pragma_service("compile host does not support setting the database cache size")
    }
    /// Query or change the B-tree spill threshold and return it in pages.
    /// `None` and zero query the threshold without modifying it.
    fn database_spill_size(&mut self, _db: DbId, _pages_or_kib: Option<i32>) -> DbResult<usize> {
        missing_pragma_service("compile host did not supply the database spill threshold")
    }
    /// Use the B-tree's auto-vacuum mode codes (none, full, incremental).
    fn database_auto_vacuum(&self, _db: DbId) -> DbResult<u8> {
        missing_pragma_service("compile host did not supply the database auto-vacuum mode")
    }
    /// Record the requested mode for VACUUM and attempt to apply it to the
    /// live B-tree. Return the exact B-tree error if it cannot be applied.
    fn set_database_auto_vacuum(&mut self, _db: DbId, _mode: u8) -> DbResult<()> {
        missing_pragma_service("compile host does not support setting database auto-vacuum")
    }
    /// Query or change secure-delete mode (0=off, 1=on, 2=fast).
    fn database_secure_delete(&mut self, _db: DbId, _mode: Option<u8>) -> DbResult<u8> {
        missing_pragma_service("compile host did not supply database secure-delete control")
    }
    /// Query or change one open pager's locking mode; return the effective mode.
    fn database_locking_mode(
        &mut self,
        _db: DbId,
        _mode: Option<LockingMode>,
    ) -> DbResult<LockingMode> {
        missing_pragma_service("compile host did not supply pager locking-mode control")
    }
    /// Query or change the connection default used for future attachments,
    /// without changing any open pager.
    fn default_locking_mode(&mut self, _mode: Option<LockingMode>) -> DbResult<LockingMode> {
        missing_pragma_service("compile host did not supply default locking-mode control")
    }
    /// Query or change the pager's journal size limit, in bytes or -1 for unlimited.
    fn database_journal_size_limit(&mut self, _db: DbId, _limit: Option<i64>) -> DbResult<i64> {
        missing_pragma_service("compile host did not supply journal size limit control")
    }
    /// A negative request restores the configured mmap default. `None` as
    /// the target sets the connection default and applies it to all open pagers.
    fn set_mmap_limit(&mut self, _db: Option<DbId>, _bytes: i64) -> DbResult<()> {
        missing_pragma_service("compile host does not support setting mmap limits")
    }
    /// Report the effective VFS mmap limit, preserving SQLITE_NOTFOUND when
    /// the file does not implement the query.
    fn database_mmap_limit(&mut self, _db: DbId) -> DbResult<i64> {
        missing_pragma_service("compile host did not supply the VFS mmap limit")
    }
    /// Dispatch the VFS lock-proxy hint. Return the callback status and any
    /// path it supplied separately; `Err` means the host could not dispatch.
    fn lock_proxy_file(&mut self, _db: DbId) -> DbResult<(ResultCode, Option<Box<[u8]>>)> {
        missing_pragma_service("compile host did not supply the lock proxy path")
    }
    /// `None` clears the path; a supplied path may be the VFS token `:auto:`.
    /// Return the callback status; `Err` means the host could not dispatch.
    fn set_lock_proxy_file(&mut self, _db: DbId, _path: Option<&[u8]>) -> DbResult<ResultCode> {
        missing_pragma_service("compile host does not support setting the lock proxy path")
    }
    /// Store the normalized pager safety level and mark synchronous as
    /// explicitly set. The caller separately applies flags to open pagers.
    fn set_database_synchronous(&mut self, _db: DbId, _safety_level: u8) -> DbResult<()> {
        missing_pragma_service("compile host does not support setting database synchronous mode")
    }
    /// Apply flags to the pager of the open database without invoking callbacks
    /// or changing any database slots.
    fn set_pager_flags(&mut self, _db: DbId, _flags: u8) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not support setting pager flags",
        ))
    }
    fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()>;
    fn set_connection_flags(
        &mut self,
        set: ConnectionFlags,
        clear: ConnectionFlags,
    ) -> DbResult<()>;
    /// Disable both DQS flags for stored-DDL reductions, including reentrant
    /// callbacks, without holding connection data guards over reentry.
    /// Acquisition failure must leave the flags unchanged. Dropping the
    /// returned guard restores the flags without another host operation.
    fn suspend_rename_dqs(&mut self) -> DbResult<crate::alter::RenameDqsGuard> {
        Err(DbError::new(
            ResultCode::INTERNAL,
            "compile host does not supply a scoped ALTER DQS override",
        ))
    }
    /// Query or replace the busy timeout in milliseconds. A nonpositive
    /// setting disables the busy handler; custom handlers report zero.
    fn busy_timeout(&mut self, _milliseconds: Option<i32>) -> DbResult<i32> {
        missing_pragma_service("compile host did not supply busy timeout control")
    }
    /// Query or replace the automatic WAL checkpoint threshold in frames.
    /// A nonpositive setting disables the hook; custom WAL hooks report zero.
    fn wal_autocheckpoint(&mut self, _frames: Option<i32>) -> DbResult<i32> {
        missing_pragma_service("compile host did not supply WAL autocheckpoint control")
    }
    /// Query or set the connection's ANALYZE row limit, where zero is unlimited.
    fn analysis_limit(&mut self, _limit: Option<u32>) -> DbResult<u32> {
        missing_pragma_service("compile host did not supply the analysis limit")
    }
    /// True while the VM is executing SQL through OP_SqlExec.
    fn in_internal_sql_exec(&self) -> bool {
        false
    }
    /// Apply SQLITE_LIMIT_WORKER_THREADS using the normal limit clamp.
    fn set_worker_thread_limit(&mut self, _limit: i32) -> DbResult<()> {
        missing_pragma_service("compile host does not support setting the worker-thread limit")
    }
    /// Clear both deferred constraint counters when defer_foreign_keys is disabled.
    fn reset_deferred_foreign_key_counts(&mut self) -> DbResult<()> {
        missing_pragma_service("compile host does not support clearing deferred foreign-key counts")
    }
    /// Replace both connection-local LIKE overloads as a PRAGMA effect.
    fn register_like_functions(&mut self, _case_sensitive: bool) -> DbResult<()> {
        missing_pragma_service("compile host does not support replacing LIKE")
    }
    fn release_connection_memory(&mut self) -> DbResult<()> {
        missing_pragma_service("compile host does not support releasing connection memory")
    }
    /// Visit each collation family once in SQLite's collation registry order.
    /// The visitor only consumes the borrowed name and its first error stops traversal.
    fn visit_pragma_collations(
        &self,
        _visit: &mut dyn FnMut(&[u8]) -> DbResult<()>,
    ) -> DbResult<()> {
        missing_pragma_service("compile host did not supply ordered collation enumeration")
    }
    /// Visit built-in definitions first in bucket/chain order, then connection
    /// definitions in name-hash/overload order. Pass `true` for a built-in.
    /// The visitor handles visibility and stops traversal on its first error.
    fn visit_pragma_functions(
        &self,
        _visit: &mut dyn FnMut(&FuncDef, bool) -> DbResult<()>,
    ) -> DbResult<()> {
        missing_pragma_service("compile host did not supply ordered function enumeration")
    }
    /// Visit registered names in SQLite's module registry order. The visitor
    /// only consumes the borrowed name and its first error stops traversal.
    fn visit_pragma_modules(&self, _visit: &mut dyn FnMut(&[u8]) -> DbResult<()>) -> DbResult<()> {
        missing_pragma_service("compile host did not supply ordered module enumeration")
    }
    /// Executes scoped SQL on this connection. Generated SQL that adds
    /// instructions to the current draft remains a compiler operation.
    fn sql_host(&mut self) -> &mut dyn SqlHost;
}

fn missing_pragma_service<T>(message: &'static str) -> DbResult<T> {
    Err(DbError::new(ResultCode::INTERNAL, message))
}
