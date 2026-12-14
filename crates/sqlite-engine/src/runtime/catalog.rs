use super::{copy_bytes, unsupported, ConnectionRuntime};
use crate::callback::{sqlite3_schema_clear, CollationContext, SchemaCleanup};
use crate::prepare::{self, PrepareHost, SchemaFile, SchemaLoadHost};
use compiler::build::{catalog::SchemaObjects, SchemaLoadRow};
use compiler::expr::ast_affinity;
use compiler::whereint::ComparisonCollation;
use compiler::{CatalogSchema, CompileHost, SchemaObject};
use core::malloc::ConnectionMemory;
use core::printf::ErrorOffset;
use core::sqliteint::*;
use core::util;
use core::vdbemem::Mem;
use std::cmp::Ordering;
use std::num::NonZeroU32;
use std::sync::Arc;
use storage::btree::{mutation, transaction, Btree, TransactionRequest, TransactionState};
use vm::vdbeaux::part_02::StatementExpiration;

#[derive(Default)]
pub(super) struct Catalog {
    // These are the compiler's connection-owned descriptors. The B-tree owns
    // physical metadata and shared-cache admission; the cookie is read live.
    main: Schema,
    temp: Schema,
    tables: Vec<Option<Table>>,
    indexes: Vec<Option<Index>>,
    triggers: Vec<Option<Trigger>>,
    row: Option<[Option<Vec<u8>>; 3]>,
    memory: Option<ConnectionMemory>,
}

fn stale() -> DbError {
    DbError::new(
        ResultCode::SCHEMA,
        "catalog object or database is no longer available",
    )
}

fn append<T>(entries: &mut Vec<Option<T>>, entry: T) -> DbResult<u32> {
    let id = u32::try_from(entries.len())
        .map_err(|_| DbError::new(ResultCode::FULL, "catalog ID space exhausted"))?;
    entries.try_reserve(1)?;
    entries.push(Some(entry));
    Ok(id)
}

impl Catalog {
    fn schema(&self, db: DbId) -> DbResult<&Schema> {
        match db {
            DbId::MAIN => Ok(&self.main),
            DbId::TEMP => Ok(&self.temp),
            _ => Err(stale()),
        }
    }

    fn schema_mut(&mut self, db: DbId) -> DbResult<&mut Schema> {
        match db {
            DbId::MAIN => Ok(&mut self.main),
            DbId::TEMP => Ok(&mut self.temp),
            _ => Err(stale()),
        }
    }

    fn clear(&mut self, db: DbId) -> DbResult<()> {
        let mut schema = std::mem::take(self.schema_mut(db)?);
        let result = sqlite3_schema_clear(&mut schema, self);
        *self.schema_mut(db)? = schema;
        result
    }
}

impl SchemaObjects for Catalog {
    fn release_table(&mut self, table: TableId) -> DbResult<Option<Table>> {
        self.tables
            .get_mut(table.0 as usize)
            .map(Option::take)
            .ok_or_else(stale)
    }

    fn table_mut(&mut self, table: TableId) -> DbResult<&mut Table> {
        self.tables
            .get_mut(table.0 as usize)
            .and_then(Option::as_mut)
            .ok_or_else(stale)
    }

    fn take_index(&mut self, index: IndexId) -> DbResult<Index> {
        self.indexes
            .get_mut(index.0 as usize)
            .and_then(Option::take)
            .ok_or_else(stale)
    }

    fn unlink_foreign_keys(&mut self, _: &mut Schema, _: TableId, _: &[FKey]) {
        // No foreign-key actions are installed in this catalog.
    }

    fn clear_vtab(&mut self, _: TableId) {
        // No virtual-table instances are owned by this catalog.
    }

    fn reset_views(&mut self, schema: &mut Schema) {
        for id in schema.tables.iter().map(|entry| *entry.data()) {
            if let Ok(table) = self.table_mut(id) {
                if table.is_view() {
                    table.columns.clear();
                    table.non_virtual_columns = 0;
                }
            }
        }
        schema.flags.remove(SchemaFlags::UNRESET_VIEWS);
    }
}

impl SchemaCleanup for Catalog {
    fn release_trigger(&mut self, trigger: TriggerId) -> DbResult<()> {
        self.triggers
            .get_mut(trigger.0 as usize)
            .and_then(Option::take)
            .map(drop)
            .ok_or_else(stale)
    }
}

impl ConnectionRuntime {
    pub(super) fn tree(&self, db: DbId) -> DbResult<&Btree> {
        self.db
            .trees
            .get(db.index())
            .and_then(Option::as_ref)
            .ok_or_else(stale)
    }

    pub(super) fn set_schema_cookie(&mut self, db: DbId, cookie: i32) -> DbResult<()> {
        self.catalog.schema_mut(db)?.cookie = cookie;
        self.db.db_flags.insert(DbFlags::SCHEMA_CHANGE);
        Ok(())
    }

    pub(super) fn set_schema_format(&mut self, db: DbId, format: u8) -> DbResult<()> {
        self.catalog.schema_mut(db)?.file_format = format;
        Ok(())
    }

    pub(super) fn collation_context(
        &mut self,
    ) -> (
        &mut crate::callback::ConnectionCollations,
        CollationContext<'_>,
    ) {
        (
            &mut self.db.collations,
            CollationContext {
                memory: &self.db.memory,
                error: &mut self.db.error,
                suppress_errors: false,
                max_length: self.db.limits[0] as u32,
                active_statements: self.db.active_statements != 0,
                statements: &mut self.db.statements,
            },
        )
    }

    fn schema_row(&self) -> DbResult<SchemaLoadRow<'_>> {
        let row = self.catalog.row.as_ref().ok_or_else(stale)?;
        Ok(SchemaLoadRow {
            object_type: row[0].as_deref(),
            name: row[1].as_deref(),
            table_name: row[2].as_deref(),
        })
    }

    pub(super) fn parse_schema_rows(
        &mut self,
        db: DbId,
        filter: Option<&[u8]>,
        flags: u16,
        max_page: Option<u32>,
    ) -> DbResult<usize> {
        if filter.is_none() {
            StatementExpiration::expire_all(&mut self.db.statements, false);
            self.reset_schema(Some(db))?;
            prepare::sqlite3_init_one(self, db, u32::from(flags))?;
            return Ok(0);
        }
        let file = self.schema_file(db)?;
        let mut data = InitData {
            db,
            error: None,
            flags: u32::from(flags),
            rows_processed: 0,
            max_page: max_page.unwrap_or(file.last_page),
        };
        let prior = self.db.schema_load.busy;
        self.db.schema_load.begin_reload(data.flags);
        let result = prepare::scan_schema(self, &mut data, file.read_only, filter);
        self.db.schema_load.busy = prior;
        result.map(|()| data.rows_processed as usize)
    }
}

impl CompileHost for ConnectionRuntime {
    fn connection(&self) -> ConnectionView<'_> {
        self.db.view()
    }

    fn connection_memory(&self) -> Option<&ConnectionMemory> {
        self.catalog.memory.as_ref()
    }

    fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
        let info = self.db.databases.get(db.index()).ok_or_else(stale)?;
        Ok(CatalogSchema {
            id: info.schema,
            schema: self.catalog.schema(db)?,
            shared_cache: self.db.trees[db.index()]
                .as_ref()
                .is_some_and(mutation::is_sharable),
        })
    }

    fn probe_schema_cookie(&mut self, db: DbId, expected: i32) -> DbResult<bool> {
        let opened = self.begin_schema_read(db)?;
        let cookie = self.schema_file(db).map(|file| file.cookie as i32);
        let end = if opened {
            self.end_schema_read(db)
        } else {
            Ok(())
        };
        let cookie = cookie.and_then(|cookie| end.map(|()| cookie))?;
        if cookie != expected {
            self.reset_schema(Some(db))?;
        }
        Ok(cookie == expected)
    }

    fn database_is_read_only(&self, db: DbId) -> DbResult<bool> {
        self.tree(db).map(mutation::is_readonly)
    }

    fn table(&self, id: TableId) -> DbResult<&Table> {
        self.catalog
            .tables
            .get(id.0 as usize)
            .and_then(Option::as_ref)
            .ok_or_else(stale)
    }

    fn index(&self, id: IndexId) -> DbResult<&Index> {
        self.catalog
            .indexes
            .get(id.0 as usize)
            .and_then(Option::as_ref)
            .ok_or_else(stale)
    }

    fn index_key_info(
        &mut self,
        parse: &mut Parse<'_>,
        db: DbId,
        id: IndexId,
    ) -> DbResult<Arc<KeyInfo>> {
        let index = self.index(id)?;
        let mut fields = Vec::new();
        fields.try_reserve_exact(index.collations.len())?;
        for (collation, sort) in index.collations.iter().zip(&index.sort_orders) {
            let collation = match collation {
                KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
                KeyCollation::Named(name) => {
                    KeyCollation::Named(copy_bytes(name)?.into_boxed_slice())
                }
            };
            fields.push(KeyField {
                collation,
                sort: *sort,
            });
        }
        let key_fields = if index.unique_not_null {
            index.key_columns
        } else {
            u16::try_from(index.columns.len()).map_err(|_| stale())?
        };
        let encoding = self.db.collations.encoding();
        if fields.len() != index.columns.len() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "incomplete index key descriptor",
            ));
        }
        for field in &fields {
            if let KeyCollation::Named(name) = &field.collation {
                let (registry, mut context) = self.collation_context();
                if let Err(mut error) =
                    registry.sqlite3_get_coll_seq(parse, &mut context, encoding, name)
                {
                    if error.code == ResultCode::ERROR_MISSING_COLLSEQ
                        && self.catalog.schema(db)?.indexes.find(&self.index(id)?.name) == Some(&id)
                    {
                        let index = self.catalog.indexes[id.0 as usize]
                            .as_mut()
                            .ok_or_else(stale)?;
                        if !index.no_query {
                            index.no_query = true;
                            error.code = ResultCode::ERROR_RETRY;
                        }
                    }
                    return Err(error);
                }
            }
        }
        Ok(Arc::new(KeyInfo::Index {
            encoding,
            fields,
            key_fields,
        }))
    }

    fn trigger(&self, id: TriggerId) -> DbResult<&Trigger> {
        self.catalog
            .triggers
            .get(id.0 as usize)
            .and_then(Option::as_ref)
            .ok_or_else(stale)
    }

    fn index_samples(&self, id: IndexId) -> DbResult<&[IndexSample]> {
        self.index(id)?;
        Ok(&[])
    }

    fn schema_load_row(&self) -> DbResult<SchemaLoadRow<'_>> {
        self.schema_row()
    }

    fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()> {
        match object {
            SchemaObject::Table(table) => self
                .install_schema_table_with_indexes(db, TableId(0), table, Vec::new())
                .map(drop),
            SchemaObject::Index(index) => {
                let table = index.table;
                self.catalog.table_mut(table)?.indexes.try_reserve(1)?;
                let name = copy_bytes(&index.name)?.into_boxed_slice();
                let id = IndexId(append(&mut self.catalog.indexes, index)?);
                if let Err((error, _)) = self.catalog.schema_mut(db)?.indexes.insert(name, Some(id))
                {
                    self.catalog.indexes.pop();
                    return Err(error);
                }
                self.catalog.table_mut(table)?.indexes.push(id);
                Ok(())
            }
            SchemaObject::Trigger(trigger) => {
                let name = copy_bytes(&trigger.name)?.into_boxed_slice();
                let id = TriggerId(append(&mut self.catalog.triggers, trigger)?);
                if let Err((error, _)) =
                    self.catalog.schema_mut(db)?.triggers.insert(name, Some(id))
                {
                    self.catalog.triggers.pop();
                    return Err(error);
                }
                Ok(())
            }
        }
    }

    fn install_schema_table_with_indexes(
        &mut self,
        db: DbId,
        _: TableId,
        mut table: Table,
        mut indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        if matches!(&table.kind, TableKind::Ordinary { foreign_keys, .. } if !foreign_keys.is_empty())
        {
            return Err(unsupported(
                "foreign keys are not supported by the native runtime catalog",
            ));
        }
        let id = TableId(u32::try_from(self.catalog.tables.len()).map_err(|_| stale())?);
        self.catalog.tables.try_reserve(1)?;
        self.catalog.indexes.try_reserve(indexes.len())?;
        table.indexes.try_reserve(indexes.len())?;
        let table_name = copy_bytes(&table.name)?.into_boxed_slice();
        let mut names = Vec::new();
        names.try_reserve_exact(indexes.len())?;
        let start = self.catalog.indexes.len();
        for (i, index) in indexes.iter_mut().enumerate() {
            let index_id = IndexId(u32::try_from(start + i).map_err(|_| stale())?);
            index.table = id;
            table.indexes.push(index_id);
            names.push((copy_bytes(&index.name)?.into_boxed_slice(), index_id));
        }
        let schema = self.catalog.schema_mut(db)?;
        if schema.tables.find(&table_name).is_some()
            || names
                .iter()
                .any(|(name, _)| schema.indexes.find(name).is_some())
        {
            return Err(DbError::new(ResultCode::CORRUPT, "duplicate schema object"));
        }
        for (n, (name, index)) in names.iter().enumerate() {
            let result = copy_bytes(name).and_then(|name| {
                schema
                    .indexes
                    .insert(name.into_boxed_slice(), Some(*index))
                    .map(drop)
                    .map_err(|(error, _)| error)
            });
            if let Err(error) = result {
                for (name, _) in names.into_iter().take(n) {
                    let _ = schema.indexes.insert(name, None);
                }
                return Err(error);
            }
        }
        let is_sequence = table_name.as_ref() == b"sqlite_sequence";
        if let Err((error, _)) = schema.tables.insert(table_name, Some(id)) {
            for (name, _) in names {
                let _ = schema.indexes.insert(name, None);
            }
            return Err(error);
        }
        if is_sequence {
            schema.sequence_table = Some(id);
        }
        self.catalog.indexes.extend(indexes.into_iter().map(Some));
        self.catalog.tables.push(Some(table));
        Ok(id)
    }

    fn mark_orphaned_temp_trigger(&mut self) -> DbResult<()> {
        self.db.schema_load.orphan_trigger = true;
        Ok(())
    }

    fn retained_binding(
        &self,
        id: StatementId,
        parameter: NonZeroU32,
    ) -> DbResult<Option<&Mem<'_>>> {
        let bindings =
            if let Some((_, bindings)) = self.reprepare.as_ref().filter(|(stmt, _)| *stmt == id) {
                bindings.as_slice()
            } else {
                self.statement(id)?.code.vm.bindings()
            };
        Ok(bindings.get((parameter.get() - 1) as usize))
    }

    fn find_function(
        &self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
        prefer: bool,
    ) -> FunctionResolution<'_> {
        self.db
            .functions
            .find_function(super::super::builtins(), name, arity, encoding, prefer)
    }

    fn retain_function(&self, function: &FuncDef) -> Option<Arc<FuncDef>> {
        Some(Arc::new(FuncDef {
            name: Arc::clone(&function.name),
            arity: function.arity,
            encoding: function.encoding,
            flags: function.flags,
            implementation: function.implementation.clone(),
            destructor: function.destructor.clone(),
        }))
    }

    fn collations(&mut self) -> &mut dyn CollationHost {
        self
    }

    fn comparison_collation(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ComparisonCollation<'_>> {
        let collation = self.expr_compare_coll_seq(parse, expr)?;
        Ok(ComparisonCollation {
            name: collation.name,
            encoding: collation.encoding,
            is_builtin_binary: false,
        })
    }

    fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
        self
    }

    fn has_authorizer(&self) -> bool {
        self.db.hooks.authorizer.is_some()
    }

    fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
        self.db
            .hooks
            .authorizer
            .as_ref()
            .map_or(Ok(AuthorizerDecision::Allow), |callback| callback(request))
    }

    fn has_preupdate_hook(&self) -> DbResult<bool> {
        Ok(self.db.hooks.pre_update.is_some())
    }

    fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId> {
        Err(unsupported(
            "virtual-table dispatch is not available in the native runtime",
        ))
    }
    fn locate_eponymous_table(&mut self, name: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
        if self
            .lifecycle
            .module_names()
            .any(|module| module.eq_ignore_ascii_case(name))
        {
            Err(unsupported(
                "virtual-table dispatch is not available in the native runtime",
            ))
        } else {
            Ok(None)
        }
    }
    fn best_index(
        &mut self,
        _: VirtualTableId,
        _: compiler::VtabPlanRequest<'_>,
    ) -> DbResult<compiler::VtabPlan> {
        Err(unsupported(
            "virtual-table planning requires a connected instance",
        ))
    }

    fn read_schema(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
        prepare::sqlite3_read_schema(self, parse)
    }

    fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
        self.db.open_temp_database()
    }

    fn database_page_size(&self, db: DbId) -> DbResult<u32> {
        self.tree(db).map(transaction::page_size)
    }

    fn temp_store(&self) -> u8 {
        self.db.temp_store
    }

    fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
        self.db.set_text_encoding(encoding)
    }
    fn set_connection_flags(
        &mut self,
        set: ConnectionFlags,
        clear: ConnectionFlags,
    ) -> DbResult<()> {
        self.db.flags.remove(clear);
        self.db.flags.insert(set);
        Ok(())
    }

    fn visit_pragma_modules(&self, visit: &mut dyn FnMut(&[u8]) -> DbResult<()>) -> DbResult<()> {
        self.lifecycle.module_names().try_for_each(visit)
    }

    fn sql_host(&mut self) -> &mut dyn SqlHost {
        self
    }
}

impl PrepareHost for ConnectionRuntime {
    fn with_prepare<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        self.admit(run)
    }

    fn with_prepare_btrees<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let admission = self.db.locks.admission_handle();
        self.catalog.memory = Some(self.db.memory.memory());
        let (guard, error) = match admission.enter_all() {
            Ok(guard) => (Some(guard), None),
            Err(error) => (None, Some(error)),
        };
        // PrepareHost's callback is infallible, so check_schema_locks
        // propagates an admission error before prepare can access the catalog.
        let prior = std::mem::replace(&mut self.prepare_admission_error, error);
        let result = run(self);
        self.prepare_admission_error = prior;
        drop(guard);
        result
    }

    fn check_schema_locks(&mut self) -> DbResult<()> {
        if let Some(error) = &self.prepare_admission_error {
            return Err(error.clone());
        }
        let guard = self.db.locks.enter_all();
        for tree in self.db.trees.iter().flatten() {
            mutation::schema_locked(tree, &guard)?;
        }
        Ok(())
    }

    fn drain_vtab_disconnects(&mut self) -> DbResult<()> {
        // No virtual instances have been connected by this host.
        Ok(())
    }

    fn reset_schema(&mut self, db: Option<DbId>) -> DbResult<()> {
        if db.is_none_or(|db| db != DbId::TEMP) {
            self.catalog.clear(db.unwrap_or(DbId::MAIN))?;
        }
        self.catalog.clear(DbId::TEMP)?;
        self.db.db_flags.remove(DbFlags::SCHEMA_KNOWN_OK);
        Ok(())
    }

    fn lookaside_for_prepare(&mut self, disable: bool) {
        if disable {
            self.db.memory.lookaside_disable();
        } else {
            self.db.memory.lookaside_enable();
        }
    }

    fn prepare_interrupt(&self) -> Option<Arc<InterruptFlag>> {
        Some(Arc::clone(&self.db.interrupt))
    }
    fn has_active_vm(&self) -> bool {
        self.db.active_statements != 0
    }
    fn reset_prepare_busy_count(&mut self) {
        self.db.busy.count = 0;
    }

    fn prepare_api_exit(&mut self, error: Option<&DbError>, offset: Option<usize>) -> ResultCode {
        self.publish_result(error, offset)
    }
}

impl SchemaLoadHost for ConnectionRuntime {
    fn set_schema_load_state(&mut self, state: SchemaLoadState) {
        self.db.schema_load.busy = state;
    }
    fn set_schema_db_flags(&mut self, flags: DbFlags) {
        self.db.db_flags = flags;
    }
    fn set_legacy_file_format(&mut self, enabled: bool) {
        if enabled {
            self.db.flags.insert(ConnectionFlags::LEGACY_FILE_FORMAT);
        } else {
            self.db.flags.remove(ConnectionFlags::LEGACY_FILE_FORMAT);
        }
    }
    fn set_schema_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
        self.db.set_text_encoding(encoding)
    }

    fn with_schema_row<T>(
        &mut self,
        db: DbId,
        row: SchemaLoadRow<'_>,
        root: u32,
        run: impl FnOnce(&mut Self) -> T,
    ) -> DbResult<(T, bool)> {
        let row = [
            row.object_type.map(copy_bytes).transpose()?,
            row.name.map(copy_bytes).transpose()?,
            row.table_name.map(copy_bytes).transpose()?,
        ];
        let previous = self.catalog.row.replace(row);
        let state = &mut self.db.schema_load;
        let saved = (
            state.db.replace(db),
            std::mem::replace(&mut state.new_root_page, root),
            std::mem::take(&mut state.orphan_trigger),
        );
        let result = run(self);
        let state = &mut self.db.schema_load;
        let orphaned = state.orphan_trigger;
        (state.db, state.new_root_page, state.orphan_trigger) = saved;
        self.catalog.row = previous;
        Ok((result, orphaned))
    }

    fn begin_schema_read(&mut self, db: DbId) -> DbResult<bool> {
        if mutation::transaction_state(Some(self.tree(db)?)) != TransactionState::None {
            return Ok(false);
        }
        let guard = self.db.locks.enter_all();
        let tree = self.db.trees[db.index()].as_mut().ok_or_else(stale)?;
        transaction::begin_transaction(
            tree,
            &guard,
            TransactionRequest::Read,
            None,
            transaction::BeginOptions {
                busy: Some(&mut self.db.busy),
                ..Default::default()
            },
        )?;
        Ok(true)
    }

    fn schema_file(&self, db: DbId) -> DbResult<SchemaFile> {
        SchemaFile::read(self.tree(db)?, &self.db.locks.enter_all())
    }

    fn end_schema_read(&mut self, db: DbId) -> DbResult<()> {
        let guard = self.db.locks.enter_all();
        let tree = self.db.trees[db.index()].as_mut().ok_or_else(stale)?;
        transaction::commit(tree, &guard, transaction::CommitOptions::default())
    }

    fn set_schema_header(
        &mut self,
        db: DbId,
        cookie: i32,
        encoding: Encoding,
        cache_size: i32,
        format: u8,
    ) -> DbResult<()> {
        let schema = self.catalog.schema_mut(db)?;
        schema.cookie = cookie;
        schema.encoding = Some(encoding);
        schema.cache_size = cache_size;
        schema.file_format = format;
        if let Ok(tree) = self.tree(db) {
            transaction::set_cache_size(tree, &self.db.locks.enter_all(), cache_size)?;
        }
        Ok(())
    }

    fn with_schema_authorizer_disabled<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let authorizer = self.db.hooks.authorizer.take();
        let result = run(self);
        self.db.hooks.authorizer = authorizer;
        result
    }

    fn load_analysis(&mut self, db: DbId) -> DbResult<()> {
        if self
            .catalog
            .schema(db)?
            .tables
            .find(b"sqlite_stat1")
            .is_some()
        {
            return Err(unsupported(
                "native runtime catalog does not load planner statistics",
            ));
        }
        Ok(())
    }

    fn set_schema_loaded(&mut self, db: DbId) -> DbResult<()> {
        self.catalog
            .schema_mut(db)?
            .flags
            .insert(SchemaFlags::LOADED);
        Ok(())
    }

    fn set_index_root(&mut self, index: IndexId, root: u32) -> DbResult<()> {
        self.catalog
            .indexes
            .get_mut(index.0 as usize)
            .and_then(Option::as_mut)
            .ok_or_else(stale)?
            .root = SchemaRoot::Page(root);
        Ok(())
    }

    fn commit_internal_schema_changes(&mut self) {
        self.db.db_flags.remove(DbFlags::SCHEMA_CHANGE);
    }

    fn extra_schema_checks(&self) -> bool {
        core::global::SQLITE3_CONFIG
            .read()
            .expect("SQLite configuration lock")
            .extra_schema_checks
    }
}

impl DiagnosticHost for ConnectionRuntime {
    fn report_error(&mut self, code: ResultCode, line: u32, kind: &str) -> ResultCode {
        let _ = core::printf::sqlite3_log(
            code,
            b"%s at line %u",
            &[
                core::printf::PrintfArg::Text(Some(kind.as_bytes())),
                core::printf::PrintfArg::Unsigned(u64::from(line)),
            ],
            &mut core::printf::PrintfContext::default(),
        );
        code
    }
    fn corrupt_error(&mut self, line: u32) -> ResultCode {
        self.report_error(ResultCode::CORRUPT, line, "database corruption")
    }
    fn misuse_error(&mut self, line: u32) -> ResultCode {
        self.report_error(ResultCode::MISUSE, line, "API misuse")
    }
    fn cantopen_error(&mut self, line: u32) -> ResultCode {
        self.report_error(ResultCode::CANTOPEN, line, "cannot open database")
    }

    fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
        // The tokenizer handles parser progress cadence and interruption.
        if self.db.interrupt.load() {
            Err(DbError::new(ResultCode::INTERRUPT, "interrupted"))
        } else {
            Ok(())
        }
    }

    fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
        parse.errors = parse.errors.wrapping_add(1);
        parse.tail.with = None;
        parse.error = Some(error);
    }

    fn error_to_parser(&mut self, parse: &mut Parse<'_>, code: ResultCode) -> ResultCode {
        util::error_to_parser(Some(parse), code)
    }
    fn err_str(&self, code: ResultCode) -> &'static str {
        super::sqlite3_errstr(code)
    }
    fn error(&mut self, code: ResultCode) {
        self.db.set_error(code, None);
    }
    fn error_clear(&mut self) {
        util::error_clear(&mut self.db.error);
    }
    fn error_with_msg(&mut self, error: DbError) {
        self.db.set_error(error.code, Some(error.message_bytes()));
    }
    fn system_error(&mut self, code: ResultCode) {
        let vfs = &self.db.vfs;
        util::system_error(&mut self.db.error, code, || {
            vfs.as_deref().map_or(0, vfs::os::os_get_last_error)
        });
    }
    fn record_error_byte_offset(&mut self, offset: Option<usize>) {
        self.db.error.byte_offset = offset.map_or(ErrorOffset::Unknown, ErrorOffset::Located);
    }
    fn record_error_offset_of_expr(&mut self, expr: &Expr) {
        self.record_error_byte_offset(match expr.origin {
            ExprOrigin::Offset(n) => Some(n),
            ExprOrigin::Join(_) => None,
        });
    }
    fn api_exit(&mut self, code: ResultCode) -> ResultCode {
        self.db.api_exit(code)
    }
}

struct Collations<'a> {
    registry: &'a mut crate::callback::ConnectionCollations,
    context: CollationContext<'a>,
}

impl CollationHost for Collations<'_> {
    fn find_coll_seq(
        &mut self,
        encoding: Encoding,
        name: Option<&[u8]>,
        mode: CollationLookupMode,
    ) -> DbResult<CollationLookup<'_>> {
        self.registry
            .sqlite3_find_coll_seq(self.context.memory, encoding, name, mode)
    }
    fn locate_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        name: &[u8],
        state: SchemaLoadState,
    ) -> DbResult<CollationLookup<'_>> {
        self.registry
            .sqlite3_locate_coll_seq(parse, &mut self.context, name, state)
    }
    // Expression collation requires the runtime's catalog as well.
    fn expr_coll_seq(
        &mut self,
        _: &mut Parse<'_>,
        _: &Expr,
    ) -> DbResult<Option<ResolvedCollation<'_>>> {
        Err(stale())
    }
    fn expr_nn_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>> {
        Err(stale())
    }
    fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool> {
        Err(stale())
    }
    fn expr_compare_coll_seq(
        &mut self,
        _: &mut Parse<'_>,
        _: &Expr,
    ) -> DbResult<ResolvedCollation<'_>> {
        Err(stale())
    }
    fn binary_compare_coll_seq(
        &mut self,
        _: &mut Parse<'_>,
        _: &Expr,
        _: &Expr,
    ) -> DbResult<ResolvedCollation<'_>> {
        Err(stale())
    }
    fn binary_compare(&self, lhs: &[u8], rhs: &[u8]) -> Ordering {
        lhs.cmp(rhs)
    }
    fn is_binary(&self, sequence: Option<ResolvedCollation<'_>>) -> bool {
        sequence.is_none_or(is_binary)
    }
    fn expr_add_collate_token(
        &mut self,
        _: &mut Parse<'_>,
        _: Expr,
        _: Token<'_>,
        _: bool,
    ) -> DbResult<Expr> {
        Err(stale())
    }
    fn expr_add_collate_string(&mut self, _: &mut Parse<'_>, _: Expr, _: &[u8]) -> DbResult<Expr> {
        Err(stale())
    }
    fn expr_skip_collate<'a>(&self, expr: &'a Expr) -> &'a Expr {
        expr
    }
    fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr {
        expr
    }
}

fn is_binary(seq: ResolvedCollation<'_>) -> bool {
    seq.name.eq_ignore_ascii_case(b"BINARY")
}

impl ConnectionRuntime {
    fn expression_collations(&mut self) -> (Collations<'_>, &[Option<Table>]) {
        let context = CollationContext {
            memory: &self.db.memory,
            error: &mut self.db.error,
            suppress_errors: false,
            max_length: self.db.limits[0] as u32,
            active_statements: self.db.active_statements != 0,
            statements: &mut self.db.statements,
        };
        (
            Collations {
                registry: &mut self.db.collations,
                context,
            },
            &self.catalog.tables,
        )
    }

    fn resolve_expression_collation(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        other: Option<&Expr>,
        comparison: bool,
        default: bool,
    ) -> DbResult<Option<ResolvedCollation<'_>>> {
        let encoding = self.db.collations.encoding();
        let name = {
            let (mut collations, tables) = self.expression_collations();
            let table = |id: TableId| {
                tables
                    .get(id.0 as usize)
                    .and_then(Option::as_ref)
                    .ok_or_else(stale)
            };
            let selected = match (comparison, other, default) {
                (true, Some(rhs), _) => ast_affinity::binary_compare_coll_seq(
                    parse,
                    &mut collations,
                    encoding,
                    expr,
                    Some(rhs),
                    table,
                )?,
                (true, None, _) => ast_affinity::expr_compare_coll_seq(
                    parse,
                    &mut collations,
                    encoding,
                    expr,
                    table,
                )?,
                (false, _, true) => Some(ast_affinity::expr_nn_coll_seq(
                    parse,
                    &mut collations,
                    encoding,
                    Some(expr),
                    table,
                )?),
                _ => ast_affinity::expr_coll_seq(
                    parse,
                    &mut collations,
                    encoding,
                    Some(expr),
                    table,
                )?,
            };
            selected.map(|seq| copy_bytes(seq.name)).transpose()?
        };
        let name = name
            .as_deref()
            .or_else(|| default.then_some(b"BINARY".as_slice()));
        name.map(|name| {
            let (registry, mut context) = self.collation_context();
            registry.sqlite3_get_coll_seq(parse, &mut context, encoding, name)
        })
        .transpose()
    }
}

// Collation lookups return borrows into the registry, not the temporary
// collation context. The compiler's expression helpers are used directly by
// its normal lowering paths.
impl CollationHost for ConnectionRuntime {
    fn find_coll_seq(
        &mut self,
        encoding: Encoding,
        name: Option<&[u8]>,
        mode: CollationLookupMode,
    ) -> DbResult<CollationLookup<'_>> {
        self.db
            .collations
            .sqlite3_find_coll_seq(&self.db.memory, encoding, name, mode)
    }

    fn locate_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        name: &[u8],
        state: SchemaLoadState,
    ) -> DbResult<CollationLookup<'_>> {
        let (registry, mut context) = self.collation_context();
        registry.sqlite3_locate_coll_seq(parse, &mut context, name, state)
    }

    fn expr_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<Option<ResolvedCollation<'_>>> {
        self.resolve_expression_collation(parse, expr, None, false, false)
    }
    fn expr_nn_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ResolvedCollation<'_>> {
        self.resolve_expression_collation(parse, expr, None, false, true)?
            .ok_or_else(stale)
    }
    fn expr_coll_seq_match(
        &mut self,
        parse: &mut Parse<'_>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> DbResult<bool> {
        let encoding = self.db.collations.encoding();
        let (mut collations, tables) = self.expression_collations();
        ast_affinity::expr_coll_seq_match(parse, &mut collations, encoding, lhs, rhs, |id| {
            tables
                .get(id.0 as usize)
                .and_then(Option::as_ref)
                .ok_or_else(stale)
        })
    }
    fn expr_compare_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ResolvedCollation<'_>> {
        self.resolve_expression_collation(parse, expr, None, true, true)?
            .ok_or_else(stale)
    }
    fn binary_compare_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> DbResult<ResolvedCollation<'_>> {
        self.resolve_expression_collation(parse, lhs, Some(rhs), true, true)?
            .ok_or_else(stale)
    }
    fn binary_compare(&self, lhs: &[u8], rhs: &[u8]) -> Ordering {
        lhs.cmp(rhs)
    }
    fn is_binary(&self, sequence: Option<ResolvedCollation<'_>>) -> bool {
        sequence.is_none_or(is_binary)
    }
    fn expr_add_collate_token(
        &mut self,
        parse: &mut Parse<'_>,
        child: Expr,
        token: Token<'_>,
        unquote: bool,
    ) -> DbResult<Expr> {
        if token.bytes.is_empty() || parse.errors != 0 {
            return Ok(child);
        }
        let mut name = copy_bytes(token.bytes)?;
        if unquote {
            util::dequote(&mut name)?;
        }
        let mut expr = Expr::new(
            ExprOp::Token(syntax::parse::TK_COLLATE),
            ExprOrigin::Offset(token.offset),
        );
        expr.flags.insert(ExprFlags::COLLATE.union(ExprFlags::SKIP));
        expr.height = child.height.saturating_add(1);
        let limit = self.db.limits[3];
        if limit > 0 && expr.height > limit {
            return Err(DbError::new(
                ResultCode::ERROR,
                format!("Expression tree is too large (maximum depth {limit})"),
            ));
        }
        expr.literal = ExprLiteral::Token(name.into_boxed_slice());
        expr.left = Some(Box::new(child));
        Ok(expr)
    }
    fn expr_add_collate_string(
        &mut self,
        parse: &mut Parse<'_>,
        expr: Expr,
        name: &[u8],
    ) -> DbResult<Expr> {
        self.expr_add_collate_token(
            parse,
            expr,
            Token {
                bytes: crate::legacy::c_string(name),
                offset: 0,
            },
            false,
        )
    }
    fn expr_skip_collate<'a>(&self, mut expr: &'a Expr) -> &'a Expr {
        while expr.op == ExprOp::Token(syntax::parse::TK_COLLATE)
            && expr.flags.contains(ExprFlags::SKIP)
        {
            let Some(left) = expr.left.as_deref() else {
                break;
            };
            expr = left;
        }
        expr
    }
    fn expr_skip_collate_and_likely<'a>(&self, mut expr: &'a Expr) -> &'a Expr {
        loop {
            expr = self.expr_skip_collate(expr);
            if !expr.flags.contains(ExprFlags::UNLIKELY) {
                return expr;
            }
            let ExprArguments::List(args) = &expr.arguments else {
                return expr;
            };
            let Some(first) = args.0.first() else {
                return expr;
            };
            expr = &first.expr;
        }
    }
}
