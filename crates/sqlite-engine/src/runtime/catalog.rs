use super::super::{
    builtins, publish_temp_directory, sqlite3_busy_timeout, sqlite3_db_release_memory,
    sqlite3_limit, sqlite3_temp_in_memory, TEMP_DIRECTORY,
};
use super::{copy_bytes, unsupported, ConnectionRuntime};
use crate::attach::{self, AttachmentHost, AttachmentOptions, AttachmentSlots};
use crate::callback::{close_btree_with_schema, sqlite3_schema_clear, CollationContext, SchemaCleanup};
use crate::legacy::ExecHost;
use crate::main::part_02::{table_column_metadata_with_guard, ColumnMetadataHost, TableColumnMetadata};
use crate::prepare::{self, PrepareHost, SchemaFile, SchemaLoadHost};
use crate::vacuum::{VacuumHost, VacuumSource, VacuumState};
use crate::vtab::{self, VtabHost};
use compiler::alter::RenameDqsGuard;
use compiler::analyze::{sqlite3_analysis_load, AnalysisHost};
use compiler::build::{
    catalog::{
        find_table_in_catalog, rebind_table_expressions, unlink_and_delete_index,
        unlink_and_delete_table, SchemaObjects,
    },
    tables::root_page_moved,
    SchemaLoadRow,
};
use compiler::expr::ast_affinity;
use compiler::fkey::fk_clear_trigger_cache;
use compiler::pragma::descriptors::invalidate_temp_storage;
use compiler::trigger::unlink_and_delete_trigger;
use compiler::whereint::{ComparisonCollation, VtabPlanAttempt};
use compiler::{CatalogSchema, CompileHost, SchemaObject};
use core::global::SQLITE3_CONFIG;
use core::malloc::{AllocationMeasure, ConnectionMemory};
use core::printf::{sqlite3_record_error_offset_of_expr, ErrorOffset};
use core::sqliteint::*;
use core::sqlitelimit::SQLITE_LIMIT_WORKER_THREADS;
use core::util;
use core::vdbemem::{FunctionHost, Mem};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::ffi::{OsStr, OsString};
use std::num::NonZeroU32;
use std::ops::{ControlFlow, Range};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering as AtomicOrdering};
use std::sync::{Arc, OnceLock};
use storage::btmutex::{BtreeGuard, BtreeLocks};
use storage::btree::{mutation, transaction, Btree, TransactionRequest, TransactionState};
use storage::pager::{ClosePolicy, LockingMode};
use vfs::os::{os_access, Access, FileControl};
use vm::vdbeaux::part_02::StatementExpiration;

struct FlaggedBuiltinLike {
    definition: FuncDef,
    id: FunctionId,
}

// A busy LIKE registration can set CASE on the shared built-ins without
// replacing their callbacks. Publish stable variants of the immutable entries.
static BUILTIN_LIKE_WITH_CASE: [OnceLock<FlaggedBuiltinLike>; 2] =
    [OnceLock::new(), OnceLock::new()];

fn builtin_like_case_slot(def: &FuncDef) -> Option<&'static OnceLock<FlaggedBuiltinLike>> {
    if def.flags & SQLITE_FUNC_BUILTIN == 0 || def.name.as_ref() != b"like" {
        return None;
    }
    match def.arity {
        2 => Some(&BUILTIN_LIKE_WITH_CASE[0]),
        3 => Some(&BUILTIN_LIKE_WITH_CASE[1]),
        _ => None,
    }
}

fn effective_function(def: &FuncDef) -> &FuncDef {
    builtin_like_case_slot(def)
        .and_then(OnceLock::get)
        .map_or(def, |flagged| &flagged.definition)
}

#[derive(Default)]
pub(super) struct Catalog {
    // These are the compiler's connection-owned descriptors. The B-tree owns
    // physical metadata and shared-cache admission; the cookie is read live.
    main: Schema,
    temp: Schema,
    // Keep slot order for DbId lookups, and stable IDs for DETACH compaction.
    attached: Vec<(SchemaId, Schema)>,
    tables: Vec<Option<Table>>,
    indexes: Vec<Option<Index>>,
    triggers: Vec<Option<Arc<Trigger>>>,
    foreign_keys: Vec<Option<(TableId, usize)>>,
    child_keys: HashMap<TableId, Range<u32>>,
    row: Option<[Option<Vec<u8>>; 3]>,
    memory: Option<ConnectionMemory>,
    rename_dqs_suspended: Arc<AtomicBool>,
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
    pub(super) fn with_memory(memory: ConnectionMemory) -> Self {
        Self {
            memory: Some(memory),
            ..Self::default()
        }
    }

    /// Estimate live schema objects without clearing the catalog or charging
    /// unused arena slots to objects that have already been dropped.
    pub(super) fn measure_allocations(&self, measure: &mut AllocationMeasure<'_>) {
        fn buffer<T>(items: &Vec<T>) -> i32 {
            (items.capacity() * size_of::<T>()) as i32
        }

        for schema in [&self.main, &self.temp]
            .into_iter()
            .chain(self.attached.iter().map(|(_, schema)| schema))
        {
            schema.tables.measure_allocations(measure);
            schema.indexes.measure_allocations(measure);
            schema.triggers.measure_allocations(measure);
            schema.foreign_keys.measure_allocations(measure);
            for entry in schema.foreign_keys.iter() {
                measure.add_bytes(buffer(&entry.data));
            }
        }
        for table in self.tables.iter().flatten() {
            measure.add_bytes(size_of::<Table>() as i32);
            measure.add_bytes(table.name.len() as i32);
            measure.add_bytes(buffer(&table.columns));
            measure.add_bytes(buffer(&table.indexes));
            measure.add_bytes(buffer(&table.affinities));
            measure.add_bytes(buffer(&table.triggers));
            measure.add_bytes(buffer(&table.checks_or_view_column_names.0));
            for column in &table.columns {
                for bytes in [Some(&column.name), column.declared_type.as_ref(), column.collation.as_ref()]
                    .into_iter()
                    .flatten()
                {
                    measure.add_bytes(bytes.len() as i32);
                }
            }
            match &table.kind {
                TableKind::Ordinary { foreign_keys, defaults, .. } => {
                    measure.add_bytes(buffer(foreign_keys));
                    measure.add_bytes(buffer(&defaults.0));
                    for key in foreign_keys {
                        measure.add_bytes(key.parent_name.len() as i32);
                        measure.add_bytes(buffer(&key.columns));
                    }
                }
                TableKind::Virtual { arguments } => {
                    measure.add_bytes(buffer(arguments));
                    for argument in arguments {
                        measure.add_bytes(argument.len() as i32);
                    }
                }
                TableKind::View { .. } => measure.add_bytes(size_of::<Select>() as i32),
            }
        }
        for index in self.indexes.iter().flatten() {
            measure.add_bytes(size_of::<Index>() as i32);
            measure.add_bytes(index.name.len() as i32);
            measure.add_bytes(buffer(&index.columns));
            measure.add_bytes(buffer(&index.row_estimates));
            measure.add_bytes(buffer(&index.affinities));
            measure.add_bytes(buffer(&index.sort_orders));
            measure.add_bytes(buffer(&index.collations));
            measure.add_bytes(buffer(&index.expressions.0));
        }
        for trigger in self.triggers.iter().flatten() {
            measure.add_bytes(size_of::<Trigger>() as i32);
            measure.add_bytes(trigger.name.len() as i32);
            measure.add_bytes(trigger.table.len() as i32);
            measure.add_bytes(buffer(&trigger.steps));
            for step in &trigger.steps {
                measure.add_bytes(step.span.len() as i32);
                measure.add_bytes(step.target.as_ref().map_or(0, |name| name.len()) as i32);
            }
        }
    }

    pub(super) fn table(&self, id: TableId) -> DbResult<&Table> {
        self.tables.get(id.0 as usize).and_then(Option::as_ref).ok_or_else(stale)
    }

    pub(super) fn with_table_mut<T>(
        &mut self, table: TableId, run: impl FnOnce(&mut Table) -> DbResult<T>,
    ) -> DbResult<T> {
        run(self.table_mut(table)?)
    }

    pub(super) fn install_vtab_declaration(
        &mut self, table: TableId, declaration: Table, primary: Option<Index>,
    ) -> DbResult<()> {
        let index = if let Some(mut index) = primary {
            self.table_mut(table)?.indexes.try_reserve(1)?;
            index.table = table;
            index.schema = self.table_mut(table)?.schema;
            Some(IndexId(append(&mut self.indexes, index)?))
        } else {
            None
        };
        let target = self.table_mut(table)?;
        target.columns = declaration.columns;
        target.affinities = declaration.affinities;
        target.column_hashes = declaration.column_hashes;
        target.non_virtual_columns = declaration.non_virtual_columns;
        target.flags.insert(TableFlags(
            declaration.flags.0 & (TableFlags::WITHOUT_ROWID.0 | TableFlags::NO_VISIBLE_ROWID.0),
        ));
        if let Some(index) = index {
            target.indexes.push(index);
        }
        Ok(())
    }

    pub(super) fn create_eponymous_table(&mut self, name: &[u8], schema: SchemaId) -> DbResult<TableId> {
        let name = copy_bytes(name)?.into_boxed_slice();
        let mut arguments = Vec::new();
        arguments.try_reserve_exact(3)?;
        arguments.push(copy_bytes(&name)?.into_boxed_slice());
        arguments.push(copy_bytes(b"main")?.into_boxed_slice());
        arguments.push(copy_bytes(&name)?.into_boxed_slice());
        append(&mut self.tables, Table {
            name,
            columns: Vec::new(),
            indexes: Vec::new(),
            affinities: Vec::new(),
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Unassigned,
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 0,
            row_estimate: 200,
            row_size_estimate: 0,
            key_conflict: ConflictAction::Default,
            kind: TableKind::Virtual { arguments },
            triggers: Vec::new(),
            schema,
            column_hashes: [0; 16],
        }).map(TableId)
    }

    pub(super) fn erase_eponymous_table(&mut self, table: TableId) {
        if let Some(Some(table)) = self.tables.get_mut(table.0 as usize).map(Option::take) {
            for index in table.indexes {
                self.indexes[index.0 as usize] = None;
            }
        }
    }

    pub(super) fn mark_vtab_shadows(
        &mut self, table: TableId, matches: impl FnMut(&[u8]) -> DbResult<bool>,
    ) -> DbResult<()> {
        let (before, entries) = self.tables.split_at_mut(table.0 as usize);
        let (vtab, after) = entries.split_first_mut().ok_or_else(stale)?;
        compiler::build::tables::mark_all_shadow_tables_of(
            vtab.as_ref().ok_or_else(stale)?,
            before.iter_mut().chain(after).filter_map(Option::as_mut),
            matches,
        )
    }

    pub(super) fn main_schema_cookie(&self) -> i32 {
        self.main.cookie
    }

    fn schema(&self, db: DbId) -> DbResult<&Schema> {
        match db {
            DbId::MAIN => Ok(&self.main),
            DbId::TEMP => Ok(&self.temp),
            _ => self
                .attached
                .get(db.index() - 2)
                .map(|(_, schema)| schema)
                .ok_or_else(stale),
        }
    }

    fn schema_mut(&mut self, db: DbId) -> DbResult<&mut Schema> {
        match db {
            DbId::MAIN => Ok(&mut self.main),
            DbId::TEMP => Ok(&mut self.temp),
            _ => self
                .attached
                .get_mut(db.index() - 2)
                .map(|(_, schema)| schema)
                .ok_or_else(stale),
        }
    }

    fn key_location(&self, db: DbId, id: ForeignKeyId) -> DbResult<(TableId, usize)> {
        let (table, ordinal) = self
            .foreign_keys
            .get(id.0 as usize)
            .copied()
            .flatten()
            .ok_or_else(stale)?;
        if self.schema(db)?.tables.find(&self.table(table)?.name) != Some(&table) {
            return Err(stale());
        }
        Ok((table, ordinal))
    }

    fn with_schema_objects<T>(
        &mut self,
        db: DbId,
        run: impl FnOnce(&mut Schema, &mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let mut schema = std::mem::take(self.schema_mut(db)?);
        let result = run(&mut schema, self);
        *self.schema_mut(db)? = schema;
        result
    }

    fn clear(&mut self, db: DbId) -> DbResult<()> {
        self.with_schema_objects(db, sqlite3_schema_clear)
    }

    pub(super) fn set_attachment_schema_id(&mut self, db: DbId, schema: SchemaId) {
        if db.index() >= 2 {
            self.attached[db.index() - 2].0 = schema;
        }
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

    fn unlink_foreign_keys(&mut self, schema: &mut Schema, table: TableId, keys: &[FKey]) {
        if let Some(ids) = self.child_keys.remove(&table) {
            for (id, key) in ids.zip(keys) {
                if let Some(refs) = schema.foreign_keys.find_mut(&key.parent_name) {
                    refs.retain(|entry| entry.0 != id);
                    if refs.is_empty() {
                        schema.foreign_keys.remove(&key.parent_name);
                    }
                }
                self.foreign_keys[id as usize] = None;
                for action in key.action_triggers.iter().flatten() {
                    self.triggers[action.0 as usize] = None;
                }
            }
        }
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
    pub(super) fn configure_attached_database(&mut self, db: DbId) -> DbResult<()> {
        attach::configure_attached_database(&mut LiveAttachment(self), db)
    }

    pub(super) fn invoke_attachment_function(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        let result = attach::invoke_attachment_scalar(&mut LiveAttachment(self), function, args);
        let mut cleanup = Ok(());
        let mut index = 0;
        while let Some((id, schema)) = self.catalog.attached.get(index) {
            if self
                .db
                .databases
                .iter()
                .any(|db| db.schema == *id && db.btree.is_some())
            {
                index += 1;
                continue;
            }
            for table in schema.tables.iter() {
                self.vtabs.registry.queue_disconnect(*table.data());
            }
            let (_, mut schema) = self.catalog.attached.remove(index);
            cleanup = cleanup.and(sqlite3_schema_clear(&mut schema, &mut self.catalog));
        }
        match (result, cleanup) {
            (Ok(value), cleanup) => cleanup.map(|()| value),
            (Err(error), cleanup) => {
                if let Err(cleanup) = cleanup {
                    super::super::report(&cleanup);
                }
                Err(error)
            }
        }
    }

    pub(super) fn unlink_catalog_table(&mut self, db: DbId, name: &[u8]) -> DbResult<()> {
        let name = copy_bytes(name)?.into_boxed_slice();
        if let Some(id) = self.catalog.schema(db)?.tables.find(&name) {
            self.vtabs.registry.queue_disconnect(*id);
        }
        let flags = &mut self.db.db_flags;
        self.catalog.with_schema_objects(db, |schema, objects| {
            unlink_and_delete_table(schema, objects, name, flags)
        })
    }

    pub(super) fn unlink_catalog_index(&mut self, db: DbId, name: &[u8]) -> DbResult<()> {
        let flags = &mut self.db.db_flags;
        self.catalog.with_schema_objects(db, |schema, objects| {
            unlink_and_delete_index(schema, objects, name, flags)
        })
    }

    pub(super) fn unlink_catalog_trigger(&mut self, db: DbId, name: &[u8]) -> DbResult<()> {
        let flags = &mut self.db.db_flags;
        self.catalog.with_schema_objects(db, |schema, objects| {
            unlink_and_delete_trigger(schema, name, flags, |schema, id| {
                let trigger = objects
                    .triggers
                    .get(id.0 as usize)
                    .and_then(Option::as_deref)
                    .ok_or_else(stale)?;
                if trigger.schema == trigger.table_schema {
                    if let Some(&table) = schema.tables.find(&trigger.table) {
                        objects.table_mut(table)?.triggers.retain(|&entry| entry != id);
                    }
                }
                objects.release_trigger(id)
            })
            .map(drop)
        })
    }

    fn queue_schema_vtabs(&mut self, db: DbId) -> DbResult<()> {
        for entry in self.catalog.schema(db)?.tables.iter() {
            self.vtabs.registry.queue_disconnect(*entry.data());
        }
        Ok(())
    }

    pub(super) fn tree(&self, db: DbId) -> DbResult<&Btree> {
        self.db
            .trees
            .get(db.index())
            .and_then(Option::as_ref)
            .ok_or_else(stale)
    }

    pub(super) fn set_schema_cookie(&mut self, db: DbId, cookie: i32) -> DbResult<()> {
        let flags = &mut self.db.db_flags;
        self.catalog.with_schema_objects(db, |schema, catalog| {
            schema.cookie = cookie;
            flags.insert(DbFlags::SCHEMA_CHANGE);
            for entry in schema.tables.iter() {
                let table = catalog
                    .tables
                    .get_mut(entry.data().0 as usize)
                    .and_then(Option::as_mut)
                    .ok_or_else(stale)?;
                fk_clear_trigger_cache([table], |id| catalog.triggers[id.0 as usize] = None);
            }
            Ok(())
        })
    }

    pub(super) fn set_schema_format(&mut self, db: DbId, format: u8) -> DbResult<()> {
        self.catalog.schema_mut(db)?.file_format = format;
        Ok(())
    }

    pub(super) fn relocate_catalog_root(&mut self, db: DbId, old: u32, new: u32) -> DbResult<()> {
        let schema = self.db.databases.get(db.index()).ok_or_else(stale)?.schema;
        root_page_moved(
            self.catalog
                .tables
                .iter_mut()
                .flatten()
                .filter(|table| table.schema == schema),
            self.catalog
                .indexes
                .iter_mut()
                .flatten()
                .filter(|index| index.schema == schema),
            old,
            new,
        );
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
        active: StatementId,
        db: DbId,
        filter: Option<&[u8]>,
        flags: u16,
        max_page: Option<u32>,
    ) -> DbResult<usize> {
        if filter.is_none() {
            StatementExpiration::expire_using_schema(self.expirable_statements(), db, Some(active));
            self.clear_schema_slot(db)?;
            let result = prepare::sqlite3_init_one(self, db, u32::from(flags));
            self.db.db_flags.insert(DbFlags::SCHEMA_CHANGE);
            if let Some(slot) = self.slot(active) {
                self.db.statements[slot] = StatementExpiration::Current;
            }
            return result.map(|()| 0);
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

    fn check_schema_unlocked(&self) -> DbResult<()> {
        if self.vtabs.schema_lock != 0 {
            return Err(DbError::new(
                ResultCode::LOCKED,
                "virtual table constructor holds the schema",
            ));
        }
        Ok(())
    }

    fn clear_schema_slot(&mut self, db: DbId) -> DbResult<()> {
        self.check_schema_unlocked()?;
        self.queue_schema_vtabs(db)?;
        self.catalog.clear(db)?;
        self.db.db_flags.remove(DbFlags::SCHEMA_KNOWN_OK);
        Ok(())
    }

    fn schema_reset_slot_count(&self) -> usize {
        // ATTACH registers the database slot before its catalog Schema exists.
        self.db.databases.len().min(2 + self.catalog.attached.len())
    }

    pub(super) fn request_schema_reset(
        &mut self,
        database: Option<DbId>,
        excluding: Option<StatementId>,
    ) -> DbResult<()> {
        if let Some(db) = database {
            self.catalog.schema_mut(db)?.flags.insert(SchemaFlags::RESET_WANTED);
            self.catalog.schema_mut(DbId::TEMP)?.flags.insert(SchemaFlags::RESET_WANTED);
        } else {
            for index in 0..self.schema_reset_slot_count() {
                let db = DbId::new(index as u8).ok_or_else(stale)?;
                self.catalog.schema_mut(db)?.flags.insert(SchemaFlags::RESET_WANTED);
            }
        }
        self.db.db_flags.remove(DbFlags::SCHEMA_KNOWN_OK);
        self.drain_schema_resets(excluding)
    }

    pub(super) fn drain_schema_resets(&mut self, excluding: Option<StatementId>) -> DbResult<()> {
        if self.vtabs.schema_lock != 0 {
            return Ok(());
        }
        let mut in_use = DbMask::default();
        for slot in &self.statements {
            if slot.active && Some(slot.id) != excluding {
                in_use.union(slot.databases);
            }
        }
        for index in 0..self.schema_reset_slot_count() {
            let db = DbId::new(index as u8).ok_or_else(stale)?;
            if in_use.test(db) || !self.catalog.schema(db)?.flags.contains(SchemaFlags::RESET_WANTED) {
                continue;
            }
            self.clear_schema_slot(db)?;
            self.catalog.schema_mut(db)?.flags.remove(SchemaFlags::RESET_WANTED);
            StatementExpiration::expire_using_schema(self.expirable_statements(), db, excluding);
        }
        Ok(())
    }
}

impl CompileHost for ConnectionRuntime {
    fn connection(&self) -> ConnectionView<'_> {
        let mut view = self.db.view();
        if self.catalog.rename_dqs_suspended.load(AtomicOrdering::Relaxed) {
            view.flags
                .remove(ConnectionFlags::DQS_DDL.union(ConnectionFlags::DQS_DML));
        }
        view
    }

    fn suspend_rename_dqs(&mut self) -> DbResult<RenameDqsGuard> {
        let suspended = Arc::clone(&self.catalog.rename_dqs_suspended);
        let prior = suspended.swap(true, AtomicOrdering::Relaxed);
        Ok(RenameDqsGuard::new(move || {
            suspended.store(prior, AtomicOrdering::Relaxed)
        }))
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
        self.catalog.table(id)
    }

    fn raise_table_row_estimate(&mut self, db: DbId, id: TableId, minimum: LogEst) -> DbResult<()> {
        let schema = self.schema(db)?.id;
        let table = self.catalog.table_mut(id)?;
        if table.schema != schema {
            return Err(stale());
        }
        table.row_estimate = table.row_estimate.max(minimum);
        Ok(())
    }

    fn cache_view_columns(
        &mut self,
        db: DbId,
        view: TableId,
        columns: Vec<Column>,
        propagated_flags: TableFlags,
    ) -> DbResult<()> {
        let schema = self.schema(db)?;
        let table = self.catalog.table(view)?;
        if table.schema != schema.id || schema.schema.tables.find(&table.name) != Some(&view) {
            return Err(stale());
        }
        if !table.is_view() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "expected a catalog view",
            ));
        }
        let count = u16::try_from(columns.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many view columns"))?;
        let table = self.catalog.table_mut(view)?;
        table.columns = columns;
        table.non_virtual_columns = count;
        table.flags.insert(propagated_flags);
        self.catalog
            .schema_mut(db)?
            .flags
            .insert(SchemaFlags::UNRESET_VIEWS);
        Ok(())
    }

    fn mark_table_for_reanalysis(&mut self, table: TableId) -> DbResult<()> {
        self.catalog
            .table_mut(table)?
            .flags
            .insert(TableFlags::MAYBE_REANALYZE);
        Ok(())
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
            .and_then(Option::as_deref)
            .ok_or_else(stale)
    }

    fn foreign_key_id(&self, db: DbId, child: TableId, ordinal: usize) -> DbResult<ForeignKeyId> {
        let range = self.catalog.child_keys.get(&child).ok_or_else(stale)?;
        let offset = u32::try_from(ordinal).map_err(|_| stale())?;
        let id = ForeignKeyId(
            range
                .start
                .checked_add(offset)
                .filter(|id| *id < range.end)
                .ok_or_else(stale)?,
        );
        self.catalog.key_location(db, id)?;
        Ok(id)
    }

    fn foreign_key(&self, db: DbId, id: ForeignKeyId) -> DbResult<&FKey> {
        let (child, ordinal) = self.catalog.key_location(db, id)?;
        match &self.catalog.table(child)?.kind {
            TableKind::Ordinary { foreign_keys, .. } => {
                foreign_keys.get(ordinal).ok_or_else(stale)
            }
            _ => Err(stale()),
        }
    }

    fn foreign_key_action_trigger(&self, db: DbId, id: TriggerId) -> DbResult<Arc<Trigger>> {
        let schema = self.schema(db)?.id;
        self.catalog
            .triggers
            .get(id.0 as usize)
            .and_then(Option::as_ref)
            .filter(|trigger| trigger.schema == schema)
            .cloned()
            .ok_or_else(stale)
    }

    fn cache_foreign_key_action(
        &mut self,
        db: DbId,
        id: ForeignKeyId,
        event: TriggerOp,
        trigger: Trigger,
    ) -> DbResult<()> {
        let slot = match event {
            TriggerOp::Delete => 0,
            TriggerOp::Update => 1,
            _ => return Err(stale()),
        };
        let (child, ordinal) = self.catalog.key_location(db, id)?;
        let catalog = &mut self.catalog;
        let Some(Some(Table {
            kind: TableKind::Ordinary { foreign_keys, .. },
            ..
        })) = catalog.tables.get_mut(child.0 as usize)
        else {
            return Err(stale());
        };
        let action = &mut foreign_keys.get_mut(ordinal).ok_or_else(stale)?.action_triggers[slot];
        if action.is_none() {
            *action = Some(TriggerId(append(&mut catalog.triggers, Arc::new(trigger))?));
        }
        Ok(())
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
                self.catalog.table_mut(table)?.indexes.insert(0, id);
                Ok(())
            }
            SchemaObject::Trigger(trigger) => {
                let name = copy_bytes(&trigger.name)?.into_boxed_slice();
                let schema = self.catalog.schema(db)?;
                if schema.triggers.find(&name).is_some() {
                    return Err(DbError::new(ResultCode::CORRUPT, "duplicate schema object"));
                }
                let target = if trigger.schema == trigger.table_schema {
                    let table = *schema.tables.find(&trigger.table).ok_or_else(stale)?;
                    self.catalog.table_mut(table)?.triggers.try_reserve(1)?;
                    Some(table)
                } else {
                    None
                };
                let id = TriggerId(append(&mut self.catalog.triggers, Arc::new(trigger))?);
                if let Err((error, _)) =
                    self.catalog.schema_mut(db)?.triggers.insert(name, Some(id))
                {
                    self.catalog.triggers.pop();
                    return Err(error);
                }
                if let Some(table) = target {
                    self.catalog.table_mut(table)?.triggers.insert(0, id);
                }
                Ok(())
            }
        }
    }

    fn install_schema_table_with_indexes(
        &mut self,
        db: DbId,
        draft: TableId,
        mut table: Table,
        mut indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        let id = TableId(u32::try_from(self.catalog.tables.len()).map_err(|_| stale())?);
        rebind_table_expressions(&mut table, draft, id);
        let mut parents: Vec<(Box<[u8]>, Vec<ForeignKeyId>)> = Vec::new();
        let first_key = u32::try_from(self.catalog.foreign_keys.len()).map_err(|_| stale())?;
        let mut end_key = first_key;
        if let TableKind::Ordinary { foreign_keys, .. } = &mut table.kind {
            if !foreign_keys.is_empty() {
                self.catalog.foreign_keys.try_reserve(foreign_keys.len())?;
                self.catalog.child_keys.try_reserve(1)?;
                for key in foreign_keys.iter_mut() {
                    key.child = id;
                    let refs = match parents
                        .iter()
                        .position(|(name, _)| name.eq_ignore_ascii_case(&key.parent_name))
                    {
                        Some(index) => &mut parents[index].1,
                        None => {
                            parents.try_reserve(1)?;
                            let next = parents.len();
                            parents
                                .push((copy_bytes(&key.parent_name)?.into_boxed_slice(), Vec::new()));
                            &mut parents[next].1
                        }
                    };
                    refs.try_reserve(1)?;
                    refs.push(ForeignKeyId(end_key));
                    end_key = end_key.checked_add(1).ok_or_else(stale)?;
                }
            }
        }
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
        let mut linked = Vec::new();
        linked.try_reserve_exact(parents.len())?;
        let is_sequence = table_name.as_ref() == b"sqlite_sequence";
        let mut linked_indexes = 0;
        let result = (|| {
            for (name, mut refs) in parents {
                if let Some(previous) = schema.foreign_keys.find(&name) {
                    refs.try_reserve(previous.len())?;
                    refs.extend_from_slice(previous);
                }
                let previous = schema
                    .foreign_keys
                    .insert(copy_bytes(&name)?.into_boxed_slice(), Some(refs))
                    .map_err(|(error, _)| error)?;
                linked.push((name, previous));
            }
            for (name, index) in &names {
                schema
                    .indexes
                    .insert(copy_bytes(name)?.into_boxed_slice(), Some(*index))
                    .map_err(|(error, _)| error)?;
                linked_indexes += 1;
            }
            schema
                .tables
                .insert(table_name, Some(id))
                .map_err(|(error, _)| error)?;
            Ok(())
        })();
        if let Err(error) = result {
            for (name, _) in names.into_iter().take(linked_indexes) {
                schema.indexes.remove(&name);
            }
            for (name, previous) in linked {
                if let Some(previous) = previous {
                    *schema
                        .foreign_keys
                        .find_mut(&name)
                        .expect("published parent bucket") = previous;
                } else {
                    schema.foreign_keys.remove(&name);
                }
            }
            return Err(error);
        }
        if is_sequence {
            schema.sequence_table = Some(id);
        }
        if end_key != first_key {
            self.catalog.child_keys.insert(id, first_key..end_key);
            self.catalog.foreign_keys.extend(
                (first_key..end_key)
                    .enumerate()
                    .map(|(ordinal, _)| Some((id, ordinal))),
            );
        }
        self.catalog.indexes.extend(indexes.into_iter().map(Some));
        self.catalog.tables.push(Some(table));
        Ok(id)
    }

    fn install_schema_virtual_table(&mut self, db: DbId, table: Table, shadows: &[TableId]) -> DbResult<()> {
        for id in shadows {
            let shadow = self.table(*id)?;
            if shadow.schema != table.schema || !shadow.is_ordinary() {
                return Err(stale());
            }
        }
        self.install_schema_table_with_indexes(db, TableId(0), table, Vec::new())?;
        for id in shadows {
            self.catalog.table_mut(*id)?.flags.insert(TableFlags::SHADOW);
        }
        Ok(())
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
        match self
            .db
            .functions
            .find_function(builtins(), name, arity, encoding, prefer)
        {
            FunctionResolution::Callable(def) => {
                FunctionResolution::Callable(effective_function(def))
            }
            other => other,
        }
    }

    fn attachment_function(&self, attach: bool) -> DbResult<Arc<FuncDef>> {
        Ok(attach::attachment_function(attach))
    }

    fn function_id(&self, function: &FuncDef) -> DbResult<FunctionId> {
        match builtin_like_case_slot(function).and_then(OnceLock::get) {
            Some(flagged) if std::ptr::eq(function, &flagged.definition) => Ok(flagged.id),
            _ => self.db.functions.function_id(builtins(), function),
        }
    }

    fn collations(&mut self) -> &mut dyn CollationHost {
        self
    }

    fn binary_collation_is_builtin(&self, resolved_encoding: Option<Encoding>) -> DbResult<bool> {
        Ok(self.db.collations.binary_collation_is_builtin(resolved_encoding))
    }

    fn comparison_collation(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ComparisonCollation<'_>> {
        let (collation, is_builtin_binary) = self
            .resolve_expression_collation_with_identity(parse, expr, None, true, true)?
            .ok_or_else(stale)?;
        Ok(ComparisonCollation {
            name: collation.name,
            encoding: collation.encoding,
            is_builtin_binary,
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

    fn connect_vtab(&mut self, _: &mut Parse<'_>, table: TableId) -> DbResult<VirtualTableId> {
        vtab::sqlite3_vtab_call_connect(self, table)
    }
    fn locate_eponymous_table(&mut self, name: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
        if self.vtabs.registry.module_callbacks(name).is_some()
            || super::virtual_tables::pragma::register(self, name)?.is_some()
        {
            return vtab::sqlite3_vtab_eponymous_table_init(self, name)
                .map(|table| table.map(|table| (DbId::MAIN, table)));
        }
        Ok(None)
    }
    fn best_index(
        &mut self,
        id: VirtualTableId,
        request: compiler::VtabPlanRequest<'_>,
    ) -> DbResult<compiler::VtabPlan> {
        let table = self.vtab_instance(id)?;
        self.with_vtab_callback(|runtime| table.best_index(runtime, &request))
    }

    fn best_index_scoped(
        &mut self, id: VirtualTableId, attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<compiler::VtabPlan> {
        let table = self.vtab_instance(id)?;
        if self.vtabs.registry.instance(id).ok_or_else(stale)?.uses_all_schemas {
            attempt.require_all_schemas();
        }
        self.vtab_schema_lock(true);
        let result = self.with_vtab_callback(|runtime| table.best_index_scoped(runtime, attempt));
        self.vtab_schema_lock(false);
        result
    }

    fn vtab_risk(&self, id: VirtualTableId) -> DbResult<VtabRisk> {
        self.vtabs.registry.instance(id).map(|instance| instance.risk).ok_or_else(stale)
    }

    fn vtab_has_update(&self, id: VirtualTableId) -> DbResult<bool> {
        Ok(self.vtabs.registry.methods(id)?.update)
    }

    fn vtab_has_rename(&self, id: VirtualTableId) -> DbResult<bool> {
        Ok(self.vtab_instance(id)?.supports_rename())
    }

    fn vtab_has_integrity(&self, id: VirtualTableId) -> DbResult<bool> {
        Ok(self.vtabs.registry.methods(id)?.version >= 4 && self.vtab_instance(id)?.supports_integrity())
    }

    fn vtab_shadow_name(&mut self, _: DbId, table: TableId, suffix: &[u8]) -> DbResult<bool> {
        let definition = self.vtab_definition(table)?;
        Ok(self.module_shadow_name(&definition.module, suffix))
    }

    fn vtab_module_shadow_name(&mut self, name: &[u8], suffix: &[u8]) -> DbResult<bool> {
        Ok(self.module_shadow_name(name, suffix))
    }

    fn read_only_shadow_tables(&self) -> DbResult<bool> {
        Ok(self.vtab_defensive()
            && self.vtabs.callback_depth == 0
            && self.execution_depth == 0
            && !self.vtabs.registry.in_sync())
    }

    fn shadow_table_name(&mut self, db: DbId, name: &[u8]) -> DbResult<bool> {
        let Some(split) = name.iter().rposition(|&b| b == b'_') else {
            return Ok(false);
        };
        match self.find_vtab_table(db, &name[..split])? {
            Some(id) if self.table(id)?.is_virtual() => self.vtab_shadow_name(db, id, &name[split + 1..]),
            _ => Ok(false),
        }
    }

    fn vtab_function_constraint(&mut self, name: &[u8], arity: i16, expr: &Expr) -> DbResult<i32> {
        let Some(id) = self.vtab_column_table(expr)?.and_then(|table| vtab::sqlite3_get_vtable(self, table)) else {
            return Ok(0);
        };
        let table = self.vtab_instance(id)?;
        self.with_vtab_callback(|runtime| table.function_constraint(runtime, name, arity))
    }

    fn vtab_overload_function(&mut self, original: &FuncDef, arity: i16, expr: &Expr) -> DbResult<Option<FuncDef>> {
        vtab::sqlite3_vtab_overload_function(self, original, arity, expr)
    }

    fn read_schema(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
        prepare::sqlite3_read_schema(self, parse)
    }

    fn reset_all_schemas(&mut self) -> DbResult<()> {
        PrepareHost::reset_schema(self, None)
    }

    fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
        self.db.open_temp_database()
    }

    fn database_filename(&self, db: DbId) -> DbResult<Option<Box<[u8]>>> {
        let filenames = self.tree(db)?.pager_filenames()?;
        let path = filenames.database().map_or(b"".as_slice(), |name| &name.path);
        Ok(Some(copy_bytes(path)?.into_boxed_slice()))
    }

    fn database_page_size(&self, db: DbId) -> DbResult<u32> {
        self.tree(db).map(transaction::page_size)
    }

    fn database_secure_delete(&mut self, db: DbId, mode: Option<u8>) -> DbResult<u8> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::secure_delete(tree, &guard, mode)
    }

    fn set_database_page_size(&mut self, db: DbId, requested: i32) -> DbResult<()> {
        self.db.next_page_size = requested;
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::set_page_size(tree, &guard, self.db.next_page_size as u32, Some(0), false)
    }

    fn set_database_cache_size(&mut self, db: DbId, pages_or_kib: i32) -> DbResult<()> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::set_cache_size(tree, &guard, pages_or_kib)?;
        self.catalog.schema_mut(db)?.cache_size = pages_or_kib;
        Ok(())
    }

    fn database_spill_size(&mut self, db: DbId, pages_or_kib: Option<i32>) -> DbResult<usize> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::set_spill_size(tree, &guard, pages_or_kib.unwrap_or(0))
    }

    fn database_locking_mode(
        &mut self,
        db: DbId,
        mode: Option<LockingMode>,
    ) -> DbResult<LockingMode> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::locking_mode(tree, &guard, mode)
    }

    fn default_locking_mode(&mut self, mode: Option<LockingMode>) -> DbResult<LockingMode> {
        if let Some(mode) = mode {
            self.db.default_locking_mode = mode;
        }
        Ok(self.db.default_locking_mode)
    }

    fn database_journal_size_limit(&mut self, db: DbId, limit: Option<i64>) -> DbResult<i64> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::journal_size_limit(tree, &guard, limit)
    }

    fn set_mmap_limit(&mut self, db: Option<DbId>, bytes: i64) -> DbResult<()> {
        let bytes = if bytes < 0 {
            SQLITE3_CONFIG
                .read()
                .expect("SQLite configuration lock")
                .mmap_size
        } else {
            bytes
        };
        if db.is_none() {
            self.db.mmap_limit = bytes;
        }
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        for (index, tree) in self.db.trees.iter().enumerate().rev() {
            if let Some(tree) = tree
                .as_ref()
                .filter(|_| db.is_none_or(|db| db.index() == index))
            {
                transaction::set_mmap_limit(tree, &guard, bytes)?;
            }
        }
        Ok(())
    }

    fn database_mmap_limit(&mut self, db: DbId) -> DbResult<i64> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        let mut bytes = -1;
        tree.file_control(&guard, FileControl::MmapSize(&mut bytes))?;
        Ok(bytes)
    }

    fn lock_proxy_file(&mut self, db: DbId) -> DbResult<(ResultCode, Option<Box<[u8]>>)> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        let mut path = None;
        let status = tree
            .file_control(&guard, FileControl::GetLockProxyFile(&mut path))
            .map_or_else(|error| error.code, |()| ResultCode::OK);
        let path = path
            .map(|path| copy_bytes(path.as_os_str().as_bytes()).map(Vec::into_boxed_slice))
            .transpose()?;
        Ok((status, path))
    }

    fn set_lock_proxy_file(&mut self, db: DbId, path: Option<&[u8]>) -> DbResult<ResultCode> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        let path = path.map(|path| Path::new(OsStr::from_bytes(path)));
        Ok(tree
            .file_control(&guard, FileControl::SetLockProxyFile(path))
            .map_or_else(|error| error.code, |()| ResultCode::OK))
    }

    fn busy_timeout(&mut self, milliseconds: Option<i32>) -> DbResult<i32> {
        if let Some(milliseconds) = milliseconds {
            sqlite3_busy_timeout(&mut self.db, milliseconds);
        }
        Ok(self.db.busy_timeout)
    }

    fn wal_autocheckpoint(&mut self, frames: Option<i32>) -> DbResult<i32> {
        if let Some(frames) = frames {
            crate::main::part_01::sqlite3_wal_autocheckpoint(&mut self.db, frames);
        }
        Ok(self.db.wal_auto_checkpoint.unwrap_or(0))
    }

    fn set_worker_thread_limit(&mut self, limit: i32) -> DbResult<()> {
        sqlite3_limit(&mut self.db, SQLITE_LIMIT_WORKER_THREADS as i32, limit);
        Ok(())
    }

    fn release_connection_memory(&mut self) -> DbResult<()> {
        sqlite3_db_release_memory(&self.db)
    }

    fn database_auto_vacuum(&self, db: DbId) -> DbResult<u8> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::auto_vacuum(tree, &guard)
    }

    fn set_database_auto_vacuum(&mut self, db: DbId, mode: u8) -> DbResult<()> {
        self.db.next_auto_vacuum = Some(mode);
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        transaction::set_auto_vacuum(tree, &guard, mode)
    }

    fn analysis_limit(&mut self, limit: Option<u32>) -> DbResult<u32> {
        if let Some(limit) = limit {
            self.db.analysis_limit = limit;
        }
        Ok(self.db.analysis_limit)
    }

    fn in_internal_sql_exec(&self) -> bool {
        self.internal_sql_exec
    }

    fn pragma_file_control(
        &mut self, db: DbId, name: &[u8], argument: Option<&[u8]>,
    ) -> DbResult<ControlFlow<Option<Box<[u8]>>>> {
        self.db.busy.reset();
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        let tree = self
            .db
            .trees
            .get(db.index())
            .and_then(Option::as_ref)
            .ok_or_else(|| unsupported("database has no open B-tree"))?;
        const SQLITE_FCNTL_PRAGMA: i32 = 14;
        let mut request = super::PragmaFileControl {
            name: copy_bytes(name)?.into_boxed_slice(),
            argument: argument.map(copy_bytes).transpose()?.map(Vec::into_boxed_slice),
            result: None,
        };
        match tree.file_control_with_busy(
            &guard,
            vfs::os::FileControl::Custom {
                opcode: SQLITE_FCNTL_PRAGMA,
                argument: &mut request,
            },
            &mut self.db.busy,
        ) {
            Ok(()) => Ok(ControlFlow::Break(request.result)),
            Err(error) if error.code == ResultCode::NOTFOUND => Ok(ControlFlow::Continue(())),
            Err(error) => Err(error),
        }
    }

    fn temp_store(&self) -> u8 {
        self.db.temp_store
    }

    fn temp_store_directory(&self) -> DbResult<Option<Box<[u8]>>> {
        TEMP_DIRECTORY
            .read()
            .expect("temp directory lock")
            .as_ref()
            .map(|path| copy_bytes(path.as_os_str().as_bytes()).map(Vec::into_boxed_slice))
            .transpose()
    }

    fn set_temp_store_directory(&mut self, path: Option<&[u8]>) -> DbResult<()> {
        let mut directory = TEMP_DIRECTORY.write().expect("temp directory lock");
        let path = path
            .map(|bytes| {
                let path = Path::new(OsStr::from_bytes(bytes));
                let vfs = self
                    .db
                    .vfs
                    .as_deref()
                    .ok_or_else(|| unsupported("connection has no VFS"))?;
                if !matches!(os_access(vfs, path, Access::ReadWrite), Ok(true)) {
                    return Err(DbError::new(ResultCode::ERROR, "not a writable directory"));
                }
                Ok(OsString::from_vec(copy_bytes(bytes)?).into())
            })
            .transpose()?;
        let result = if sqlite3_temp_in_memory(self.db.temp_store) {
            Ok(())
        } else {
            invalidate_temp_storage(self)
        };
        publish_temp_directory(&mut directory, path);
        result
    }

    fn temp_transaction(&self) -> DbResult<TransactionState> {
        Ok(mutation::transaction_state(Some(self.tree(DbId::TEMP)?)))
    }

    fn temp_in_backup(&self) -> DbResult<bool> {
        Ok(mutation::is_in_backup(self.tree(DbId::TEMP)?))
    }

    fn close_temp_database(&mut self) -> DbResult<()> {
        self.check_schema_unlocked()?;
        let index = DbId::TEMP.index();
        let tree = self.db.trees[index].take().ok_or_else(stale)?;
        self.db.databases[index].btree = None;
        StatementExpiration::expire_all(&mut self.db.statements, false);
        close_btree_with_schema(
            &mut self.db.locks,
            tree,
            ClosePolicy::NoCheckpoint,
            &self.db.interrupt,
            &mut self.catalog,
        )
    }

    fn set_temp_store(&mut self, store: u8) -> DbResult<()> {
        self.db.temp_store = store;
        Ok(())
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

    fn set_database_synchronous(&mut self, db: DbId, safety_level: u8) -> DbResult<()> {
        let slot = self.db.databases.get_mut(db.index()).ok_or_else(stale)?;
        slot.safety_level = safety_level;
        slot.explicit_synchronous = true;
        Ok(())
    }

    fn set_pager_flags(&mut self, db: DbId, flags: u8) -> DbResult<()> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        transaction::set_pager_flags(self.tree(db)?, &guard, flags)
    }

    fn reset_deferred_foreign_key_counts(&mut self) -> DbResult<()> {
        self.db.deferred_constraints = 0;
        self.db.deferred_immediate_constraints = 0;
        Ok(())
    }

    fn register_like_functions(&mut self, case_sensitive: bool) -> DbResult<()> {
        use functions::func::sqlite3_register_like_functions;

        let registrations = self.db.function_registrations();
        let builtins = builtins();
        let registry = registrations.functions;
        if !registrations.active {
            return sqlite3_register_like_functions(
                registry,
                builtins,
                case_sensitive,
                false,
                registrations.prefer_builtin,
                || StatementExpiration::expire_all(registrations.statements.iter_mut(), false),
            );
        }

        let flags = SQLITE_FUNC_LIKE | if case_sensitive { SQLITE_FUNC_CASE } else { 0 };
        let mut replacements = None;
        for arity in [2, 3] {
            let existing = registry
                .find_function(
                    builtins, b"like", arity, Encoding::Utf8, registrations.prefer_builtin,
                )
                .callable()
                .filter(|def| def.arity == arity && def.encoding == Encoding::Utf8);
            if let Some(existing) = existing {
                // This replacement would return BUSY, but the selected entry's
                // flags still change without touching the callback or expiring statements.
                if let Some(slot) = builtin_like_case_slot(existing) {
                    if case_sensitive && slot.get().is_none() {
                        let id = registry.function_id(builtins, existing)?;
                        slot.get_or_init(|| FlaggedBuiltinLike {
                            definition: FuncDef {
                                name: existing.name.clone(),
                                arity: existing.arity,
                                encoding: existing.encoding,
                                flags: (existing.flags | flags) & !SQLITE_FUNC_UNSAFE,
                                implementation: existing.implementation.clone(),
                                destructor: existing.destructor.clone(),
                            },
                            id,
                        });
                    }
                } else {
                    let entry = registry.find_or_create_exact(b"like", arity, Encoding::Utf8)?;
                    entry.flags = (entry.flags | flags) & !SQLITE_FUNC_UNSAFE;
                }
                continue;
            }

            // Generate callbacks only if an arity can be installed despite the active VM.
            let replacements = match &mut replacements {
                Some(replacements) => replacements,
                slot => {
                    let mut definitions = FunctionRegistry::default();
                    sqlite3_register_like_functions(
                        &mut definitions, builtins, case_sensitive, false, false, || {},
                    )?;
                    slot.insert(definitions)
                }
            };
            let replacement = replacements
                .application_functions()
                .find(|def| def.arity == arity)
                .expect("installed LIKE overload");
            let entry = registry.find_or_create_exact(b"like", arity, Encoding::Utf8)?;
            entry.flags = replacement.flags;
            entry.implementation = replacement.implementation.clone();
            entry.destructor = None;
        }
        Ok(())
    }

    fn visit_pragma_collations(&self, visit: &mut dyn FnMut(&[u8]) -> DbResult<()>) -> DbResult<()> {
        self.db.collations.family_names().try_for_each(visit)
    }

    fn visit_pragma_functions(
        &self,
        visit: &mut dyn FnMut(&FuncDef, bool) -> DbResult<()>,
    ) -> DbResult<()> {
        for definition in builtins().definitions() {
            visit(effective_function(definition), true)?;
        }
        for definition in self.db.functions.functions_in_hash_order() {
            visit(definition, false)?;
        }
        Ok(())
    }

    fn visit_pragma_modules(&self, visit: &mut dyn FnMut(&[u8]) -> DbResult<()>) -> DbResult<()> {
        self.vtabs.registry.module_names().try_for_each(visit)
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
        for (slot, tree) in self.db.databases.iter().zip(&self.db.trees) {
            let Some(tree) = tree else { continue };
            if let Err(error) = mutation::schema_locked(tree, &guard) {
                if error.code == ResultCode(ResultCode::LOCKED.0 | (1 << 8)) {
                    let mut message = copy_bytes(b"database schema is locked: ")?;
                    message.try_reserve_exact(slot.schema_name.len())?;
                    message.extend_from_slice(&slot.schema_name);
                    return Err(DbError::from_bytes(error.code, message));
                }
                return Err(error);
            }
        }
        Ok(())
    }

    fn drain_vtab_disconnects(&mut self) -> DbResult<()> {
        self.drain_runtime_vtab_disconnects()
    }

    fn reset_schema(&mut self, db: Option<DbId>) -> DbResult<()> {
        self.request_schema_reset(db, None)
    }

    fn process_pending_schema_resets(&mut self) -> DbResult<()> {
        self.drain_schema_resets(None)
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
        let recorded = match self.db.error.byte_offset {
            ErrorOffset::Located(n) => Some(n),
            _ => None,
        };
        self.publish_result(error, offset.or(recorded))
    }
}

impl ConnectionRuntime {
    pub fn table_column_metadata(
        &mut self,
        database: Option<&[u8]>,
        table: &[u8],
        column: Option<&[u8]>,
        output: &mut TableColumnMetadata,
    ) -> ResultCode {
        self.admit(|runtime| {
            let admission = runtime.db.locks.admission_handle();
            let guard = runtime
                .check_exec_connection()
                .and_then(|()| admission.enter_all());
            table_column_metadata_with_guard(guard, runtime, database, table, column, output)
        })
    }
}

impl ColumnMetadataHost for ConnectionRuntime {
    fn init_schemas(&mut self, _: &BtreeGuard<'_>) -> DbResult<()> {
        prepare::sqlite3_init(self)
    }

    fn find_table(
        &self,
        _: &BtreeGuard<'_>,
        table: &[u8],
        database: Option<&[u8]>,
    ) -> DbResult<Option<&Table>> {
        find_table_in_catalog(self, table, database)?
            .map(|id| self.catalog.table(id))
            .transpose()
    }

    fn metadata_error_state(&mut self) -> (&mut core::malloc::DbMemory, &mut util::ConnectionError) {
        (&mut self.db.memory, &mut self.db.error)
    }

    fn last_system_error(&self) -> i32 {
        self.db.vfs.as_deref().map_or(0, vfs::os::os_get_last_error)
    }
}

impl VacuumHost for ConnectionRuntime {
    fn autocommit(&self) -> bool {
        self.db.auto_commit
    }

    fn active_statements(&self) -> u32 {
        self.db.active_statements
    }

    fn vacuum_state(&self) -> VacuumState {
        let db = &self.db;
        VacuumState {
            flags: db.flags,
            db_flags: db.db_flags,
            open_flags: db.open_flags,
            changes: db.changes.get(),
            total_changes: db.total_changes,
            trace_mask: db.trace_mask,
        }
    }

    fn set_vacuum_state(&mut self, state: VacuumState) {
        let db = &mut self.db;
        db.flags = state.flags;
        db.db_flags = state.db_flags;
        db.open_flags = state.open_flags;
        db.changes.set(state.changes);
        db.total_changes = state.total_changes;
        db.trace_mask = state.trace_mask;
    }

    fn set_autocommit(&mut self, enabled: bool) {
        self.db.auto_commit = enabled;
    }

    fn vacuum_source(&self, db: DbId) -> DbResult<VacuumSource> {
        let tree = self.tree(db)?;
        let guard = tree.enter(&self.db.locks)?;
        let slot = &self.db.databases[db.index()];
        Ok(VacuumSource {
            schema_name: copy_bytes(&slot.schema_name)?.into_boxed_slice(),
            memory: mutation::pager_diagnostics(tree, &guard)?.is_memdb,
            cache_size: self.catalog.schema(db)?.cache_size,
            safety_level: slot.safety_level,
        })
    }

    fn vacuum_randomness(&mut self) -> DbResult<u64> {
        let mut bytes = [0; 8];
        self.db.random_bytes(&mut bytes)?;
        Ok(u64::from_ne_bytes(bytes))
    }

    fn vacuum_attachment(&self, schema: &[u8]) -> DbResult<DbId> {
        let index = self.db.databases.len().checked_sub(1).ok_or_else(stale)?;
        let db = u8::try_from(index)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(stale)?;
        if index < 2 || self.db.databases[index].schema_name.as_ref() != schema {
            return Err(stale());
        }
        self.tree(db)?;
        Ok(db)
    }

    fn close_vacuum(&mut self, db: DbId) -> DbResult<()> {
        let index = db.index();
        if index < 2 || index + 1 != self.db.databases.len() {
            return Err(stale());
        }
        self.tree(db)?;
        let catalog = self.clear_schema_slot(db);
        self.catalog.attached.pop();
        self.db.databases.pop();
        let tree = self.db.trees.pop().flatten().ok_or_else(stale)?;
        let policy = if self.db.flags.contains(ConnectionFlags::NO_CHECKPOINT_ON_CLOSE) {
            ClosePolicy::NoCheckpoint
        } else {
            ClosePolicy::Checkpoint
        };
        let close = close_btree_with_schema(
            &mut self.db.locks,
            tree,
            policy,
            &self.db.interrupt,
            &mut self.catalog,
        );
        catalog.and(close)
    }

    fn force_create_schema(&mut self, db: Option<DbId>) {
        self.db.schema_load.db = db;
    }

    fn reset_vacuum_schemas(&mut self) -> DbResult<()> {
        self.reset_schema(None)
    }

    fn next_page_size(&self) -> u32 {
        self.db.next_page_size as u32
    }

    fn clear_next_page_size(&mut self) {
        self.db.next_page_size = 0;
    }

    fn next_auto_vacuum(&self) -> Option<u8> {
        self.db.next_auto_vacuum
    }

    fn begin_vacuum_transaction(&mut self, db: DbId, request: TransactionRequest) -> DbResult<()> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        let tree = self
            .db
            .trees
            .get_mut(db.index())
            .and_then(Option::as_mut)
            .ok_or_else(stale)?;
        transaction::begin_transaction(
            tree,
            &guard,
            request,
            None,
            transaction::BeginOptions {
                busy: Some(&mut self.db.busy),
                writable_schema: true,
                ..Default::default()
            },
        )
    }

    fn commit_vacuum_transaction(&mut self, db: DbId) -> DbResult<()> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        let tree = self
            .db
            .trees
            .get_mut(db.index())
            .and_then(Option::as_mut)
            .ok_or_else(stale)?;
        transaction::commit(
            tree,
            &guard,
            transaction::CommitOptions {
                busy: Some(&mut self.db.busy),
                ..Default::default()
            },
        )
    }

    fn with_vacuum_tree<T>(
        &mut self,
        db: DbId,
        run: impl FnOnce(&mut Btree, &BtreeGuard<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        run(self.db.tree_mut(db).ok_or_else(stale)?, &guard)
    }

    fn with_vacuum_trees<T>(
        &mut self,
        main: DbId,
        temporary: DbId,
        run: impl FnOnce(&mut Btree, &mut Btree, &BtreeGuard<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        let admission = self.db.locks.admission_handle();
        let guard = admission.enter_all()?;
        let [main, temporary] = self
            .db
            .trees
            .get_disjoint_mut([main.index(), temporary.index()])
            .map_err(|_| stale())?;
        run(
            main.as_mut().ok_or_else(stale)?,
            temporary.as_mut().ok_or_else(stale)?,
            &guard,
        )
    }
}

struct LiveAttachment<'a>(&'a mut ConnectionRuntime);

impl AttachmentHost for LiveAttachment<'_> {
    type Catalog = Catalog;

    fn attachment_view(&self) -> ConnectionView<'_> {
        self.0.db.view()
    }

    fn attachment_options(&self) -> AttachmentOptions<'_> {
        let db = &self.0.db;
        AttachmentOptions {
            vfs_name: db.vfs.as_ref().expect("open connection VFS").name(),
            open_flags: db.open_flags,
            locking_mode: db.default_locking_mode,
            close_policy: if db.flags.contains(ConnectionFlags::NO_CHECKPOINT_ON_CLOSE) {
                ClosePolicy::NoCheckpoint
            } else {
                ClosePolicy::Checkpoint
            },
            temp_in_memory: sqlite3_temp_in_memory(db.temp_store),
            mmap_limit: db.mmap_limit,
        }
    }

    fn attachment_slots(&mut self) -> AttachmentSlots<'_> {
        let db = &mut self.0.db;
        AttachmentSlots {
            databases: &mut db.databases,
            trees: &mut db.trees,
            next_schema_id: &mut db.next_schema_id,
            locks: &mut db.locks,
        }
    }

    fn attachment_close_parts(&mut self) -> (&mut BtreeLocks, &mut Catalog) {
        (&mut self.0.db.locks, &mut self.0.catalog)
    }

    fn attachment_memory(&self) -> &core::malloc::DbMemory {
        self.0.db.memory()
    }

    fn attachment_interrupt(&self) -> Arc<InterruptFlag> {
        Arc::clone(&self.0.db.interrupt)
    }

    fn visit_temp_triggers(&mut self, mut visit: impl FnMut(&mut Trigger)) -> DbResult<()> {
        let catalog = &mut self.0.catalog;
        for entry in catalog.temp.triggers.iter() {
            catalog
                .triggers
                .get_mut(entry.data().0 as usize)
                .and_then(Option::as_mut)
                .and_then(Arc::get_mut)
                .ok_or_else(stale)?;
        }
        for entry in catalog.temp.triggers.iter() {
            let trigger = catalog.triggers[entry.data().0 as usize]
                .as_mut()
                .and_then(Arc::get_mut)
                .expect("validated TEMP trigger");
            visit(trigger);
        }
        Ok(())
    }

    fn invalidate_attachment_schema_cache(&mut self) {
        let db = &mut self.0.db;
        db.schema_load.db = Some(DbId::MAIN);
        db.db_flags.remove(DbFlags::SCHEMA_KNOWN_OK);
    }

    fn load_attachment_schemas(&mut self) -> DbResult<()> {
        let runtime = &mut *self.0;
        let db = runtime
            .db
            .databases
            .get(runtime.catalog.attached.len() + 2)
            .ok_or_else(stale)?;
        runtime.catalog.attached.try_reserve(1)?;
        runtime
            .catalog
            .attached
            .push((db.schema, Schema::default()));
        let admission = runtime.db.locks.admission_handle();
        let _guard = admission.enter_all()?;
        prepare::sqlite3_init(runtime)
    }

    fn reset_attachment_schemas(&mut self) -> DbResult<()> {
        StatementExpiration::expire_all(&mut self.0.db.statements, false);
        self.0.reset_schema(None)
    }

    fn clear_eponymous_tables(&mut self) -> DbResult<()> {
        vtab::sqlite3_vtab_eponymous_table_clear_all(self.0)
    }

    fn expire_attachment_statements_advisory(&mut self) {
        StatementExpiration::expire_all(&mut self.0.db.statements, true);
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
        sqlite3_analysis_load(self, db)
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

impl AnalysisHost for ConnectionRuntime {
    fn analysis_schema(&self, db: DbId) -> DbResult<(&[u8], &Schema)> {
        let info = self.db.databases.get(db.index()).ok_or_else(stale)?;
        Ok((&info.schema_name, self.catalog.schema(db)?))
    }

    fn analysis_table(&mut self, id: TableId) -> DbResult<&mut Table> {
        self.catalog.table_mut(id)
    }

    fn analysis_index(&mut self, id: IndexId) -> DbResult<&mut Index> {
        self.catalog
            .indexes
            .get_mut(id.0 as usize)
            .and_then(Option::as_mut)
            .ok_or_else(stale)
    }

    fn analysis_printf_settings(&self) -> (&ConnectionMemory, u32) {
        (
            self.catalog.memory.as_ref().expect("open catalog memory"),
            self.db.limits[0] as u32,
        )
    }

    fn analysis_sql(&mut self) -> &mut dyn SqlHost {
        self
    }

    fn analysis_oom_fault(&mut self) {
        self.db.memory.memory().oom_fault();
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

    fn progress_check(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
        let Some(interval) = self.progress_interval() else {
            return util::progress_check(parse, &self.db.interrupt, None);
        };
        let interrupt = Arc::clone(&self.db.interrupt);
        util::progress_check(
            parse,
            &interrupt,
            Some((interval.get(), &mut || self.invoke_progress())),
        )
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
        sqlite3_record_error_offset_of_expr(&mut self.db.error.byte_offset, expr);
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
        self.resolve_expression_collation_with_identity(parse, expr, other, comparison, default)
            .map(|sequence| sequence.map(|(sequence, _)| sequence))
    }

    fn resolve_expression_collation_with_identity(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        other: Option<&Expr>,
        comparison: bool,
        default: bool,
    ) -> DbResult<Option<(ResolvedCollation<'_>, bool)>> {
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
            registry.get_coll_seq_with_identity(parse, &mut context, encoding, name)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cascade_rebinds_to_a_recreated_parents_primary_key() {
        let mut runtime = ConnectionRuntime::open(Some(b":memory:")).connection.unwrap();
        runtime.exec(
            Some(b"PRAGMA foreign_keys=ON;
                   CREATE TABLE p(old_id INTEGER PRIMARY KEY);
                   CREATE TABLE c(pid REFERENCES p ON DELETE CASCADE);
                   INSERT INTO p VALUES(1),(2);
                   INSERT INTO c VALUES(1),(2);
                   DELETE FROM p WHERE old_id=1;"),
            None,
        ).unwrap();
        let db = DbId::MAIN;
        let child = *runtime.schema(db).unwrap().schema.tables.find(b"c").unwrap();
        let key = runtime.foreign_key_id(db, child, 0).unwrap();
        let action = runtime.foreign_key(db, key).unwrap().action_triggers[0].unwrap();

        runtime.exec(
            Some(b"DROP TABLE p; CREATE TABLE p(new_id INTEGER PRIMARY KEY);
                   INSERT INTO p VALUES(3),(4);
                   INSERT INTO c VALUES(3),(4);
                   DELETE FROM p WHERE new_id=3;"),
            None,
        ).unwrap();
        let mut rows = Vec::new();
        runtime.exec(
            Some(b"SELECT pid FROM c ORDER BY pid"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        ).unwrap();
        assert_eq!(rows, [b"4"]);
        assert!(runtime.foreign_key_action_trigger(db, action).is_err());
        assert_eq!(runtime.close(), ResultCode::OK);
    }
}
