use std::{
    cell::RefCell,
    collections::HashMap,
    mem,
    num::{NonZeroU16, NonZeroU32},
    rc::Rc,
    sync::{Arc, LazyLock},
};

use core::malloc::ConnectionMemory;
use core::printf::{sqlite3_log, PrintfContext};
use core::sqliteint::{
    Affinity, AuthorizerDecision, AuthorizerRequest, AutoincInfo, CollationHost, Column,
    ConflictAction, ConnectionFlags, ConnectionView, CteUse, CteUseId, CursorId, DbError, DbFlags,
    DbId, DbMask, DbResult, DiagnosticHost, Encoding, Expr, ExprDetail, ExprFlags, ExprId,
    ExprList, ExprOp, ExprOrigin, FKey, ForeignKeyId, FuncDef, FunctionId, FunctionImplementation,
    FunctionResolution, Index, IndexId, IndexSample, KeyInfo, LogEst, Parse, ParseMode, ParseTail,
    Pc, PrepareFlags, Register, RenameTarget, ResultCode, SchemaId, SchemaInitInfo, SchemaLoadState,
    SchemaRoot, SqlHost, SubProgramId, Table, TableFlags, TableId, TableKind, TableLock, Token,
    Trigger, TriggerId, TriggerOp, TriggerPrg, UpsertId, VirtualTableId, VtabRisk, With, SQLITE_MAX_DB,
};
use core::sqlitelimit::SQLITE_MAX_EXPR_DEPTH;
use core::vdbemem::{value_from_expr, Mem, ValueSettings};
use syntax::parse::part_01::{ParseError, ReductionDiagnostic};
use syntax::parse::TK_SELECT_COLUMN;
use syntax::tokenize::{ParseOptions, StatementStatus};
use vm::vdbeaux::part_01::{PreparedCode, VdbeBuilder};
use vm::{Label, Opcode, SubProgram};

use crate::alter::{AddColumnDraft, RenameDqsGuard};
use crate::build::{tables::TableDraft, SchemaLoadRow};
use crate::dispatch::{run_reductions, CompileActions};
use crate::expr::analysis_subqueries::{SubqueryOutput, Subroutine};
use crate::whereint::{ComparisonCollation, PlanningTable, VtabPlanAttempt};
use crate::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};

mod planning;
pub(crate) mod select_row;
use select_row::Snapshot;

const LENGTH_LIMIT: usize = 0;
const EXPR_DEPTH_LIMIT: usize = 3;
const TRIGGER_DEPTH_LIMIT: usize = 10;
const TRANSIENT_TABLE_BIT: u32 = 1 << 31;
static DECLARATION_SCHEMA_LOAD: LazyLock<SchemaInitInfo> = LazyLock::new(SchemaInitInfo::default);

enum Draft<'a> {
    Pending(&'a mut Parse<'static>),
    Code(VdbeBuilder<'a, 'static>),
    Failed(DbError),
}

struct TriggerDrafts {
    first: usize,
    // Reserve slots before lowering so recursive calls can refer to unfinished programs.
    programs: Vec<Option<SubProgram>>,
    // The root's register allocator and trackers while detached drafts are active.
    root_registers: u32,
    root_autoincrement: Vec<AutoincInfo>,
}

struct TriggerFrame<'a> {
    trigger: TriggerId,
    parent: Option<&'a Self>,
    depth: i32,
}

/// State shared across reductions, including those of generated SQL.
pub(crate) struct CompileState<'a> {
    host: &'a mut dyn CompileHost,
    authorizer_suspended: bool,
    authorizer_failed: bool,
    draft: Option<Draft<'a>>,
    catalog: CatalogVersions,
    expressions: Vec<Expr>,
    aggregate_definitions: HashMap<ExprId, Arc<FuncDef>>,
    transient_tables: Vec<Option<Table>>,
    cte_uses: Vec<CteUse>,
    subquery_nesting_depth: u32,
    select_materializations: Vec<select_row::Materialization>,
    subquery_routines: HashMap<i32, (Subroutine, SubqueryOutput)>,
    opcode_limit: usize,
    trigger_drafts: Option<&'a mut TriggerDrafts>,
    trigger_frame: Option<&'a TriggerFrame<'a>>,
    trigger_table: Option<TableId>,
    // Rename resolution binds the target columns without assigning VM registers.
    upsert_targets: Vec<(TableId, Option<Register>)>,
    // Deduplicate module callbacks across parse tails and trigger drafts.
    registered_vtab_writes: Vec<TableId>,
    count_changes: bool,
}

impl<'a> CompileState<'a> {
    pub(crate) fn new(
        host: &'a mut dyn CompileHost,
        parse: &'a mut Parse<'static>,
        opcode_limit: usize,
    ) -> Self {
        Self {
            host,
            authorizer_suspended: false,
            authorizer_failed: false,
            draft: Some(Draft::Pending(parse)),
            catalog: CatalogVersions::default(),
            expressions: Vec::new(),
            aggregate_definitions: HashMap::new(),
            transient_tables: Vec::new(),
            cte_uses: Vec::new(),
            subquery_nesting_depth: 0,
            select_materializations: Vec::new(),
            subquery_routines: HashMap::new(),
            opcode_limit,
            trigger_drafts: None,
            trigger_frame: None,
            trigger_table: None,
            upsert_targets: Vec::new(),
            registered_vtab_writes: Vec::new(),
            count_changes: false,
        }
    }

    fn parse_mut<'b>(draft: &'b mut Option<Draft<'a>>) -> DbResult<&'b mut Parse<'static>> {
        match draft.as_mut().expect("draft slot filled outside promotion") {
            Draft::Pending(parse) => Ok(parse),
            Draft::Code(vdbe) => Ok(vdbe.parser()),
            Draft::Failed(error) => Err(error.clone()),
        }
    }

    fn vdbe(
        &mut self,
        nested: bool,
    ) -> DbResult<(&mut VdbeBuilder<'a, 'static>, &mut dyn CompileHost)> {
        let vdbe = Self::promote_draft(&mut self.draft, self.opcode_limit, nested)?;
        Ok((vdbe, self.host))
    }

    fn promote_draft<'b>(
        draft: &'b mut Option<Draft<'a>>,
        opcode_limit: usize,
        nested: bool,
    ) -> DbResult<&'b mut VdbeBuilder<'a, 'static>> {
        if matches!(draft, Some(Draft::Pending(_))) {
            let Some(Draft::Pending(parse)) = draft.take() else {
                unreachable!("only a pending draft can be promoted");
            };
            // A trigger subprogram has its own draft but is not a top-level parse.
            if !nested && parse.trigger_op.is_none() {
                parse.ok_const_factor = true;
            }
            *draft = Some(match VdbeBuilder::new(parse, opcode_limit) {
                Ok(vdbe) => Draft::Code(vdbe),
                Err(error) => Draft::Failed(error),
            });
        }
        match draft.as_mut().expect("draft slot filled after promotion") {
            Draft::Code(vdbe) => Ok(vdbe),
            Draft::Failed(error) => Err(error.clone()),
            Draft::Pending(_) => unreachable!("pending draft was promoted"),
        }
    }

    pub(crate) fn check_error(&mut self) -> DbResult<()> {
        let parse = Self::parse_mut(&mut self.draft)?;
        if let Some(error) = &parse.error {
            return Err(error.clone());
        }
        if parse.errors != 0 {
            return Err(DbError::new(ResultCode::ERROR, "SQL compilation failed"));
        }
        Ok(())
    }

    fn latch_error(&mut self, error: &DbError) {
        // A failed draft already has a latched allocation error.
        if let Ok(parse) = Self::parse_mut(&mut self.draft) {
            if parse.error.is_none() {
                parse.errors = parse.errors.saturating_add(1);
                parse.error = Some(error.clone());
            }
        }
    }

    /// Package after the outer leaf has emitted its epilogue and schema checks.
    pub(crate) fn finish(
        mut self,
        sql: &[u8],
        tail: ParseTail<'_>,
        schema_loading: bool,
        keep_statement_journal: bool,
        trigger_query_plan: bool,
    ) -> DbResult<Option<PreparedCode>> {
        self.check_error()?;
        let parse = Self::parse_mut(&mut self.draft)?;
        let mut used = parse.cookie_mask;
        used.union(parse.write_mask);
        for lock in &parse.table_locks {
            used.set(lock.db);
        }
        let flags = PrepareFlags(u32::from(parse.prep_flags));
        let draft = match self.draft.take().expect("draft not yet packaged") {
            Draft::Code(mut vdbe) => {
                let metadata = &vdbe.code().metadata;
                used.union(metadata.databases);
                used.union(metadata.lock_mask);
                for child in &metadata.subprograms {
                    used.union(child.program.metadata().databases);
                    used.union(child.program.metadata().lock_mask);
                }
                Some(vdbe)
            }
            Draft::Pending(_) if schema_loading => None,
            Draft::Pending(_) => {
                return Err(DbError::new(
                    ResultCode::INTERNAL,
                    "statement reduction did not emit a VM program",
                ));
            }
            Draft::Failed(error) => return Err(error),
        };
        self.catalog.validate_used(used, |db| {
            self.host.schema(db).map(|view| SchemaVersion::from(&view))
        })?;
        let Some(mut vdbe) = draft else {
            return Ok(None);
        };
        if vdbe.code().next_pc() == Pc(1) {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "statement reduction did not emit a VM body",
            ));
        }
        vdbe.parser().tail.explain = tail.explain;
        vdbe.parser().tail.variables = tail.variables;
        vdbe.parser().tail.variable_names = tail.variable_names;
        if schema_loading {
            // These flags governed parsing, but sqlite3VdbeSetSql is skipped
            // during schema load, so they are not retained by the statement.
            vdbe.parser().prep_flags = 0;
        } else {
            vdbe.set_sql(sql, flags)?;
        }
        let mut code = vdbe.prepare_code(keep_statement_journal, trigger_query_plan)?;
        if self.count_changes {
            code.metadata.count_changes();
        }
        Ok(Some(code))
    }
}

/// A stored CREATE statement captured for ALTER, not installed in the catalog.
pub enum RenameObject {
    Table {
        /// Look up the descriptor in the scoped compiler's transient arena.
        id: TableId,
        indexes: Vec<Index>,
        duplicate_indexes: Vec<Index>,
        rowid_alias_terms: Option<ExprList>,
    },
    Index(Index),
    Trigger(Trigger),
}

struct RenameCapture {
    schema: SchemaInitInfo,
    table: Option<RenameObject>,
    foreign_keys: Vec<ForeignKeyId>,
    on_table: Option<RenameTarget>,
    columns: HashMap<ExprId, RenameColumn>,
}

struct RenameColumn {
    qualifier: Option<RenameTarget>,
    join: Option<CursorId>,
}

pub(crate) enum TableReduction<'sql> {
    Create(Box<TableDraft<'sql>>),
    AddColumn(Box<AddColumnDraft<'sql>>, Token<'sql>),
}

impl<'sql> TableReduction<'sql> {
    pub(crate) fn draft_mut(&mut self) -> &mut TableDraft<'sql> {
        match self {
            Self::Create(draft) => draft,
            Self::AddColumn(add, _) => &mut add.draft,
        }
    }
}

/// Scoped capability passed to semantic reductions. A generated-SQL parser gets
/// its own tail and diagnostic, but shares database observations, counters and bytecode.
pub struct CompileContext<'scope, 'sql, 'draft> {
    state: &'scope mut CompileState<'draft>,
    tail: ParseTail<'sql>,
    inherited_explain: Option<u8>,
    pub(crate) options: ParseOptions<'scope>,
    pub(crate) diagnostic: Option<ReductionDiagnostic<'sql>>,
    pub(crate) table_reduction: Option<TableReduction<'sql>>,
    pub(crate) rename_cte_scopes: Vec<With>,
    depth: u8,
    rename_capture: Option<&'scope mut RenameCapture>,
}

impl<'scope, 'sql, 'draft> CompileContext<'scope, 'sql, 'draft> {
    pub(crate) fn new(
        state: &'scope mut CompileState<'draft>,
        options: ParseOptions<'scope>,
        tail: ParseTail<'sql>,
        depth: u8,
    ) -> Self {
        Self {
            state,
            tail,
            inherited_explain: None,
            options,
            diagnostic: None,
            table_reduction: None,
            rename_cte_scopes: Vec::new(),
            depth,
            rename_capture: None,
        }
    }

    pub(crate) fn into_tail(self) -> ParseTail<'sql> {
        let explain = self.explain_mode();
        ParseTail { explain, ..self.tail }
    }

    pub(crate) fn override_explain(&mut self, mode: u8) {
        self.tail.explain = mode;
        self.inherited_explain = Some(mode);
    }

    pub(crate) fn sql_explain(&mut self, mode: u8) {
        if self.tail.reprepare.is_none() && self.inherited_explain.is_none() {
            self.tail.explain = mode;
        }
    }

    pub fn tail(&mut self) -> &mut ParseTail<'sql> {
        &mut self.tail
    }

    /// Effective top-level EXPLAIN mode: 0 for normal SQL, 1 for bytecode,
    /// and 2 for the query plan, regardless of the nested parser's local mode.
    pub fn explain_mode(&self) -> u8 {
        self.inherited_explain.unwrap_or(self.tail.explain)
    }

    /// Current parent for new EXPLAIN instructions in this draft and scope.
    pub fn explain_parent(&self) -> Option<Pc> {
        self.tail.explain_pc
    }

    pub fn is_nested(&self) -> bool {
        self.depth != 0
    }

    pub fn active_trigger_id(&self) -> Option<TriggerId> {
        self.state.trigger_frame.map(|frame| frame.trigger)
    }

    pub(crate) fn trigger_table(&self) -> Option<TableId> {
        self.state.trigger_table
    }

    pub(crate) fn with_trigger_table<T>(
        &mut self,
        table: TableId,
        lower: impl FnOnce(&mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let previous = self.state.trigger_table.replace(table);
        let result = lower(self);
        self.state.trigger_table = previous;
        result
    }

    pub(crate) fn with_upsert_target<T>(
        &mut self,
        table: TableId,
        registers: Option<Register>,
        lower: impl FnOnce(&mut Self, UpsertId) -> DbResult<T>,
    ) -> DbResult<T> {
        let id = UpsertId(
            u32::try_from(self.state.upsert_targets.len())
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many nested UPSERT scopes"))?,
        );
        self.state.upsert_targets.try_reserve(1)?;
        self.state.upsert_targets.push((table, registers));
        let result = lower(self, id);
        self.state.upsert_targets.pop();
        result
    }

    pub(crate) fn upsert_target(&self, id: UpsertId) -> DbResult<(TableId, Option<Register>)> {
        self.state
            .upsert_targets
            .get(id.0 as usize)
            .copied()
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "missing UPSERT target binding"))
    }

    /// Publish this statement's change count on VM finalization, not counts
    /// from trigger bodies or internal SQL.
    pub fn mark_count_changes(&mut self) {
        if !self.is_nested() && self.active_trigger_id().is_none() {
            self.state.count_changes = true;
        }
    }

    pub fn report_reduction_diagnostic(&mut self, diagnostic: ReductionDiagnostic<'sql>) {
        self.diagnostic = Some(diagnostic);
    }

    pub(crate) fn connection_memory(&self) -> Option<&ConnectionMemory> {
        self.state.host.connection_memory()
    }

    pub fn connection(&self) -> ConnectionView<'_> {
        let mut view = self.state.host.connection();
        if self.is_nested() {
            view.db_flags.insert(DbFlags::PREFER_BUILTIN);
        }
        if let Some(rename) = &self.rename_capture {
            view.schema_load = &rename.schema;
        } else if self.tail.mode.in_declare_vtab() {
            // A declaration is not the CREATE statement of a stored schema row.
            view.schema_load = &DECLARATION_SCHEMA_LOAD;
        }
        view
    }

    pub fn catalog_schema(&mut self, db: DbId) -> DbResult<CatalogSchema<'_>> {
        let view = self.state.host.schema(db)?;
        self.state.catalog.observe(db, SchemaVersion::from(&view))?;
        Ok(view)
    }

    pub fn catalog_table(&mut self, db: DbId, id: TableId) -> DbResult<&Table> {
        let owner = self.catalog_schema(db)?.id;
        let table = self.state.host.table(id)?;
        require_same_schema(owner, table.schema)?;
        Ok(table)
    }

    pub(crate) fn table_database(&self, id: TableId) -> DbResult<DbId> {
        if Self::is_transient_table_id(id) {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "statement-local table has no catalog database",
            ));
        }
        let owner = self.state.host.table(id)?.schema;
        crate::build::catalog::database_for_schema(self.connection().databases, owner)
    }

    /// Read the descriptor of an already bound expression. Catalog binding observes
    /// the owning schema before this helper is needed.
    pub(crate) fn table_for_affinity(&self, id: TableId) -> DbResult<&Table> {
        if Self::is_transient_table_id(id) {
            self.transient_table(id)
        } else {
            self.state.host.table(id)
        }
    }

    /// Cache derived columns only while the observed schemas are still current.
    pub fn cache_view_columns(
        &mut self,
        db: DbId,
        view: TableId,
        columns: Vec<Column>,
        propagated_flags: TableFlags,
    ) -> DbResult<()> {
        if Self::is_transient_table_id(view) || !self.catalog_table(db, view)?.is_view() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "view column cache requires a live catalog view",
            ));
        }
        self.validate_planning_catalog()?;
        self.state
            .host
            .cache_view_columns(db, view, columns, propagated_flags)?;
        self.validate_planning_catalog()
    }

    /// Update the live estimate without invalidating the catalog observations.
    pub fn raise_table_row_estimate(
        &mut self,
        db: DbId,
        table: TableId,
        minimum: LogEst,
    ) -> DbResult<()> {
        self.catalog_table(db, table)?;
        self.validate_planning_catalog()?;
        self.state
            .host
            .raise_table_row_estimate(db, table, minimum)?;
        self.validate_planning_catalog()
    }

    pub fn catalog_index(&mut self, db: DbId, id: IndexId) -> DbResult<&Index> {
        let owner = self.catalog_schema(db)?.id;
        let index = self.state.host.index(id)?;
        require_same_schema(owner, index.schema)?;
        Ok(index)
    }

    /// Resolve a live index's key without retaining a catalog borrow across callbacks.
    pub fn catalog_index_key_info(&mut self, db: DbId, index: IndexId) -> DbResult<Arc<KeyInfo>> {
        self.state.check_error()?;
        self.catalog_index(db, index)?;
        self.validate_planning_catalog()?;
        let key = self.edit_parse(|parse, host| host.index_key_info(parse, db, index))?;
        self.validate_planning_catalog()?;
        Ok(key)
    }

    pub fn catalog_trigger(&mut self, db: DbId, id: TriggerId) -> DbResult<&Trigger> {
        let owner = self.catalog_schema(db)?.id;
        let trigger = self.state.host.trigger(id)?;
        require_same_schema(owner, trigger.schema)?;
        Ok(trigger)
    }

    pub fn catalog_foreign_key_id(
        &mut self,
        db: DbId,
        child: TableId,
        ordinal: usize,
    ) -> DbResult<ForeignKeyId> {
        self.catalog_table(db, child)?;
        let id = self.state.host.foreign_key_id(db, child, ordinal)?;
        require_schema(self.catalog_foreign_key(db, id)?.child == child)?;
        Ok(id)
    }

    pub fn catalog_foreign_key(&mut self, db: DbId, id: ForeignKeyId) -> DbResult<&FKey> {
        let owner = self.catalog_schema(db)?.id;
        let key = self.state.host.foreign_key(db, id)?;
        require_same_schema(owner, self.state.host.table(key.child)?.schema)?;
        Ok(key)
    }

    /// Borrow the definition from an owned handle, not from the schema,
    /// when lowering the synthetic trigger in a recursive compiler call.
    pub fn foreign_key_action(
        &mut self,
        db: DbId,
        key: ForeignKeyId,
        event: TriggerOp,
    ) -> DbResult<Option<(TriggerId, Arc<Trigger>)>> {
        let slot = foreign_key_action_slot(event)?;
        let owner = self.catalog_schema(db)?.id;
        let Some(id) = self.catalog_foreign_key(db, key)?.action_triggers[slot] else {
            return Ok(None);
        };
        let trigger = self.state.host.foreign_key_action_trigger(db, id)?;
        validate_foreign_key_action(owner, event, &trigger)?;
        Ok(Some((id, trigger)))
    }

    /// Cache an action only after successfully building its definition. A cache
    /// hit keeps the original identity for recursive trigger-program lookup.
    pub fn cache_foreign_key_action(
        &mut self,
        db: DbId,
        key: ForeignKeyId,
        event: TriggerOp,
        trigger: Trigger,
    ) -> DbResult<(TriggerId, Arc<Trigger>)> {
        if let Some(action) = self.foreign_key_action(db, key, event)? {
            return Ok(action);
        }
        let owner = self.catalog_schema(db)?.id;
        validate_foreign_key_action(owner, event, &trigger)?;
        self.state
            .host
            .cache_foreign_key_action(db, key, event, trigger)?;
        self.foreign_key_action(db, key, event)?.ok_or_else(|| {
            DbError::new(
                ResultCode::INTERNAL,
                "foreign-key action cache was not updated",
            )
        })
    }

    pub fn catalog_index_samples(&mut self, db: DbId, id: IndexId) -> DbResult<&[IndexSample]> {
        self.catalog_index(db, id)?;
        self.state.host.index_samples(id)
    }

    /// Copy the planning fields without retaining a catalog borrow. Revalidate
    /// the observations before using the copy after a reentrant operation.
    pub(crate) fn catalog_table_owned(&mut self, db: DbId, id: TableId) -> DbResult<PlanningTable> {
        planning::table_snapshot(self.catalog_table(db, id)?)
    }

    pub(crate) fn transient_table_owned(&self, id: TableId) -> DbResult<PlanningTable> {
        planning::table_snapshot(self.transient_table(id)?)
    }

    pub fn catalog_index_owned(&mut self, db: DbId, id: IndexId) -> DbResult<Index> {
        self.catalog_index(db, id)?.snapshot()
    }

    pub fn catalog_index_samples_owned(
        &mut self,
        db: DbId,
        id: IndexId,
    ) -> DbResult<Vec<IndexSample>> {
        planning::sample_snapshots(self.catalog_index_samples(db, id)?)
    }

    /// Check all observed schemas before reusing owned planning data after callbacks.
    pub fn validate_planning_catalog(&self) -> DbResult<()> {
        self.state.catalog.validate(|db| {
            self.state
                .host
                .schema(db)
                .map(|view| SchemaVersion::from(&view))
        })
    }

    pub fn log_planner_search_limit(&self) -> DbResult<()> {
        sqlite3_log(
            ResultCode::WARNING,
            b"abbreviated query algorithm search",
            &[],
            &mut PrintfContext::default(),
        )
    }

    pub fn mark_table_for_reanalysis(&mut self, db: DbId, table: TableId) -> DbResult<()> {
        self.catalog_table(db, table)?;
        self.state.host.mark_table_for_reanalysis(table)?;
        self.catalog_schema(db)?;
        Ok(())
    }

    /// Record schema verification in the shared parse for the VM epilogue.
    pub fn code_verify_schema(&mut self, db: DbId) -> DbResult<()> {
        self.catalog_schema(db)?;
        if db == DbId::TEMP && !self.with_parse(|parse| Ok(parse.cookie_mask.test(db)))? {
            self.open_temp_database()?;
            self.catalog_schema(db)?;
        }
        self.with_parse(|parse| {
            parse.cookie_mask.set(db);
            Ok(())
        })
    }

    pub fn begin_write_operation(&mut self, db: DbId, multi_write: bool) -> DbResult<()> {
        self.code_verify_schema(db)?;
        self.with_parse(|parse| {
            parse.write_mask.set(db);
            parse.multi_write |= multi_write;
            Ok(())
        })
    }

    /// A vtab that may access any schema must verify all attached databases.
    /// For an existing write statement, extend that statement's write intent.
    pub fn vtab_uses_all_schemas(&mut self) -> DbResult<()> {
        let count = self.connection().databases.len();
        if count > SQLITE_MAX_DB {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "too many database slots",
            ));
        }
        let mut verified = DbMask::default();
        for index in 0..count {
            let db = DbId::new(index as u8).expect("validated attached database count");
            self.code_verify_schema(db)?;
            verified.set(db);
        }
        self.with_parse(|parse| {
            if !parse.write_mask.is_empty() {
                parse.write_mask.union(verified);
            }
            Ok(())
        })
    }

    /// Borrow the current stored schema row during DDL validation.
    pub fn schema_load_row(&self) -> DbResult<SchemaLoadRow<'_>> {
        if self.connection().schema_load.busy == SchemaLoadState::Idle {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "schema row requested outside schema load",
            ));
        }
        self.state.host.schema_load_row()
    }

    pub fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()> {
        require_same_schema(self.schema_install_owner(db)?, object.schema())?;
        self.state.host.install_schema_object(db, object)
    }

    /// Publish the table extracted by `take_transient_table` when decoding
    /// stored DDL. The host owns the catalog IDs and the entire update.
    pub fn install_schema_table_with_indexes(
        &mut self,
        db: DbId,
        draft_id: TableId,
        table: Table,
        indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        self.state.check_error()?;
        self.publish_schema_table_with_indexes(db, draft_id, table, indexes)
    }

    /// Publish a descriptor whose invalid schema expressions have been
    /// replaced, without consuming the binding error needed by the loader.
    pub(crate) fn install_sanitized_schema_table(
        &mut self,
        db: DbId,
        draft_id: TableId,
        table: Table,
        indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        match self.state.check_error() {
            Err(error) if error.code == ResultCode::ERROR => {
                self.publish_schema_table_with_indexes(db, draft_id, table, indexes)?;
                Err(error)
            }
            Err(error) => Err(error),
            Ok(()) => Err(DbError::new(ResultCode::INTERNAL, "missing schema binding error")),
        }
    }

    fn publish_schema_table_with_indexes(
        &mut self,
        db: DbId,
        draft_id: TableId,
        table: Table,
        indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        let owner = self.schema_install_owner(db)?;
        require_same_schema(owner, table.schema)?;
        if !matches!(
            self.state
                .transient_tables
                .get(transient_table_index(draft_id)?),
            Some(None)
        ) {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "schema table draft has not been taken",
            ));
        }
        for index in &indexes {
            require_same_schema(owner, index.schema)?;
        }
        if indexes.iter().any(|index| index.table != draft_id)
            || matches!(&table.kind, TableKind::Ordinary { foreign_keys, .. }
                if foreign_keys.iter().any(|key| key.child != draft_id))
        {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "schema table dependencies refer to another table",
            ));
        }
        let is_sequence = table.name.as_ref() == b"sqlite_sequence";
        let id = self
            .state
            .host
            .install_schema_table_with_indexes(db, draft_id, table, indexes)?;
        if Self::is_transient_table_id(id) {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "compile host returned a transient schema table ID",
            ));
        }
        if is_sequence && self.catalog_schema(db)?.schema.sequence_table != Some(id) {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "compile host did not register the installed sqlite_sequence table",
            ));
        }
        Ok(id)
    }

    pub(crate) fn install_schema_virtual_table(
        &mut self,
        db: DbId,
        table: Table,
        shadows: &[TableId],
    ) -> DbResult<()> {
        self.state.check_error()?;
        require_same_schema(self.schema_install_owner(db)?, table.schema)?;
        self.state
            .host
            .install_schema_virtual_table(db, table, shadows)
    }

    fn schema_install_owner(&mut self, db: DbId) -> DbResult<SchemaId> {
        let init = self.connection().schema_load;
        if self.is_nested() || init.busy == SchemaLoadState::Idle || init.db != Some(db) {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "schema object installation outside its schema load",
            ));
        }
        Ok(self.catalog_schema(db)?.id)
    }

    pub fn mark_orphaned_temp_trigger(&mut self) -> DbResult<()> {
        let init = self.connection().schema_load;
        if self.is_nested()
            || self.state.trigger_frame.is_some()
            || init.busy == SchemaLoadState::Idle
            || init.db != Some(DbId::TEMP)
        {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "orphaned TEMP trigger mark outside TEMP schema load",
            ));
        }
        self.state.host.mark_orphaned_temp_trigger()
    }

    pub fn read_only_shadow_tables(&self) -> DbResult<bool> {
        self.state.host.read_only_shadow_tables()
    }

    /// Resolve shadow names against the destination schema and recheck catalog
    /// observations after the module callback.
    pub fn shadow_table_name(&mut self, db: DbId, name: &[u8]) -> DbResult<bool> {
        self.catalog_schema(db)?;
        self.validate_planning_catalog()?;
        let is_shadow = self.state.host.shadow_table_name(db, name)?;
        self.validate_planning_catalog()?;
        Ok(is_shadow)
    }

    /// Look up an eponymous table after the caller's ordinary catalog lookup misses.
    pub fn locate_eponymous_table(&mut self, name: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
        // Eponymous descriptors belong to MAIN, even when the caller has not observed it.
        self.catalog_schema(DbId::MAIN)?;
        self.validate_planning_catalog()?;
        let found = self.state.host.locate_eponymous_table(name)?;
        self.validate_planning_catalog()?;
        if let Some((db, table)) = found {
            self.catalog_table(db, table)?;
        }
        Ok(found)
    }

    /// Connect before resolving virtual-table columns. Use the returned ID
    /// for planning and virtual-table P4 operands, including writes that do not plan a scan.
    pub fn connect_vtab(&mut self, db: DbId, table: TableId) -> DbResult<VirtualTableId> {
        if !self.catalog_table(db, table)?.is_virtual() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "virtual table connection requested for a non-virtual table",
            ));
        }
        let instance = self.edit_parse(|parse, host| host.connect_vtab(parse, table))?;
        self.catalog_schema(db)?;
        Ok(instance)
    }

    /// Read the effective risk of the instance returned by `connect_vtab` for this database.
    pub fn vtab_risk(&mut self, db: DbId, instance: VirtualTableId) -> DbResult<VtabRisk> {
        self.catalog_schema(db)?;
        let risk = self.state.host.vtab_risk(instance)?;
        self.catalog_schema(db)?;
        Ok(risk)
    }

    pub fn vtab_has_update(&mut self, db: DbId, instance: VirtualTableId) -> DbResult<bool> {
        self.catalog_schema(db)?;
        self.state.host.vtab_has_update(instance)
    }

    pub fn vtab_has_rename(&mut self, db: DbId, instance: VirtualTableId) -> DbResult<bool> {
        self.catalog_schema(db)?;
        self.state.host.vtab_has_rename(instance)
    }

    /// Once the caller has admitted the write, schedule one VBegin in the
    /// root epilogue and arrange shared-cache write locks for its shadow tables.
    pub fn register_vtab_write(&mut self, db: DbId, table: TableId) -> DbResult<()> {
        if !self.catalog_table(db, table)?.is_virtual() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "virtual-table write registration requested for a non-virtual table",
            ));
        }
        if self.state.registered_vtab_writes.contains(&table) {
            return Ok(());
        }
        if db != DbId::TEMP && self.catalog_schema(db)?.shared_cache {
            let locks = self.vtab_shadow_locks(db, table)?;
            self.with_parse(|parse| {
                for lock in locks {
                    register_table_lock(&mut parse.table_locks, lock)?;
                }
                Ok(())
            })?;
        }
        self.state.registered_vtab_writes.try_reserve(1)?;
        register_vtab_lock(&mut self.tail.virtual_table_locks, table)?;
        self.state.registered_vtab_writes.push(table);
        Ok(())
    }

    fn vtab_shadow_locks(&mut self, db: DbId, table: TableId) -> DbResult<Vec<TableLock>> {
        self.validate_planning_catalog()?;
        let host = &*self.state.host;
        let catalog = host.schema(db)?;
        let prefix = &host.table(table)?.name;
        let prefix_len = prefix.len();
        let mut candidates = Vec::new();
        for entry in catalog.schema.tables.iter() {
            let other = host.table(entry.data)?;
            require_same_schema(catalog.id, other.schema)?;
            if other.is_ordinary()
                && other.name.get(prefix_len) == Some(&b'_')
                && other.name[..prefix_len].eq_ignore_ascii_case(prefix)
            {
                candidates.try_reserve(1)?;
                candidates.push((other.root, other.name.snapshot()?));
            }
        }
        let mut locks = Vec::new();
        for (root, name) in candidates {
            let is_shadow = self
                .state
                .host
                .vtab_shadow_name(db, table, &name[prefix_len + 1..])?;
            self.validate_planning_catalog()?;
            if is_shadow {
                let SchemaRoot::Page(root_page) = root else {
                    return Err(DbError::new(
                        ResultCode::INTERNAL,
                        "shadow table has no database root",
                    ));
                };
                locks.try_reserve(1)?;
                locks.push(TableLock {
                    db,
                    root_page,
                    write: true,
                    name,
                });
            }
        }
        Ok(locks)
    }

    /// Plan using the instance returned by `connect_vtab` for this database.
    pub fn best_index(
        &mut self,
        db: DbId,
        instance: VirtualTableId,
        request: VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        self.catalog_schema(db)?;
        let plan = self.state.host.best_index(instance, request)?;
        self.catalog_schema(db)?;
        Ok(plan)
    }

    /// Run one xBestIndex attempt. Only RHS values and collations requested
    /// by the module are evaluated.
    pub fn best_index_scoped<'expr>(
        &mut self,
        db: DbId,
        instance: VirtualTableId,
        request: VtabPlanRequest<'_>,
        rhs_expr: impl Fn(usize) -> DbResult<Option<&'expr Expr>>,
        resolve_collation: impl Fn(
            usize,
            &mut Parse<'_>,
            &mut dyn CompileHost,
            &[Option<Table>],
        ) -> DbResult<Box<[u8]>>,
    ) -> DbResult<VtabPlan> {
        self.catalog_schema(db)?;
        self.validate_planning_catalog()?;
        let connection = self.connection();
        let (encoding, length_limit) = (connection.encoding, connection.limits[LENGTH_LIMIT]);
        let load_rhs = |constraint| {
            let settings = ValueSettings {
                length_limit: usize::try_from(length_limit)
                    .map_err(|_| DbError::new(ResultCode::INTERNAL, "negative length limit"))?,
                ..ValueSettings::default()
            };
            value_from_expr(&settings, rhs_expr(constraint)?, encoding, Affinity::Blob)
                .map(|value| value.map(|value| Mem::from_value(value, settings)))
        };
        let (plan, all_schemas) = self.edit_parse_with_transient_tables(|parse, host, tables| {
            let parse = RefCell::new(parse);
            let load_collation = |constraint, host: &mut dyn CompileHost| {
                let mut parse = parse.try_borrow_mut().map_err(|_| {
                    DbError::new(ResultCode::MISUSE, "reentrant xBestIndex collation lookup")
                })?;
                resolve_collation(constraint, &mut parse, host, tables)
            };
            let attempt = VtabPlanAttempt::new(request, &load_rhs, &load_collation)?;
            let mut plan = host.best_index_scoped(instance, &attempt);
            if let Ok(plan) = &mut plan {
                attempt.apply_in_choices(plan);
            }
            Ok((plan, attempt.uses_all_schemas()))
        })?;
        // A rejected attempt can be retried, but not with invalidated descriptors.
        if plan.is_ok()
            || plan
                .as_ref()
                .is_err_and(|error| error.code == ResultCode::CONSTRAINT)
        {
            self.validate_planning_catalog()?;
            if all_schemas {
                self.vtab_uses_all_schemas()?;
            }
        }
        plan
    }

    /// Query the planner's xFindFunction result separately from scalar overload
    /// resolution. The planner decides whether the raw code denotes a constraint.
    pub fn vtab_function_constraint(
        &mut self,
        name: &[u8],
        arity: i16,
        column: &Expr,
    ) -> DbResult<i32> {
        self.state
            .host
            .vtab_function_constraint(name, arity, column)
    }

    /// Record a binding-sensitive plan decision even on initial prepare. QPSG
    /// suppresses the specialization; NULL and unavailable values are absent.
    pub fn planning_binding(
        &mut self,
        parameter: NonZeroU32,
        small_integer: bool,
    ) -> DbResult<Option<&Mem<'_>>> {
        if self
            .connection()
            .flags
            .intersects(ConnectionFlags::ENABLE_QPSG)
        {
            return Ok(None);
        }
        self.with_vdbe(|vdbe| {
            vdbe.reprepare_on_bind()
                .register(parameter.get(), small_integer)
        })?;
        let Some(statement) = self.tail.reprepare else {
            return Ok(None);
        };
        Ok(self
            .state
            .host
            .retained_binding(statement, parameter)?
            .filter(|value| !value.is_null()))
    }

    pub fn find_function(
        &self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
    ) -> FunctionResolution<'_> {
        let prefer_builtin = self
            .connection()
            .db_flags
            .intersects(DbFlags::PREFER_BUILTIN);
        self.state
            .host
            .find_function(name, arity, encoding, prefer_builtin)
    }

    pub(crate) fn retain_function(&self, function: &FuncDef) -> Option<Arc<FuncDef>> {
        self.state.host.retain_function(function)
    }

    pub(crate) fn function_id(&self, function: &FuncDef) -> DbResult<FunctionId> {
        self.state.host.function_id(function)
    }

    /// Ask the virtual-table host for an xFindFunction override of a scalar call.
    pub fn overload_virtual_scalar(
        &mut self,
        original: &FuncDef,
        arity: i16,
        argument: &Expr,
    ) -> DbResult<Option<FuncDef>> {
        self.state
            .host
            .vtab_overload_function(original, arity, argument)
    }

    /// Project one resolved SELECT row. Each call registers a distinct occurrence;
    /// all its projections share the materialization for the current VM draft.
    pub fn project_select_row(&mut self, expr: &Expr, width: NonZeroU16) -> DbResult<Vec<Expr>> {
        let actual = select_row::result(expr)?.len();
        if actual != usize::from(width.get()) {
            return Err(select_row::width_error(u32::from(width.get()), actual));
        }
        self.project_owned_select_row(select_row::copy_expr(expr)?, width, select_row::copy_expr)
    }

    pub(crate) fn project_owned_select_row(
        &mut self,
        mut subquery: Expr,
        width: NonZeroU16,
        mut duplicate_expr: impl FnMut(&Expr) -> DbResult<Expr>,
    ) -> DbResult<Vec<Expr>> {
        let result = select_row::result(&subquery)?;
        let last = i16::try_from(width.get() - 1)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many assigned columns"))?;
        let slots = self.select_materializations();
        let slot = i32::try_from(slots.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many split SELECT assignments"))?;

        let mut columns = Vec::new();
        columns.try_reserve_exact(usize::from(width.get()))?;
        slots.try_reserve(1)?;
        for field in 0..=last {
            let mut expr = Expr::new(ExprOp::Token(TK_SELECT_COLUMN), subquery.origin);
            expr.flags = ExprFlags::FULL_SIZE.union(ExprFlags::SUBQUERY);
            expr.table_or_register = slot;
            expr.column_or_variable = field;
            expr.detail = ExprDetail::RegisterCount(u32::from(width.get()));
            // Keep the field's affinity expression through register rewrites.
            if let Some(item) = result.get(field as usize) {
                expr.left = Some(Box::new(duplicate_expr(&item.expr)?));
            }
            columns.push(expr);
        }
        subquery.table_or_register = -1 - slot;
        slots.push((Rc::new(subquery), None));
        Ok(columns)
    }

    pub(crate) fn subquery_routines(&mut self) -> &mut HashMap<i32, (Subroutine, SubqueryOutput)> {
        &mut self.state.subquery_routines
    }

    pub(crate) fn select_materializations(&mut self) -> &mut Vec<select_row::Materialization> {
        &mut self.state.select_materializations
    }

    /// Resolve an already bound aggregate to the selected overload's host ID and flags.
    pub fn resolve_aggregate(
        &self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
    ) -> DbResult<(FunctionId, u32)> {
        let (id, function) = self.aggregate_overload(name, arity, encoding)?;
        Ok((id, function.flags))
    }

    fn aggregate_overload(
        &self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
    ) -> DbResult<(FunctionId, &FuncDef)> {
        let function = self
            .find_function(name, arity, encoding)
            .callable()
            .filter(|function| {
                matches!(
                    function.implementation,
                    FunctionImplementation::Aggregate { .. }
                )
            })
            .ok_or_else(|| {
                DbError::new(
                    ResultCode::INTERNAL,
                    "expected a resolved aggregate function",
                )
            })?;
        Ok((self.function_id(function)?, function))
    }

    pub(crate) fn retain_aggregate_overload(
        &self,
        name: &[u8],
        arity: i16,
    ) -> DbResult<(FunctionId, Arc<FuncDef>)> {
        let (id, function) = self.aggregate_overload(name, arity, self.connection().encoding)?;
        let definition = self.retain_function(function).unwrap_or_else(|| {
            Arc::new(FuncDef {
                name: Arc::clone(&function.name),
                arity: function.arity,
                encoding: function.encoding,
                flags: function.flags,
                implementation: function.implementation.clone(),
                destructor: function.destructor.clone(),
            })
        });
        Ok((id, definition))
    }

    // AggInfo refers to the canonical call by ExprId. Keep the definition
    // selected for that call even if planning callbacks change the registry.
    pub(crate) fn store_aggregate_definition(
        &mut self,
        call: ExprId,
        definition: Arc<FuncDef>,
    ) -> DbResult<()> {
        let definitions = &mut self.state.aggregate_definitions;
        definitions.try_reserve(1)?;
        definitions.insert(call, definition);
        Ok(())
    }

    pub(crate) fn aggregate_definition(&self, call: ExprId) -> DbResult<&Arc<FuncDef>> {
        self.state
            .aggregate_definitions
            .get(&call)
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "missing aggregate definition"))
    }

    /// Move a canonical expression into the current compilation. Keep its ID
    /// to refer to the same expression across rewrites and nested reductions.
    pub fn store_expr(&mut self, expr: Expr) -> DbResult<ExprId> {
        let expressions = &mut self.state.expressions;
        let id = u32::try_from(expressions.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many compiler expressions"))?;
        expressions.try_reserve(1)?;
        expressions.push(expr);
        Ok(ExprId(id))
    }

    pub fn expr(&self, id: ExprId) -> DbResult<&Expr> {
        self.state
            .expressions
            .get(id.0 as usize)
            .ok_or_else(unknown_expr)
    }

    pub fn expr_mut(&mut self, id: ExprId) -> DbResult<&mut Expr> {
        self.state
            .expressions
            .get_mut(id.0 as usize)
            .ok_or_else(unknown_expr)
    }

    /// Store a transient table for this statement, including its nested reductions.
    /// Its ID can be used in the AST, but not for catalog lookup.
    pub fn store_transient_table(&mut self, table: Table) -> DbResult<TableId> {
        let tables = &mut self.state.transient_tables;
        let index = u32::try_from(tables.len())
            .ok()
            .filter(|&index| index < TRANSIENT_TABLE_BIT)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many transient tables"))?;
        tables.try_reserve(1)?;
        tables.push(Some(table));
        Ok(TableId(TRANSIENT_TABLE_BIT | index))
    }

    /// Distinguish IDs in mixed SELECT trees, where catalog IDs leave the high
    /// bit clear. This checks the ID's range, not its presence in the arena.
    pub fn is_transient_table_id(id: TableId) -> bool {
        id.0 & TRANSIENT_TABLE_BIT != 0
    }

    pub fn transient_table(&self, id: TableId) -> DbResult<&Table> {
        lookup_transient_table(&self.state.transient_tables, id)
    }

    pub fn transient_table_mut(&mut self, id: TableId) -> DbResult<&mut Table> {
        self.state
            .transient_tables
            .get_mut(transient_table_index(id)?)
            .and_then(Option::as_mut)
            .ok_or_else(unknown_transient_table)
    }

    /// Move a draft out without shifting or reusing its statement-local ID.
    pub fn take_transient_table(&mut self, id: TableId) -> DbResult<Table> {
        self.state
            .transient_tables
            .get_mut(transient_table_index(id)?)
            .and_then(Option::take)
            .ok_or_else(unknown_transient_table)
    }

    /// Store one use record shared by references to the same CTE.
    pub fn store_cte_use(&mut self, usage: CteUse) -> DbResult<CteUseId> {
        let uses = &mut self.state.cte_uses;
        let index = u32::try_from(uses.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many CTE use records"))?;
        uses.try_reserve(1)?;
        uses.push(usage);
        Ok(CteUseId(index))
    }

    pub fn cte_use(&self, id: CteUseId) -> DbResult<&CteUse> {
        self.state
            .cte_uses
            .get(id.0 as usize)
            .ok_or_else(unknown_cte_use)
    }

    pub fn cte_use_mut(&mut self, id: CteUseId) -> DbResult<&mut CteUse> {
        self.state
            .cte_uses
            .get_mut(id.0 as usize)
            .ok_or_else(unknown_cte_use)
    }

    pub fn subquery_nesting_depth(&self) -> u32 {
        self.state.subquery_nesting_depth
    }

    /// Prepare a nested SELECT at the next depth, restoring the caller's
    /// depth even when preparation returns an error.
    pub fn with_subquery_nesting<T>(
        &mut self,
        prepare: impl FnOnce(&mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let previous = self.subquery_nesting_depth();
        let depth = previous.checked_add(1).ok_or_else(subquery_nesting_error)?;
        check_subquery_nesting_depth(depth, self.connection().limits[EXPR_DEPTH_LIMIT])?;
        self.state.subquery_nesting_depth = depth;
        let result = prepare(self);
        self.state.subquery_nesting_depth = previous;
        result
    }

    /// Preserve an AST expression before it is rewritten. The expression pass
    /// supplies its fallible, non-reducing deep duplicator; the copy gets its own ID.
    pub fn retain_expr_copy(
        &mut self,
        expr: &Expr,
        duplicate_full: impl FnOnce(&Expr) -> DbResult<Expr>,
    ) -> DbResult<ExprId> {
        let copy = duplicate_full(expr)?;
        if !copy.is_full_size() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "expected a full-size expression copy",
            ));
        }
        self.store_expr(copy)
    }

    /// Run without authorizer callbacks, leaving parse mode and the registered
    /// callback unchanged.
    pub fn with_authorizer_suspended<T>(
        &mut self,
        run: impl FnOnce(&mut Self) -> DbResult<T>,
    ) -> DbResult<T> {
        let previous = mem::replace(&mut self.state.authorizer_suspended, true);
        let result = run(self);
        self.state.authorizer_suspended = previous;
        result
    }

    pub fn has_authorizer(&self) -> bool {
        !self.state.authorizer_suspended && self.state.host.has_authorizer()
    }

    pub(crate) fn mark_authorizer_failed(&mut self) {
        self.state.authorizer_failed = true;
    }

    pub(crate) fn parse_error_count(&mut self) -> DbResult<u32> {
        Ok(CompileState::parse_mut(&mut self.state.draft)?.errors)
    }

    pub(crate) fn is_latched_sql_error(&mut self, error: &DbError) -> bool {
        matches!(error.code.primary(), ResultCode::ERROR | ResultCode::AUTH)
            && self.is_recorded_parse_error(error)
    }

    pub(crate) fn is_recorded_parse_error(&mut self, error: &DbError) -> bool {
        // Authorizer adapter failures are latched for reporting, not continuation.
        !self.state.authorizer_failed
            && CompileState::parse_mut(&mut self.state.draft)
                .is_ok_and(|parse| parse.error.as_ref() == Some(error))
    }

    pub fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
        if self.state.authorizer_suspended {
            Ok(AuthorizerDecision::Allow)
        } else {
            self.state.host.authorize(request)
        }
    }

    pub fn has_preupdate_hook(&self) -> DbResult<bool> {
        self.state.host.has_preupdate_hook()
    }

    pub fn read_schema(&mut self) -> DbResult<()> {
        self.edit_parse(|parse, host| host.read_schema(parse))
    }

    pub fn open_temp_database(&mut self) -> DbResult<()> {
        self.edit_parse(|parse, host| host.open_temp_database(parse))
    }

    pub fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
        self.state.host.set_text_encoding(encoding)
    }

    pub fn set_connection_flags(
        &mut self,
        set: ConnectionFlags,
        clear: ConnectionFlags,
    ) -> DbResult<()> {
        self.state.host.set_connection_flags(set, clear)
    }

    pub fn sql_host(&mut self) -> &mut dyn SqlHost {
        self.state.host.sql_host()
    }

    pub fn with_collations<T>(
        &mut self,
        edit: impl FnOnce(&mut Parse<'sql>, &mut dyn CollationHost) -> DbResult<T>,
    ) -> DbResult<T> {
        self.edit_parse(|parse, host| edit(parse, host.collations()))
    }

    pub(crate) fn binary_collation_is_builtin(
        &self,
        resolved_encoding: Option<Encoding>,
    ) -> DbResult<bool> {
        self.state.host.binary_collation_is_builtin(resolved_encoding)
    }

    pub fn with_comparison_collation<T>(
        &mut self,
        expr: &Expr,
        inspect: impl FnOnce(ComparisonCollation<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        let local =
            crate::expr::ast_affinity::comparison_collation_for_transient_table(self, expr)?;
        self.edit_parse(|parse, host| {
            inspect(host.comparison_collation(parse, local.as_ref().unwrap_or(expr))?)
        })
    }

    pub fn with_diagnostics<T>(
        &mut self,
        edit: impl FnOnce(&mut Parse<'sql>, &mut dyn DiagnosticHost) -> DbResult<T>,
    ) -> DbResult<T> {
        self.edit_parse(|parse, host| edit(parse, host.diagnostics()))
    }

    pub(crate) fn check_progress(&mut self) -> DbResult<()> {
        self.with_diagnostics(|parse, host| {
            let errors = parse.errors;
            let result = host.progress_check(parse);
            if let (Err(error), Some(recorded)) = (&result, &mut parse.error) {
                if parse.errors != errors && recorded.code == error.code {
                    // The progress helper can latch only the code on the parse.
                    *recorded = error.clone();
                }
            }
            result
        })
    }

    /// Borrow the active token state together with the shared Parse fields for
    /// upstream helpers. The VM draft never holds borrowed SQL between calls.
    pub fn with_parse<T>(
        &mut self,
        edit: impl FnOnce(&mut Parse<'sql>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.edit_parse(|parse, _| edit(parse))
    }

    pub(crate) fn edit_parse<T>(
        &mut self,
        edit: impl FnOnce(&mut Parse<'sql>, &mut dyn CompileHost) -> DbResult<T>,
    ) -> DbResult<T> {
        self.edit_parse_with_transient_tables(|parse, host, _| edit(parse, host))
    }

    pub(crate) fn edit_parse_with_transient_tables<T>(
        &mut self,
        edit: impl FnOnce(&mut Parse<'sql>, &mut dyn CompileHost, &[Option<Table>]) -> DbResult<T>,
    ) -> DbResult<T> {
        let shared = CompileState::parse_mut(&mut self.state.draft)?;
        let mut local = Parse {
            tail: mem::take(&mut self.tail),
            ..Parse::default()
        };
        swap_shared_parse(shared, &mut local);
        local.nested = self.depth;
        let result = edit(&mut local, self.state.host, &self.state.transient_tables);
        local.nested = 0;
        swap_shared_parse(shared, &mut local);
        self.tail = local.tail;
        result
    }

    pub fn alloc_registers(&mut self, count: NonZeroU32) -> DbResult<Register> {
        let parse = CompileState::parse_mut(&mut self.state.draft)?;
        alloc_registers(&mut parse.registers, count)
    }

    /// Track an AUTOINCREMENT table in the root statement, even from a trigger.
    /// The four registers hold the table name, counter, sequence rowid, and
    /// original counter, in that order. Return the counter register.
    pub fn track_root_autoincrement(&mut self, db: DbId, table: TableId) -> DbResult<Register> {
        let parse = CompileState::parse_mut(&mut self.state.draft)?;
        let (registers, entries) = match self.state.trigger_drafts.as_deref_mut() {
            Some(drafts) => (&mut drafts.root_registers, &mut drafts.root_autoincrement),
            None => (&mut parse.registers, &mut parse.autoincrement),
        };
        if let Some(entry) = entries
            .iter()
            .find(|entry| entry.db == db && entry.table == table)
        {
            return Ok(entry.counter);
        }
        entries.try_reserve(1)?;
        let first = alloc_registers(registers, NonZeroU32::new(4).unwrap())?;
        let counter = Register(first.0 + 1);
        entries.push(AutoincInfo { table, db, counter });
        Ok(counter)
    }

    pub fn alloc_cursors(&mut self, count: NonZeroU32) -> DbResult<CursorId> {
        alloc_cursors(CompileState::parse_mut(&mut self.state.draft)?, count)
    }

    /// Check for a VM draft without promoting a schema-only parse.
    pub(crate) fn has_vdbe_draft(&self) -> DbResult<bool> {
        match self
            .state
            .draft
            .as_ref()
            .expect("draft slot filled outside promotion")
        {
            Draft::Pending(_) => Ok(false),
            Draft::Code(_) => Ok(true),
            Draft::Failed(error) => Err(error.clone()),
        }
    }

    /// Edit the current VM body. Report B-tree use in the draft metadata;
    /// each database used must first be consulted through the catalog methods.
    pub fn with_vdbe<T>(
        &mut self,
        edit: impl FnOnce(&mut VdbeBuilder<'_, 'static>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.edit_vdbe(|vdbe, _| edit(vdbe))
    }

    pub fn resolve_label(&mut self, label: Label) -> DbResult<()> {
        self.edit_vdbe(|vdbe, host| vdbe.resolve_label(label, host.diagnostics()))
    }

    pub(crate) fn edit_vdbe<T>(
        &mut self,
        edit: impl FnOnce(&mut VdbeBuilder<'_, 'static>, &mut dyn CompileHost) -> DbResult<T>,
    ) -> DbResult<T> {
        if self.tail.mode.in_declare_vtab() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "virtual-table declarations cannot emit VM bytecode",
            ));
        }
        if self.rename_capture.is_some() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "rename reductions cannot emit VM bytecode",
            ));
        }
        let nested = self.is_nested();
        let explain = self.explain_mode();
        let (vdbe, host) = self.state.vdbe(nested)?;
        let parse = vdbe.parser();
        parse.nested = self.depth;
        let saved_explain = mem::replace(&mut parse.tail.explain, explain);
        mem::swap(&mut parse.tail.explain_pc, &mut self.tail.explain_pc);
        let result = edit(vdbe, host);
        let parse = vdbe.parser();
        parse.nested = 0;
        let edited_explain = mem::replace(&mut parse.tail.explain, saved_explain);
        if self.inherited_explain.is_none() {
            self.tail.explain = edited_explain;
        }
        mem::swap(&mut parse.tail.explain_pc, &mut self.tail.explain_pc);
        result
    }

    /// Lower the body of a trigger in its own parse and VM frame and append its
    /// terminal Halt. The body can set trigger-specific parse state such as the
    /// authorizer context and OLD/NEW column masks. Calls for the same trigger
    /// and conflict policy reuse the root-relative ID and skip lowering.
    /// Unfinished programs have conservative column masks, and cache hits for
    /// active triggers mark the statement as potentially aborting.
    pub fn with_trigger_subprogram(
        &mut self,
        trigger: TriggerId,
        op: TriggerOp,
        conflict: ConflictAction,
        lower: impl FnOnce(&mut CompileContext<'_, '_, '_>) -> DbResult<()>,
    ) -> DbResult<TriggerPrg> {
        let result = self
            .lower_trigger_subprogram(trigger, op, conflict, false, lower)
            .map(|program| program.expect("ordinary trigger does not discard its program"));
        if let Err(error) = &result {
            self.state.latch_error(error);
        }
        result
    }

    pub(crate) fn with_fk_trigger_subprogram(
        &mut self,
        trigger: TriggerId,
        op: TriggerOp,
        conflict: ConflictAction,
        lower: impl FnOnce(&mut CompileContext<'_, '_, '_>) -> DbResult<()>,
    ) -> DbResult<Option<TriggerPrg>> {
        self.lower_trigger_subprogram(trigger, op, conflict, true, lower)
    }

    fn lower_trigger_subprogram(
        &mut self,
        trigger: TriggerId,
        op: TriggerOp,
        conflict: ConflictAction,
        fk_action: bool,
        lower: impl FnOnce(&mut CompileContext<'_, '_, '_>) -> DbResult<()>,
    ) -> DbResult<Option<TriggerPrg>> {
        if !fk_action {
            self.state.check_error()?;
        }
        let active_frame = self.state.trigger_frame;
        let parse = CompileState::parse_mut(&mut self.state.draft)?;
        let discard = parse.errors != 0 || parse.error.is_some();
        if let Some(cached) = parse
            .trigger_programs
            .iter()
            .find(|entry| entry.trigger == trigger && entry.conflict == conflict)
        {
            parse.may_abort |= std::iter::successors(active_frame, |frame| frame.parent)
                .any(|frame| frame.trigger == trigger);
            return Ok((!discard).then_some(TriggerPrg { ..*cached }));
        }
        let trigger_depth = active_frame.map_or(0, |frame| frame.depth);
        if trigger_depth >= self.connection().limits[TRIGGER_DEPTH_LIMIT] {
            let error = DbError::new(ResultCode::ERROR, "triggers nested too deep");
            if fk_action {
                self.state.latch_error(&error);
                return Ok(None);
            }
            return Err(error);
        }

        let opcode_limit = self.state.opcode_limit;
        let nested = self.is_nested();
        let explain = self.explain_mode();
        let parent = CompileState::promote_draft(&mut self.state.draft, opcode_limit, nested)?;
        let mut root_drafts = TriggerDrafts {
            first: parent.code().metadata.subprograms.len(),
            programs: Vec::new(),
            root_registers: 0,
            root_autoincrement: Vec::new(),
        };
        let is_root = self.state.trigger_drafts.is_none();
        let drafts = self
            .state
            .trigger_drafts
            .as_deref_mut()
            .unwrap_or(&mut root_drafts);
        let slot = drafts.programs.len();
        let id = drafts
            .first
            .checked_add(slot)
            .and_then(|index| u32::try_from(index).ok())
            .map(SubProgramId)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many trigger subprograms"))?;

        let parse = parent.parser();
        let cache_slot = parse.trigger_programs.len();
        parse.trigger_programs.try_reserve(1)?;
        drafts.programs.try_reserve(1)?;
        if is_root {
            drafts.root_registers = parse.registers;
            drafts.root_autoincrement = mem::take(&mut parse.autoincrement);
        }
        parse.trigger_programs.push(TriggerPrg {
            trigger,
            program: id,
            conflict,
            column_masks: [u32::MAX; 2],
        });
        drafts.programs.push(None);

        // DROP TABLE suppresses triggers only for the implicit parent DELETE,
        // not for DML inside a foreign-key action's fresh parse.
        let mut child_parse = Parse {
            trigger_op: Some(op),
            trigger_conflict: conflict,
            prep_flags: parse.prep_flags,
            query_loop_estimate: parse.query_loop_estimate,
            cookie_mask: parse.cookie_mask,
            write_mask: parse.write_mask,
            trigger_programs: mem::take(&mut parse.trigger_programs),
            ..Parse::default()
        };
        let options = ParseOptions {
            nested: false,
            prep_flags: child_parse.prep_flags,
            ..self.options
        };
        let (code, tail, action_error) = {
            let frame = TriggerFrame {
                trigger,
                parent: active_frame,
                depth: trigger_depth + 1,
            };
            let mut state = CompileState::new(self.state.host, &mut child_parse, opcode_limit);
            state.authorizer_suspended = self.state.authorizer_suspended;
            state.trigger_drafts = Some(drafts);
            state.trigger_frame = Some(&frame);
            state.catalog = mem::take(&mut self.state.catalog);
            state.registered_vtab_writes = mem::take(&mut self.state.registered_vtab_writes);
            let mut child = CompileContext {
                inherited_explain: Some(explain),
                ..CompileContext::new(&mut state, options, ParseTail::default(), 0)
            };
            let result = lower(&mut child).and_then(|()| child.state.check_error());
            let action_error = match &result {
                Err(error) if fk_action && child.is_latched_sql_error(error) => Some(error.clone()),
                _ => None,
            };
            let result = result.and_then(|()| {
                if discard {
                    return Ok(());
                }
                child.with_vdbe(|vdbe| vdbe.code().emit_op0(Opcode::Halt))?;
                Ok(())
            });
            let tail = child.into_tail();
            self.state.catalog = mem::take(&mut state.catalog);
            self.state.registered_vtab_writes = mem::take(&mut state.registered_vtab_writes);
            self.state.authorizer_failed |= state.authorizer_failed;
            let code = result.and_then(|()| {
                if discard {
                    return Ok(None);
                }
                let Some(Draft::Code(mut vdbe)) = state.draft.take() else {
                    unreachable!("trigger terminator was emitted");
                };
                // Detached VM drafts cannot own B-tree access or shared cache locks.
                let databases = mem::take(&mut vdbe.code().metadata.databases);
                let lock_mask = mem::take(&mut vdbe.code().metadata.lock_mask);
                let mut max_args = 0;
                let program = vdbe.take_subprogram(parent, &mut max_args)?;
                parent.code().metadata.databases.union(databases);
                parent.code().metadata.lock_mask.union(lock_mask);
                let max_args = i32::try_from(max_args).map_err(|_| {
                    DbError::new(ResultCode::TOOBIG, "too many trigger program arguments")
                })?;
                parent.parser().max_args = parent.parser().max_args.max(max_args);
                Ok(Some(SubProgram {
                    program: Arc::new(program),
                    trigger: Some(trigger),
                }))
            });
            (code, tail, action_error)
        };
        let parse = parent.parser();
        if is_root {
            parse.registers = drafts.root_registers;
            parse.autoincrement = mem::take(&mut drafts.root_autoincrement);
        }
        parse.trigger_programs = mem::take(&mut child_parse.trigger_programs);
        for cleanup in child_parse.cleanup.drain(..).rev() {
            cleanup.run();
        }
        // Offsets from trigger DDL do not refer to the statement being prepared.
        self.state.host.diagnostics().record_error_byte_offset(None);
        if code.as_ref().is_err() || discard {
            parse.trigger_programs.truncate(cache_slot);
            drafts.programs.truncate(slot);
        }
        if let Some(error) = action_error {
            // Each action still gets a fresh subparse, but only the first
            // diagnostic is transferred to the enclosing statement.
            if !discard {
                parse.errors = 1;
                parse.error = Some(error);
            }
            return Ok(None);
        }
        let Some(code) = code? else {
            return Ok(None);
        };
        parse.cookie_mask.union(child_parse.cookie_mask);
        parse.write_mask.union(child_parse.write_mask);
        parse.multi_write |= child_parse.multi_write;
        parse.may_abort |= child_parse.may_abort;
        for lock in child_parse.table_locks {
            register_table_lock(&mut parse.table_locks, lock)?;
        }
        for table in tail.virtual_table_locks {
            register_vtab_lock(&mut self.tail.virtual_table_locks, table)?;
        }
        let entry = &mut parse.trigger_programs[cache_slot];
        entry.column_masks = [child_parse.old_column_mask, child_parse.new_column_mask];
        let entry = TriggerPrg { ..*entry };
        drafts.programs[slot] = Some(code);
        if is_root {
            for draft in root_drafts.programs {
                let program = draft.ok_or_else(|| {
                    DbError::new(ResultCode::INTERNAL, "unfinished trigger subprogram")
                })?;
                parent.code().link_subprogram(program)?;
            }
        }
        Ok(Some(entry))
    }

    /// Reduce stored DDL in its owning database (including TEMP) for an ALTER
    /// scalar callback. The inspector can resolve and walk the captured object
    /// while its arena IDs and `tail().rename_tokens` are still available.
    /// No schema object is installed and no VM program is produced.
    pub fn with_rename_reductions<'ddl, T>(
        sql: &'ddl [u8],
        host: &mut dyn CompileHost,
        db: DbId,
        options: ParseOptions<'_>,
        actions: &mut impl CompileActions,
        inspect: impl FnOnce(&mut CompileContext<'_, 'ddl, '_>, RenameObject) -> DbResult<T>,
    ) -> Result<T, ParseError> {
        Self::with_rename_reductions_and_actions(
            sql,
            host,
            db,
            options,
            actions,
            |context, object, _| inspect(context, object),
        )
    }

    /// Like [`Self::with_rename_reductions`], but also lends the inspector the
    /// same semantic backend so it can use identities retained during reduction.
    pub fn with_rename_reductions_and_actions<'ddl, A: CompileActions, T>(
        sql: &'ddl [u8],
        host: &mut dyn CompileHost,
        db: DbId,
        options: ParseOptions<'_>,
        actions: &mut A,
        inspect: impl FnOnce(&mut CompileContext<'_, 'ddl, '_>, RenameObject, &mut A) -> DbResult<T>,
    ) -> Result<T, ParseError> {
        Self::with_rename_reduction_scope(sql, host, db, options, actions, None, inspect)
    }

    pub(crate) fn with_rename_reduction_scope<'ddl, A: CompileActions, T>(
        sql: &'ddl [u8],
        host: &mut dyn CompileHost,
        db: DbId,
        mut options: ParseOptions<'_>,
        actions: &mut A,
        dqs_guard: Option<RenameDqsGuard>,
        inspect: impl FnOnce(&mut CompileContext<'_, 'ddl, '_>, RenameObject, &mut A) -> DbResult<T>,
    ) -> Result<T, ParseError> {
        if !sql
            .get(..7)
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"CREATE "))
        {
            return Err(
                DbError::new(ResultCode::CORRUPT, "invalid stored CREATE statement").into(),
            );
        }
        options.comments_enabled = true;
        options.nested = false;
        let mut parse = Parse {
            prep_flags: options.prep_flags,
            query_loop_estimate: 1,
            ..Parse::default()
        };
        let mut capture = RenameCapture {
            schema: SchemaInitInfo {
                db: Some(db),
                ..SchemaInitInfo::default()
            },
            table: None,
            foreign_keys: Vec::new(),
            on_table: None,
            columns: HashMap::new(),
        };
        let result = (|| {
            let mut state = CompileState::new(host, &mut parse, 0);
            state.authorizer_suspended = true;
            let tail = ParseTail {
                mode: ParseMode::Rename,
                ..ParseTail::default()
            };
            let mut context = CompileContext {
                rename_capture: Some(&mut capture),
                ..CompileContext::new(&mut state, options, tail, 0)
            };
            let status = run_reductions(sql, &mut context, actions).result;
            drop(dqs_guard);
            let status = status?;
            context.state.check_error()?;
            let object = match (
                status,
                context
                    .rename_capture
                    .as_deref_mut()
                    .and_then(|capture| capture.table.take()),
                context.tail.new_index.take(),
                context.tail.new_trigger.take(),
            ) {
                (
                    StatementStatus::Statement,
                    Some(table @ RenameObject::Table { id, .. }),
                    None,
                    None,
                ) => {
                    context.transient_table(id)?;
                    table
                }
                (StatementStatus::Statement, None, Some(index), None) => RenameObject::Index(index),
                (StatementStatus::Statement, None, None, Some(trigger)) => {
                    RenameObject::Trigger(trigger)
                }
                _ => {
                    return Err(DbError::new(
                        ResultCode::CORRUPT,
                        "rename parse did not produce exactly one schema object",
                    )
                    .into());
                }
            };
            context.validate_planning_catalog()?;
            let inspected = inspect(&mut context, object, actions)?;
            context.state.check_error()?;
            context.validate_planning_catalog()?;
            Ok(inspected)
        })();
        for cleanup in parse.cleanup.drain(..).rev() {
            cleanup.run();
        }
        result
    }

    /// Retain table-specific rename data when a CREATE reduction finishes.
    /// Other parse modes leave the draft intact.
    pub fn capture_rename_table(&mut self, draft: &mut TableDraft<'_>) -> DbResult<()> {
        let Some(capture) = &mut self.rename_capture else {
            return Ok(());
        };
        if capture.table.is_some() {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "rename parse already has a table",
            ));
        }
        capture.table = Some(RenameObject::Table {
            id: draft.table_id(),
            indexes: mem::take(&mut draft.indexes.indexes),
            duplicate_indexes: mem::take(&mut draft.indexes.rename_duplicates),
            rowid_alias_terms: draft.rowid_alias_terms.take(),
        });
        Ok(())
    }

    pub(crate) fn capture_rename_foreign_key(&mut self, key: ForeignKeyId) -> DbResult<()> {
        if let Some(capture) = &mut self.rename_capture {
            capture.foreign_keys.try_reserve(1)?;
            capture.foreign_keys.push(key);
        }
        Ok(())
    }

    pub(crate) fn rename_foreign_key(&self, ordinal: usize) -> Option<ForeignKeyId> {
        // The builder prepends each descriptor; capture records reductions in SQL order.
        self.rename_capture
            .as_ref()?
            .foreign_keys
            .iter()
            .rev()
            .nth(ordinal)
            .copied()
    }

    pub(crate) fn capture_rename_on_table(&mut self, target: RenameTarget) {
        if let Some(capture) = &mut self.rename_capture {
            capture.on_table = Some(target);
        }
    }

    pub(crate) fn rename_on_table(&self) -> Option<RenameTarget> {
        self.rename_capture.as_ref()?.on_table
    }

    pub(crate) fn capture_rename_column(
        &mut self,
        column: ExprId,
        qualifier: Option<RenameTarget>,
        join: Option<CursorId>,
    ) -> DbResult<()> {
        if let Some(capture) = &mut self.rename_capture {
            capture.columns.try_reserve(1)?;
            capture
                .columns
                .insert(column, RenameColumn { qualifier, join });
        }
        Ok(())
    }

    fn rename_column(&self, origin: ExprOrigin) -> Option<&RenameColumn> {
        let ExprOrigin::Offset(offset) = origin else {
            return None;
        };
        let id = ExprId(u32::try_from(offset).ok()?);
        self.rename_capture.as_ref()?.columns.get(&id)
    }

    pub(crate) fn rename_column_qualifier(
        &self,
        expr: &Expr,
        fallback: Option<RenameTarget>,
    ) -> Option<RenameTarget> {
        self.rename_column(expr.origin)
            .map_or(fallback, |column| column.qualifier)
    }

    pub(crate) fn rename_column_join(&self, origin: ExprOrigin) -> Option<CursorId> {
        self.rename_column(origin)?.join
    }

    /// Lower generated SQL to the current draft. A nested error is latched on
    /// the shared parse, but offsets in generated text do not refer to user SQL.
    pub fn compile_nested(
        &mut self,
        sql: &[u8],
        actions: &mut impl CompileActions,
    ) -> Result<(), ParseError> {
        self.state.check_error()?;
        if self.tail.mode.is_special() {
            return Ok(());
        }
        let result = if self.depth >= 10 {
            Err(DbError::new(ResultCode::INTERNAL, "compiler nesting limit exceeded").into())
        } else {
            let options = ParseOptions {
                nested: true,
                prep_flags: CompileState::parse_mut(&mut self.state.draft)?.prep_flags,
                ..self.options
            };
            let tail = ParseTail {
                explain_pc: self.explain_parent(),
                ..ParseTail::default()
            };
            let mut nested = CompileContext {
                inherited_explain: Some(self.explain_mode()),
                ..CompileContext::new(self.state, options, tail, self.depth + 1)
            };
            run_reductions(sql, &mut nested, actions)
                .result
                .map_err(|error| ParseError::from(error.error))
                .and_then(|_| {
                    for table in nested.into_tail().virtual_table_locks {
                        register_vtab_lock(&mut self.tail.virtual_table_locks, table)?;
                    }
                    Ok(())
                })
        };
        match result {
            Ok(()) => self.state.check_error().map_err(ParseError::from),
            Err(error) => {
                self.state.latch_error(&error.error);
                Err(error)
            }
        }
    }
}

fn foreign_key_action_slot(event: TriggerOp) -> DbResult<usize> {
    match event {
        TriggerOp::Delete => Ok(0),
        TriggerOp::Update => Ok(1),
        TriggerOp::Insert => Err(DbError::new(
            ResultCode::INTERNAL,
            "INSERT has no referential action",
        )),
    }
}

fn validate_foreign_key_action(
    owner: SchemaId,
    event: TriggerOp,
    trigger: &Trigger,
) -> DbResult<()> {
    require_same_schema(owner, trigger.schema)?;
    require_same_schema(owner, trigger.table_schema)?;
    if trigger.op != event {
        return Err(DbError::new(
            ResultCode::INTERNAL,
            "foreign-key action trigger has the wrong event",
        ));
    }
    Ok(())
}

fn register_table_lock(locks: &mut Vec<TableLock>, lock: TableLock) -> DbResult<()> {
    if let Some(existing) = locks
        .iter_mut()
        .find(|entry| entry.db == lock.db && entry.root_page == lock.root_page)
    {
        existing.write |= lock.write;
    } else {
        locks.try_reserve(1)?;
        locks.push(lock);
    }
    Ok(())
}

fn register_vtab_lock(locks: &mut Vec<TableId>, table: TableId) -> DbResult<()> {
    if !locks.contains(&table) {
        locks.try_reserve(1)?;
        locks.push(table);
    }
    Ok(())
}

fn unknown_expr() -> DbError {
    DbError::new(ResultCode::INTERNAL, "unknown compiler expression ID")
}

fn transient_table_index(id: TableId) -> DbResult<usize> {
    id.0.checked_sub(TRANSIENT_TABLE_BIT)
        .map(|index| index as usize)
        .ok_or_else(unknown_transient_table)
}

pub(crate) fn lookup_transient_table(tables: &[Option<Table>], id: TableId) -> DbResult<&Table> {
    tables
        .get(transient_table_index(id)?)
        .and_then(Option::as_ref)
        .ok_or_else(unknown_transient_table)
}

fn unknown_transient_table() -> DbError {
    DbError::new(ResultCode::INTERNAL, "unknown transient table ID")
}

fn unknown_cte_use() -> DbError {
    DbError::new(ResultCode::INTERNAL, "unknown CTE use ID")
}

fn subquery_nesting_error() -> DbError {
    DbError::new(ResultCode::ERROR, "VIEWs and/or subqueries nested too deep")
}

pub(crate) fn check_subquery_nesting_depth(depth: u32, limit: i32) -> DbResult<()> {
    if SQLITE_MAX_EXPR_DEPTH > 0 && i64::from(depth) >= i64::from(limit) {
        return Err(subquery_nesting_error());
    }
    Ok(())
}

fn swap_shared_parse(shared: &mut Parse<'static>, local: &mut Parse<'_>) {
    // Keep the prefix in lockstep with core's Parse, excluding the token tail.
    macro_rules! swap_fields {
        ($($field:ident),+ $(,)?) => {
            let Parse { $($field,)+ tail: _ } = shared;
            $(mem::swap($field, &mut local.$field);)+
        };
    }
    swap_fields!(
        error,
        errors,
        query_loop_estimate,
        nested,
        prep_flags,
        within_right_join_subroutine,
        subroutine_signature,
        trigger_op,
        trigger_conflict,
        disable_triggers,
        may_abort,
        multi_write,
        disable_lookaside,
        has_compound,
        coding_returning,
        has_exists,
        column_names_set,
        has_with,
        ok_const_factor,
        check_schema,
        write_mask,
        cookie_mask,
        max_args,
        next_select_id,
        progress_steps,
        cursors,
        registers,
        labels,
        constants,
        indexed_exprs,
        partial_index_exprs,
        trigger_programs,
        temporary_registers,
        temporary_range,
        old_column_mask,
        new_column_mask,
        returning,
        autoincrement,
        table_locks,
        cleanup,
    );
}

fn alloc_registers(registers: &mut u32, count: NonZeroU32) -> DbResult<Register> {
    let first = reserve_ids(registers, count, "too many VDBE registers")? + 1;
    Ok(Register(first))
}

fn alloc_cursors(parse: &mut Parse<'_>, count: NonZeroU32) -> DbResult<CursorId> {
    reserve_ids(&mut parse.cursors, count, "too many VDBE cursors").map(CursorId)
}

fn reserve_ids(counter: &mut u32, count: NonZeroU32, error: &'static str) -> DbResult<u32> {
    let end = counter
        .checked_add(count.get())
        .filter(|&value| value <= i32::MAX as u32)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, error))?;
    Ok(std::mem::replace(counter, end))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SchemaVersion {
    id: SchemaId,
    cookie: i32,
    generation: u32,
}

impl From<&CatalogSchema<'_>> for SchemaVersion {
    fn from(view: &CatalogSchema<'_>) -> Self {
        Self {
            id: view.id,
            cookie: view.schema.cookie,
            generation: view.schema.generation,
        }
    }
}

#[derive(Default)]
struct CatalogVersions([Option<(DbId, SchemaVersion)>; SQLITE_MAX_DB]);

impl CatalogVersions {
    fn observe(&mut self, db: DbId, version: SchemaVersion) -> DbResult<()> {
        match &mut self.0[db.index()] {
            Some((_, original)) => require_same_version(*original, version),
            entry @ None => {
                *entry = Some((db, version));
                Ok(())
            }
        }
    }

    fn validate(&self, mut current: impl FnMut(DbId) -> DbResult<SchemaVersion>) -> DbResult<()> {
        for &(db, original) in self.0.iter().flatten() {
            require_same_version(original, current(db)?)?;
        }
        Ok(())
    }

    fn validate_used(
        &self,
        used: DbMask,
        current: impl FnMut(DbId) -> DbResult<SchemaVersion>,
    ) -> DbResult<()> {
        for (index, entry) in self.0.iter().enumerate() {
            let db = DbId::new(index as u8).expect("catalog index is a database slot");
            if used.test(db) && entry.is_none() {
                return Err(DbError::new(
                    ResultCode::INTERNAL,
                    "VM uses a database whose schema was not observed during lowering",
                ));
            }
        }
        self.validate(current)
    }
}

fn require_same_version(original: SchemaVersion, current: SchemaVersion) -> DbResult<()> {
    require_schema(original == current)
}

fn require_same_schema(expected: SchemaId, actual: SchemaId) -> DbResult<()> {
    require_schema(expected == actual)
}

fn require_schema(unchanged: bool) -> DbResult<()> {
    if unchanged {
        Ok(())
    } else {
        Err(DbError::new(
            ResultCode::SCHEMA,
            "database schema has changed",
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn register_and_cursor_ranges_follow_vm_numbering_and_do_not_wrap() {
        let mut parse = Parse::default();
        let three = NonZeroU32::new(3).unwrap();
        let one = NonZeroU32::MIN;
        assert_eq!(
            alloc_registers(&mut parse.registers, three).unwrap(),
            Register(1)
        );
        assert_eq!(
            alloc_registers(&mut parse.registers, one).unwrap(),
            Register(4)
        );
        assert_eq!(alloc_cursors(&mut parse, three).unwrap(), CursorId(0));
        assert_eq!(alloc_cursors(&mut parse, one).unwrap(), CursorId(3));

        let max = i32::MAX as u32;
        parse.registers = max - 1;
        parse.cursors = max - 1;
        assert_eq!(
            alloc_registers(&mut parse.registers, one).unwrap(),
            Register(max)
        );
        assert_eq!(alloc_cursors(&mut parse, one).unwrap(), CursorId(max - 1));
        assert_eq!(
            alloc_registers(&mut parse.registers, one).unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!(
            alloc_cursors(&mut parse, one).unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!((parse.registers, parse.cursors), (max, max));
    }

    #[test]
    fn catalog_keeps_the_first_version_and_rechecks_only_observed_databases() {
        let mut catalog = CatalogVersions::default();
        let attached = DbId::new(2).unwrap();
        let version = SchemaVersion {
            id: SchemaId(7),
            cookie: -1,
            generation: u32::MAX,
        };
        catalog.observe(attached, version).unwrap();
        catalog
            .validate(|db| {
                assert_eq!(db, attached);
                Ok(version)
            })
            .unwrap();

        for changed in [
            SchemaVersion {
                cookie: 0,
                ..version
            },
            SchemaVersion {
                generation: 0,
                ..version
            },
            SchemaVersion {
                id: SchemaId(8),
                ..version
            },
        ] {
            assert_eq!(
                catalog.observe(attached, changed).unwrap_err().code,
                ResultCode::SCHEMA
            );
            assert_eq!(
                catalog.validate(|_| Ok(changed)).unwrap_err().code,
                ResultCode::SCHEMA
            );
        }
        catalog.observe(attached, version).unwrap();

        let error = DbError::new(ResultCode::IOERR_NOMEM, "schema read failed");
        assert_eq!(catalog.validate(|_| Err(error.clone())), Err(error));
    }
}
