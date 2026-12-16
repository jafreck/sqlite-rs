use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::num::NonZeroU32;
use std::rc::Rc;
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};

use core::printf::{sqlite3_record_error_offset_of_expr, ErrorOffset};
use core::sqliteint::{
    Affinity, AuthorizerDecision, AuthorizerRequest, BtreeId, CollSeq, CollationHost, CollationRegistry,
    Column, ColumnType, ConflictAction, ConnectionFlags, ConnectionId, ConnectionView, CteUse, Db,
    DbError, DbFlags, DbId, DbResult, DiagnosticHost, Encoding, Expr, ExprDetail, ExprFlags,
    ExprId, ExprOp, ExprOrigin, FKey, ForeignKeyId, FuncDef, FunctionId, FunctionImplementation,
    FunctionResolution, Index, IndexId, IndexKind, IndexSample, IndexedColumn, KeyCollation,
    KeyInfo, LogEst, OpenState, Parse, ParseCleanup, ParseMode, Register, RenameTarget, ResultCode,
    Schema, SchemaFlags, SchemaId, SchemaInitInfo, SchemaLoadState, SchemaRoot, SortFlags, SqlHost,
    StatementId, SubProgramId, Table, TableFlags, TableId, TableKind, TableLock, Token, Trigger,
    TriggerId, TriggerOp, Value, VirtualTableId, VtabRisk, SQLITE_FUNC_EPHEM, SQLITE_FUNC_NEEDCOLL,
    SQLITE_N_LIMIT, SQLITE_SUBTYPE,
};
use core::vdbemem::{Mem, ValueRef, ValueSettings};
use syntax::parse::part_01::{Minor, ParseError, Reduction, Rule, StackEntry};
use syntax::tokenize::{ParseOptions, SQLITE_PREPARE_DONT_LOG};
use vm::vdbe::HaltContext;
use vm::vdbeaux::part_01::PreparedCode;
use vm::vdbeaux::part_02::BindReprepare;
use vm::vdbeint::{ExplainMode, PREPARE_SAVESQL};
use vm::{Opcode, Pc, P4};

use crate::build::{
    tables::{add_column, TableDraft},
    SchemaLoadRow,
};
use crate::spine::{CompileState, RenameObject};
use crate::whereint::{ComparisonCollation, VtabPlanAttempt};
use crate::{
    compile_first, parse_vtab_declaration, prepare_first, CatalogSchema, CompileActions,
    CompileContext, CompileHost, CompileOptions, CompileOutput, CompileStatement, ReprepareMode,
    SchemaObject, VtabConstraint, VtabConstraintUse, VtabDistinct, VtabPlan, VtabPlanRequest,
};

#[path = "select/audit_tests.rs"]
mod select_audit;
#[path = "where_plan/audit_tests.rs"]
mod where_audit;

const SCHEMA: SchemaId = SchemaId(3);
const TABLE: TableId = TableId(19);
const INDEX: IndexId = IndexId(20);
const FK: ForeignKeyId = ForeignKeyId(9);
const INSTANCE: VirtualTableId = VirtualTableId(72);
const OLD: StatementId = StatementId(23);
const TRIGGER: TriggerId = TriggerId(17);

type ScopedIndex = fn(&mut Host, &VtabPlanAttempt<'_>) -> DbResult<VtabPlan>;
type ShadowName = fn(DbId, &[u8]) -> DbResult<bool>;
type SchemaTableInstall = fn(&mut Host, DbId, TableId, Table, Vec<Index>) -> DbResult<TableId>;
type ReindexAuthorizer = fn(&[u8]) -> DbResult<AuthorizerDecision>;

#[derive(Debug, PartialEq, Eq)]
enum VtabCall {
    Connect(TableId),
    BestIndex(VirtualTableId),
}

#[derive(Default)]
struct Host {
    schema: Schema,
    shared_cache: bool,
    extra_schemas: Vec<Schema>,
    databases: Vec<Db>,
    temp_opens: usize,
    interrupt_planning: bool,
    init: SchemaInitInfo,
    schema_row: Option<SchemaLoadRow<'static>>,
    schema_table_install: Option<SchemaTableInstall>,
    table: Option<Table>,
    other_tables: Vec<(TableId, Table)>,
    fk: Option<FKey>,
    fk_triggers: Vec<(TriggerId, Arc<Trigger>)>,
    next_fk_trigger: u32,
    index: Option<Index>,
    other_indexes: Vec<(IndexId, Index)>,
    limits: [i32; SQLITE_N_LIMIT],
    ddl_collations: Option<Box<dyn CollationHost>>,
    collation_registry: CollationRegistry,
    collation_requests: usize,
    supply_index_collation: bool,
    flags: ConnectionFlags,
    rename_flags: Option<Rc<Cell<ConnectionFlags>>>,
    rename_dqs_error: Option<DbError>,
    rename_catalog_error: Option<DbError>,
    db_flags: DbFlags,
    schema_read_error: Option<DbError>,
    schema_reads: usize,
    live_schema_cookie: Option<i32>,
    schema_cookie_probes: Vec<DbId>,
    authorizer_actions: Option<Vec<i32>>,
    empty_read_responses: Vec<(&'static [u8], DbResult<AuthorizerDecision>)>,
    empty_reads: Vec<Box<[u8]>>,
    deny_action: Option<i32>,
    action_response: Option<(i32, DbResult<AuthorizerDecision>)>,
    ignored_virtual_rowids: Option<usize>,
    expected_auth_context: Option<&'static [u8]>,
    reindex_authorizer: Option<ReindexAuthorizer>,
    reindex_checks: Vec<Box<[u8]>>,
    deny_function: Option<&'static [u8]>,
    allow_function_calls: usize,
    function_responses: VecDeque<(&'static [u8], AuthorizerDecision)>,
    authorizer_suspended: bool,
    attachment: Option<Arc<FuncDef>>,
    error_offset: ErrorOffset,
    replace_binary: bool,
    lookup_explicit_comparison_collations: bool,
    comparison_registers: Option<u32>,
    function: Option<(FuncDef, DbResult<FunctionId>)>,
    fixed_arity_overload: Option<(FuncDef, FunctionId)>,
    lookup_preference: RefCell<Vec<bool>>,
    callback_generation: Option<u32>,
    eponymous_lookup: Option<DbResult<Option<(DbId, TableId)>>>,
    eponymous_name: Option<&'static [u8]>,
    connect_failure: Option<DbError>,
    reentrant_prepare: bool,
    reentrant_prepares: usize,
    instance: Option<VirtualTableId>,
    vtab_calls: Vec<VtabCall>,
    vtab_constraint_ops: Vec<u8>,
    vtab_risk: Option<DbResult<VtabRisk>>,
    vtab_writable: bool,
    vtab_rename: Option<DbResult<bool>>,
    vtab_shadow_queries: Vec<Box<[u8]>>,
    shadow_module_version: Option<u32>,
    preupdate_hook: bool,
    shadow_read_only: Option<DbResult<bool>>,
    shadow_name: Option<ShadowName>,
    shadow_name_calls: Vec<(DbId, Box<[u8]>)>,
    planned_instance: Option<VirtualTableId>,
    scoped_index: Option<ScopedIndex>,
    function_constraint: Option<DbResult<i32>>,
    scalar_overload: Option<DbResult<Option<FuncDef>>>,
    binding: Option<Mem<'static>>,
    binding_reads: Cell<usize>,
    installed_trigger: Option<Trigger>,
}

impl Host {
    fn table_mut(&mut self, id: TableId) -> &mut Table {
        if id == TABLE {
            self.table.as_mut().expect("catalog table installed")
        } else {
            &mut self
                .other_tables
                .iter_mut()
                .find(|(other, _)| *other == id)
                .expect("catalog table installed")
                .1
        }
    }

    fn schema_mut(&mut self, db: DbId) -> &mut Schema {
        if db == DbId::MAIN {
            &mut self.schema
        } else {
            &mut self.extra_schemas[db.index() - 1]
        }
    }

    fn publish_loaded_table(&mut self, db: DbId, table: Table) -> DbResult<TableId> {
        let id = if self.table.is_none() {
            TABLE
        } else {
            self.other_tables.try_reserve(1)?;
            let last = self.other_tables.iter().map(|(id, _)| id.0).max();
            TableId(last.unwrap_or(TABLE.0).max(TABLE.0) + 1)
        };
        self.schema_mut(db)
            .tables
            .insert(table.name.clone(), Some(id))
            .map_err(|(error, _)| error)?;
        if id == TABLE {
            self.table = Some(table);
        } else {
            self.other_tables.push((id, table));
        }
        Ok(id)
    }

    fn publish_loaded_index(&mut self, db: DbId, index: Index) -> DbResult<()> {
        let SchemaRoot::Page(root) = index.root else {
            panic!("expected a stored index root");
        };
        let id = IndexId(root);
        self.schema_mut(db)
            .indexes
            .insert(index.name.clone(), Some(id))
            .map_err(|(error, _)| error)?;
        self.table_mut(index.table).indexes.push(id);
        self.other_indexes.push((id, index));
        Ok(())
    }
}

impl CompileHost for Host {
    fn connection(&self) -> ConnectionView<'_> {
        ConnectionView {
            id: ConnectionId(1),
            databases: &self.databases,
            encoding: Encoding::Utf8,
            flags: self.rename_flags.as_ref().map_or(self.flags, |flags| flags.get()),
            db_flags: self.db_flags,
            disabled_optimizations: 0,
            limits: &self.limits,
            schema_load: &self.init,
            in_autocommit: true,
            open_state: OpenState::Open,
        }
    }

    fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
        if let (Some(flags), Some(error)) = (&self.rename_flags, &self.rename_catalog_error) {
            let dqs = ConnectionFlags::DQS_DDL.union(ConnectionFlags::DQS_DML);
            assert!(!flags.get().intersects(dqs), "DDL callbacks must see DQS disabled");
            return Err(error.clone());
        }
        if db == DbId::MAIN {
            return Ok(CatalogSchema {
                id: SCHEMA,
                schema: &self.schema,
                shared_cache: self.shared_cache,
            });
        }
        let schema = self
            .extra_schemas
            .get(db.index() - 1)
            .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "database was detached"))?;
        Ok(CatalogSchema {
            id: self.databases[db.index()].schema,
            schema,
            shared_cache: false,
        })
    }

    fn probe_schema_cookie(&mut self, db: DbId, expected: i32) -> DbResult<bool> {
        let Some(live) = self.live_schema_cookie else {
            return Err(DbError::new(ResultCode::INTERNAL, "unexpected schema-cookie probe"));
        };
        assert_eq!(db, DbId::MAIN);
        assert_eq!(expected, self.schema.cookie);
        self.schema_cookie_probes.push(db);
        if live != expected {
            self.schema.flags.remove(SchemaFlags::LOADED);
        }
        Ok(live == expected)
    }

    fn table(&self, id: TableId) -> DbResult<&Table> {
        if id == TABLE {
            return Ok(self.table.as_ref().expect("catalog table installed"));
        }
        Ok(&self
            .other_tables
            .iter()
            .find(|(other, _)| *other == id)
            .expect("catalog table installed")
            .1)
    }

    fn cache_view_columns(
        &mut self,
        db: DbId,
        view: TableId,
        columns: Vec<Column>,
        propagated_flags: TableFlags,
    ) -> DbResult<()> {
        let count = u16::try_from(columns.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many view columns"))?;
        let table = self.table_mut(view);
        assert!(table.is_view());
        table.columns = columns;
        table.non_virtual_columns = count;
        table.flags.insert(propagated_flags);
        self.schema_mut(db).flags.insert(SchemaFlags::UNRESET_VIEWS);
        Ok(())
    }

    fn raise_table_row_estimate(&mut self, db: DbId, id: TableId, minimum: LogEst) -> DbResult<()> {
        assert_eq!((db, id), (DbId::MAIN, TABLE));
        let table = self.table.as_mut().expect("catalog table installed");
        table.row_estimate = table.row_estimate.max(minimum);
        Ok(())
    }

    fn index(&self, id: IndexId) -> DbResult<&Index> {
        if id == INDEX {
            Ok(self.index.as_ref().expect("catalog index installed"))
        } else {
            let (_, index) = self
                .other_indexes
                .iter()
                .find(|(other, _)| *other == id)
                .expect("catalog index installed");
            Ok(index)
        }
    }

    fn index_key_info(
        &mut self,
        _: &mut Parse<'_>,
        db: DbId,
        id: IndexId,
    ) -> DbResult<Arc<KeyInfo>> {
        let encoding = self.connection().encoding;
        let schema = if db == DbId::MAIN {
            &mut self.schema
        } else {
            &mut self.extra_schemas[db.index() - 1]
        };
        let index = if id == INDEX {
            self.index.as_mut().expect("catalog index installed")
        } else {
            let (_, index) = self
                .other_indexes
                .iter_mut()
                .find(|(other, _)| *other == id)
                .expect("catalog index installed");
            index
        };
        let installed = schema.indexes.find(&index.name) == Some(&id);
        index
            .build_key_info(
                installed,
                encoding,
                &mut self.collation_registry,
                |registry, enc, name| {
                    self.collation_requests += 1;
                    if let Some(generation) = self.callback_generation {
                        schema.generation = generation;
                    }
                    if self.supply_index_collation {
                        registry.register(CollSeq {
                            name: name.into(),
                            encoding: enc,
                            compare: Some(Box::new(|left, right| right.cmp(left))),
                            aligned: false,
                            destructor: None,
                        })?;
                    }
                    Ok(())
                },
            )
            .map(Arc::new)
    }

    fn trigger(&self, id: TriggerId) -> DbResult<&Trigger> {
        assert_eq!(id, TRIGGER);
        Ok(self.installed_trigger.as_ref().expect("catalog trigger installed"))
    }

    fn foreign_key_id(&self, db: DbId, child: TableId, ordinal: usize) -> DbResult<ForeignKeyId> {
        assert_eq!((child, ordinal), (TABLE, 0));
        assert_eq!(self.schema(db)?.id, self.table(child)?.schema);
        Ok(FK)
    }

    fn foreign_key(&self, db: DbId, id: ForeignKeyId) -> DbResult<&FKey> {
        assert_eq!(id, FK);
        assert_eq!(self.schema(db)?.id, self.table(TABLE)?.schema);
        if let Some(key) = &self.fk {
            return Ok(key);
        }
        let TableKind::Ordinary { foreign_keys, .. } = &self.table(TABLE)?.kind else {
            panic!("expected an ordinary child table");
        };
        Ok(foreign_keys.first().expect("live key installed"))
    }

    fn foreign_key_action_trigger(&self, db: DbId, trigger: TriggerId) -> DbResult<Arc<Trigger>> {
        assert_eq!(db, DbId::MAIN);
        Ok(Arc::clone(
            &self
                .fk_triggers
                .iter()
                .find(|(id, _)| *id == trigger)
                .expect("action trigger installed")
                .1,
        ))
    }

    fn cache_foreign_key_action(
        &mut self,
        db: DbId,
        id: ForeignKeyId,
        event: TriggerOp,
        trigger: Trigger,
    ) -> DbResult<()> {
        assert_eq!((db, id), (DbId::MAIN, FK));
        let slot =
            &mut self.fk.as_mut().unwrap().action_triggers[usize::from(event == TriggerOp::Update)];
        assert!(slot.is_none());
        let id = TriggerId(self.next_fk_trigger);
        self.next_fk_trigger += 1;
        self.fk_triggers.push((id, Arc::new(trigger)));
        *slot = Some(id);
        Ok(())
    }

    fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
        panic!("unexpected statistics lookup")
    }

    fn mark_table_for_reanalysis(&mut self, table: TableId) -> DbResult<()> {
        self.table_mut(table)
            .flags
            .insert(TableFlags::MAYBE_REANALYZE);
        Ok(())
    }

    fn schema_load_row(&self) -> DbResult<SchemaLoadRow<'_>> {
        Ok(self.schema_row.expect("unexpected schema row query"))
    }

    fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()> {
        match object {
            SchemaObject::Table(table) => {
                self.publish_loaded_table(db, table)?;
            }
            SchemaObject::Trigger(trigger) => {
                assert_eq!(Some(db), self.init.db);
                self.installed_trigger = Some(trigger);
            }
            SchemaObject::Index(index) => self.publish_loaded_index(db, index)?,
        }
        Ok(())
    }

    fn install_schema_table_with_indexes(
        &mut self,
        db: DbId,
        draft_id: TableId,
        table: Table,
        indexes: Vec<Index>,
    ) -> DbResult<TableId> {
        if let Some(install) = self.schema_table_install {
            return install(self, db, draft_id, table, indexes);
        }
        assert!(indexes.is_empty(), "unexpected bundled indexes");
        let is_sequence = table.name.as_ref() == b"sqlite_sequence";
        let id = self.publish_loaded_table(db, table)?;
        if is_sequence {
            self.schema_mut(db).sequence_table = Some(id);
        }
        Ok(id)
    }

    fn install_schema_virtual_table(
        &mut self,
        db: DbId,
        table: Table,
        shadows: &[TableId],
    ) -> DbResult<()> {
        for &id in shadows {
            assert!(self.table(id)?.is_ordinary());
            assert_eq!(self.table(id)?.schema, table.schema);
        }
        self.publish_loaded_table(db, table)?;
        for &id in shadows {
            let shadow = if id == TABLE {
                self.table.as_mut().unwrap()
            } else {
                let (_, shadow) = self
                    .other_tables
                    .iter_mut()
                    .find(|(other, _)| *other == id)
                    .expect("shadow table installed");
                shadow
            };
            shadow.flags.insert(TableFlags::SHADOW);
        }
        Ok(())
    }

    fn mark_orphaned_temp_trigger(&mut self) -> DbResult<()> {
        assert_eq!(self.init.db, Some(DbId::TEMP));
        self.init.orphan_trigger = true;
        Ok(())
    }

    fn retained_binding(
        &self,
        statement: StatementId,
        parameter: NonZeroU32,
    ) -> DbResult<Option<&Mem<'_>>> {
        assert_eq!((statement, parameter), (OLD, NonZeroU32::MIN));
        self.binding_reads.set(self.binding_reads.get() + 1);
        Ok(self.binding.as_ref())
    }

    fn find_function(
        &self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
        prefer_builtin: bool,
    ) -> FunctionResolution<'_> {
        self.lookup_preference.borrow_mut().push(prefer_builtin);
        if let Some((function, _)) = &self.fixed_arity_overload {
            if function.name.eq_ignore_ascii_case(name)
                && function.arity == arity
                && function.encoding == encoding
            {
                return FunctionResolution::Callable(function);
            }
        }
        match &self.function {
            Some((function, _))
                if function.name.eq_ignore_ascii_case(name)
                    && (function.arity == -1 || function.arity == arity)
                    && function.encoding == encoding =>
            {
                if function.is_callable() {
                    FunctionResolution::Callable(function)
                } else {
                    FunctionResolution::Disabled(function)
                }
            }
            _ => FunctionResolution::Missing,
        }
    }

    fn function_id(&self, function: &FuncDef) -> DbResult<FunctionId> {
        if let Some((overload, id)) = &self.fixed_arity_overload {
            if Arc::ptr_eq(&function.name, &overload.name) {
                return Ok(*id);
            }
        }
        let (definition, id) = self.function.as_ref().expect("host selected a definition");
        assert!(Arc::ptr_eq(&function.name, &definition.name));
        id.clone()
    }

    fn attachment_function(&self, _: bool) -> DbResult<Arc<FuncDef>> {
        self.attachment.clone().ok_or_else(|| {
            DbError::new(ResultCode::INTERNAL, "attachment function not configured")
        })
    }

    fn collations(&mut self) -> &mut dyn CollationHost {
        self.ddl_collations
            .as_deref_mut()
            .expect("unexpected collation lookup")
    }

    fn comparison_collation(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ComparisonCollation<'_>> {
        if let Some(registers) = self.comparison_registers {
            assert_eq!(parse.registers, registers);
        }
        assert_eq!(expr.op, ExprOp::Token(syntax::parse::TK_EQ));
        if self.lookup_explicit_comparison_collations {
            if let Some(operand) = [&expr.left, &expr.right]
                .into_iter()
                .filter_map(Option::as_deref)
                .find(|operand| operand.flags.contains(ExprFlags::COLLATE))
            {
                self.collations().expr_coll_seq(parse, operand)?;
            }
        }
        let collation = crate::delete::tests::test_comparison_collation(expr);
        Ok(ComparisonCollation {
            name: collation.name,
            encoding: collation.encoding,
            is_builtin_binary: collation.name == b"BINARY" && !self.replace_binary,
        })
    }

    fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
        self
    }

    fn has_authorizer(&self) -> bool {
        !self.authorizer_suspended
            && (self.callback_generation.is_some()
                || self.authorizer_actions.is_some()
                || !self.empty_read_responses.is_empty()
                || self.reindex_authorizer.is_some()
                || self.ignored_virtual_rowids.is_some()
                || self.deny_function.is_some()
                || self.action_response.is_some()
                || !self.function_responses.is_empty())
    }

    fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
        if let Some(actions) = &mut self.authorizer_actions {
            actions.push(request.action);
        }
        if let Some(generation) = self.callback_generation {
            self.schema.generation = generation;
        }
        if let Some((action, response)) = &self.action_response {
            if request.action == *action {
                assert_eq!(request.context, self.expected_auth_context);
                return response.clone();
            }
        }
        if !self.empty_read_responses.is_empty()
            && request.action == crate::auth::SQLITE_READ
            && request.detail2 == Some(b"")
        {
            let name = request.detail1.expect("a table read has a name");
            self.empty_reads.push(name.into());
            if let Some((_, response)) = self
                .empty_read_responses
                .iter()
                .find(|(table, _)| *table == name)
            {
                return response.clone();
            }
        }
        if self.deny_action == Some(request.action) {
            assert_eq!(request.context, self.expected_auth_context);
            return Ok(AuthorizerDecision::Deny);
        }
        if request.action == 23 && request.detail1 == Some(b"v") && request.detail2 == Some(b"ROWID") {
            if let Some(count) = &mut self.ignored_virtual_rowids {
                *count += 1;
                return Ok(AuthorizerDecision::Ignore);
            }
        }
        if request.action == 27 {
            if let Some(authorize) = self.reindex_authorizer {
                assert_eq!(request.database, Some(b"aux".as_slice()));
                let name = request.detail1.unwrap();
                self.reindex_checks.push(name.into());
                return authorize(name);
            }
        }
        if request.action == crate::auth::SQLITE_FUNCTION {
            if let Some((name, decision)) = self.function_responses.pop_front() {
                assert_eq!(request.detail2, Some(name));
                return Ok(decision);
            }
            if self.deny_function.is_some() && request.detail2 == self.deny_function {
                if self.expected_auth_context.is_some() {
                    assert_eq!(request.context, self.expected_auth_context);
                }
                if self.allow_function_calls != 0 {
                    self.allow_function_calls -= 1;
                    return Ok(AuthorizerDecision::Allow);
                }
                return Ok(AuthorizerDecision::Deny);
            }
        }
        Ok(AuthorizerDecision::Allow)
    }

    fn has_preupdate_hook(&self) -> DbResult<bool> {
        Ok(self.preupdate_hook)
    }

    fn locate_eponymous_table(&mut self, name: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
        if let Some(Ok(Some((_, table)))) = &self.eponymous_lookup {
            assert_eq!(name, self.table(*table)?.name.as_ref());
        } else {
            assert_eq!(name, self.eponymous_name.unwrap_or(b"v"));
        }
        if let Some(generation) = self.callback_generation {
            self.schema.generation = generation;
        }
        self.eponymous_lookup
            .take()
            .expect("unexpected module lookup")
    }

    fn connect_vtab(&mut self, _: &mut Parse<'_>, table: TableId) -> DbResult<VirtualTableId> {
        assert_eq!(table, TABLE);
        if let Some(instance) = self.instance {
            return Ok(instance);
        }
        self.vtab_calls.push(VtabCall::Connect(table));
        if let Some(error) = &self.connect_failure {
            return Err(error.clone());
        }
        if self.reentrant_prepare {
            let prepared = prepare_first(b"SELECT 1", self, options());
            prepared.result.map_err(|error| error.error)?;
            self.reentrant_prepares += 1;
        }
        if let Some(generation) = self.callback_generation {
            self.schema.generation = generation;
        }
        let table = self.table.as_mut().expect("virtual table installed");
        table.columns.push(Column {
            name: b"value".as_slice().into(),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Integer,
            not_null: ConflictAction::None,
            size_estimate: 0,
            name_hash: core::util::str_i_hash(Some(b"value")),
            default_index: None,
            flags: Default::default(),
        });
        table.non_virtual_columns = 1;
        self.instance = Some(INSTANCE);
        Ok(INSTANCE)
    }

    fn vtab_risk(&self, instance: VirtualTableId) -> DbResult<VtabRisk> {
        assert_eq!(self.instance, Some(instance));
        self.vtab_risk
            .clone()
            .expect("unexpected virtual-table risk lookup")
    }

    fn vtab_has_update(&self, instance: VirtualTableId) -> DbResult<bool> {
        assert_eq!(self.instance, Some(instance));
        Ok(self.vtab_writable)
    }

    fn vtab_has_rename(&self, instance: VirtualTableId) -> DbResult<bool> {
        assert_eq!(self.instance, Some(instance));
        self.vtab_rename.clone().expect("unexpected rename lookup")
    }

    fn vtab_shadow_name(&mut self, db: DbId, table: TableId, suffix: &[u8]) -> DbResult<bool> {
        assert_eq!((db, table), (DbId::MAIN, TABLE));
        self.vtab_shadow_queries.push(suffix.into());
        if let Some(generation) = self.callback_generation {
            self.schema.generation = generation;
        }
        Ok(suffix == b"data_extra")
    }

    fn vtab_module_shadow_name(&mut self, module: &[u8], suffix: &[u8]) -> DbResult<bool> {
        assert_eq!(module, b"mod");
        if self.shadow_module_version.is_some_and(|version| version >= 3) {
            self.vtab_shadow_queries.push(suffix.into());
            Ok(suffix == b"data_extra")
        } else {
            Ok(false)
        }
    }

    fn read_only_shadow_tables(&self) -> DbResult<bool> {
        self.shadow_read_only
            .clone()
            .expect("unexpected shadow-table policy query")
    }

    fn shadow_table_name(&mut self, db: DbId, name: &[u8]) -> DbResult<bool> {
        self.shadow_name_calls.push((db, name.into()));
        if let Some(generation) = self.callback_generation {
            self.schema.generation = generation;
        }
        self.shadow_name.expect("unexpected shadow-name query")(db, name)
    }

    fn best_index(
        &mut self,
        instance: VirtualTableId,
        _: VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        assert_eq!(self.instance, Some(instance));
        self.planned_instance = Some(instance);
        Ok(VtabPlan {
            usage: Vec::new(),
            index_number: 41,
            index_string: None,
            order_consumed: false,
            estimated_cost: 6.0,
            estimated_rows: 3,
            unique: false,
            explain_index_hex: false,
        })
    }

    fn best_index_scoped(
        &mut self,
        instance: VirtualTableId,
        attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<VtabPlan> {
        assert_eq!(self.instance, Some(instance));
        self.vtab_calls.push(VtabCall::BestIndex(instance));
        self.planned_instance = Some(instance);
        self.scoped_index.expect("unexpected scoped planning")(self, attempt)
    }

    fn vtab_function_constraint(
        &mut self,
        name: &[u8],
        arity: i16,
        column: &Expr,
    ) -> DbResult<i32> {
        assert_eq!((name, arity), (&b"CuStOm"[..], 2));
        assert_eq!(column.op, ExprOp::Column);
        assert!(matches!(column.detail, ExprDetail::Table(Some(TABLE))));
        assert_eq!(self.instance, Some(INSTANCE));
        self.function_constraint
            .take()
            .expect("unexpected virtual-table function constraint lookup")
    }

    fn vtab_overload_function(
        &mut self,
        original: &FuncDef,
        arity: i16,
        argument: &Expr,
    ) -> DbResult<Option<FuncDef>> {
        assert_eq!(original.name.as_ref(), b"custom");
        assert_eq!((original.arity, arity), (-1, 2));
        assert_eq!(argument.op, ExprOp::Column);
        assert!(matches!(argument.detail, ExprDetail::Table(Some(TABLE))));
        assert_eq!(self.instance, Some(INSTANCE));
        self.scalar_overload
            .take()
            .expect("unexpected virtual scalar lookup")
    }

    fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
        self.schema_reads += 1;
        self.schema_read_error.clone().map_or(Ok(()), Err)
    }

    fn pragma_file_control(
        &mut self,
        db: DbId,
        name: &[u8],
        _: Option<&[u8]>,
    ) -> DbResult<std::ops::ControlFlow<Option<Box<[u8]>>>> {
        assert_eq!(db, DbId::MAIN);
        assert!(matches!(
            name,
            b"table_info" | b"integrity_check" | b"quick_check"
        ));
        Ok(std::ops::ControlFlow::Continue(()))
    }

    fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
        assert!(!self.extra_schemas.is_empty(), "unexpected temp open");
        self.temp_opens += 1;
        Ok(())
    }

    fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
        panic!("unexpected encoding change")
    }

    fn set_connection_flags(&mut self, set: ConnectionFlags, clear: ConnectionFlags) -> DbResult<()> {
        if let Some(flags) = &self.rename_flags {
            let mut value = flags.get();
            value.remove(clear);
            value.insert(set);
            flags.set(value);
        } else {
            self.flags.remove(clear);
            self.flags.insert(set);
        }
        Ok(())
    }

    fn suspend_rename_dqs(&mut self) -> DbResult<crate::alter::RenameDqsGuard> {
        if let Some(error) = &self.rename_dqs_error {
            return Err(error.clone());
        }
        let flags = Rc::clone(self.rename_flags.as_ref().unwrap());
        let previous = flags.get();
        let mut temporary = previous;
        temporary.remove(ConnectionFlags::DQS_DDL.union(ConnectionFlags::DQS_DML));
        flags.set(temporary);
        Ok(crate::alter::RenameDqsGuard::new(move || flags.set(previous)))
    }

    fn sql_host(&mut self) -> &mut dyn SqlHost {
        panic!("nested SQL must not enter SqlHost")
    }
}

impl DiagnosticHost for Host {
    fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
        parse.errors += 1;
        parse.error = Some(error);
    }

    fn record_error_byte_offset(&mut self, offset: Option<usize>) {
        self.error_offset = offset.map_or(ErrorOffset::Unknown, ErrorOffset::Located);
    }

    fn record_error_offset_of_expr(&mut self, expr: &Expr) {
        sqlite3_record_error_offset_of_expr(&mut self.error_offset, expr);
    }

    fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode {
        unreachable!()
    }
    fn corrupt_error(&mut self, _: u32) -> ResultCode {
        unreachable!()
    }
    fn misuse_error(&mut self, _: u32) -> ResultCode {
        unreachable!()
    }
    fn cantopen_error(&mut self, _: u32) -> ResultCode {
        unreachable!()
    }
    fn progress_check(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
        if std::mem::take(&mut self.interrupt_planning) {
            core::util::progress_check(parse, &Default::default(), Some((1, &mut || true)))
        } else {
            Ok(())
        }
    }
    fn error_to_parser(&mut self, _: &mut Parse<'_>, _: ResultCode) -> ResultCode {
        unreachable!()
    }
    fn err_str(&self, _: ResultCode) -> &'static str {
        unreachable!()
    }
    fn error(&mut self, _: ResultCode) {
        unreachable!()
    }
    fn error_clear(&mut self) {
        unreachable!()
    }
    fn error_with_msg(&mut self, _: DbError) {
        unreachable!()
    }
    fn system_error(&mut self, _: ResultCode) {
        unreachable!()
    }
    fn api_exit(&mut self, _: ResultCode) -> ResultCode {
        unreachable!()
    }
}

struct OnFinish<F>(F);

impl<F> CompileActions for OnFinish<F>
where
    F: FnMut(&mut CompileContext<'_, '_, '_>) -> Result<(), ParseError>,
{
    type Value<'sql> = ();

    fn reduce<'sql>(
        &mut self,
        context: &mut CompileContext<'_, 'sql, '_>,
        reduction: Reduction<'sql>,
        _: &mut [StackEntry<'sql, ()>],
    ) -> Result<Minor<'sql, ()>, ParseError> {
        if reduction.rule == Rule::FINISH_STATEMENT {
            (self.0)(context)?;
        }
        Ok(Minor::Empty)
    }
}

fn on_finish(
    action: impl FnMut(&mut CompileContext<'_, '_, '_>) -> Result<(), ParseError>,
) -> impl CompileActions {
    OnFinish(action)
}

fn table(name: &[u8], kind: TableKind) -> Table {
    Table {
        name: name.into(),
        columns: Vec::new(),
        indexes: Vec::new(),
        affinities: Vec::new(),
        checks_or_view_column_names: Default::default(),
        root: SchemaRoot::Page(5),
        flags: TableFlags::default(),
        integer_primary_key_column: None,
        non_virtual_columns: 0,
        row_estimate: 0,
        row_size_estimate: 0,
        key_conflict: ConflictAction::None,
        kind,
        triggers: Vec::new(),
        schema: SCHEMA,
        column_hashes: [0; 16],
    }
}

fn ordinary_table() -> Table {
    table(
        b"t",
        TableKind::Ordinary {
            add_column_offset: 0,
            foreign_keys: Vec::new(),
            defaults: Default::default(),
        },
    )
}

fn virtual_table_host() -> Host {
    Host {
        table: Some(table(
            b"v",
            TableKind::Virtual {
                arguments: vec![Box::from(&b"virtual_module"[..])],
            },
        )),
        ..Host::default()
    }
}

fn catalog_virtual_table() -> Host {
    let mut host = with_attached_schemas(virtual_table_host());
    host.limits = core::sqlitelimit::HARD_LIMITS;
    host.schema.tables.insert(b"v".as_slice().into(), Some(TABLE)).unwrap();
    host.vtab_risk = Some(Ok(VtabRisk::Low));
    host
}

pub(crate) fn virtual_constraint_ops(sql: &[u8]) -> Vec<u8> {
    let mut host = catalog_virtual_table();
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host.scoped_index = Some(|host, attempt| {
        let constraints = attempt.request().constraints;
        host.vtab_constraint_ops
            .extend(constraints.iter().map(|constraint| constraint.op));
        let mut plan = host.best_index(INSTANCE, empty_vtab_request())?;
        plan.usage
            .resize(constraints.len(), VtabConstraintUse::default());
        Ok(plan)
    });
    program(prepare_first(sql, &mut host, options()));
    assert_eq!(host.planned_instance, Some(INSTANCE));
    host.vtab_constraint_ops
}

fn with_attached_schemas(mut host: Host) -> Host {
    host.databases = [b"main".as_slice(), b"temp", b"aux"]
        .into_iter()
        .enumerate()
        .map(|(slot, name)| Db {
            schema_name: name.into(),
            schema: SchemaId(SCHEMA.0 + slot as u32),
            btree: None,
            safety_level: 0,
            explicit_synchronous: false,
        })
        .collect();
    host.extra_schemas = vec![Schema::default(), Schema::default()];
    host
}

fn options() -> CompileOptions<'static> {
    CompileOptions {
        parser: ParseOptions {
            prep_flags: PREPARE_SAVESQL | SQLITE_PREPARE_DONT_LOG,
            ..ParseOptions::default()
        },
        ..CompileOptions::default()
    }
}

fn halt(context: &mut CompileContext<'_, '_, '_>) -> Result<(), ParseError> {
    context.with_vdbe(|draft| draft.code().emit_op0(Opcode::Halt))?;
    Ok(())
}

fn program(output: CompileOutput<'_>) -> PreparedCode {
    let CompileStatement::Program(code) = output.result.unwrap() else {
        panic!("expected compiled bytecode");
    };
    code
}

#[derive(Default)]
struct LiteralVmHost(core::sqliteint::InterruptFlag);

impl vm::vdbe::VmHost for LiteralVmHost {
    fn interrupt_flag(&self) -> &core::sqliteint::InterruptFlag {
        &self.0
    }

    fn trigger_counters(&self) -> vm::vdbe::TriggerCounters {
        vm::vdbe::TriggerCounters::default()
    }

    fn publish_trigger_changes(&mut self, _: i64) {
        panic!("unexpected trigger")
    }

    fn restore_trigger_counters(&mut self, _: vm::vdbe::TriggerCounters) {
        panic!("unexpected trigger")
    }

    fn finish_statement(&mut self, _: HaltContext<'_>) -> vm::vdbe::HaltOutcome {
        vm::vdbe::HaltOutcome::Complete
    }

    fn expire_statements(&mut self, _: bool, _: bool) -> DbResult<()> {
        Ok(())
    }
}

fn assert_integer_row(code: PreparedCode, expected: &[i64]) {
    let mut host = LiteralVmHost::default();
    let mut ready = code.into_ready(&host).unwrap();
    let vm::vdbe::Step::Row(row) = ready.vm.step(&mut host).unwrap() else {
        panic!("expected result row");
    };
    assert_eq!(row.len(), expected.len());
    for (cell, &integer) in row.iter().zip(expected) {
        assert_eq!(cell.as_integer(), Some(integer));
    }
    assert!(matches!(ready.vm.step(&mut host).unwrap(), vm::vdbe::Step::Done));
}

fn subquery_collations(replace_binary: bool) -> crate::expr::ast_affinity::tests::Host {
    let mut collations = crate::expr::ast_affinity::tests::Host::default();
    collations
        .registry
        .register(CollSeq {
            name: b"BINARY".as_slice().into(),
            encoding: Encoding::Utf8,
            aligned: false,
            compare: Some(Box::new(move |left, right| {
                if replace_binary {
                    core::util::str_i_cmp(left, right).cmp(&0)
                } else {
                    left.cmp(right)
                }
            })),
            destructor: None,
        })
        .unwrap();
    collations
}

fn subquery_host(replace_binary: bool) -> Host {
    Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        ddl_collations: Some(Box::new(subquery_collations(replace_binary))),
        replace_binary,
        ..Host::default()
    }
}

#[test]
fn in_select_keeps_intrinsic_binary_when_neither_operand_has_collation() {
    use crate::select::resolve_aggregate::tests::run_ephemeral_row;
    let code = program(prepare_first(
        b"SELECT 'a' IN (SELECT 'A'), 'a' IN (SELECT 'A' COLLATE BINARY), \
                 ('a',NULL) IN (SELECT 'A',1), ('a' COLLATE BINARY,NULL) IN (SELECT 'A',1);",
        &mut subquery_host(true),
        options(),
    ));
    assert_eq!(
        run_ephemeral_row(code.program, true),
        vec![
            Value::Integer(0),
            Value::Integer(1),
            Value::Integer(0),
            Value::Null,
        ],
    );
}

#[test]
fn execute_in_and_scalar_subqueries() {
    use crate::select::resolve_aggregate::tests::run_ephemeral_row;
    let code = program(prepare_first(
        b"SELECT (SELECT 1 WHERE 0) IN (2,3,4), (SELECT 1 WHERE 0) IN (SELECT 2 WHERE 0), \
                 (NULL,2) IN (SELECT 0,1 UNION ALL SELECT 1,2), \
                 (SELECT DISTINCT 7 FROM (VALUES (1),(2)) LIMIT 1 OFFSET 1);",
        &mut subquery_host(false),
        options(),
    ));
    assert_eq!(
        run_ephemeral_row(code.program, false),
        vec![Value::Null, Value::Integer(0), Value::Null, Value::Null],
    );
}

#[test]
fn subquery_reemission_reuses_completed_bodies_but_not_distinct_occurrences() {
    use crate::actions::CompilerActions;
    use crate::expr::analysis_subqueries::assign_occurrence;
    use crate::expr::ast_affinity::{expr_alloc, expr_list_append};
    use crate::expr::emit::ExprEmitter;
    use crate::select::resolve_aggregate::tests::run_ephemeral_row;
    use core::sqliteint::{ExprArguments, ExprList, ExprLiteral, Select, SelectFlags};
    use std::{num::NonZeroU16, sync::atomic::AtomicI64};
    use syntax::parse::{TK_FUNCTION, TK_IN, TK_INTEGER, TK_SELECT};

    fn select(value: Expr, flags: SelectFlags) -> Select {
        let mut result = ExprList::default();
        expr_list_append(&mut result, value).unwrap();
        Select {
            result,
            flags,
            ..Select::default()
        }
    }

    let node = |op| Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0));
    let integer = |n| {
        let mut expr = node(TK_INTEGER);
        expr.literal = ExprLiteral::Integer(n);
        expr.flags.insert(ExprFlags::INT_VALUE.union(ExprFlags::LEAF));
        expr
    };
    let tick = || {
        expr_alloc(
            ExprOp::Token(TK_FUNCTION),
            Some(Token { bytes: b"tick", offset: 0 }),
            false,
        )
        .unwrap()
    };
    let calls = Arc::new(AtomicI64::new(0));
    let callback_calls = Arc::clone(&calls);
    let mut host = subquery_host(false);
    host.function = Some((
        FuncDef {
            name: Arc::from(b"tick".as_slice()),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Scalar(Arc::new(move |ctx, _| {
                ctx.set_result(Value::Integer(
                    callback_calls.fetch_add(1, Ordering::Relaxed) + 1,
                ));
            })),
            destructor: None,
        },
        Ok(FunctionId(1)),
    ));

    assert_integer_row(
        program(prepare_first(
            b"SELECT (SELECT tick()), (SELECT tick());",
            &mut host,
            options(),
        )),
        &[1, 2],
    );
    assert_eq!(calls.swap(0, Ordering::Relaxed), 2);

    let mut lower_split_scalar = on_finish(|ctx| {
        let mut services = CompilerActions::default();
        let mut scalar = node(TK_SELECT);
        scalar.arguments = ExprArguments::Select(Box::new(select(tick(), SelectFlags::default())));
        let first = ctx.project_select_row(&scalar, NonZeroU16::MIN)?;
        let distinct = ctx.project_select_row(&scalar, NonZeroU16::MIN)?;
        let base = ctx.alloc_registers(NonZeroU32::new(3).unwrap())?;
        for (i, (depth, projection)) in [(0, &first[0]), (1, &first[0]), (1, &distinct[0])]
            .into_iter()
            .enumerate()
        {
            ctx.with_parse(|parse| {
                parse.within_right_join_subroutine = depth;
                Ok(())
            })?;
            ExprEmitter::new(ctx, &mut services)
                .expr_code(Some(projection), Register(base.0 + i as u32))?;
        }
        ctx.with_vdbe(|vdbe| {
            vdbe.set_num_columns(3)?;
            vdbe.code().emit_op2(Opcode::ResultRow, base.0 as i32, 3)
        })?;
        halt(ctx)
    });
    let code = program(compile_first(b"SELECT 1;", &mut host, options(), &mut lower_split_scalar));
    assert_integer_row(code, &[1, 1, 2]);
    assert_eq!(calls.swap(0, Ordering::Relaxed), 2);

    let mut lower_in = on_finish(|ctx| {
        let mut services = CompilerActions::default();
        let mut all = node(TK_IN);
        all.left = Some(Box::new(integer(1)));
        all.arguments = ExprArguments::Select(Box::new(select(tick(), SelectFlags::ALL)));
        assign_occurrence(&mut all, ExprId(0))?;
        let mut list = node(TK_IN);
        list.left = Some(Box::new(integer(1)));
        let mut items = ExprList::default();
        for n in 1..=3 {
            expr_list_append(&mut items, integer(n))?;
        }
        list.arguments = ExprArguments::List(items);
        assign_occurrence(&mut list, ExprId(1))?;
        let base = ctx.alloc_registers(NonZeroU32::new(4).unwrap())?;
        for (i, expr) in [&all, &all, &list, &list].into_iter().enumerate() {
            ExprEmitter::new(ctx, &mut services)
                .expr_code(Some(expr), Register(base.0 + i as u32))?;
        }
        ctx.with_vdbe(|vdbe| {
            vdbe.set_num_columns(4)?;
            vdbe.code().emit_op2(Opcode::ResultRow, base.0 as i32, 4)
        })?;
        halt(ctx)
    });
    let code = program(compile_first(b"SELECT 1;", &mut host, options(), &mut lower_in));
    assert_eq!(
        code.program
            .instructions()
            .iter()
            .filter(|op| op.opcode == Opcode::OpenDup)
            .count(),
        2
    );
    assert_eq!(run_ephemeral_row(code.program, false), vec![Value::Integer(1); 4]);
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

#[test]
fn prepare_runs_native_sql_reductions_and_the_statement_epilogue() {
    let mut host = crate::delete::tests::Host::new();
    let output = prepare_first(b"SELECT 40 + 2 AS answer; SELECT 99;", &mut host, options());
    assert_eq!(output.tail, b" SELECT 99;");
    let code = program(output);
    assert_eq!(code.columns.name(0, vm::vdbeaux::part_01::ColumnNameSlot::Name), Some(b"answer".as_slice()));
    assert_integer_row(code, &[42]);
}

#[test]
fn prepare_folds_unary_plus_before_negating_the_minimum_integer() {
    let code = program(prepare_first(
        b"SELECT -+9223372036854775808, + +1, - -1;",
        &mut crate::delete::tests::Host::new(),
        options(),
    ));
    let mut host = LiteralVmHost::default();
    let mut ready = code.into_ready(&host).unwrap();
    let vm::vdbe::Step::Row(row) = ready.vm.step(&mut host).unwrap() else {
        panic!("expected result row");
    };
    assert_eq!(row[0].value_ref().unwrap(), ValueRef::Integer(i64::MIN));
    assert_eq!(row[1].value_ref().unwrap(), ValueRef::Integer(1));
    assert_eq!(row[2].value_ref().unwrap(), ValueRef::Integer(1));
}

#[test]
fn compound_values_rhs_preserves_rows_and_counts_as_one_term() {
    let sql = b"WITH q AS (SELECT 1) SELECT 0 UNION ALL VALUES (1),(2);";
    let mut host = crate::delete::tests::Host::new();
    host.limits[4] = 2;
    for (query, expected) in [
        (sql.as_slice(), &[0, 1, 2][..]),
        (
            &b"SELECT 0 UNION ALL VALUES (1),(2),(3 COLLATE BINARY);"[..],
            &[0, 1, 2, 3][..],
        ),
    ] {
        let code = program(prepare_first(query, &mut host, options()));
        let mut vm_host = LiteralVmHost::default();
        let mut ready = code.into_ready(&vm_host).unwrap();
        for &expected in expected {
            let vm::vdbe::Step::Row(row) = ready.vm.step(&mut vm_host).unwrap() else {
                panic!("expected row {expected}");
            };
            assert_eq!(row[0].as_integer(), Some(expected));
        }
        assert!(matches!(ready.vm.step(&mut vm_host).unwrap(), vm::vdbe::Step::Done));
    }

    host.limits[4] = 1;
    let Err(error) = prepare_first(sql, &mut host, options()).result else {
        panic!("the two explicit terms must exceed the limit");
    };
    assert_eq!(error.error.message_bytes(), b"too many terms in compound SELECT");
}

#[test]
fn table_free_select_reads_schema_before_authorization_until_encoding_is_fixed() {
    let error = DbError::new(ResultCode::IOERR, "schema read failed");
    let mut host = Host {
        schema_read_error: Some(error.clone()),
        authorizer_actions: Some(Vec::new()),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    };
    let sql = b"SELECT 1;";
    assert!(matches!(prepare_first(sql, &mut host, options()).result, Err(e) if e.error == error));
    assert_eq!(host.schema_reads, 1);
    assert_eq!(host.authorizer_actions.as_deref(), Some(&[][..]));

    host.db_flags.insert(DbFlags::ENCODING_FIXED);
    assert_integer_row(program(prepare_first(sql, &mut host, options())), &[1]);
    assert_eq!(host.schema_reads, 1);
    assert_eq!(host.authorizer_actions.as_deref(), Some(&[21][..])); // SQLITE_SELECT
}

#[test]
fn attachment_non_root_identifiers_follow_dml_double_quote_setting() {
    let mut host = Host {
        flags: ConnectionFlags::DQS_DML,
        limits: core::sqlitelimit::HARD_LIMITS,
        attachment: Some(Arc::new(FuncDef {
            name: Arc::from(&b"sqlite_attach"[..]),
            arity: 3,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Scalar(Arc::new(|_, _| unreachable!())),
            destructor: None,
        })),
        ..Host::default()
    };
    let sql = b"ATTACH DATABASE (\":memory:\" || '') AS aux;";
    let code = program(prepare_first(sql, &mut host, options()));
    assert!(code.program.instructions().iter().any(|op| op.opcode == Opcode::Concat));

    host.flags = ConnectionFlags::DQS_DDL;
    let Err(error) = prepare_first(sql, &mut host, options()).result else {
        panic!("DQS_DDL alone must not enable an ATTACH expression's double-quoted string");
    };
    assert!(error.error.message_bytes().starts_with(b"no such column: \":memory:\""));
    program(prepare_first(b"ATTACH DATABASE memory AS aux;", &mut host, options()));
}

#[test]
fn create_table_prefix_applies_columns_and_defaults_before_a_syntax_error() {
    let mut host = with_attached_schemas(Host {
        authorizer_actions: Some(Vec::new()),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    let Err(error) =
        prepare_first(b"CREATE TABLE t(a DEFAULT (abs(1)), );", &mut host, options()).result
    else {
        panic!("CREATE TABLE accepted a trailing comma");
    };
    assert_eq!(error.error.message_bytes(), b"near \")\": syntax error");
    assert_eq!(
        host.authorizer_actions.as_deref(),
        Some(&[18, 2, crate::auth::SQLITE_FUNCTION][..]) // INSERT, CREATE_TABLE, FUNCTION
    );

    let Err(error) = prepare_first(b"CREATE TABLE t(a, A, );", &mut host, options()).result else {
        panic!("CREATE TABLE accepted a duplicate column");
    };
    assert_eq!(error.error.message_bytes(), b"duplicate column name: A");
}

#[test]
fn create_table_unknown_options_report_the_original_token_without_an_offset() {
    let mut host = with_attached_schemas(Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    for sql in [
        b"CREATE TABLE t(a) WITHOUT OtHeR;".as_slice(),
        b"CREATE TABLE t(a) STRICT, OtHeR;",
    ] {
        let Err(error) = prepare_first(sql, &mut host, options()).result else {
            panic!("CREATE TABLE accepted an unknown option");
        };
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), b"unknown table option: OtHeR");
        assert_eq!(error.span, None);
        assert_eq!(host.error_offset, ErrorOffset::default());
    }
}

struct AlterTestRuntime(Host, bool);
impl crate::alter::AlterRuntime for AlterTestRuntime {
    fn with_authorizer_suspended_schema<T>(
        &mut self,
        lock_all: bool,
        inspect: impl FnOnce(&mut dyn CompileHost) -> DbResult<T>,
    ) -> DbResult<T> {
        assert_eq!(lock_all, self.1);
        let previous = std::mem::replace(&mut self.0.authorizer_suspended, true);
        let result = inspect(&mut self.0);
        self.0.authorizer_suspended = previous;
        result
    }

    fn with_authorizer_suspended_sql<T>(
        &mut self,
        _: impl FnOnce(&mut dyn SqlHost) -> DbResult<T>,
    ) -> DbResult<T> {
        unreachable!()
    }

    fn has_deferred_foreign_key_violations(&self) -> bool {
        false
    }
}

#[test]
fn stored_ddl_authorizer_scope_covers_reentrant_virtual_table_prepare_and_restores_on_error() {
    use crate::alter::{invoke_alter_scalar, sqlite3_alter_functions};
    use core::sqliteint::FuncDefHash;

    let mut builtins = FuncDefHash::default();
    sqlite3_alter_functions(&mut builtins).unwrap();
    let rename = builtins.overloads(b"sqlite_rename_table").next().unwrap();
    for (sql, valid) in [
        (b"CREATE VIEW vv AS SELECT value FROM v;".as_slice(), true),
        (b"CREATE VIEW vv AS SELECT missing FROM v;", false),
    ] {
        let mut host = with_attached_schemas(virtual_table_host());
        host.schema.tables.insert(b"v".as_slice().into(), Some(TABLE)).unwrap();
        host.limits = core::sqlitelimit::HARD_LIMITS;
        host.flags = ConnectionFlags::ENABLE_VIEW;
        host.vtab_risk = Some(Ok(VtabRisk::Low));
        host.authorizer_actions = Some(Vec::new());
        host.reentrant_prepare = true;
        let mut runtime = AlterTestRuntime(host, true);
        let settings = ValueSettings::default();
        let text = |bytes: &[u8]| Mem::from_value(
            Value::Text { bytes: bytes.to_vec(), encoding: Encoding::Utf8 },
            settings,
        );
        let args = [
            text(b"main"), text(b"view"), text(b"vv"), text(sql), text(b"v"), text(b"new"),
            Mem::from_value(Value::Integer(0), settings),
        ];
        let args = args.iter().map(Mem::callback_value).collect::<Vec<_>>();
        let result = invoke_alter_scalar(&mut runtime, options().parser, rename, &args);
        if valid {
            assert_eq!(result.unwrap(), Some(Value::Text {
                bytes: b"CREATE VIEW vv AS SELECT value FROM \"new\";".to_vec(),
                encoding: Encoding::Utf8,
            }));
        } else {
            assert!(result.unwrap_err().message_bytes().ends_with(b"no such column: missing"));
        }
        assert_eq!(runtime.0.reentrant_prepares, 1);
        assert_eq!(runtime.0.authorizer_actions.as_deref(), Some(&[][..]));
        program(prepare_first(b"SELECT 1", &mut runtime.0, options()));
        assert_eq!(runtime.0.authorizer_actions.as_deref(), Some(&[21][..])); // SQLITE_SELECT
    }
}

#[test]
fn rename_validation_restores_dqs_after_parse_and_host_errors() {
    use crate::alter::{invoke_alter_scalar, sqlite3_alter_functions};
    use core::sqliteint::FuncDefHash;

    let mut builtins = FuncDefHash::default();
    sqlite3_alter_functions(&mut builtins).unwrap();
    let test = builtins.overloads(b"sqlite_rename_test").next().unwrap();
    let original = ConnectionFlags::DQS_DDL.union(ConnectionFlags::DQS_DML)
        .union(ConnectionFlags::ENABLE_VIEW);
    let flags = Rc::new(Cell::new(original));
    let mut runtime = AlterTestRuntime(
        with_attached_schemas(Host {
            rename_flags: Some(Rc::clone(&flags)),
            limits: core::sqlitelimit::HARD_LIMITS,
            ..Host::default()
        }),
        false,
    );
    let invoke = |runtime: &mut AlterTestRuntime, ddl: &[u8]| {
        let settings = ValueSettings::default();
        let text = |bytes: &[u8]| Mem::from_value(
            Value::Text { bytes: bytes.to_vec(), encoding: Encoding::Utf8 }, settings,
        );
        let args = [
            text(b"main"), text(ddl), text(b"table"), text(b"t"),
            Mem::from_value(Value::Integer(0), settings), text(b"after alter"),
            Mem::from_value(Value::Integer(1), settings),
        ];
        let args = args.iter().map(Mem::callback_value).collect::<Vec<_>>();
        invoke_alter_scalar(runtime, options().parser, test, &args)
    };

    assert!(invoke(&mut runtime, b"CREATE TABLE t(").is_err());
    assert_eq!(flags.get(), original);
    assert_eq!(
        invoke(&mut runtime, b"CREATE VIEW t AS SELECT \"quoted text\"").unwrap(),
        Some(Value::Null),
    );
    assert_eq!(flags.get(), original);
    runtime.0.rename_catalog_error = Some(DbError::new(ResultCode::IOERR, "catalog unavailable"));
    let error = invoke(&mut runtime, b"CREATE TABLE t(a)").unwrap_err();
    assert!(error.message_bytes().ends_with(b"catalog unavailable"));
    assert_eq!(flags.get(), original);
    runtime.0.rename_catalog_error = None;
    runtime.0.rename_dqs_error = Some(DbError::new(ResultCode::BUSY, "override unavailable"));
    assert_eq!(invoke(&mut runtime, b"CREATE TABLE t(a)").unwrap_err().code, ResultCode::BUSY);
    assert_eq!(flags.get(), original);
}

#[test]
fn prepare_row_value_in_checks_the_width_of_each_rhs_row() {
    let mut host = crate::delete::tests::Host::new();
    program(prepare_first(
        b"SELECT (1, 2) IN ((1, 2), (3, 4));",
        &mut host,
        options(),
    ));
    let output = prepare_first(
        b"SELECT (1, 2) IN ((1, 2), 3);",
        &mut host,
        options(),
    );
    let Err(error) = output.result else {
        panic!("row-valued IN accepted a scalar RHS element");
    };
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"IN(...) element has 1 term - expected 2"
    );
}

#[test]
fn prepare_dispatches_dml_and_pragma_to_their_lowerers() {
    let mut host = crate::delete::tests::Host::new();
    let code = program(prepare_first(b"DELETE FROM main.p WHERE 1;", &mut host, options()));
    assert!(code.program.instructions().iter().any(|op| matches!(op.opcode, Opcode::Clear | Opcode::Delete)));
    assert!(code.program.instructions().iter().any(|op| op.opcode == Opcode::Transaction));
    let code = program(prepare_first(b"PRAGMA foreign_keys;", &mut host, options()));
    assert_integer_row(code, &[0]);
}

#[test]
fn prepare_update_counts_set_assignments_against_the_column_limit() {
    let mut host = crate::delete::tests::Host::new();
    host.parent.columns = vec![crate::delete::tests::column(b"a", Affinity::Integer)];
    host.parent.non_virtual_columns = 1;
    host.limits[2] = 1; // SQLITE_LIMIT_COLUMN

    program(prepare_first(b"UPDATE p SET a=1;", &mut host, options()));
    let output = prepare_first(b"UPDATE p SET a=1,a=2;", &mut host, options());
    let Err(error) = output.result else {
        panic!("UPDATE compiled with more SET assignments than the column limit");
    };
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(error.error.message_bytes(), b"too many columns in set list");
}

#[test]
fn prepare_update_from_join_cannot_use_target_as_a_join_operand() {
    use crate::delete::tests::{column, Host};

    let mut host = Host::new();
    host.parent.columns = vec![
        column(b"id", Affinity::Integer),
        column(b"v", Affinity::Integer),
    ];
    host.parent.non_virtual_columns = 2;

    let output = prepare_first(
        b"UPDATE p SET v=1 FROM (SELECT 1 AS x) AS a JOIN (SELECT 1 AS id) AS b USING(id);",
        &mut host,
        options(),
    );
    let Err(error) = output.result else {
        panic!("UPDATE target satisfied an inner FROM join's USING clause");
    };
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"cannot join using column id - column not present in both tables"
    );

    program(prepare_first(
        b"UPDATE p SET v=b.id FROM (SELECT 1 AS x) AS a JOIN (SELECT 1 AS id) AS b \
          ON a.x<=b.id WHERE p.id>b.id;",
        &mut host,
        options(),
    ));
}

#[test]
fn prepare_update_binds_row_subqueries_in_the_update_scope() {
    use crate::delete::tests::{column, Host};

    let mut host = Host::new();
    host.parent.columns = vec![
        column(b"id", Affinity::Integer),
        column(b"a", Affinity::Integer),
        column(b"b", Affinity::Integer),
    ];
    host.parent.non_virtual_columns = 3;
    for sql in [
        b"UPDATE p SET (a,b)=(SELECT p.b,p.a);".as_slice(),
        b"UPDATE p SET (a,b)=(SELECT s.x,p.a) FROM (SELECT 2 AS x) AS s;",
    ] {
        let code = program(prepare_first(sql, &mut host, options()));
        assert_eq!(
            code.program
                .instructions()
                .iter()
                .filter(|op| op.opcode == Opcode::BeginSubrtn)
                .count(),
            1
        );
    }

    let output = prepare_first(b"UPDATE p SET (a,b)=(SELECT p.a);", &mut host, options());
    let Err(error) = output.result else {
        panic!("UPDATE accepted a row subquery of the wrong width");
    };
    assert_eq!(error.error.message_bytes(), b"2 columns assigned 1 values");
}

#[test]
fn prepare_installs_stored_schema_and_rejects_duplicate_columns() {
    static SQL: &[u8] = b"CREATE TABLE t(a INTEGER, b TEXT);";
    let mut host = with_attached_schemas(Host {
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: 5,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        schema_row: Some(crate::build::SchemaLoadRow {
            object_type: Some(b"table"),
            name: Some(b"t"),
            table_name: Some(b"t"),
        }),
        schema_table_install: Some(|_, db, draft, table, indexes| {
            assert_eq!(db, DbId::MAIN);
            assert!(CompileContext::is_transient_table_id(draft));
            assert_eq!(table.name.as_ref(), b"t");
            assert_eq!(table.root, SchemaRoot::Page(5));
            assert_eq!(table.columns[0].name.as_ref(), b"a");
            assert_eq!(table.columns[0].affinity, Affinity::Integer);
            assert_eq!(table.columns[1].name.as_ref(), b"b");
            assert_eq!(table.columns[1].affinity, Affinity::Text);
            assert!(indexes.is_empty());
            Ok(TABLE)
        }),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    let output = prepare_first(SQL, &mut host, options());
    assert!(matches!(output.result.unwrap(), CompileStatement::SchemaOnly));
    let error = prepare_first(b"CREATE TABLE t(a, A);", &mut host, options()).result;
    let Err(error) = error else { panic!("duplicate column compiled") };
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert!(error.error.message_bytes().windows(b"duplicate column".len()).any(|part| part == b"duplicate column"));
}

#[test]
fn vtab_declaration_returns_transient_descriptors_without_schema_writes() {
    let mut host = with_attached_schemas(Host {
        table: Some(ordinary_table()),
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: 5,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        schema_table_install: Some(|_, _, _, _, _| panic!("declaration installed a table")),
        limits: core::sqlitelimit::HARD_LIMITS,
        ddl_collations: Some(Box::new(crate::delete::tests::Host::new())),
        ..Host::default()
    });
    host.schema
        .tables
        .insert(b"t".as_slice().into(), Some(TABLE))
        .unwrap();
    let sql = b"/* module schema */ cReAtE -- comment\n TABLE main.t(\
                a TEXT, b INT, payload BLOB UNIQUE CHECK (missing_column), \
                PRIMARY KEY (b,a)) WITHOUT ROWID; DROP TABLE t;";
    let (table, index) = parse_vtab_declaration(sql, &mut host, options()).unwrap();

    assert!(table.is_ordinary());
    assert_eq!(table.name.as_ref(), b"t");
    assert_eq!(table.root, SchemaRoot::Unassigned);
    assert_eq!(table.columns[0].affinity, Affinity::Text);
    assert_eq!(table.columns[1].affinity, Affinity::Integer);
    assert!(!table.has_rowid());
    assert!(!table.visible_rowid());
    assert!(table.checks_or_view_column_names.0.is_empty());
    assert!(table.indexes.is_empty());
    let index = index.expect("PRIMARY KEY descriptor");
    assert!(index.is_primary_key());
    assert!(CompileContext::is_transient_table_id(index.table));
    assert_eq!(index.root, SchemaRoot::Unassigned);
    assert_eq!(index.key_columns, 2);
    assert_eq!(
        index.columns,
        [
            IndexedColumn::Column(1),
            IndexedColumn::Column(0),
            IndexedColumn::Column(2),
        ]
    );
    assert_eq!(host.init.busy, SchemaLoadState::Loading);
    assert_eq!(host.schema.tables.find(b"t"), Some(&TABLE));
    assert_eq!(host.schema.indexes.count(), 0);
}

#[test]
fn vtab_declaration_converts_an_integer_rowid_alias_only_for_without_rowid() {
    let mut host = with_attached_schemas(Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        ddl_collations: Some(Box::new(crate::delete::tests::Host::new())),
        ..Host::default()
    });
    let (table, index) = parse_vtab_declaration(
        b"CREATE TABLE t(id INTEGER PRIMARY KEY)",
        &mut host,
        options(),
    )
    .unwrap();
    assert_eq!(table.integer_primary_key_column, Some(0));
    assert!(index.is_none());

    let (table, index) = parse_vtab_declaration(
        b"CREATE TABLE t(id INTEGER PRIMARY KEY) WITHOUT ROWID",
        &mut host,
        options(),
    )
    .unwrap();
    assert_eq!(table.integer_primary_key_column, None);
    let index = index.expect("converted INTEGER PRIMARY KEY");
    assert!(index.is_primary_key());
    assert_eq!(index.key_columns, 1);
    assert_eq!(index.columns, [IndexedColumn::Column(0)]);
}

#[test]
fn vtab_declaration_rejects_non_declarations_and_preserves_parse_errors() {
    let mut host = with_attached_schemas(Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    for sql in [
        b"CREATE TEMP TABLE t(a)".as_slice(),
        b"CREATE VIRTUAL TABLE t USING module",
        b";CREATE TABLE t(a)",
    ] {
        let error = parse_vtab_declaration(sql, &mut host, options()).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"syntax error");
    }
    assert_eq!(host.schema_reads, 0);

    for (sql, message) in [
        (
            b"CREATE TABLE t AS SELECT 1".as_slice(),
            b"virtual-table declarations require explicit columns".as_slice(),
        ),
        (
            b"CREATE TABLE t(a, b AS (a + 1))",
            b"virtual tables cannot use computed columns",
        ),
        (
            b"CREATE TABLE t(a) WITHOUT ROWID",
            b"PRIMARY KEY missing on table t",
        ),
    ] {
        let error = parse_vtab_declaration(sql, &mut host, options()).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), message);
    }
}

fn schema_replay_host(kind: &'static [u8], name: &'static [u8], root: u32) -> Host {
    with_attached_schemas(Host {
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: root,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        schema_row: Some(SchemaLoadRow {
            object_type: Some(kind),
            name: Some(name),
            table_name: Some(name),
        }),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    })
}

fn replay_schema(sql: &[u8], host: &mut Host) {
    assert!(matches!(
        prepare_first(sql, host, options()).result.unwrap(),
        CompileStatement::SchemaOnly
    ));
}

fn insert_check_host(ddl: &[u8]) -> Host {
    let mut host = schema_replay_host(b"table", b"t", 2);
    host.databases[0].btree = Some(BtreeId(1));
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    replay_schema(ddl, &mut host);
    host.init = SchemaInitInfo::default();
    host.live_schema_cookie = Some(host.schema.cookie);
    host
}

#[test]
fn uncollated_distinct_prepares_when_the_default_comparator_is_unregistered() {
    let mut host = insert_check_host(b"CREATE TABLE t(x TEXT);");
    let mut collations = crate::expr::ast_affinity::tests::Host::default();
    collations
        .registry
        .register(CollSeq {
            name: b"BINARY".as_slice().into(),
            encoding: Encoding::Utf8,
            compare: None,
            aligned: false,
            destructor: None,
        })
        .unwrap();
    host.ddl_collations = Some(Box::new(collations));
    let code = program(prepare_first(b"SELECT DISTINCT 'x' FROM t;", &mut host, options()));
    assert!(code.program.instructions().iter().any(|op| {
        let P4::KeyInfo(key) = &op.p4 else {
            return false;
        };
        op.opcode == Opcode::OpenEphemeral
            && matches!(key.as_ref(), KeyInfo::Index { fields, .. }
                if matches!(fields.first().map(|field| &field.collation),
                    Some(KeyCollation::Named(name)) if name.as_ref() == b"BINARY"))
    }));
}

#[test]
fn order_by_expression_index_checks_default_collation_name_without_recovery() {
    let mut host = insert_check_host(b"CREATE TABLE t(x);");
    host.init = SchemaInitInfo {
        db: Some(DbId::MAIN),
        new_root_page: 3,
        busy: SchemaLoadState::Loading,
        ..SchemaInitInfo::default()
    };
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"index"),
        name: Some(b"ix"),
        table_name: Some(b"t"),
    });
    replay_schema(b"CREATE INDEX ix ON t((x+1) COLLATE NOCASE);", &mut host);
    host.init = SchemaInitInfo::default();
    let mut collations = crate::expr::ast_affinity::tests::Host::default();
    let needed = collations.needed.clone();
    collations
        .registry
        .register(CollSeq {
            name: b"BINARY".as_slice().into(),
            encoding: Encoding::Utf8,
            compare: None,
            aligned: false,
            destructor: None,
        })
        .unwrap();
    for registry in [&mut collations.registry, &mut host.collation_registry] {
        registry
            .register(CollSeq {
                name: b"NOCASE".as_slice().into(),
                encoding: Encoding::Utf8,
                compare: Some(Box::new(|a, b| {
                    a.iter()
                        .map(u8::to_ascii_lowercase)
                        .cmp(b.iter().map(u8::to_ascii_lowercase))
                })),
                aligned: false,
                destructor: None,
            })
            .unwrap();
    }
    host.ddl_collations = Some(Box::new(collations));
    let code = program(prepare_first(
        b"SELECT x+1 FROM t INDEXED BY ix ORDER BY x+1;",
        &mut host,
        options(),
    ));
    assert!(code.program.instructions().iter().any(|op| op.opcode == Opcode::SorterOpen));
    assert!(needed.borrow().is_empty());
}

fn add_check_index(
    host: &mut Host,
    table: TableId,
    root: u32,
    column: u16,
    on_error: ConflictAction,
) {
    let id = IndexId(root);
    let mut index = crate::build::indexes::allocate_index_object(2).unwrap();
    index.name = format!("i{root}").into_bytes().into_boxed_slice();
    index.table = table;
    index.schema = SCHEMA;
    index.root = SchemaRoot::Page(root);
    index.key_columns = 1;
    index.columns = vec![IndexedColumn::Column(column), IndexedColumn::Rowid];
    index.collations = vec![KeyCollation::IntrinsicBinary, KeyCollation::IntrinsicBinary];
    index.on_error = on_error;
    index.not_indexed_columns = !(1 << column);
    host.schema
        .indexes
        .insert(index.name.clone(), Some(id))
        .unwrap();
    host.other_indexes.push((id, index));
    if table == TABLE {
        host.table.as_mut().unwrap().indexes.push(id);
    } else {
        host.other_tables
            .iter_mut()
            .find(|(id, _)| *id == table)
            .unwrap()
            .1
            .indexes
            .push(id);
    }
}

fn run_insert_check(host: &mut Host, roots: &[u8], sql: &[&[u8]]) -> DbResult<Vec<Vec<i64>>> {
    let programs = sql
        .iter()
        .map(|sql| program(prepare_first(sql, host, options())).program)
        .collect::<Vec<_>>();
    crate::delete::tests::execution::run_dml(&host.schema, roots, programs)
}

#[test]
fn insert_replaces_each_null_with_the_default_at_row_time() {
    use storage::btree::BTREE_INTKEY;
    let mut host = insert_check_host(b"CREATE TABLE t(x NOT NULL ON CONFLICT REPLACE DEFAULT 7);");
    let mut rows = run_insert_check(
        &mut host,
        &[BTREE_INTKEY],
        &[
            b"INSERT INTO t VALUES (NULL),(9),(NULL);",
            b"SELECT rowid, x FROM t;",
        ],
    )
    .unwrap();
    rows.sort_unstable();
    assert_eq!(rows, [vec![1, 7], vec![2, 9], vec![3, 7]]);
}

#[test]
fn insert_target_diagnostics_use_the_written_source_name() {
    let mut host = insert_check_host(b"CREATE TABLE t(x, y);");
    for (sql, message) in [
        (
            b"INSERT INTO main.t(missing) VALUES(1);".as_slice(),
            b"table main.t has no column named missing".as_slice(),
        ),
        (
            b"INSERT INTO MaIn.t VALUES(1);",
            b"table MaIn.t has 2 columns but 1 values were supplied",
        ),
        (
            b"INSERT INTO main.t AS a(missing) VALUES(1);",
            b"table a has no column named missing",
        ),
        (
            b"INSERT INTO t(missing) VALUES(1);",
            b"table t has no column named missing",
        ),
    ] {
        let error = prepare_first(sql, &mut host, options())
            .result
            .err()
            .unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), message);
    }
}

#[test]
fn insert_upsert_probes_effective_rowid_action_before_untargeted_index() {
    use storage::btree::{BTREE_BLOBKEY, BTREE_INTKEY};
    let mut host = insert_check_host(
        b"CREATE TABLE t(id INTEGER PRIMARY KEY ON CONFLICT REPLACE, a, b, marker);",
    );
    add_check_index(&mut host, TABLE, 3, 2, ConflictAction::Abort);
    add_check_index(&mut host, TABLE, 4, 1, ConflictAction::Abort);
    let mut rows = run_insert_check(
        &mut host,
        &[BTREE_INTKEY, BTREE_BLOBKEY, BTREE_BLOBKEY],
        &[
            b"INSERT INTO t VALUES (1,10,20,100),(2,11,21,200);",
            b"INSERT INTO t VALUES (1,12,21,300) ON CONFLICT(a) DO NOTHING \
              ON CONFLICT DO UPDATE SET marker=excluded.marker;",
            b"SELECT id, marker FROM t;",
        ],
    )
    .unwrap();
    rows.sort_unstable();
    assert_eq!(rows, [vec![1, 300], vec![2, 200]]);
}

#[test]
fn insert_rechecks_trigger_conflicts_in_upsert_probe_order() {
    use storage::btree::{BTREE_BLOBKEY, BTREE_INTKEY};
    let mut host = insert_check_host(b"CREATE TABLE t(id INTEGER PRIMARY KEY, a, b, c);");
    add_check_index(&mut host, TABLE, 3, 2, ConflictAction::Abort);
    add_check_index(&mut host, TABLE, 4, 1, ConflictAction::Abort);
    add_check_index(&mut host, TABLE, 5, 3, ConflictAction::Replace);
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    replay_trigger(
        &mut host,
        b"t",
        b"CREATE TRIGGER tr AFTER DELETE ON t WHEN old.c=1 BEGIN \
          INSERT INTO t VALUES (20,2,3,4),(30,3,2,5); END;",
    );
    host.flags.insert(ConnectionFlags::RECURSIVE_TRIGGERS);
    let error = run_insert_check(
        &mut host,
        &[BTREE_INTKEY, BTREE_BLOBKEY, BTREE_BLOBKEY, BTREE_BLOBKEY],
        &[
            b"INSERT INTO t VALUES (1,1,1,1);",
            b"INSERT INTO t VALUES (10,2,2,1) ON CONFLICT(a) DO NOTHING ON CONFLICT(b) DO NOTHING;",
        ],
    )
    .unwrap_err();
    assert_eq!(error.code, ResultCode(2067));
    assert_eq!(error.message_bytes(), b"UNIQUE constraint failed: t.a");
}

#[test]
fn insert_transfer_falls_back_when_only_one_column_declares_binary() {
    use storage::btree::{BTREE_BLOBKEY, BTREE_INTKEY};
    let mut host = insert_check_host(b"CREATE TABLE t(x TEXT COLLATE BINARY);");
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    host.init.new_root_page = 3;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"table"),
        name: Some(b"source"),
        table_name: Some(b"source"),
    });
    replay_schema(b"CREATE TABLE source(x TEXT);", &mut host);
    host.init = SchemaInitInfo::default();
    let source = *host.schema.tables.find(b"source").unwrap();
    add_check_index(&mut host, TABLE, 4, 0, ConflictAction::None);
    add_check_index(&mut host, source, 5, 0, ConflictAction::None);
    let rows = run_insert_check(
        &mut host,
        &[BTREE_INTKEY, BTREE_INTKEY, BTREE_BLOBKEY, BTREE_BLOBKEY],
        &[
            b"INSERT INTO source(rowid,x) VALUES(42,'v');",
            b"INSERT INTO t SELECT * FROM source;",
            b"SELECT rowid FROM t;",
        ],
    )
    .unwrap();
    assert_eq!(rows, [vec![1]]);
}

#[test]
fn integrity_check_authorizes_each_required_default_load() {
    use crate::auth::SQLITE_FUNCTION;
    for not_null in [true, false] {
        let ddl = if not_null {
            b"CREATE TABLE t(x TEXT NOT NULL DEFAULT (lower('ABC')));".as_slice()
        } else {
            b"CREATE TABLE t(x TEXT DEFAULT (lower('ABC')));"
        };
        let mut host = insert_check_host(ddl);
        let sql = if not_null {
            b"PRAGMA quick_check(t);".as_slice()
        } else {
            add_check_index(&mut host, TABLE, 3, 0, ConflictAction::None);
            add_check_index(&mut host, TABLE, 4, 0, ConflictAction::None);
            b"PRAGMA integrity_check(t);"
        };
        host.authorizer_actions = Some(Vec::new());
        host.deny_function = Some(b"lower");
        host.allow_function_calls = if not_null { 1 } else { 2 };
        let result = prepare_first(sql, &mut host, options()).result;
        if not_null {
            let error = result
                .err()
                .expect("second default authorization must be honored");
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(
                error.error.message_bytes(),
                b"not authorized to use function: lower"
            );
        } else {
            assert!(matches!(result.unwrap(), CompileStatement::Program(_)));
        }
        let calls = host.authorizer_actions.unwrap();
        assert_eq!(
            calls
                .iter()
                .filter(|&&action| action == SQLITE_FUNCTION)
                .count(),
            2
        );
    }
}

#[test]
fn quick_check_continues_authorizing_defaults_after_a_fallback_denial() {
    let mut host = insert_check_host(
        b"CREATE TABLE t(x TEXT NOT NULL DEFAULT (lower('ABC')), y TEXT DEFAULT (upper('ABC')));",
    );
    host.authorizer_actions = Some(Vec::new());
    host.function_responses = [
        (b"lower".as_slice(), AuthorizerDecision::Allow),
        (b"lower", AuthorizerDecision::Deny),
        (b"upper", AuthorizerDecision::Deny),
    ]
    .into();
    let result = prepare_first(b"PRAGMA quick_check(t);", &mut host, options()).result;
    let error = result.err().expect("denied defaults must not publish bytecode");
    assert_eq!(
        error.error,
        DbError::new(ResultCode::ERROR, "not authorized to use function: upper")
    );
    assert!(host.function_responses.is_empty());
    let function = crate::auth::SQLITE_FUNCTION;
    assert_eq!(
        host.authorizer_actions.unwrap(),
        [19, function, function, function]
    );
}

#[test]
fn malformed_schema_expressions_leave_a_sanitized_table_for_recovery() {
    for (sql, generated) in [
        (b"CREATE TABLE t(a INT CHECK(missing > 0));".as_slice(), false),
        (b"CREATE TABLE t(a INT, b INT AS (missing + a));".as_slice(), true),
    ] {
        for writable in [false, true] {
            let mut host = schema_replay_host(b"table", b"t", 5);
            if writable {
                host.flags.insert(ConnectionFlags::WRITE_SCHEMA);
            }
            let error = prepare_first(sql, &mut host, options()).result.err().unwrap();
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(error.error.message_bytes(), b"no such column: missing");
            let id = *host.schema.tables.find(b"t").expect("sanitized descriptor installed");
            let table = host.table(id).unwrap();
            assert_eq!(table.root, SchemaRoot::Page(5));
            if generated {
                let expr = crate::build::catalog::column_expr(table, &table.columns[1]).unwrap();
                assert_eq!(expr.op, ExprOp::Token(syntax::parse::TK_NULL));
            } else {
                assert!(table.checks_or_view_column_names.0.is_empty());
            }
            if writable {
                host.init = SchemaInitInfo::default();
                let select = if generated { b"SELECT b FROM t;".as_slice() } else { b"SELECT a FROM t;" };
                program(prepare_first(select, &mut host, options()));
            }
        }

        let mut host = with_attached_schemas(Host {
            limits: core::sqlitelimit::HARD_LIMITS,
            ..Host::default()
        });
        let error = prepare_first(sql, &mut host, options()).result.err().unwrap();
        assert_eq!(error.error.message_bytes(), b"no such column: missing");
        assert!(host.schema.tables.find(b"t").is_none());
    }

    let mut host = schema_replay_host(b"table", b"t", 5);
    host.flags.insert(ConnectionFlags::WRITE_SCHEMA);
    let error = prepare_first(b"CREATE TABLE t(a INT AS (missing));", &mut host, options())
        .result.err().unwrap();
    assert_eq!(error.error.message_bytes(), b"must have at least one non-generated column");
    assert!(host.schema.tables.find(b"t").is_none());
}

fn ddl_catalog() -> Host {
    let mut host = schema_replay_host(b"table", b"sqlite_master", 1);
    replay_schema(
        b"CREATE TABLE sqlite_master(type TEXT,name TEXT,tbl_name TEXT,rootpage INT,sql TEXT)",
        &mut host,
    );
    host.init = SchemaInitInfo::default();
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host
}

#[test]
fn create_table_as_select_lowers_coroutine_and_stored_schema() {
    use vm::Operand::{Address, Int, Register as Reg};

    let mut host = ddl_catalog();
    let code = program(prepare_first(
        b"CREATE TABLE t AS SELECT CAST(7 AS INT) AS n, CAST('hi' AS TEXT) AS s;",
        &mut host,
        options(),
    ));
    let ops = code.program.instructions();
    let init = ops.iter().find(|op| op.opcode == Opcode::InitCoroutine).unwrap();
    let (Address(consumer), Address(producer)) = (init.p2, init.p3) else {
        panic!("unresolved CTAS coroutine addresses");
    };
    let yield_row = &ops[consumer.0 as usize];
    assert_eq!((yield_row.opcode, yield_row.p1), (Opcode::Yield, init.p1));
    let Address(done) = yield_row.p2 else {
        panic!("unresolved CTAS completion address");
    };
    let producer_ops = &ops[producer.0 as usize..consumer.0 as usize];
    assert!(producer_ops.iter().any(|op| op.opcode == Opcode::Yield && op.p1 == init.p1));
    let end = producer_ops.last().unwrap();
    assert_eq!(end.opcode, Opcode::EndCoroutine);
    assert_eq!(end.p1.as_i32().unwrap(), init.p1.as_i32().unwrap());
    let [record, new_rowid, insert, repeat] = &ops[consumer.0 as usize + 1..done.0 as usize] else {
        panic!("expected the CTAS row insertion loop");
    };
    assert_eq!((record.opcode, record.p2), (Opcode::MakeRecord, Int(2)));
    let Reg(first) = record.p1 else { panic!("missing CTAS result registers") };
    let cast_registers: Vec<_> = producer_ops.iter()
        .filter(|op| op.opcode == Opcode::Cast)
        .map(|op| op.p1)
        .collect();
    assert_eq!(cast_registers, [Reg(first), Reg(Register(first.0 + 1))]);
    assert!(matches!(&record.p4, P4::Affinities(affinities)
        if affinities.as_ref() == [Affinity::Integer, Affinity::Text]));
    assert_eq!((new_rowid.opcode, insert.opcode), (Opcode::NewRowid, Opcode::Insert));
    assert_eq!((insert.p2, insert.p3), (record.p3, new_rowid.p2));
    assert_eq!((repeat.opcode, repeat.p2), (Opcode::Goto, Address(consumer)));
    assert_eq!((ops[done.0 as usize].opcode, ops[done.0 as usize].p1), (Opcode::Close, insert.p1));
    assert!(ops.iter().any(|op| op.opcode == Opcode::String8
        && matches!(&op.p4, P4::Bytes(sql) if sql.as_ref() == b"CREATE TABLE t(n INT,s TEXT)")));
    assert!(ops.iter().any(|op| op.opcode == Opcode::ParseSchema));

    let failed = prepare_first(b"CREATE TABLE t AS SELECT missing;", &mut host, options());
    assert!(matches!(failed.result, Err(error)
        if error.error.code == ResultCode::ERROR
            && error.error.message_bytes() == b"no such column: missing"));
    assert!(host.schema.tables.find(b"t").is_none());
}

#[test]
fn prepare_checks_live_cookie_after_a_column_miss() {
    for (live, code) in [(7, ResultCode::ERROR), (8, ResultCode::SCHEMA)] {
        let mut host = schema_replay_host(b"table", b"t", 5);
        replay_schema(b"CREATE TABLE t(a INT);", &mut host);
        host.init = SchemaInitInfo::default();
        host.databases[0].btree = Some(BtreeId(1));
        host.schema.cookie = 7;
        host.schema.flags.insert(SchemaFlags::LOADED);
        host.live_schema_cookie = Some(live);
        let output = prepare_first(b"SELECT missing FROM t;", &mut host, options());
        let error = output.result.err().unwrap();
        assert_eq!(error.error.code, code);
        assert_eq!(error.error.message_bytes(), b"no such column: missing");
        assert_eq!(host.schema_cookie_probes, [DbId::MAIN]);
        assert_eq!(host.schema.flags.contains(SchemaFlags::LOADED), live == 7);
    }
}

#[test]
fn default_function_denial_points_to_the_function_name_in_user_sql() {
    let sql = b"CREATE TABLE t(a DEFAULT (lower(abs(1))));";
    let mut host = with_attached_schemas(Host {
        deny_function: Some(b"abs"),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    let error = prepare_first(sql, &mut host, options())
        .result
        .err()
        .unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"not authorized to use function: abs"
    );
    let offset = sql.windows(3).position(|text| text == b"abs").unwrap();
    assert_eq!(host.error_offset, ErrorOffset::Located(offset));
}

#[test]
fn default_function_denial_in_generated_sql_does_not_publish_an_offset() {
    let mut host = with_attached_schemas(Host {
        deny_function: Some(b"abs"),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    let output = compile_first(
        b"SELECT 1;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            context.compile_nested(
                b"CREATE TABLE t(a DEFAULT (abs(1)));",
                &mut crate::actions::CompilerActions::default(),
            )
        }),
    );
    let error = output.result.err().unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"not authorized to use function: abs"
    );
    assert_eq!(error.span, None);
    assert_eq!(output.first_error_span, None);
    assert_eq!(host.error_offset, ErrorOffset::Searching);
}

#[test]
fn foreign_key_column_count_error_points_to_the_quoted_parent_name() {
    let sql = b"CREATE TABLE t(a REFERENCES [parent table](x, y));";
    let mut host = with_attached_schemas(Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    let output = prepare_first(sql, &mut host, options());
    let error = output.result.err().unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(
        error.error.message_bytes(),
        b"foreign key on a should reference only one column of table [parent table]"
    );
    let offset = sql.iter().position(|&byte| byte == b'[').unwrap();
    assert_eq!(
        output.first_error_span,
        Some(offset..offset + b"[parent table]".len())
    );
    assert_eq!(host.error_offset, ErrorOffset::Located(offset));
}

#[test]
fn create_ddl_diagnostics_locate_the_original_quoted_token() {
    let mut host = schema_replay_host(b"table", b"MiXeD", 5);
    replay_schema(b"CREATE TABLE MiXeD(a);", &mut host);
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"view"),
        name: Some(b"v name"),
        table_name: Some(b"v name"),
    });
    host.init.new_root_page = 0;
    replay_schema(b"CREATE VIEW [v name] AS SELECT 1;", &mut host);
    host.init = SchemaInitInfo::default();

    for (sql, token, message) in [
        (
            b"CREATE INDEX [missing].ix ON MiXeD(a);".as_slice(),
            b"[missing]".as_slice(),
            b"unknown database [missing]".as_slice(),
        ),
        (
            b"CREATE TABLE [missing].t(a);",
            b"[missing]",
            b"unknown database [missing]",
        ),
        (
            b"CREATE TABLE main.[mixed](a);",
            b"[mixed]",
            b"table [mixed] already exists",
        ),
        (
            b"CREATE VIEW main.[v name] AS SELECT 1;",
            b"[v name]",
            b"view [v name] already exists",
        ),
        (
            b"CREATE VIEW main.[other view] AS SELECT * FROM aux.t;",
            b"[other view]",
            b"view [other view] cannot reference objects in database aux",
        ),
    ] {
        host.error_offset = ErrorOffset::Searching;
        let output = prepare_first(sql, &mut host, options());
        let error = output.result.err().unwrap();
        let offset = sql
            .windows(token.len())
            .position(|part| part == token)
            .unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), message);
        assert_eq!(error.span, Some(offset..offset + token.len()));
        assert_eq!(output.first_error_span, error.span);
        assert_eq!(host.error_offset, ErrorOffset::Located(offset));
    }

    let output = prepare_first(b"CREATE INDEX temp.i ON mixed(a);", &mut host, options());
    let error = output.result.err().unwrap();
    assert_eq!(
        error.error.message_bytes(),
        b"cannot create a TEMP index on non-TEMP table \"MiXeD\""
    );
    assert_eq!(error.span, None);

    let generated = compile_first(
        b"SELECT 1;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            context.compile_nested(
                b"CREATE TABLE [missing].t(a);",
                &mut crate::actions::CompilerActions::default(),
            )
        }),
    );
    let error = generated.result.err().unwrap();
    assert_eq!(error.error.message_bytes(), b"unknown database [missing]");
    assert_eq!(generated.first_error_span, None);
    assert_eq!(host.error_offset, ErrorOffset::Unknown);
}

#[test]
fn writable_schema_index_names_still_collide_with_schema_table_aliases() {
    use core::sqliteint::{LEGACY_SCHEMA_TABLE, LEGACY_TEMP_SCHEMA_TABLE};

    let mut host = with_attached_schemas(Host {
        flags: ConnectionFlags::WRITE_SCHEMA,
        table: Some(ordinary_table()),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    let temp_table = TableId(21);
    let mut temp = ordinary_table();
    temp.name = b"temp_target".as_slice().into();
    temp.schema = host.databases[DbId::TEMP.index()].schema;
    host.other_tables.push((temp_table, temp));
    for (schema, name, target, catalog_name) in [
        (&mut host.schema, b"t".as_slice(), TABLE, LEGACY_SCHEMA_TABLE),
        (
            &mut host.extra_schemas[0],
            b"temp_target",
            temp_table,
            LEGACY_TEMP_SCHEMA_TABLE,
        ),
    ] {
        schema.tables.insert(name.into(), Some(target)).unwrap();
        schema
            .tables
            .insert(catalog_name.into(), Some(TableId(22)))
            .unwrap();
    }

    for (sql, name) in [
        (
            b"CREATE INDEX sqlite_schema ON t(a);".as_slice(),
            b"sqlite_schema".as_slice(),
        ),
        (
            b"CREATE INDEX temp.sqlite_schema ON temp_target(a);",
            b"sqlite_schema",
        ),
        (
            b"CREATE INDEX temp.sqlite_temp_schema ON temp_target(a);",
            b"sqlite_temp_schema",
        ),
        (
            b"CREATE INDEX temp.sqlite_master ON temp_target(a);",
            b"sqlite_master",
        ),
    ] {
        let error = prepare_first(sql, &mut host, options())
            .result
            .err()
            .unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(
            error.error.message_bytes(),
            [b"there is already a table named ", name].concat()
        );
    }
}

#[test]
fn drop_if_exists_with_no_vtab_verifies_schema_without_dropping_the_table() {
    use core::sqliteint::{BtreeId, PrepareFlags};
    use vm::Operand::Database;

    let mut host = with_attached_schemas(virtual_table_host());
    host.databases[0].btree = Some(BtreeId(1));
    host.schema
        .tables
        .insert(b"v".as_slice().into(), Some(TABLE))
        .unwrap();
    let connection_error = DbError::new(ResultCode::IOERR, "unexpected virtual table connection");
    host.connect_failure = Some(connection_error);
    let opts = || {
        let mut opts = options();
        opts.parser.prep_flags |= PrepareFlags::NO_VTAB.0 as u8;
        opts
    };

    let no_op = program(prepare_first(
        b"DROP TABLE IF EXISTS main.missing;",
        &mut host,
        opts(),
    ));
    let filtered = program(prepare_first(
        b"DROP TABLE IF EXISTS main.v;",
        &mut host,
        opts(),
    ));
    assert!(!filtered.program.read_only());
    let filtered_ops = filtered.program.instructions();
    assert!(filtered_ops
        .iter()
        .any(|op| op.opcode == Opcode::Transaction && op.p1 == Database(DbId::MAIN)));
    assert!(filtered_ops
        .iter()
        .map(|op| op.opcode)
        .eq(no_op.program.instructions().iter().map(|op| op.opcode)));
    assert_eq!(host.schema.tables.find(b"v"), Some(&TABLE));

    let error = prepare_first(b"DROP TABLE main.v;", &mut host, opts())
        .result
        .err()
        .unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(error.error.message_bytes(), b"no such table: main.v");

    host.schema_read_error = Some(DbError::new(ResultCode::IOERR, "schema read failed"));
    let error = prepare_first(b"DROP TABLE IF EXISTS main.v;", &mut host, opts())
        .result
        .err()
        .unwrap();
    assert_eq!(Some(error.error), host.schema_read_error);
}

#[test]
fn schema_defaults_distinguish_bare_booleans_from_quoted_text() {
    let mut host = schema_replay_host(b"table", b"t", 5);
    replay_schema(
        b"CREATE TABLE t(a DEFAULT TrUe, b DEFAULT FALSE, \
          c DEFAULT 'TRUE', d DEFAULT \"FALSE\");",
        &mut host,
    );
    host.init = SchemaInitInfo::default();
    let code = program(prepare_first(
        b"INSERT INTO t DEFAULT VALUES;",
        &mut host,
        options(),
    ));
    let ops = code.program.instructions();
    let record = ops.iter().find(|op| op.opcode == Opcode::MakeRecord).unwrap();
    let first = record.p1.as_register().unwrap().0;
    let defaults = (first..first + 4).map(|reg| {
        let op = ops
            .iter()
            .find(|op| {
                op.p2 == vm::Operand::Register(Register(reg))
                    && matches!(op.opcode, Opcode::Integer | Opcode::String8)
            })
            .unwrap();
        match (&op.opcode, &op.p4) {
            (Opcode::Integer, _) => ValueRef::Integer(i64::from(op.p1.as_i32().unwrap())),
            (Opcode::String8, P4::Bytes(text)) => ValueRef::Text(text, Encoding::Utf8),
            _ => panic!("missing default literal"),
        }
    });
    assert_eq!(
        defaults.collect::<Vec<_>>(),
        [
            ValueRef::Integer(1),
            ValueRef::Integer(0),
            ValueRef::Text(b"TRUE", Encoding::Utf8),
            ValueRef::Text(b"FALSE", Encoding::Utf8),
        ]
    );
}

#[test]
fn schema_defaults_exclude_trailing_comments_but_keep_text_after_a_sign() {
    let mut host = schema_replay_host(b"table", b"t", 5);
    replay_schema(
        b"CREATE TABLE t(a DEFAULT 1 /* trailing */, b DEFAULT - /* inside */ 2 /* trailing */, \
          c DEFAULT +3 /* trailing */, d DEFAULT (4 /* inside */) /* trailing */);",
        &mut host,
    );
    host.init = SchemaInitInfo::default();
    let code = program(prepare_first(
        b"PRAGMA table_info(t);",
        &mut host,
        options(),
    ));
    let mut vm_host = LiteralVmHost::default();
    let mut ready = code.into_ready(&vm_host).unwrap();
    for default in [b"1".as_slice(), b"- /* inside */ 2", b"+3", b"4 /* inside */"] {
        let vm::Step::Row(row) = ready.vm.step(&mut vm_host).unwrap() else {
            panic!("expected table_info row");
        };
        assert_eq!(
            row[4].value_ref().unwrap(),
            ValueRef::Text(default, Encoding::Utf8)
        );
    }
    assert!(matches!(ready.vm.step(&mut vm_host).unwrap(), vm::Step::Done));
}

#[test]
fn schema_identifier_lists_reject_explicit_sort_and_collation_except_during_replay() {
    for sql in [
        b"CREATE VIEW v(a ASC) AS SELECT 1;".as_slice(),
        b"CREATE VIEW v(a DESC) AS SELECT 1;",
        b"CREATE VIEW v(a COLLATE binary) AS SELECT 1;",
        b"CREATE VIEW v(first, a ASC) AS SELECT 1, 2;",
    ] {
        let mut host = schema_replay_host(b"view", b"v", 0);
        replay_schema(sql, &mut host);
        host.init = SchemaInitInfo::default();
        let error = prepare_first(sql, &mut host, options())
            .result
            .err()
            .unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(
            error.error.message_bytes(),
            b"syntax error after column name \"a\""
        );
    }
}

#[test]
fn schema_not_deferrable_overrides_initially_deferred() {
    use vm::vdbeaux::part_01::CONSTRAINT_FOREIGNKEY;
    use vm::Operand::Int;

    for (sql, deferred) in [
        (
            b"CREATE TABLE t(a REFERENCES p(id) NOT DEFERRABLE INITIALLY DEFERRED);".as_slice(),
            false,
        ),
        (
            b"CREATE TABLE t(a, FOREIGN KEY (a) REFERENCES p(id) NOT DEFERRABLE INITIALLY DEFERRED);",
            false,
        ),
        (
            b"CREATE TABLE t(a REFERENCES p(id) DEFERRABLE INITIALLY DEFERRED);",
            true,
        ),
    ] {
        let mut host = schema_replay_host(b"table", b"t", 5);
        replay_schema(sql, &mut host);
        let TableKind::Ordinary { foreign_keys, .. } = &mut host.table.as_mut().unwrap().kind else {
            panic!("expected a table with foreign keys");
        };
        foreign_keys[0].child = TABLE;

        let parent_id = TableId(21);
        let mut parent = ordinary_table();
        parent.name = b"p".as_slice().into();
        parent.root = SchemaRoot::Page(4);
        parent.columns = vec![crate::delete::tests::column(b"id", Affinity::Integer)];
        parent.non_virtual_columns = 1;
        parent.integer_primary_key_column = Some(0);
        host.schema
            .tables
            .insert(parent.name.clone(), Some(parent_id))
            .unwrap();
        host.other_tables.push((parent_id, parent));
        host.init = SchemaInitInfo::default();
        host.flags.insert(ConnectionFlags::FOREIGN_KEYS);

        let code = program(prepare_first(
            b"INSERT INTO t VALUES (1);",
            &mut host,
            options(),
        ));
        let ops = code.program.instructions();
        assert_eq!(
            ops.iter().any(|op| {
                (op.opcode, op.p1) == (Opcode::Halt, Int(CONSTRAINT_FOREIGNKEY.0))
            }),
            !deferred
        );
        assert_eq!(
            ops.iter().any(|op| {
                (op.opcode, op.p1, op.p2) == (Opcode::FkCounter, Int(1), Int(1))
            }),
            deferred
        );
    }
}

#[test]
fn schema_table_constraints_parse_and_commas_reset_the_pending_name() {
    for (sql, expected) in [
        (b"CREATE TABLE t(a, CHECK(a>0));".as_slice(), ["a>0"].as_slice()),
        (
            b"CREATE TABLE t(a, CONSTRAINT positive CHECK(a>0), CHECK(a<10));",
            ["positive", "a<10"].as_slice(),
        ),
        (
            b"CREATE TABLE t(a, CONSTRAINT positive CHECK(a>0) CHECK(a<10));",
            ["positive", "positive"].as_slice(),
        ),
    ] {
        let mut host = schema_replay_host(b"table", b"t", 5);
        replay_schema(sql, &mut host);
        let checks = &host.table(TABLE).unwrap().checks_or_view_column_names.0;
        assert_eq!(
            checks
                .iter()
                .map(|check| check.name.as_deref().unwrap())
                .collect::<Vec<_>>(),
            expected.iter().map(|name| name.as_bytes()).collect::<Vec<_>>(),
        );
    }
}

#[test]
fn schema_replay_keeps_temp_keywords_in_the_loader_selected_database() {
    let mut host = schema_replay_host(b"table", b"t", 5);
    replay_schema(b"CREATE TEMP TABLE t(a);", &mut host);
    assert_eq!(host.table(TABLE).unwrap().schema, SCHEMA);

    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"trigger"),
        name: Some(b"tr"),
        table_name: Some(b"t"),
    });
    host.init.new_root_page = 0;
    replay_schema(
        b"CREATE TEMP TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; END;",
        &mut host,
    );
    assert_eq!(host.installed_trigger.unwrap().schema, SCHEMA);

    let mut host = schema_replay_host(b"view", b"v", 0);
    replay_schema(b"CREATE TEMP VIEW v AS SELECT 1;", &mut host);
    assert_eq!(host.table(TABLE).unwrap().schema, SCHEMA);
}

#[test]
fn prepare_loads_trigger_steps_and_preserves_virtual_table_argument_spans() {
    let mut host = with_attached_schemas(Host {
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: 0,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        schema_row: Some(crate::build::SchemaLoadRow {
            object_type: Some(b"trigger"),
            name: Some(b"tr"),
            table_name: Some(b"t"),
        }),
        table: Some(ordinary_table()),
        limits: core::sqlitelimit::HARD_LIMITS,
        ..Host::default()
    });
    host.schema.tables.insert(b"t".as_slice().into(), Some(TABLE)).unwrap();
    let trigger = prepare_first(
        b"CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; END;",
        &mut host,
        options(),
    );
    assert!(matches!(trigger.result.unwrap(), CompileStatement::SchemaOnly));
    let trigger = host.installed_trigger.take().unwrap();
    assert_eq!(trigger.timing, core::sqliteint::TriggerTiming::AFTER);
    assert!(matches!(trigger.steps[0].kind, core::sqliteint::TriggerStepKind::Select(_)));
    assert_eq!(trigger.steps[0].span.as_ref(), b"SELECT 1");

    host.schema_row = Some(crate::build::SchemaLoadRow {
        object_type: Some(b"table"),
        name: Some(b"v"),
        table_name: Some(b"v"),
    });
    let virtual_table = prepare_first(
        b"CREATE VIRTUAL TABLE v USING mod(a, option = nested(1,2), 'a,b');",
        &mut host,
        options(),
    );
    assert!(matches!(virtual_table.result.unwrap(), CompileStatement::SchemaOnly));
    let id = *host.schema.tables.find(b"v").unwrap();
    let TableKind::Virtual { arguments } = &host.table(id).unwrap().kind else {
        panic!("expected a virtual table");
    };
    assert_eq!(arguments.iter().map(AsRef::as_ref).collect::<Vec<&[u8]>>(),
        [b"mod".as_slice(), b"main", b"v", b"a", b"option = nested(1,2)", b"'a,b'"]);
}

#[test]
fn trigger_body_is_fixed_before_the_when_expression() {
    let mut host = schema_replay_host(b"table", b"t", 5);
    replay_schema(b"CREATE TABLE t(a INT);", &mut host);
    host.init = SchemaInitInfo::default();
    host.shadow_read_only = Some(Ok(false));
    for (sql, message) in [
        (
            b"CREATE TRIGGER tr AFTER INSERT ON t WHEN ? BEGIN SELECT * FROM aux.lookup; END;".as_slice(),
            b"trigger tr cannot reference objects in database aux".as_slice(),
        ),
        (
            b"CREATE TRIGGER tr AFTER INSERT ON t BEGIN UPDATE t SET a=? FROM aux.lookup; END;",
            b"trigger cannot use variables",
        ),
    ] {
        let output = prepare_first(sql, &mut host, options());
        assert!(matches!(output.result, Err(error)
            if error.error.code == ResultCode::ERROR && error.error.message_bytes() == message));
    }
}

#[test]
fn virtual_table_argument_limit_counts_setup_arguments_before_user_arguments() {
    let bare = b"CREATE VIRTUAL TABLE v USING mod;";
    let with_arg = b"CREATE VIRTUAL TABLE v USING mod(a);";
    for (limit, sql, allowed) in [
        (5, bare.as_slice(), false),
        (6, bare.as_slice(), true),
        (6, with_arg.as_slice(), false),
        (7, with_arg.as_slice(), true),
    ] {
        let mut host = ddl_catalog();
        host.limits[2] = limit;
        host.authorizer_actions = Some(Vec::new());
        let output = prepare_first(sql, &mut host, options());
        let actions = host.authorizer_actions.as_deref().unwrap();
        assert!(actions.starts_with(&[18, 29]));
        if allowed {
            let code = program(output);
            assert!(code.program.instructions().iter().any(|op| op.opcode == Opcode::VCreate));
        } else {
            assert_eq!(actions, [18, 29]);
            let error = output.result.err().unwrap();
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(error.error.message_bytes(), b"too many columns on v");
        }
    }
}

#[test]
fn virtual_table_argument_limit_is_checked_before_tokenizing_the_rest() {
    let mut host = ddl_catalog();
    host.limits[2] = 6;
    let error = prepare_first(
        b"CREATE VIRTUAL TABLE v USING mod(a,b !);",
        &mut host,
        options(),
    )
    .result
    .err()
    .unwrap();
    assert_eq!(
        error.error,
        DbError::new(ResultCode::ERROR, "too many columns on v")
    );
    assert_eq!(error.span, None);
}

fn replay_trigger(host: &mut Host, table_name: &'static [u8], sql: &[u8]) {
    host.init.new_root_page = 0;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"trigger"),
        name: Some(b"tr"),
        table_name: Some(table_name),
    });
    replay_schema(sql, host);
    let target = *host.schema.tables.find(table_name).unwrap();
    let table = if target == TABLE {
        host.table.as_mut().unwrap()
    } else {
        &mut host.other_tables.iter_mut().find(|(id, _)| *id == target).unwrap().1
    };
    table.triggers.push(TRIGGER);
    host.init = SchemaInitInfo::default();
    host.flags.insert(ConnectionFlags::ENABLE_TRIGGER);
}

#[test]
fn temp_trigger_error_discards_the_ddl_byte_offset() {
    let mut host = schema_replay_host(b"table", b"t", 5);
    replay_schema(b"CREATE TABLE t(x);", &mut host);
    host.init.db = Some(DbId::TEMP);
    host.init.new_root_page = 0;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"trigger"),
        name: Some(b"tr"),
        table_name: Some(b"t"),
    });
    replay_schema(
        b"CREATE TRIGGER tr AFTER INSERT ON main.t BEGIN SELECT missing; END;",
        &mut host,
    );
    host.extra_schemas[DbId::TEMP.index() - 1]
        .triggers
        .insert(b"tr".as_slice().into(), Some(TRIGGER))
        .unwrap();
    host.init = SchemaInitInfo::default();

    let output = prepare_first(b"INSERT INTO t VALUES(1);", &mut host, options());
    let error = output
        .result
        .err()
        .expect("trigger body has an unresolved column");
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(error.error.message_bytes(), b"no such column: missing");
    assert_eq!(host.error_offset, ErrorOffset::Unknown);
}

#[test]
fn create_trigger_checks_schema_on_a_fixed_target_miss() {
    let sql = b"CREATE TRIGGER tr AFTER INSERT ON absent BEGIN SELECT 1; END;";
    let mut host = with_attached_schemas(Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        live_schema_cookie: Some(0),
        ..Host::default()
    });
    host.databases[0].btree = Some(BtreeId(1));
    host.schema.flags.insert(SchemaFlags::LOADED);
    let lookup_options = || {
        let mut options = options();
        options.parser.prep_flags |= core::sqliteint::PrepareFlags::NO_VTAB.0 as u8;
        options
    };
    for (cookie, code) in [(0, ResultCode::ERROR), (1, ResultCode::SCHEMA)] {
        host.live_schema_cookie = Some(cookie);
        let error = prepare_first(sql, &mut host, lookup_options()).result.err().unwrap();
        assert_eq!(error.error.code, code);
        assert_eq!(error.error.message_bytes(), b"no such table: main.absent");
    }
    assert_eq!(host.schema_cookie_probes, [DbId::MAIN, DbId::MAIN]);

    host.init.busy = SchemaLoadState::Loading;
    host.init.db = Some(DbId::TEMP);
    let error = prepare_first(sql, &mut host, lookup_options()).result.err().unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(error.error.message_bytes(), b"no such table: absent");
    assert!(host.init.orphan_trigger);
}

#[test]
fn create_trigger_timing_diagnostic_uses_the_fixed_view_name_without_qualifier() {
    let mut host = schema_replay_host(b"view", b"v name", 0);
    replay_schema(b"CREATE VIEW [v name] AS SELECT 1;", &mut host);
    host.init = SchemaInitInfo::default();
    host.shadow_read_only = Some(Ok(false));
    let error = prepare_first(
        b"CREATE TRIGGER tr BEFORE INSERT ON main.[v name] BEGIN SELECT 1; END;",
        &mut host,
        options(),
    ).result.err().unwrap();
    assert_eq!(error.error.message_bytes(), b"cannot create BEFORE trigger on view: v name");
}

#[test]
fn create_trigger_diagnostics_locate_quoted_tokens_after_multibyte_sql() {
    let mut host = schema_replay_host(b"table", b"t", 2);
    replay_schema(b"CREATE TABLE t(a);", &mut host);
    replay_trigger(
        &mut host, b"t", b"CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; END;",
    );
    host.shadow_read_only = Some(Ok(false));
    host.schema.triggers.insert(b"tr".as_slice().into(), Some(TRIGGER)).unwrap();
    for (sql, token, message) in [
        (
            "/* \u{2603} */ CREATE TRIGGER [missing].new AFTER INSERT ON t BEGIN SELECT 1; END;",
            "[missing]",
            "unknown database [missing]",
        ),
        (
            "/* \u{2603} */ CREATE TRIGGER main.\"tr\" AFTER INSERT ON t BEGIN SELECT 1; END;",
            "\"tr\"",
            "trigger \"tr\" already exists",
        ),
    ] {
        host.error_offset = ErrorOffset::Searching;
        let offset = sql.find(token).unwrap();
        let output = prepare_first(sql.as_bytes(), &mut host, options());
        let error = output.result.err().unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), message.as_bytes());
        assert_eq!(error.span, Some(offset..offset + token.len()));
        assert_eq!(output.first_error_span, error.span);
        assert_eq!(host.error_offset, ErrorOffset::Located(offset));
    }
}

#[test]
fn temp_trigger_probes_shadow_table_callbacks_in_database_slot_order() {
    let mut host = schema_replay_host(b"table", b"t", 2);
    replay_schema(b"CREATE TABLE t(a);", &mut host);
    host.init = SchemaInitInfo::default();
    for db in [DbId::MAIN, DbId::TEMP] {
        let mut descriptor = table(b"v", TableKind::Virtual {
            arguments: vec![Box::from(&b"virtual_module"[..])],
        });
        descriptor.schema = host.databases[db.index()].schema;
        host.publish_loaded_table(db, descriptor).unwrap();
    }
    host.shadow_read_only = Some(Ok(true));
    host.shadow_name = Some(|db, name| {
        Ok(matches!(db, DbId::MAIN | DbId::TEMP) && name == b"v_data")
    });
    let error = prepare_first(
        b"CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN INSERT INTO v_data VALUES(1); END;",
        &mut host,
        options(),
    ).result.err().unwrap();
    assert_eq!(error.error.message_bytes(), b"trigger \"tr\" may not write to shadow table \"v_data\"");
    assert_eq!(
        host.shadow_name_calls.iter()
            .filter_map(|(db, name)| (name.as_ref() == b"v_data").then_some(*db))
            .collect::<Vec<_>>(),
        [DbId::MAIN],
    );
}

#[test]
fn trigger_catalog_writes_obey_length_limit_on_create_and_drop() {
    let mut host = ddl_catalog();
    host.shadow_read_only = Some(Ok(false));
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    host.init.new_root_page = 2;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"table"), name: Some(b"t"), table_name: Some(b"t"),
    });
    replay_schema(b"CREATE TABLE t(a);", &mut host);
    let create = b"CREATE TRIGGER tr2 AFTER INSERT ON t BEGIN SELECT 'x'; END;";
    let drop = b"DROP TRIGGER tr;";
    host.init = SchemaInitInfo::default();
    program(prepare_first(create, &mut host, options()));
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    replay_trigger(
        &mut host, b"t", b"CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 'x'; END;",
    );
    host.schema.triggers.insert(b"tr".as_slice().into(), Some(TRIGGER)).unwrap();
    program(prepare_first(drop, &mut host, options()));

    host.limits[0] = 60;
    let error = prepare_first(create, &mut host, options()).result.err().unwrap();
    assert_eq!(error.error.code, ResultCode::TOOBIG);
    host.limits[0] = 45;
    let code = program(prepare_first(drop, &mut host, options()));
    assert!(code
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::DropTrigger));

    host.limits[0] = core::sqlitelimit::HARD_LIMITS[0];
    let long_name = b"long_trigger";
    let long_drop = b"DROP TRIGGER long_trigger;";
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"trigger"),
        name: Some(long_name),
        table_name: Some(b"t"),
    });
    replay_schema(
        b"CREATE TRIGGER long_trigger AFTER INSERT ON t BEGIN SELECT 'x'; END;",
        &mut host,
    );
    host.schema
        .triggers
        .insert(long_name.as_slice().into(), Some(TRIGGER))
        .unwrap();
    host.init = SchemaInitInfo::default();
    program(prepare_first(long_drop, &mut host, options()));
    host.limits[0] = 45;
    let error = prepare_first(long_drop, &mut host, options()).result.err().unwrap();
    assert_eq!(error.error.code, ResultCode::TOOBIG);
}

#[test]
fn returning_qualified_star_diagnostic_supersedes_metadata_lookup() {
    let mut host = insert_check_host(b"CREATE TABLE t(a);");
    for sql in [
        b"INSERT INTO t VALUES (1) RETURNING t.*;".as_slice(),
        b"INSERT INTO t VALUES (1) RETURNING absent.*;",
    ] {
        let error = prepare_first(sql, &mut host, options()).result.err().unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), b"RETURNING may not use \"TABLE.*\" wildcards");
    }
}

#[test]
fn returning_raise_prepares_and_reports_the_trigger_constraint_at_step() {
    let mut host = insert_check_host(b"CREATE TABLE t(a);");
    let code = program(prepare_first(
        b"INSERT INTO t VALUES (1) RETURNING RAISE(FAIL,'blocked');",
        &mut host, options(),
    ));
    let error = crate::delete::tests::execution::query_values(&host.schema, code).unwrap_err();
    assert_eq!(error.code, ResultCode::CONSTRAINT_TRIGGER);
    assert_eq!(error.message_bytes(), b"blocked");
}

fn abs_function() -> (FuncDef, DbResult<FunctionId>) {
    (
        FuncDef {
            name: Arc::from(b"abs".as_slice()),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new(|_, _| unreachable!())),
            destructor: None,
        },
        Ok(FunctionId(1)),
    )
}

#[test]
fn delete_view_continues_after_sql_denial_but_not_after_an_authorizer_host_error() {
    const SELECT: i32 = 21;
    const DELETE: i32 = 9;
    for (response, expected, actions) in [
        (
            Ok(AuthorizerDecision::Deny),
            DbError::new(ResultCode::ERROR, "not authorized to use function: abs"),
            &[DELETE, SELECT, crate::auth::SQLITE_FUNCTION][..],
        ),
        (
            Err(DbError::new(ResultCode::AUTH, "authorizer unavailable")),
            DbError::new(ResultCode::AUTH, "authorizer unavailable"),
            &[DELETE, SELECT],
        ),
        (
            Err(DbError::new(ResultCode::ERROR, "authorizer unavailable")),
            DbError::new(ResultCode::ERROR, "authorizer unavailable"),
            &[DELETE, SELECT],
        ),
    ] {
        let mut host = schema_replay_host(b"view", b"v", 0);
        replay_schema(b"CREATE VIEW v AS SELECT 1 AS a;", &mut host);
        replay_trigger(
            &mut host,
            b"v",
            b"CREATE TRIGGER tr INSTEAD OF DELETE ON v BEGIN SELECT 1; END;",
        );
        host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
        host.function = Some(abs_function());
        host.authorizer_actions = Some(Vec::new());
        host.action_response = Some((SELECT, response));
        host.deny_function = Some(b"abs");
        host.expected_auth_context = Some(b"v");
        let output = prepare_first(b"DELETE FROM v WHERE abs(1);", &mut host, options());
        assert_eq!(output.result.err().unwrap().error, expected);
        assert_eq!(host.authorizer_actions.as_deref(), Some(actions));
    }
}

#[test]
fn delete_view_resolves_original_predicate_after_materialization_column_mismatch() {
    for deny_abs in [false, true] {
        let mut host = schema_replay_host(b"view", b"v", 0);
        replay_schema(b"CREATE VIEW v(a,b) AS SELECT 1;", &mut host);
        host.flags.insert(ConnectionFlags::ENABLE_VIEW);
        replay_trigger(
            &mut host,
            b"v",
            b"CREATE TRIGGER tr INSTEAD OF DELETE ON v BEGIN SELECT 1; END;",
        );
        host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
        host.function = Some(abs_function());
        host.authorizer_actions = Some(Vec::new());
        host.deny_function = deny_abs.then_some(b"abs");
        host.allow_function_calls = 1;
        host.expected_auth_context = Some(b"v");
        let output = prepare_first(b"DELETE FROM v WHERE abs(1);", &mut host, options());
        let message = if deny_abs {
            "not authorized to use function: abs"
        } else {
            "expected 2 columns for 'v' but got 1"
        };
        assert_eq!(output.result.err().unwrap().error, DbError::new(ResultCode::ERROR, message));
        let calls = host.authorizer_actions.unwrap();
        assert_eq!(calls.iter().filter(|&&action| action == crate::auth::SQLITE_FUNCTION).count(), 2);
    }
}

#[test]
fn delete_view_resolves_original_predicate_after_planner_interruption() {
    for deny_abs in [false, true] {
        let mut host = insert_check_host(b"CREATE TABLE t(a);");
        host.init = SchemaInitInfo {
            db: Some(DbId::MAIN),
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        };
        host.schema_row = Some(SchemaLoadRow {
            object_type: Some(b"view"),
            name: Some(b"v"),
            table_name: Some(b"v"),
        });
        replay_schema(
            b"CREATE VIEW v AS SELECT t.a FROM t CROSS JOIN t AS other WHERE t.a > 0;",
            &mut host,
        );
        replay_trigger(
            &mut host,
            b"v",
            b"CREATE TRIGGER tr INSTEAD OF DELETE ON v BEGIN SELECT 1; END;",
        );
        host.flags.insert(ConnectionFlags::ENABLE_VIEW);
        host.function = Some(abs_function());
        host.interrupt_planning = true;
        host.authorizer_actions = Some(Vec::new());
        host.deny_function = deny_abs.then_some(b"abs");
        host.allow_function_calls = 1;
        host.expected_auth_context = Some(b"v");
        let output = prepare_first(b"DELETE FROM v WHERE abs(1);", &mut host, options());
        let expected = if deny_abs {
            DbError::new(ResultCode::ERROR, "not authorized to use function: abs")
        } else {
            DbError::new(ResultCode::INTERRUPT, "interrupted")
        };
        assert_eq!(output.result.err().unwrap().error, expected);
        assert!(!host.interrupt_planning);
        let calls = host.authorizer_actions.unwrap();
        assert_eq!(
            calls.iter().filter(|&&action| action == crate::auth::SQLITE_FUNCTION).count(),
            2
        );
    }
}

#[test]
fn trigger_delete_authorizes_writable_directonly_virtual_table_before_failing() {
    const DELETE: i32 = 9;
    const FUNCTION: i32 = crate::auth::SQLITE_FUNCTION;
    use AuthorizerDecision::{Allow, Deny, Ignore};
    let predicate_calls = &[18, DELETE, FUNCTION];
    let abs_denied = b"not authorized to use function: abs".as_slice();
    for (writable, decision, deny_abs, code, message, actions) in [
        (true, Deny, true, ResultCode::AUTH, b"not authorized".as_slice(), &[18, DELETE][..]),
        (
            true, Allow, false, ResultCode::ERROR,
            b"unsafe use of virtual table \"v\"", predicate_calls,
        ),
        (true, Allow, true, ResultCode::ERROR, abs_denied, predicate_calls),
        (true, Ignore, true, ResultCode::ERROR, abs_denied, predicate_calls),
        (false, Deny, true, ResultCode::ERROR, b"table v may not be modified", &[18]),
    ] {
        let mut host = catalog_virtual_table();
        host.init = SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: 5,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        };
        host.schema_row = Some(SchemaLoadRow {
            object_type: Some(b"table"),
            name: Some(b"t"),
            table_name: Some(b"t"),
        });
        replay_schema(b"CREATE TABLE t(a INT);", &mut host);
        replay_trigger(
            &mut host,
            b"t",
            b"CREATE TRIGGER tr AFTER INSERT ON t BEGIN DELETE FROM v WHERE abs(1); END;",
        );
        host.vtab_writable = writable;
        host.vtab_risk = Some(Ok(VtabRisk::High));
        host.flags.insert(ConnectionFlags::TRUSTED_SCHEMA);
        host.function = Some(abs_function());
        host.authorizer_actions = Some(Vec::new());
        host.action_response = Some((DELETE, Ok(decision)));
        host.deny_function = deny_abs.then_some(b"abs");
        host.expected_auth_context = Some(b"tr");
        let output = prepare_first(b"INSERT INTO t VALUES(1);", &mut host, options());
        let error = output.result.err().expect("unsafe trigger must not publish bytecode");
        assert_eq!((error.error.code, error.error.message_bytes()), (code, message));
        assert_eq!(host.authorizer_actions.as_deref(), Some(actions));
    }
}

#[test]
fn schema_replay_registers_sqlite_sequence_for_autoincrement_insert() {
    let mut host = schema_replay_host(b"table", b"sqlite_sequence", 5);
    let aux = DbId::new(2).unwrap();
    host.init.db = Some(aux);
    replay_schema(b"CREATE TABLE sqlite_sequence(name,seq);", &mut host);
    let schema = host.schema(aux).unwrap().schema;
    let installed = *schema.tables.find(b"sqlite_sequence").unwrap();
    assert_eq!(schema.sequence_table, Some(installed));
    assert_eq!(host.schema.sequence_table, None);

    host.init.new_root_page = 6;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"table"),
        name: Some(b"t"),
        table_name: Some(b"t"),
    });
    replay_schema(
        b"CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT);",
        &mut host,
    );
    host.init = SchemaInitInfo::default();
    let code = program(prepare_first(
        b"INSERT INTO aux.t DEFAULT VALUES;",
        &mut host,
        options(),
    ));
    assert!(code.program.instructions().iter().any(|op| {
        op.opcode == Opcode::OpenWrite
            && op.p2 == vm::Operand::Int(5)
            && op.p3 == vm::Operand::Database(aux)
    }));
}

#[test]
fn schema_replay_rejects_a_host_that_leaves_the_sequence_slot_unset() {
    let mut host = schema_replay_host(b"table", b"sqlite_sequence", 5);
    host.schema_table_install = Some(|host, db, _, table, _| host.publish_loaded_table(db, table));
    let output = prepare_first(
        b"CREATE TABLE sqlite_sequence(name,seq);",
        &mut host,
        options(),
    );
    let error = output.result.err().unwrap();
    assert_eq!(error.error.code, ResultCode::INTERNAL);
    assert_eq!(
        error.error.message_bytes(),
        b"compile host did not register the installed sqlite_sequence table"
    );
}

#[test]
fn schema_replay_marks_preexisting_shadows_only_for_supported_modules() {
    for version in [2, 3] {
        let name = b"DOCS_data_extra";
        let mut host = schema_replay_host(b"table", name, 5);
        replay_schema(b"CREATE TABLE DOCS_data_extra(a);", &mut host);
        let flags = host.table(TABLE).unwrap().flags;
        assert!(!flags.contains(TableFlags::SHADOW));

        host.init.new_root_page = 0;
        host.schema_row = Some(SchemaLoadRow {
            object_type: Some(b"table"),
            name: Some(b"docs"),
            table_name: Some(b"docs"),
        });
        host.shadow_module_version = Some(version);
        replay_schema(b"CREATE VIRTUAL TABLE docs USING mod;", &mut host);
        let flags = host.table(TABLE).unwrap().flags;
        assert_eq!(flags.contains(TableFlags::SHADOW), version == 3);

        host.init = SchemaInitInfo::default();
        host.flags = ConnectionFlags::DEFENSIVE;
        host.shadow_read_only = Some(Ok(true));
        let output = prepare_first(
            b"INSERT INTO DOCS_data_extra VALUES(1);",
            &mut host,
            options(),
        );
        if version == 3 {
            assert_eq!(
                host.vtab_shadow_queries,
                [Box::from(b"data_extra".as_slice())]
            );
            let error = output.result.err().unwrap();
            assert_eq!(
                error.error.message_bytes(),
                b"table DOCS_data_extra may not be modified"
            );
        } else {
            assert!(host.vtab_shadow_queries.is_empty());
            program(output);
        }
    }
}

#[test]
fn prepare_lowers_materialized_and_coroutine_projections() {
    let mut host = crate::delete::tests::Host::new();
    let materialized = program(prepare_first(
        b"WITH q AS MATERIALIZED (SELECT 7 AS x) SELECT x FROM q;",
        &mut host,
        options(),
    ));
    let ops = materialized.program.instructions();
    assert!(ops.iter().any(|op| op.opcode == Opcode::OpenEphemeral));
    assert!(ops.iter().any(|op| op.opcode == Opcode::Column));

    let coroutine = program(prepare_first(
        b"SELECT x FROM (SELECT 8 AS x LIMIT 1) LIMIT 1;",
        &mut host,
        options(),
    ));
    let ops = coroutine.program.instructions();
    assert!(ops.iter().any(|op| op.opcode == Opcode::Yield));
    assert!(!ops.iter().any(|op| op.opcode == Opcode::Column));
    assert_integer_row(coroutine, &[8]);
}

#[test]
fn window_rewrite_preserves_integer_coercion_and_declared_collation_in_comparisons() {
    use crate::delete::tests::execution::run_query_programs;
    use crate::delete::tests::{column, Host};
    use storage::btree::BTREE_INTKEY;

    let mut host = Host::new();
    let mut a = column(b"a", Affinity::Integer);
    a.declared_type = Some(b"INTEGER".as_slice().into());
    a.flags.insert(core::sqliteint::ColumnFlags::HAS_TYPE);
    let mut b = column(b"b", Affinity::Text);
    b.collation = Some(b"NOCASE".as_slice().into());
    b.flags.insert(core::sqliteint::ColumnFlags::HAS_COLLATION);
    host.parent.columns = vec![a, b];
    host.parent.non_virtual_columns = 2;
    crate::window::window_functions(&mut host.window_functions).unwrap();
    let insert = program(prepare_first(b"INSERT INTO p VALUES (1,'a');", &mut host, options()));
    for (sql, count) in [
        (b"SELECT a='1', b='A' FROM p;".as_slice(), 2),
        (b"SELECT a='1', b='A', row_number() OVER () FROM p;", 3),
    ] {
        let code = program(prepare_first(sql, &mut host, options()));
        let comparisons: Vec<_> = code.program.instructions().iter()
            .filter(|op| matches!(op.opcode, Opcode::Eq | Opcode::Ne))
            .collect();
        assert!(comparisons.iter().any(|op| {
            op.p5 & u16::from(core::sqliteint::SQLITE_AFF_MASK) == Affinity::Integer as u16
        }), "INTEGER comparison must coerce the text literal");
        assert!(comparisons.iter().any(|op| matches!(
            &op.p4, P4::Collation { name, .. } if name.as_ref() == b"NOCASE"
        )), "TEXT comparison must be case insensitive");
        let rows = run_query_programs(
            &host.schema,
            &[BTREE_INTKEY],
            [Arc::clone(&insert.program), code.program],
            <[u8]>::cmp,
        )
        .unwrap();
        assert_eq!(rows, [vec![Value::Integer(1); count]]);
    }
}

#[test]
fn window_order_by_reports_the_last_misused_aggregate() {
    let mut host = crate::delete::tests::Host::new();
    host.parent.columns = vec![crate::delete::tests::column(b"x", Affinity::Integer)];
    host.parent.non_virtual_columns = 1;
    crate::window::window_functions(&mut host.window_functions).unwrap();
    for name in [b"sum", b"max"] {
        host.window_functions.insert(FuncDef {
            name: Arc::from(name.as_slice()),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|_, _| panic!("invalid SELECT must not execute")),
                finalize: Arc::new(|_| panic!("invalid SELECT must not execute")),
                window: None,
            },
            destructor: None,
        }).unwrap();
    }
    let output = prepare_first(
        b"SELECT row_number() OVER () FROM p ORDER BY sum(x), max(x);",
        &mut host,
        options(),
    );
    let Err(error) = output.result else { panic!("misused aggregates were accepted") };
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(error.error.message_bytes(), b"misuse of aggregate: max()");
}

#[test]
fn prepare_overrides_saved_sql_explain_before_lowering() {
    let mut host = crate::delete::tests::Host::new();
    for (sql, mode) in [
        (b"EXPLAIN SELECT 1;".as_slice(), ExplainMode::Bytecode),
        (b"EXPLAIN QUERY PLAN SELECT 1;", ExplainMode::QueryPlan { include_triggers: true }),
    ] {
        let mut opts = options();
        opts.reprepare = Some(OLD);
        opts.reprepare_mode = Some(ReprepareMode::Explain(mode));
        let code = program(prepare_first(sql, &mut host, opts));
        assert_eq!(code.explain, Some(mode));
        assert_eq!(
            code.program.instructions().iter().any(|op| op.opcode == Opcode::Explain),
            matches!(mode, ExplainMode::QueryPlan { .. })
        );
        assert_eq!(code.into_ready(&LiteralVmHost::default()).unwrap().vm.saved_sql(), Some(sql));
    }

    let sql = b"EXPLAIN QUERY PLAN SELECT 1;";
    let code = program(prepare_first(sql, &mut host, options()));
    assert_eq!(code.explain, Some(ExplainMode::QueryPlan { include_triggers: false }));
    let mut opts = options();
    opts.reprepare = Some(OLD);
    opts.reprepare_mode = Some(ReprepareMode::Normal);
    let code = program(prepare_first(sql, &mut host, opts));
    assert_eq!(code.explain, None);
    assert!(!code.program.instructions().iter().any(|op| op.opcode == Opcode::Explain));
    assert_eq!(code.program.metadata().sql.as_deref(), Some(sql.as_slice()));
    assert_integer_row(code, &[1]);
}

#[test]
fn incomplete_reprepare_options_are_rejected_before_parsing() {
    let sql = b"EXPLAIN QUERY PLAN SELECT 1;";
    for (reprepare, reprepare_mode) in [
        (Some(OLD), None),
        (None, Some(ReprepareMode::Normal)),
    ] {
        let opts = CompileOptions { reprepare, reprepare_mode, ..options() };
        let output = compile_first(
            sql,
            &mut Host::default(),
            opts,
            &mut on_finish(|_| panic!("invalid options must not reach lowering")),
        );
        assert_eq!(output.tail, sql);
        assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::MISUSE));
    }
}

#[test]
fn dispatch_finishes_only_the_first_statement_and_saves_exact_sql() {
    let mut count = 0;
    let output = compile_first(
        b"SELECT 1; SELECT \xff;",
        &mut Host::default(),
        options(),
        &mut on_finish(|context| {
            count += 1;
            halt(context)
        }),
    );
    assert_eq!(count, 1);
    assert_eq!(output.tail, b" SELECT \xff;");
    let prepared = program(output);
    assert_eq!(
        prepared.program.metadata().sql.as_deref(),
        Some(&b"SELECT 1;"[..])
    );
    assert_eq!(prepared.program.instructions()[1].opcode, Opcode::Halt);
}

#[test]
fn dispatch_never_packages_empty_or_malformed_input() {
    let mut opts = options();
    opts.opcode_limit = 0;
    let mut host = Host::default();
    let mut actions = on_finish(|_| panic!("no valid statement to finish"));
    let empty = compile_first(b"; -- empty", &mut host, opts, &mut actions);
    assert!(matches!(empty.result, Ok(CompileStatement::Empty)));
    assert!(empty.tail.is_empty());

    let malformed = compile_first(b"SELECT !;SELECT 1;", &mut host, options(), &mut actions);
    assert_eq!(malformed.first_error_span, Some(7..8));
    assert_eq!(malformed.tail, b"!;SELECT 1;");
    assert!(matches!(malformed.result, Err(error) if error.error.code == ResultCode::ERROR));
}

#[test]
fn draft_promotion_enables_constant_factoring_only_on_first_top_level_use() {
    for (depth, before, after) in [(0, false, true), (1, false, false), (1, true, true)] {
        let mut host = Host::default();
        let mut parse = Parse {
            ok_const_factor: before,
            ..Parse::default()
        };
        let opts = options();
        let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);

        CompileContext::new(&mut state, opts.parser, Default::default(), depth)
            .with_vdbe(|draft| {
                assert_eq!(draft.parser().ok_const_factor, after, "parse depth {depth}");
                draft.parser().ok_const_factor = false;
                Ok(())
            })
            .unwrap();

        CompileContext::new(&mut state, opts.parser, Default::default(), 0)
            .with_vdbe(|draft| {
                assert!(!draft.parser().ok_const_factor);
                Ok(())
            })
            .unwrap();
    }
}

#[test]
fn dispatch_reports_an_opcode_limit_failure_when_a_draft_is_needed() {
    let mut opts = options();
    opts.opcode_limit = 0;
    let output = compile_first(
        b"SELECT 1;",
        &mut Host::default(),
        opts,
        &mut on_finish(|context| {
            assert_eq!(context.has_vdbe_draft(), Ok(false));
            let error = halt(context).unwrap_err();
            assert_eq!(context.has_vdbe_draft(), Err(error.error.clone()));
            Err(error)
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::NOMEM));
}

#[test]
fn dispatch_preserves_finalization_error_and_statement_tail() {
    let error = DbError::new(
        ResultCode::ERROR_MISSING_COLLSEQ,
        "no such collation sequence",
    );
    let output = compile_first(
        b"SELECT 1; SELECT 2;",
        &mut Host::default(),
        options(),
        &mut on_finish(|context| {
            context.with_parse(|parse| {
                parse.error = Some(error.clone());
                Ok(())
            })?;
            Ok(())
        }),
    );
    assert_eq!(output.tail, b" SELECT 2;");
    assert!(matches!(output.result, Err(actual) if actual.error == error));
}

#[test]
fn authorizer_presence_tracks_the_host_without_invoking_the_callback() {
    let mut host = Host::default();
    for callback_generation in [None, Some(1)] {
        host.callback_generation = callback_generation;
        let output = compile_first(
            b"SELECT 1;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                assert_eq!(context.has_authorizer(), callback_generation.is_some());
                halt(context)
            }),
        );
        program(output);
        assert_eq!(host.schema.generation, 0);
    }
}

#[test]
fn authorizer_suspension_nests_and_restores_dispatch_on_success_and_error() {
    let request = || AuthorizerRequest {
        action: crate::auth::SQLITE_READ,
        detail1: Some(b"t"),
        detail2: Some(b"a"),
        database: Some(b"main"),
        context: None,
    };
    let error = DbError::new(ResultCode::ERROR, "could not derive view columns");
    for expected in [Ok(1), Err(error)] {
        let mut host = Host {
            callback_generation: Some(1),
            ..Host::default()
        };
        host.limits[10] = 1;
        let mut parse = Parse::default();
        let opts = options();
        let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);
        let mut context = CompileContext::new(&mut state, opts.parser, Default::default(), 0);
        assert!(context.has_authorizer());

        let result = context.with_authorizer_suspended(|outer| {
            assert!(!outer.has_authorizer());
            assert!(!outer.tail().mode.is_special());
            let inner_result = outer.with_authorizer_suspended(|inner| {
                assert!(!inner.has_authorizer());
                assert_eq!(inner.authorize(request())?, AuthorizerDecision::Allow);
                expected.clone()
            });
            assert_eq!(inner_result, expected);
            assert!(!outer.has_authorizer());
            outer.with_trigger_subprogram(
                TriggerId(17),
                TriggerOp::Insert,
                ConflictAction::Default,
                |child| {
                    assert!(!child.has_authorizer());
                    assert_eq!(child.authorize(request())?, AuthorizerDecision::Allow);
                    Ok(())
                },
            )?;
            inner_result
        });
        assert_eq!(result, expected);
        assert!(context.has_authorizer());
        let observed = context.catalog_schema(DbId::MAIN).unwrap();
        assert_eq!(observed.schema.generation, 0);
        assert_eq!(
            context.authorize(request()).unwrap(),
            AuthorizerDecision::Allow
        );
        assert_eq!(host.schema.generation, 1);
    }
}

#[test]
fn catalog_read_is_stamped_before_a_reentrant_callback() {
    let mut host = Host {
        table: Some(ordinary_table()),
        callback_generation: Some(1),
        ..Host::default()
    };
    let output = compile_first(
        b"SELECT * FROM t;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            assert_eq!(
                context.catalog_table(DbId::MAIN, TABLE)?.name.as_ref(),
                b"t"
            );
            context.with_parse(|parse| {
                parse.cookie_mask.set(DbId::MAIN);
                Ok(())
            })?;
            context.authorize(AuthorizerRequest {
                action: 20,
                detail1: Some(b"t"),
                detail2: None,
                database: Some(b"main"),
                context: None,
            })?;
            halt(context)
        }),
    );
    assert_eq!(host.schema.generation, 1);
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
}

fn indexed_host() -> Host {
    let name = b"i".as_slice();
    let mut host = Host {
        index: Some(Index {
            name: name.into(),
            columns: vec![IndexedColumn::Column(0), IndexedColumn::Rowid],
            row_estimates: Vec::new(),
            table: TABLE,
            affinities: vec![Affinity::Text, Affinity::Integer],
            schema: SCHEMA,
            sort_orders: vec![SortFlags::DESC, SortFlags::default()],
            collations: vec![
                KeyCollation::Named(b"custom".as_slice().into()),
                KeyCollation::IntrinsicBinary,
            ],
            predicate: None,
            expressions: Default::default(),
            root: SchemaRoot::Page(6),
            row_size_estimate: 0,
            key_columns: 1,
            on_error: ConflictAction::Abort,
            kind: IndexKind::Application,
            unordered: false,
            unique_not_null: true,
            resized: false,
            covering: false,
            no_skip_scan: false,
            has_stat1: false,
            no_query: false,
            ascending_key_bug: false,
            has_virtual_column: false,
            has_expression: false,
            not_indexed_columns: 0,
        }),
        ..Host::default()
    };
    host.schema
        .indexes
        .insert(name.into(), Some(INDEX))
        .unwrap();
    host
}

fn attached_reindex_host() -> Host {
    let mut host = schema_replay_host(b"table", b"target", 5);
    let aux = DbId::new(2).unwrap();
    host.init.db = Some(aux);
    replay_schema(b"CREATE TABLE target(a);", &mut host);
    host.init = SchemaInitInfo::default();
    host.table.as_mut().unwrap().indexes = vec![INDEX, IndexId(INDEX.0 + 1)];
    let mut index = indexed_host().index.unwrap();
    let mut other = indexed_host().index.unwrap();
    for (index, name) in [(&mut index, b"idx".as_slice()), (&mut other, b"other_idx")] {
        index.name = name.into();
        index.schema = host.databases[aux.index()].schema;
        index.collations[0] = KeyCollation::IntrinsicBinary;
    }
    other.root = SchemaRoot::Page(7);
    host.schema_mut(aux)
        .indexes
        .insert(index.name.clone(), Some(INDEX))
        .unwrap();
    let other_id = IndexId(INDEX.0 + 1);
    host.schema_mut(aux)
        .indexes
        .insert(other.name.clone(), Some(other_id))
        .unwrap();
    host.index = Some(index);
    host.other_indexes.push((other_id, other));
    host
}

#[test]
fn prepare_reindex_resolves_qualified_index_and_table_in_sql_order() {
    let mut host = attached_reindex_host();
    let aux = DbId::new(2).unwrap();
    for (sql, roots) in [
        (b"REINDEX [aux].[idx];".as_slice(), [6].as_slice()),
        (b"REINDEX aux.target;", &[6, 7]),
    ] {
        let code = program(prepare_first(sql, &mut host, options()));
        let rebuilt: Vec<_> = code
            .program
            .instructions()
            .iter()
            .filter(|op| op.opcode == Opcode::Clear)
            .map(|op| {
                assert_eq!(op.p2, vm::Operand::Database(aux));
                op.p1.as_i32().unwrap()
            })
            .collect();
        assert_eq!(rebuilt, roots);
    }
}

#[test]
fn prepare_reindex_continues_recorded_denials_but_not_fatal_host_errors() {
    let mut host = attached_reindex_host();
    host.reindex_authorizer = Some(|name| {
        if name == b"idx" {
            Ok(AuthorizerDecision::Deny)
        } else {
            Err(DbError::new(ResultCode::ERROR, "authorizer malfunction"))
        }
    });
    let sql = b"REINDEX aux.target;";
    let error = prepare_first(sql, &mut host, options())
        .result
        .err()
        .unwrap();
    assert_eq!(error.error.code, ResultCode::ERROR);
    assert_eq!(error.error.message_bytes(), b"authorizer malfunction");
    assert_eq!(
        host.reindex_checks,
        [Box::from(b"idx".as_slice()), Box::from(b"other_idx".as_slice())]
    );

    host.reindex_checks.clear();
    host.reindex_authorizer =
        Some(|_| Err(DbError::new(ResultCode::IOERR, "authorizer host failure")));
    let error = prepare_first(sql, &mut host, options())
        .result
        .err()
        .unwrap();
    assert_eq!(error.error.code, ResultCode::IOERR);
    assert_eq!(host.reindex_checks, [Box::from(b"idx".as_slice())]);
}

#[test]
fn prepare_reindex_authorizer_can_replace_an_earlier_missing_collation() {
    for deny in [false, true] {
        let mut host = attached_reindex_host();
        host.index.as_mut().unwrap().collations[0] = KeyCollation::Named(b"gone".as_slice().into());
        if deny {
            host.reindex_authorizer = Some(|name| {
                Ok(if name == b"other_idx" {
                    AuthorizerDecision::Deny
                } else {
                    AuthorizerDecision::Allow
                })
            });
        } else {
            host.reindex_authorizer = Some(|_| Ok(AuthorizerDecision::Allow));
        }
        let error = prepare_first(b"REINDEX aux.target;", &mut host, options())
            .result
            .err()
            .unwrap()
            .error;
        let expected = if deny {
            DbError::new(ResultCode::AUTH, "not authorized")
        } else {
            DbError::new(ResultCode::ERROR_RETRY, "no such collation sequence: gone")
        };
        assert_eq!(error, expected);
        assert_eq!(host.collation_requests, 1);
        assert_eq!(
            host.reindex_checks,
            [Box::from(b"idx".as_slice()), Box::from(b"other_idx".as_slice())]
        );
    }
}

fn read_index_key(host: &mut Host) -> DbResult<Arc<KeyInfo>> {
    let opts = options();
    let mut parse = Parse::default();
    let mut state = CompileState::new(host, &mut parse, opts.opcode_limit);
    CompileContext::new(&mut state, opts.parser, Default::default(), 0)
        .catalog_index_key_info(DbId::MAIN, INDEX)
}

#[test]
fn catalog_index_key_info_resolves_collations_and_rechecks_schema() {
    let mut host = indexed_host();
    host.supply_index_collation = true;
    let key = read_index_key(&mut host).unwrap();
    assert!(matches!(
        key.as_ref(),
        KeyInfo::Index { encoding: Encoding::Utf8, key_fields: 1, fields }
            if fields.len() == 2
                && matches!(&fields[0].collation, KeyCollation::Named(name) if name.as_ref() == b"custom")
                && fields[0].sort == SortFlags::DESC
                && fields[1].collation == KeyCollation::IntrinsicBinary
    ));
    assert_eq!(host.collation_requests, 1);
    assert!(!host.index(INDEX).unwrap().no_query);

    let mut host = indexed_host();
    host.supply_index_collation = true;
    host.callback_generation = Some(1);
    assert_eq!(
        read_index_key(&mut host).unwrap_err().code,
        ResultCode::SCHEMA
    );
    assert_eq!(host.collation_requests, 1);
}

#[test]
fn catalog_index_key_info_preserves_retry_and_live_index_mark() {
    let mut host = indexed_host();
    let error = read_index_key(&mut host).unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR_RETRY);
    assert_eq!(error.message_bytes(), b"no such collation sequence: custom");
    assert!(host.index(INDEX).unwrap().no_query);
    assert_eq!(host.schema.generation, 0);

    let error = read_index_key(&mut host).unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
    assert_eq!(error.message_bytes(), b"no such collation sequence: custom");
}

#[test]
fn a_draft_cannot_add_an_unstamped_database() {
    let output = compile_first(
        b"SELECT 1;",
        &mut Host::default(),
        options(),
        &mut on_finish(|context| {
            context.with_vdbe(|draft| {
                draft.code().uses_btree(DbId::MAIN, false);
                Ok(())
            })?;
            halt(context)
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::INTERNAL));
}

#[test]
fn stored_create_installs_without_a_draft_but_normal_create_emits_bytecode() {
    let mut host = Host {
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: 5,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        ..Host::default()
    };
    let mut actions = on_finish(|context| {
        let init = context.connection().schema_load;
        if let Some(db) = init.db {
            let mut descriptor = ordinary_table();
            descriptor.root = SchemaRoot::Page(init.new_root_page);
            context.install_schema_object(db, SchemaObject::Table(descriptor))?;
        } else {
            context.catalog_schema(DbId::MAIN)?;
            let register = context.alloc_registers(NonZeroU32::MIN)?;
            context.with_vdbe(|draft| {
                draft.code().uses_btree(DbId::MAIN, false);
                draft.code().emit_op3(
                    Opcode::CreateBtree,
                    0,
                    register.0 as i32,
                    i32::from(storage::btree::BTREE_INTKEY),
                )
            })?;
            halt(context)?;
        }
        Ok(())
    });
    let sql = b"CREATE TABLE t(a);";
    let mut opts = options();
    opts.opcode_limit = 0;
    let loaded = compile_first(sql, &mut host, opts, &mut actions);
    assert!(matches!(loaded.result, Ok(CompileStatement::SchemaOnly)));
    assert_eq!(host.table(TABLE).unwrap().root, SchemaRoot::Page(5));

    let mut host = Host::default();
    let created = program(compile_first(sql, &mut host, options(), &mut actions));
    assert_eq!(
        created.program.instructions()[1].opcode,
        Opcode::CreateBtree
    );
    assert!(host.table.is_none());
}

#[test]
fn rename_reductions_keep_the_transient_table_and_column_token_in_scope() {
    let mut host = with_attached_schemas(Host::default());
    host.init.db = Some(DbId::MAIN);
    host.limits[2] = 32;
    host.callback_generation = Some(1);
    let db = DbId::new(2).unwrap();
    let sql = b"cReAtE TABLE t(/* stored comment */ [id]);";
    let offset = sql.iter().position(|&b| b == b'[').unwrap();
    let column = Token {
        bytes: &sql[offset..sql.len() - 2],
        offset,
    };
    let mut id = None;
    let captured = CompileContext::with_rename_reductions(
        sql,
        &mut host,
        db,
        ParseOptions {
            comments_enabled: false,
            ..options().parser
        },
        &mut on_finish(|context| {
            assert_eq!(context.tail().mode, ParseMode::Rename);
            assert_eq!(context.connection().schema_load.db, Some(db));
            assert!(!context.has_authorizer());
            let mut table = ordinary_table();
            table.schema = context.catalog_schema(db)?.id;
            let table = context.store_transient_table(table)?;
            id = Some(table);
            let mut draft = TableDraft::for_transient(db, table, column);
            add_column(
                context,
                Some(&mut draft),
                column,
                Token {
                    bytes: b"",
                    offset: column.offset + column.bytes.len(),
                },
            )?;
            context.capture_rename_table(&mut draft)?;
            assert!(!context.has_vdbe_draft()?);
            Ok(())
        }),
        |context, object| {
            let RenameObject::Table { id, .. } = object else {
                panic!("expected a table from the reduction");
            };
            assert_eq!(context.transient_table(id)?.columns[0].name.as_ref(), b"id");
            assert_eq!(
                context
                    .tail()
                    .rename_tokens
                    .unmap(RenameTarget::ColumnName {
                        table: id,
                        column: 0,
                    }),
                Some(column)
            );
            Ok(id)
        },
    )
    .unwrap();
    assert_eq!(Some(captured), id);
    assert_eq!(host.init.db, Some(DbId::MAIN));
    assert!(host.table.is_none());
    assert_eq!(host.schema.generation, 0);
}

#[test]
fn alter_rename_column_rewrites_the_single_integer_without_rowid_key() {
    use crate::alter::{invoke_alter_scalar, sqlite3_alter_functions};
    use core::sqliteint::FuncDefHash;

    let original = b"CREATE TABLE t(id INTEGER, PRIMARY KEY(id)) WITHOUT ROWID";
    let mut host = schema_replay_host(b"table", b"t", 5);
    replay_schema(b"CREATE TABLE t(id INTEGER);", &mut host);
    host.init = SchemaInitInfo::default();
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    let mut runtime = AlterTestRuntime(host, true);

    let mut builtins = FuncDefHash::default();
    sqlite3_alter_functions(&mut builtins).unwrap();
    let rename = builtins.overloads(b"sqlite_rename_column").next().unwrap();
    let settings = ValueSettings::default();
    let text = |bytes: &[u8]| {
        Mem::from_value(
            Value::Text {
                bytes: bytes.to_vec(),
                encoding: Encoding::Utf8,
            },
            settings,
        )
    };
    let integer = |n| Mem::from_value(Value::Integer(n), settings);
    let args = [
        text(original),
        text(b"table"),
        text(b"t"),
        text(b"main"),
        text(b"t"),
        integer(0),
        text(b"k"),
        integer(0),
        integer(0),
    ];
    let args: Vec<_> = args.iter().map(Mem::callback_value).collect();
    let result = invoke_alter_scalar(&mut runtime, options().parser, rename, &args).unwrap();
    let Some(Value::Text { bytes, .. }) = result else {
        panic!("expected rewritten DDL")
    };
    assert_eq!(
        bytes,
        b"CREATE TABLE t(k INTEGER, PRIMARY KEY(k)) WITHOUT ROWID"
    );

    let mut reload = schema_replay_host(b"table", b"t", 5);
    reload.schema_table_install = Some(|host, db, draft, table, indexes| {
        assert_eq!(table.columns[0].name.as_ref(), b"k");
        assert!(table.flags.contains(TableFlags::WITHOUT_ROWID));
        assert_eq!(table.integer_primary_key_column, None);
        assert_eq!(indexes.len(), 1);
        assert!(indexes[0].is_primary_key());
        assert_eq!(indexes[0].table, draft);
        assert_eq!(indexes[0].columns, [IndexedColumn::Column(0)]);
        host.publish_loaded_table(db, table)
    });
    replay_schema(&bytes, &mut reload);
}

#[test]
fn native_rename_reductions_keep_all_using_identifiers_under_one_list_id() {
    let sql = b"CREATE VIEW v AS SELECT * FROM p JOIN q USING (first, [second]);";
    let offset = sql
        .windows(b"first".len())
        .position(|s| s == b"first")
        .unwrap();
    let list = core::sqliteint::IdListId(u32::try_from(offset).unwrap());
    CompileContext::with_rename_reductions(
        sql,
        &mut crate::delete::tests::Host::new(),
        DbId::MAIN,
        options().parser,
        &mut crate::actions::CompilerActions::default(),
        |context, _| {
            let tokens = &context.tail().rename_tokens;
            assert_eq!(
                tokens.lookup(RenameTarget::Identifier { list, item: 0 }),
                Some(Token { bytes: b"first", offset })
            );
            assert_eq!(
                tokens.lookup(RenameTarget::Identifier { list, item: 1 }),
                Some(Token { bytes: b"[second]", offset: offset + b"first, ".len() })
            );
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn rename_inspection_can_use_and_mutate_the_reduction_backend() {
    #[derive(Default)]
    struct CaptureTable {
        table: Option<TableId>,
    }

    impl CompileActions for CaptureTable {
        type Value<'sql> = ();

        fn reduce<'sql>(
            &mut self,
            context: &mut CompileContext<'_, 'sql, '_>,
            reduction: Reduction<'sql>,
            _: &mut [StackEntry<'sql, ()>],
        ) -> Result<Minor<'sql, ()>, ParseError> {
            if reduction.rule == Rule::FINISH_STATEMENT {
                let id = context.store_transient_table(ordinary_table())?;
                let mut draft =
                    TableDraft::for_transient(DbId::MAIN, id, reduction.lookahead.token);
                context.capture_rename_table(&mut draft)?;
                self.table = Some(id);
            }
            Ok(Minor::Empty)
        }
    }

    let mut actions = CaptureTable::default();
    CompileContext::with_rename_reductions_and_actions(
        b"CREATE TABLE t(a);",
        &mut Host::default(),
        DbId::MAIN,
        options().parser,
        &mut actions,
        |context, object, actions| {
            let RenameObject::Table { id, .. } = object else {
                panic!("expected a table from the reduction");
            };
            assert_eq!(actions.table.take(), Some(id));
            assert_eq!(context.transient_table(id)?.name.as_ref(), b"t");
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(actions.table, None);
}

#[test]
fn rename_reductions_propagate_failure_and_run_parse_cleanup() {
    let cleaned = Arc::new(AtomicBool::new(false));
    let mut host = Host::default();
    let failure = DbError::new(ResultCode::ERROR_RETRY, "catalog requested a retry");
    let error = CompileContext::with_rename_reductions(
        b"CREATE TABLE t(a);",
        &mut host,
        DbId::MAIN,
        options().parser,
        &mut on_finish(|context| {
            let cleaned = Arc::clone(&cleaned);
            context.with_parse(|parse| {
                parse.cleanup.push(ParseCleanup::new(move || {
                    cleaned.store(true, Ordering::Relaxed);
                }));
                Ok(())
            })?;
            Err(failure.clone().into())
        }),
        |_, _| -> DbResult<()> { panic!("failed reductions cannot be inspected") },
    )
    .unwrap_err();
    assert_eq!(error.error, failure);
    assert!(cleaned.load(Ordering::Relaxed));

    let error = CompileContext::with_rename_reductions(
        b"CREATE TABLE t(a);",
        &mut host,
        DbId::MAIN,
        options().parser,
        &mut on_finish(|_| Ok(())),
        |_, _| -> DbResult<()> { panic!("missing schema object cannot be inspected") },
    )
    .unwrap_err();
    assert_eq!(error.error.code, ResultCode::CORRUPT);
}

#[test]
fn schema_load_keeps_an_existing_vm_draft() {
    let mut host = Host {
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        ..Host::default()
    };
    let code = program(compile_first(
        b"SELECT 1;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            assert_eq!(context.has_vdbe_draft(), Ok(false));
            halt(context)?;
            assert_eq!(context.has_vdbe_draft(), Ok(true));
            Ok(())
        }),
    ));
    assert_eq!(code.program.instructions()[1].opcode, Opcode::Halt);
    assert_eq!(code.program.metadata().sql, None);
    assert_eq!(code.metadata.prepare_flags(), core::sqliteint::PrepareFlags(0));
    let ready = code.into_ready(&LiteralVmHost::default()).unwrap();
    assert_eq!(ready.vm.saved_sql(), None);
    assert!(ready.metadata.reprepare_input(&ready.vm).is_none());
}

#[test]
fn stored_table_hands_off_its_indexes_and_foreign_keys_to_the_catalog() {
    let mut host = Host {
        init: SchemaInitInfo {
            db: Some(DbId::MAIN),
            new_root_page: 5,
            busy: SchemaLoadState::Loading,
            ..SchemaInitInfo::default()
        },
        schema_table_install: Some(|_, db, draft, table, indexes| {
            assert_eq!(db, DbId::MAIN);
            assert!(CompileContext::is_transient_table_id(draft));
            assert_eq!(table.name.as_ref(), b"t");
            let TableKind::Ordinary { foreign_keys, .. } = table.kind else {
                panic!("expected an ordinary schema table");
            };
            assert_eq!(foreign_keys.len(), 1);
            assert_eq!(foreign_keys[0].child, draft);
            assert_eq!(foreign_keys[0].parent_name.as_ref(), b"parent");
            assert_eq!(indexes.len(), 1);
            assert_eq!(indexes[0].table, draft);
            assert_eq!(indexes[0].kind, IndexKind::Unique);
            Ok(TABLE)
        }),
        ..Host::default()
    };
    let mut opts = options();
    opts.opcode_limit = 0;
    let output = compile_first(
        b"CREATE TABLE t(a UNIQUE REFERENCES parent);",
        &mut host,
        opts,
        &mut on_finish(|context| {
            let draft = context.store_transient_table(ordinary_table())?;
            let TableKind::Ordinary { foreign_keys, .. } =
                &mut context.transient_table_mut(draft)?.kind
            else {
                unreachable!()
            };
            foreign_keys.push(FKey {
                child: draft,
                parent_name: b"parent".as_slice().into(),
                columns: Vec::new(),
                deferred: false,
                on_delete: ConflictAction::None,
                on_update: ConflictAction::None,
                action_triggers: [None; 2],
            });
            let mut index = indexed_host().index.unwrap();
            index.table = draft;
            index.kind = IndexKind::Unique;
            let table = context.take_transient_table(draft)?;
            let id =
                context.install_schema_table_with_indexes(DbId::MAIN, draft, table, vec![index])?;
            assert_eq!(id, TABLE);
            Ok(())
        }),
    );
    assert!(matches!(output.result, Ok(CompileStatement::SchemaOnly)));
}

#[test]
fn bundled_schema_table_install_rejects_the_wrong_phase_or_owner() {
    for (depth, db, busy, index_schema, expected) in [
        (
            0,
            DbId::MAIN,
            SchemaLoadState::Idle,
            SCHEMA,
            ResultCode::INTERNAL,
        ),
        (
            1,
            DbId::MAIN,
            SchemaLoadState::Loading,
            SCHEMA,
            ResultCode::INTERNAL,
        ),
        (
            0,
            DbId::TEMP,
            SchemaLoadState::Loading,
            SCHEMA,
            ResultCode::INTERNAL,
        ),
        (
            0,
            DbId::MAIN,
            SchemaLoadState::Loading,
            SchemaId(SCHEMA.0 + 1),
            ResultCode::SCHEMA,
        ),
    ] {
        let mut host = Host {
            init: SchemaInitInfo {
                db: Some(db),
                busy,
                ..SchemaInitInfo::default()
            },
            ..Host::default()
        };
        let opts = options();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);
        let mut context = CompileContext::new(&mut state, opts.parser, Default::default(), depth);
        let draft = context.store_transient_table(ordinary_table()).unwrap();
        let table = context.take_transient_table(draft).unwrap();
        let mut index = indexed_host().index.unwrap();
        index.table = draft;
        index.schema = index_schema;
        let error = context
            .install_schema_table_with_indexes(DbId::MAIN, draft, table, vec![index])
            .unwrap_err();
        assert_eq!(error.code, expected);
    }
}

#[test]
fn orphaned_trigger_marks_only_the_active_temp_schema_load() {
    for (db, busy, should_mark) in [
        (DbId::TEMP, SchemaLoadState::Loading, true),
        (DbId::MAIN, SchemaLoadState::Loading, false),
        (DbId::TEMP, SchemaLoadState::Idle, false),
    ] {
        let mut host = Host {
            init: SchemaInitInfo {
                db: Some(db),
                busy,
                ..SchemaInitInfo::default()
            },
            ..Host::default()
        };
        let output = compile_first(
            b"CREATE TEMP TRIGGER t AFTER INSERT ON absent BEGIN SELECT 1; END;",
            &mut host,
            options(),
            &mut on_finish(|context| Ok(context.mark_orphaned_temp_trigger()?)),
        );
        if should_mark {
            assert!(matches!(output.result, Ok(CompileStatement::SchemaOnly)));
        } else {
            assert!(
                matches!(output.result, Err(error) if error.error.code == ResultCode::INTERNAL)
            );
        }
        assert_eq!(host.init.orphan_trigger, should_mark);
    }
}

#[test]
fn schema_load_row_preserves_stored_values_without_leaking_into_normal_prepare() {
    let mut host = Host {
        init: SchemaInitInfo {
            busy: SchemaLoadState::StrictAlterReload,
            db: Some(DbId::MAIN),
            ..SchemaInitInfo::default()
        },
        ..Host::default()
    };
    let sql = b"CREATE TRIGGER t AFTER INSERT ON tab BEGIN SELECT 1; END;";
    for table_name in [Some(b"TaB".as_slice()), None] {
        host.schema_row = Some(SchemaLoadRow {
            object_type: Some(b"TrIgGeR"),
            name: Some(b"t\xff"),
            table_name,
        });
        let output = compile_first(
            sql,
            &mut host,
            options(),
            &mut on_finish(|context| {
                let row = context.schema_load_row()?;
                assert_eq!(row.object_type, Some(b"TrIgGeR".as_slice()));
                assert_eq!(row.name, Some(b"t\xff".as_slice()));
                assert_eq!(row.table_name, table_name);
                Ok(())
            }),
        );
        assert!(matches!(output.result, Ok(CompileStatement::SchemaOnly)));
    }

    host.init.end_reload();
    let output = compile_first(
        sql,
        &mut host,
        options(),
        &mut on_finish(|context| Err(context.schema_load_row().unwrap_err().into())),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::INTERNAL));
}

#[test]
fn shadow_queries_use_live_host_state_and_reject_stale_catalog_results() {
    let error = DbError::new(ResultCode::NOMEM, "shadow-name lookup failed");
    for generation in [None, Some(1)] {
        let mut host = Host {
            flags: ConnectionFlags::DEFENSIVE,
            shadow_read_only: Some(Ok(false)),
            shadow_name: Some(|db, name| {
                assert_eq!(db, DbId::MAIN);
                match name {
                    b"docs_data" => Ok(true),
                    b"docs_index" => {
                        Err(DbError::new(ResultCode::NOMEM, "shadow-name lookup failed"))
                    }
                    _ => Ok(false),
                }
            }),
            callback_generation: generation,
            ..Host::default()
        };
        let mut parse = Parse::default();
        let opts = options();
        let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);
        let mut context = CompileContext::new(&mut state, opts.parser, Default::default(), 0);
        assert!(!context.read_only_shadow_tables().unwrap());
        let result = context.shadow_table_name(DbId::MAIN, b"docs_data");
        if generation.is_some() {
            assert_eq!(result.unwrap_err().code, ResultCode::SCHEMA);
        } else {
            assert!(result.unwrap());
            assert_eq!(
                context.shadow_table_name(DbId::MAIN, b"docs_index"),
                Err(error.clone())
            );
        }
    }
}

#[test]
fn view_column_cache_updates_the_live_view_only_when_its_dependencies_are_current() {
    let db = DbId::TEMP;
    let name = b"v".as_slice();
    let existing = TableFlags::NO_VISIBLE_ROWID;
    let propagated = TableFlags::HAS_HIDDEN;
    for stale_dependency in [false, true] {
        let mut host = with_attached_schemas(Host {
            callback_generation: Some(1),
            ..Host::default()
        });
        let mut view = table(
            name,
            TableKind::View {
                select: Box::default(),
            },
        );
        view.schema = host.databases[db.index()].schema;
        view.flags = existing;
        host.table = Some(view);
        let schema = &mut host.extra_schemas[0];
        schema.tables.insert(name.into(), Some(TABLE)).unwrap();
        schema.flags = SchemaFlags::LOADED;
        schema.cookie = 7;
        schema.generation = 3;

        let mut parse = Parse::default();
        let opts = options();
        let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);
        let mut context = CompileContext::new(&mut state, opts.parser, Default::default(), 0);
        assert!(context.catalog_table(db, TABLE).unwrap().columns.is_empty());
        context.catalog_schema(DbId::MAIN).unwrap();
        if stale_dependency {
            context
                .authorize(AuthorizerRequest {
                    action: crate::auth::SQLITE_READ,
                    detail1: Some(b"t"),
                    detail2: Some(b"a"),
                    database: Some(b"main"),
                    context: None,
                })
                .unwrap();
        }
        let columns = vec![Column {
            name: b"a".as_slice().into(),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Integer,
            not_null: ConflictAction::None,
            size_estimate: 0,
            name_hash: 0,
            default_index: None,
            flags: core::sqliteint::ColumnFlags::HIDDEN,
        }];
        let result = context.cache_view_columns(db, TABLE, columns, propagated);
        if stale_dependency {
            assert_eq!(result.unwrap_err().code, ResultCode::SCHEMA);
            let view = host.table(TABLE).unwrap();
            assert!(view.columns.is_empty());
            assert_eq!(view.non_virtual_columns, 0);
            assert_eq!(view.flags, existing);
            assert_eq!(host.schema(db).unwrap().schema.flags, SchemaFlags::LOADED);
        } else {
            result.unwrap();
            let view = context.catalog_table(db, TABLE).unwrap();
            assert_eq!(view.columns[0].name.as_ref(), b"a");
            assert_eq!(view.non_virtual_columns, 1);
            assert_eq!(view.flags, existing.union(propagated));
            let schema = context.catalog_schema(db).unwrap().schema;
            assert_eq!(schema.tables.find(name), Some(&TABLE));
            assert_eq!((schema.cookie, schema.generation), (7, 3));
            assert_eq!(
                schema.flags,
                SchemaFlags::LOADED.union(SchemaFlags::UNRESET_VIEWS)
            );
            assert_eq!(host.schema.generation, 0);
        }
    }
}

#[test]
fn row_estimate_floor_updates_the_live_table_without_invalidating_its_schema() {
    let mut host = Host {
        table: Some(ordinary_table()),
        callback_generation: Some(1),
        ..Host::default()
    };
    let mut parse = Parse::default();
    let opts = options();
    let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);
    let mut context = CompileContext::new(&mut state, opts.parser, Default::default(), 0);
    let db = DbId::MAIN;
    let estimate = context.catalog_table(db, TABLE).unwrap().row_estimate;
    context
        .raise_table_row_estimate(db, TABLE, estimate + 10)
        .unwrap();
    context
        .raise_table_row_estimate(db, TABLE, estimate + 5)
        .unwrap();
    assert_eq!(
        context.catalog_table(db, TABLE).unwrap().row_estimate,
        estimate + 10
    );

    context
        .authorize(AuthorizerRequest {
            action: 1, // SQLITE_CREATE_INDEX
            detail1: Some(b"idx"),
            detail2: Some(b"t"),
            database: Some(b"main"),
            context: None,
        })
        .unwrap();
    assert_eq!(
        context
            .raise_table_row_estimate(db, TABLE, estimate + 20)
            .unwrap_err()
            .code,
        ResultCode::SCHEMA
    );
    assert_eq!(host.table(TABLE).unwrap().row_estimate, estimate + 10);
}

#[test]
fn eponymous_lookup_distinguishes_misses_and_callback_errors_from_stale_results() {
    let hit = Some((DbId::MAIN, TABLE));
    let stale = DbError::new(ResultCode::SCHEMA, "database schema has changed");
    let connect_error = DbError::new(ResultCode::IOERR_NOMEM, "module initialization failed");
    for (generation, outcome, expected) in [
        (None, Ok(hit), Ok(hit)),
        (None, Ok(None), Ok(None)),
        (Some(1), Ok(hit), Err(stale.clone())),
        (Some(1), Ok(None), Err(stale)),
        (Some(1), Err(connect_error.clone()), Err(connect_error)),
    ] {
        let mut host = virtual_table_host();
        host.table
            .as_mut()
            .unwrap()
            .flags
            .insert(TableFlags::EPONYMOUS);
        host.eponymous_lookup = Some(outcome);
        host.callback_generation = generation;
        let mut parse = Parse::default();
        let opts = options();
        let mut state = CompileState::new(&mut host, &mut parse, opts.opcode_limit);
        let mut context = CompileContext::new(&mut state, opts.parser, Default::default(), 0);
        assert_eq!(context.locate_eponymous_table(b"v"), expected);
    }
}

#[test]
fn attached_foreign_key_reports_mismatch_for_eponymous_parent_in_main() {
    let aux = DbId::new(2).unwrap();
    let module = TableId(21);
    let mut host = with_attached_schemas(Host {
        limits: core::sqlitelimit::HARD_LIMITS,
        flags: ConnectionFlags::FOREIGN_KEYS,
        ..Host::default()
    });
    let mut child = ordinary_table();
    child.schema = host.databases[aux.index()].schema;
    child.name = b"c".as_slice().into();
    child.columns = vec![crate::delete::tests::column(b"v", Affinity::Blob)];
    child.non_virtual_columns = 1;
    let TableKind::Ordinary { foreign_keys, .. } = &mut child.kind else {
        unreachable!()
    };
    foreign_keys.push(FKey {
        child: TABLE,
        parent_name: b"json_each".as_slice().into(),
        columns: vec![core::sqliteint::ForeignKeyColumn {
            child_index: 0,
            parent_name: Some(b"key".as_slice().into()),
        }],
        deferred: false,
        on_delete: ConflictAction::None,
        on_update: ConflictAction::None,
        action_triggers: [None; 2],
    });
    assert_eq!(host.publish_loaded_table(aux, child).unwrap(), TABLE);
    let mut parent = table(
        b"json_each",
        TableKind::Virtual {
            arguments: Vec::new(),
        },
    );
    parent.columns = vec![crate::delete::tests::column(b"key", Affinity::Blob)];
    parent.non_virtual_columns = 1;
    parent.flags.insert(TableFlags::EPONYMOUS);
    host.other_tables.push((module, parent));
    host.eponymous_lookup = Some(Ok(Some((DbId::MAIN, module))));

    let err = prepare_first(b"INSERT INTO aux.c VALUES(1);", &mut host, options())
        .result
        .err()
        .unwrap();
    assert_eq!(
        err.error,
        DbError::new(
            ResultCode::ERROR,
            "foreign key mismatch - \"c\" referencing \"json_each\""
        )
    );
    assert!(host.eponymous_lookup.is_none());
}

#[test]
fn foreign_key_actions_reuse_live_identities_by_event_until_schema_invalidation() {
    let mut host = Host {
        table: Some(ordinary_table()),
        fk: Some(FKey {
            child: TABLE,
            parent_name: Box::from(&b"parent"[..]),
            columns: Vec::new(),
            deferred: false,
            on_delete: ConflictAction::Cascade,
            on_update: ConflictAction::Cascade,
            action_triggers: [None; 2],
        }),
        ..Host::default()
    };
    let trigger = |event| Trigger {
        name: Box::default(),
        table: Box::from(&b"parent"[..]),
        op: event,
        timing: Default::default(),
        returning: false,
        next_select_id: 0,
        when: None,
        columns: None,
        schema: SCHEMA,
        table_schema: SCHEMA,
        steps: Vec::new(),
    };
    let db = DbId::MAIN;
    let mut first = None;
    for generation in [0, 0, 1] {
        if host.schema.generation != generation {
            host.schema.generation = generation;
            host.fk.as_mut().unwrap().action_triggers = [None; 2];
            host.fk_triggers.clear();
        }
        program(compile_first(
            b"DELETE FROM parent;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                let key = context.catalog_foreign_key_id(db, TABLE, 0)?;
                assert_eq!(
                    context.catalog_foreign_key(db, key)?.parent_name.as_ref(),
                    b"parent"
                );
                let event = TriggerOp::Delete;
                let cached = context.foreign_key_action(db, key, event)?;
                assert_eq!(cached.is_some(), first.is_some() && generation == 0);
                let (id, definition) =
                    context.cache_foreign_key_action(db, key, event, trigger(event))?;
                if let Some((existing_id, existing_definition)) = &first {
                    if generation == 0 {
                        assert_eq!(id, *existing_id);
                        assert!(Arc::ptr_eq(&definition, existing_definition));
                    } else {
                        assert_ne!(id, *existing_id);
                    }
                } else {
                    assert!(context
                        .foreign_key_action(db, key, TriggerOp::Update)?
                        .is_none());
                    let (update, _) = context.cache_foreign_key_action(
                        db,
                        key,
                        TriggerOp::Update,
                        trigger(TriggerOp::Update),
                    )?;
                    assert_ne!(id, update);
                    first = Some((id, definition));
                }
                halt(context)
            }),
        ));
    }

    host.callback_generation = Some(2);
    let output = compile_first(
        b"DELETE FROM parent;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            assert!(context
                .foreign_key_action(db, FK, TriggerOp::Delete)?
                .is_some());
            context.authorize(AuthorizerRequest {
                action: 9,
                detail1: Some(b"parent"),
                detail2: None,
                database: Some(b"main"),
                context: None,
            })?;
            context.foreign_key_action(db, FK, TriggerOp::Delete)?;
            panic!("action lookup must not read an invalidated schema")
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
}

#[test]
fn virtual_table_rename_lookup_preserves_support_absence_and_errors() {
    let db = DbId::MAIN;
    let mut host = virtual_table_host();
    host.instance = Some(INSTANCE);
    let failure = DbError::new(ResultCode::SCHEMA, "stale virtual-table instance");
    for expected in [Ok(true), Ok(false), Err(failure)] {
        host.vtab_rename = Some(expected.clone());
        program(compile_first(
            b"ALTER TABLE v RENAME TO w;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                let instance = context.connect_vtab(db, TABLE)?;
                assert_eq!(context.vtab_has_rename(db, instance), expected);
                halt(context)
            }),
        ));
    }
}

#[test]
fn vtab_writes_register_once_across_drafts_and_lock_the_modules_shadow_tables() {
    for (shared_cache, writable, callback_generation) in [
        (false, false, None),
        (false, true, None),
        (true, true, None),
        (true, true, Some(1)),
    ] {
        let mut host = virtual_table_host();
        host.shared_cache = shared_cache;
        host.vtab_writable = writable;
        host.preupdate_hook = shared_cache;
        host.callback_generation = callback_generation;
        host.instance = Some(INSTANCE);
        host.limits[10] = 2;
        for (i, name) in [b"V_data_extra".as_slice(), b"v_other", b"vv_data_extra"]
            .into_iter()
            .enumerate()
        {
            let id = TableId(21 + i as u32);
            let mut other = ordinary_table();
            other.name = name.into();
            other.root = SchemaRoot::Page(8 + i as u32);
            host.schema.tables.insert(name.into(), Some(id)).unwrap();
            host.other_tables.push((id, other));
        }
        let db = DbId::MAIN;
        let output = compile_first(
            b"UPDATE v SET value = 2;",
            &mut host,
            options(),
            &mut on_finish(|root| {
                assert_eq!(root.has_preupdate_hook()?, shared_cache);
                let has_update = root.vtab_has_update(db, INSTANCE)?;
                assert_eq!(has_update, writable);
                if !has_update {
                    return halt(root);
                }
                if shared_cache {
                    root.with_parse(|parse| {
                        parse.table_locks.push(TableLock {
                            db,
                            root_page: 8,
                            write: false,
                            name: Box::from(&b"V_data_extra"[..]),
                        });
                        Ok(())
                    })?;
                }
                root.with_trigger_subprogram(
                    TriggerId(17),
                    TriggerOp::Update,
                    ConflictAction::Abort,
                    |child| {
                        child
                            .compile_nested(
                                b"UPDATE v SET value = 3;",
                                &mut on_finish(|inner| {
                                    inner.register_vtab_write(db, TABLE)?;
                                    Ok(())
                                }),
                            )
                            .map_err(|error| error.error)
                    },
                )?;
                assert_eq!(root.tail().virtual_table_locks, [TABLE]);
                root.register_vtab_write(db, TABLE)?;
                assert_eq!(root.tail().virtual_table_locks, [TABLE]);
                root.with_parse(|parse| {
                    assert_eq!(parse.table_locks.len(), usize::from(shared_cache));
                    if let Some(lock) = parse.table_locks.first() {
                        assert_eq!((lock.db, lock.root_page, lock.write), (db, 8, true));
                    }
                    Ok(())
                })?;
                halt(root)
            }),
        );
        if callback_generation.is_some() {
            assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
            assert_eq!(host.vtab_shadow_queries.len(), 1);
        } else {
            program(output);
            let mut suffixes: Vec<_> = host.vtab_shadow_queries.iter().map(Box::as_ref).collect();
            suffixes.sort_unstable();
            if shared_cache {
                assert_eq!(suffixes, [b"data_extra".as_slice(), b"other"]);
            } else {
                assert!(suffixes.is_empty());
            }
        }
    }
}

#[test]
fn only_a_root_change_count_mark_publishes_changes() {
    let mut host = Host::default();
    host.limits[10] = 2;
    for mark_root in [false, true] {
        let compiled = program(compile_first(
            b"UPDATE t SET x = 1;",
            &mut host,
            options(),
            &mut on_finish(|root| {
                root.with_trigger_subprogram(
                    TriggerId(5),
                    TriggerOp::Update,
                    ConflictAction::Abort,
                    |child| {
                        child.mark_count_changes();
                        Ok(())
                    },
                )?;
                root.compile_nested(
                    b"DELETE FROM t;",
                    &mut on_finish(|inner| {
                        inner.mark_count_changes();
                        Ok(())
                    }),
                )?;
                if mark_root {
                    root.mark_count_changes();
                }
                root.with_vdbe(|vdbe| vdbe.code().emit_op2(Opcode::Transaction, 0, 1))?;
                halt(root)
            }),
        ));
        let halt = HaltContext {
            program: &compiled.program,
            error: None,
            action: ConflictAction::None,
            statement_journal: None,
            changes: 3,
        };
        assert_eq!(
            compiled.metadata.changes_to_publish(&halt, false),
            mark_root.then_some(3)
        );
        assert_eq!(
            compiled.metadata.changes_to_publish(&halt, true),
            mark_root.then_some(0)
        );
    }
}

fn emit_trigger_call(
    context: &mut CompileContext<'_, '_, '_>,
    target: SubProgramId,
) -> DbResult<()> {
    let frame = context.alloc_registers(NonZeroU32::MIN)?;
    context.with_vdbe(|draft| {
        draft.code().emit_op4(
            Opcode::Program,
            0,
            0,
            frame.0 as i32,
            P4::SubProgram(target),
        )?;
        Ok(())
    })
}

#[test]
fn trigger_drafts_link_recursive_ids_and_propagate_statement_effects() {
    let mut host = with_attached_schemas(Host::default());
    host.limits[10] = 2;
    let aux = DbId::new(2).unwrap();
    let a = TriggerId(17);
    let b = TriggerId(39);
    let conflict = ConflictAction::Abort;
    let lock = |write| TableLock {
        db: aux,
        root_page: 5,
        write,
        name: Box::from(b"t".as_slice()),
    };
    let compiled = program(compile_first(
        b"INSERT INTO t VALUES (1);",
        &mut host,
        options(),
        &mut on_finish(|root| {
            assert_eq!(root.active_trigger_id(), None);
            root.alloc_registers(NonZeroU32::new(2).unwrap())?;
            root.alloc_cursors(NonZeroU32::MIN)?;
            root.with_parse(|parse| {
                parse.table_locks.push(lock(false));
                Ok(())
            })?;
            root.tail().virtual_table_locks.push(TABLE);
            let first = root.with_trigger_subprogram(a, TriggerOp::Insert, conflict, |child| {
                assert_eq!(child.active_trigger_id(), Some(a));
                assert_eq!(child.alloc_cursors(NonZeroU32::MIN)?.0, 0);
                child.with_parse(|parse| {
                    assert_eq!(parse.trigger_op, Some(TriggerOp::Insert));
                    assert_eq!(parse.trigger_conflict, conflict);
                    parse.new_column_mask = 4;
                    Ok(())
                })?;
                let other = child.with_trigger_subprogram(
                    b,
                    TriggerOp::Update,
                    conflict,
                    |grandchild| {
                        assert_eq!(grandchild.active_trigger_id(), Some(b));
                        let recursive = grandchild.with_trigger_subprogram(
                            a,
                            TriggerOp::Insert,
                            conflict,
                            |_| panic!("an active trigger program must be reused"),
                        )?;
                        assert_eq!(recursive.column_masks, [u32::MAX; 2]);
                        emit_trigger_call(grandchild, recursive.program)?;
                        grandchild.begin_write_operation(aux, true)?;
                        grandchild.with_parse(|parse| {
                            parse.table_locks.push(lock(true));
                            assert!(parse.may_abort);
                            Ok(())
                        })?;
                        grandchild
                            .tail()
                            .virtual_table_locks
                            .extend([TABLE, TableId(27)]);
                        let first = grandchild.alloc_registers(NonZeroU32::new(4).unwrap())?;
                        grandchild.with_vdbe(|draft| {
                            draft.code().uses_btree(aux, true);
                            draft.code().emit_op4(
                                Opcode::VUpdate,
                                1,
                                4,
                                first.0 as i32,
                                P4::VirtualTable(INSTANCE),
                            )?;
                            Ok(())
                        })
                    },
                )?;
                assert_eq!(child.active_trigger_id(), Some(a));
                emit_trigger_call(child, other.program)
            })?;
            assert_eq!(root.active_trigger_id(), None);
            assert_eq!(first.column_masks, [0, 4]);
            let cached = root.with_trigger_subprogram(a, TriggerOp::Insert, conflict, |_| {
                panic!("a compiled trigger program must be reused")
            })?;
            assert_eq!(cached.program, first.program);
            assert_eq!(cached.column_masks, first.column_masks);
            emit_trigger_call(root, first.program)?;
            let different =
                root.with_trigger_subprogram(a, TriggerOp::Insert, ConflictAction::Ignore, |_| {
                    Ok(())
                })?;
            emit_trigger_call(root, different.program)?;
            root.with_parse(|parse| {
                assert!(parse.cookie_mask.test(aux));
                assert!(parse.write_mask.test(aux));
                assert_eq!(parse.table_locks.len(), 1);
                assert!(parse.table_locks[0].write);
                assert_eq!(parse.tail.virtual_table_locks, [TABLE, TableId(27)]);
                Ok(())
            })?;
            halt(root)
        }),
    ));
    assert!(compiled.uses_statement_journal);
    assert_eq!(compiled.max_arguments, 4);
    let root = &compiled.program;
    assert!(root.metadata().databases.test(aux));
    assert!(root.metadata().lock_mask.test(aux));
    let children = &root.metadata().subprograms;
    assert_eq!(children.len(), 3);
    assert_eq!(children[0].trigger, Some(a));
    assert_eq!(children[1].trigger, Some(b));
    assert_eq!(children[2].trigger, Some(a));
    for (program, target, registers, cursors) in [
        (root, 0, 4, 1),
        (&children[0].program, 1, 1, 1),
        (&children[1].program, 0, 5, 0),
    ] {
        assert!(
            matches!(program.instructions()[1].p4, P4::SubProgram(SubProgramId(id)) if id == target)
        );
        assert_eq!(program.instructions().last().unwrap().opcode, Opcode::Halt);
        assert_eq!(program.layout().registers, registers);
        assert_eq!(program.layout().cursors, cursors);
    }
    for child in children {
        assert!(child.program.metadata().subprograms.is_empty());
        assert!(child.program.metadata().databases.is_empty());
    }
}

#[test]
fn trigger_autoincrement_reserves_only_root_registers_and_reuses_counters() {
    let mut host = Host::default();
    host.limits[10] = 2;
    let one = NonZeroU32::MIN;
    let two = NonZeroU32::new(2).unwrap();
    let main = DbId::MAIN;
    let aux = DbId::new(2).unwrap();
    let other = TableId(27);
    let compiled = program(compile_first(
        b"INSERT INTO t VALUES (1);",
        &mut host,
        options(),
        &mut on_finish(|root| {
            root.alloc_registers(two)?;
            let root_counter = root.track_root_autoincrement(main, TABLE)?;
            assert_eq!(root_counter, Register(4));
            root.with_trigger_subprogram(
                TriggerId(17),
                TriggerOp::Insert,
                ConflictAction::Default,
                |child| {
                    assert_eq!(child.alloc_registers(one)?, Register(1));
                    assert_eq!(child.track_root_autoincrement(main, TABLE)?, root_counter);
                    let aux_counter = child.track_root_autoincrement(aux, TABLE)?;
                    assert_eq!(aux_counter, Register(8));
                    child.with_trigger_subprogram(
                        TriggerId(39),
                        TriggerOp::Insert,
                        ConflictAction::Default,
                        |grandchild| {
                            let local = grandchild.alloc_registers(two)?;
                            assert_eq!(local, Register(1));
                            assert_eq!(
                                grandchild.track_root_autoincrement(aux, TABLE)?,
                                aux_counter
                            );
                            let counter = grandchild.track_root_autoincrement(main, other)?;
                            assert_eq!(counter, Register(12));
                            grandchild.with_vdbe(|draft| {
                                draft.code().emit_op2(
                                    Opcode::MemMax,
                                    counter.0 as i32,
                                    local.0 as i32,
                                )?;
                                Ok(())
                            })
                        },
                    )?;
                    assert_eq!(child.alloc_registers(one)?, Register(2));
                    Ok(())
                },
            )?;
            assert_eq!(root.track_root_autoincrement(main, other)?, Register(12));
            assert_eq!(root.alloc_registers(one)?, Register(15));
            root.with_parse(|parse| {
                assert_eq!(parse.autoincrement.len(), 3);
                for (db, table, counter) in [
                    (main, TABLE, root_counter),
                    (aux, TABLE, Register(8)),
                    (main, other, Register(12)),
                ] {
                    assert!(parse.autoincrement.iter().any(|entry| {
                        (entry.db, entry.table, entry.counter) == (db, table, counter)
                    }));
                }
                Ok(())
            })?;
            halt(root)
        }),
    ));
    assert_eq!(compiled.program.layout().registers, 15);
    let children = &compiled.program.metadata().subprograms;
    assert_eq!(children.len(), 2);
    assert_eq!(children[0].program.layout().registers, 2);
    assert_eq!(children[1].program.layout().registers, 2);
}

#[test]
fn trigger_autoincrement_overflow_does_not_add_a_partial_root_reservation() {
    let mut host = Host::default();
    host.limits[10] = 1;
    let limit = i32::MAX as u32 - 3;
    let output = compile_first(
        b"INSERT INTO t VALUES (1);",
        &mut host,
        options(),
        &mut on_finish(|root| {
            let existing = root.track_root_autoincrement(DbId::MAIN, TABLE)?;
            root.with_parse(|parse| {
                parse.registers = limit;
                Ok(())
            })?;
            let error = root
                .with_trigger_subprogram(
                    TriggerId(17),
                    TriggerOp::Insert,
                    ConflictAction::Default,
                    |child| {
                        assert_eq!(child.track_root_autoincrement(DbId::MAIN, TABLE)?, existing);
                        child.track_root_autoincrement(DbId::MAIN, TableId(27))?;
                        Ok(())
                    },
                )
                .unwrap_err();
            assert_eq!(error.code, ResultCode::TOOBIG);
            root.with_parse(|parse| {
                assert_eq!(parse.registers, limit);
                assert_eq!(parse.autoincrement.len(), 1);
                assert_eq!(parse.autoincrement[0].counter, existing);
                Ok(())
            })?;
            halt(root)
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::TOOBIG));
}

#[test]
fn trigger_cache_detects_active_ids_across_conflict_policies() {
    let mut host = Host::default();
    host.limits[10] = 2;
    let trigger = TriggerId(17);
    let other = TriggerId(39);
    let compiled = program(compile_first(
        b"INSERT INTO t VALUES (1);",
        &mut host,
        options(),
        &mut on_finish(|root| {
            root.begin_write_operation(DbId::MAIN, true)?;
            let abort = root.with_trigger_subprogram(
                trigger,
                TriggerOp::Insert,
                ConflictAction::Abort,
                |_| Ok(()),
            )?;
            let ignore = root.with_trigger_subprogram(
                trigger,
                TriggerOp::Insert,
                ConflictAction::Ignore,
                |child| {
                    let completed = child.with_trigger_subprogram(
                        other,
                        TriggerOp::Insert,
                        ConflictAction::Abort,
                        |_| Ok(()),
                    )?;
                    let cached = child.with_trigger_subprogram(
                        other,
                        TriggerOp::Insert,
                        ConflictAction::Abort,
                        |_| panic!("a completed trigger program must be reused"),
                    )?;
                    assert_eq!(cached.program, completed.program);
                    child.with_parse(|parse| {
                        assert!(!parse.may_abort);
                        Ok(())
                    })?;
                    let recursive = child.with_trigger_subprogram(
                        trigger,
                        TriggerOp::Insert,
                        ConflictAction::Abort,
                        |_| panic!("a cached trigger program must be reused"),
                    )?;
                    assert_eq!(recursive.program, abort.program);
                    emit_trigger_call(child, recursive.program)
                },
            )?;
            emit_trigger_call(root, ignore.program)?;
            halt(root)
        }),
    ));
    assert!(compiled.uses_statement_journal);
}

#[test]
fn trigger_only_catalog_observations_survive_child_lowering() {
    let mut host = Host {
        callback_generation: Some(1),
        ..Host::default()
    };
    host.limits[10] = 1;
    let output = compile_first(
        b"INSERT INTO t VALUES (1);",
        &mut host,
        options(),
        &mut on_finish(|root| {
            root.with_trigger_subprogram(
                TriggerId(17),
                TriggerOp::Insert,
                ConflictAction::Default,
                |child| {
                    child.catalog_schema(DbId::MAIN)?;
                    Ok(())
                },
            )?;
            root.authorize(AuthorizerRequest {
                action: 20,
                detail1: None,
                detail2: None,
                database: None,
                context: None,
            })?;
            halt(root)
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
}

#[test]
fn trigger_child_error_is_latched_on_the_enclosing_parse() {
    let mut host = Host::default();
    host.limits[10] = 1;
    let failure = DbError::new(
        ResultCode::ERROR_MISSING_COLLSEQ,
        "no such collation sequence",
    );
    let output = compile_first(
        b"INSERT INTO t VALUES (1);",
        &mut host,
        options(),
        &mut on_finish(|root| {
            let result = root.with_trigger_subprogram(
                TriggerId(17),
                TriggerOp::Insert,
                ConflictAction::Default,
                |child| {
                    child.with_parse(|parse| {
                        parse.error = Some(failure.clone());
                        Ok(())
                    })
                },
            );
            assert_eq!(result.unwrap_err(), failure);
            halt(root)
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error == failure));
}

#[test]
fn virtual_scan_plans_and_opens_the_same_connected_instance() {
    let mut host = catalog_virtual_table();
    host.scoped_index = Some(|host, attempt| {
        assert_eq!(attempt.request().columns_used, 1);
        host.best_index(host.planned_instance.unwrap(), empty_vtab_request())
    });
    let compiled = program(prepare_first(
        b"SELECT value FROM v;",
        &mut host,
        options(),
    ));
    let ops = compiled.program.instructions();
    let open = ops.iter().find(|op| op.opcode == Opcode::VOpen).unwrap();
    assert!(matches!(open.p4, P4::VirtualTable(id) if id == INSTANCE));
    assert!(ops.iter().any(|op| op.opcode == Opcode::VFilter && op.p1 == open.p1));
    assert!(ops.iter().any(|op| op.opcode == Opcode::VColumn && op.p1 == open.p1));
    assert!(matches!(host.vtab_calls.as_slice(), [VtabCall::Connect(TABLE), VtabCall::BestIndex(INSTANCE), ..]));
    assert!(host.vtab_calls[1..].iter().all(|call| *call == VtabCall::BestIndex(INSTANCE)));
}

#[test]
fn nested_or_simplification_exposes_virtual_equality() {
    let mut host = catalog_virtual_table();
    host.function = Some((FuncDef {
        name: Arc::from(&b"likely"[..]),
        arity: 1,
        encoding: Encoding::Utf8,
        flags: Encoding::Utf8 as u32 | core::sqliteint::SQLITE_FUNC_UNLIKELY,
        implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {
            panic!("likely() should be removed during compilation")
        })),
        destructor: None,
    }, Ok(FunctionId(1))));
    host.scoped_index = Some(|host, attempt| {
        let request = attempt.request();
        let Some(slot) = request.constraints.iter().position(|constraint| {
            constraint.column == 0 && constraint.op == 2 && constraint.usable
        }) else {
            return Err(DbError::new(ResultCode::CONSTRAINT, "module requires equality"));
        };
        let mut plan = host.best_index(INSTANCE, empty_vtab_request())?;
        plan.usage.resize(request.constraints.len(), VtabConstraintUse::default());
        plan.usage[slot] = VtabConstraintUse {
            argument: Some(NonZeroU32::MIN),
            omit: true,
            ..VtabConstraintUse::default()
        };
        Ok(plan)
    });
    let code = program(prepare_first(
        b"SELECT value FROM v WHERE likely(v.value = 7 OR 0) OR 0;",
        &mut host,
        options(),
    ));
    assert!(code.program.instructions().iter().any(|op| op.opcode == Opcode::VFilter));
    assert!(host.vtab_calls.contains(&VtabCall::BestIndex(INSTANCE)));
}

#[test]
fn invalid_in_width_does_not_skip_earlier_virtual_function_constraints() {
    for (sql, expected) in [
        (
            b"SELECT value FROM v WHERE CuStOm(v.value,7) AND (v.value,v.value) IN (SELECT 1);".as_slice(),
            b"sub-select returns 1 columns - expected 2".as_slice(),
        ),
        (
            b"SELECT value FROM v WHERE (v.value,v.value,v.value) IN (SELECT 1) \
              AND CuStOm(v.value,7) AND (v.value,v.value) IN (SELECT 1);",
            b"sub-select returns 1 columns - expected 3",
        ),
    ] {
        let mut host = catalog_virtual_table();
        host.function = Some((FuncDef {
            name: Arc::from(&b"custom"[..]),
            arity: 2,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {
                panic!("invalid SELECT must not execute")
            })),
            destructor: None,
        }, Ok(FunctionId(1))));
        host.function_constraint = Some(Ok(150));
        let output = prepare_first(sql, &mut host, options());
        let Err(error) = output.result else { panic!("invalid IN width was accepted") };
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), expected);
        assert!(host.function_constraint.is_none(), "planner did not invoke xFindFunction");
        assert_eq!(host.vtab_calls, [VtabCall::Connect(TABLE)]);
    }
}

#[test]
fn virtual_in_reloads_scalar_arguments_and_supports_all_at_once_filtering() {
    use crate::delete::tests::execution::run_virtual_in;

    for (all_at_once, sql) in [
        (false, b"SELECT value FROM v WHERE value IN (9,NULL,'7x');".as_slice()),
        (true, b"SELECT value FROM v WHERE value IN (7,NULL,9);"),
    ] {
        let mut host = catalog_virtual_table();
        host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
        host.scoped_index = Some(if all_at_once {
            |host, attempt| virtual_in_plan(host, attempt, true)
        } else {
            |host, attempt| virtual_in_plan(host, attempt, false)
        });
        let code = program(prepare_first(sql, &mut host, options()));
        assert_eq!(
            code.program.instructions().iter().any(|op| op.opcode == Opcode::VInitIn),
            all_at_once,
        );
        let (rows, arguments) = run_virtual_in(&host.schema, INSTANCE, code.program).unwrap();
        if all_at_once {
            assert_eq!(rows, [7, 9]);
            assert_eq!(arguments, [vec![Value::Null, Value::Integer(7), Value::Integer(9)]]);
        } else {
            assert_eq!(rows, [9]);
            assert_eq!(arguments, [
                vec![Value::Integer(9)],
                vec![Value::Text { bytes: b"7x".to_vec(), encoding: Encoding::Utf8 }],
            ]);
        }
    }
}

fn virtual_in_plan(
    host: &mut Host,
    attempt: &VtabPlanAttempt<'_>,
    all_at_once: bool,
) -> DbResult<VtabPlan> {
    let request = attempt.request();
    let mut plan = host.best_index(INSTANCE, empty_vtab_request())?;
    plan.usage.resize(request.constraints.len(), VtabConstraintUse::default());
    if let Some(slot) = request.constraints.iter().position(|constraint| {
        constraint.column == 0 && constraint.usable && constraint.supports_in
    }) {
        assert!(attempt.in_constraint(slot, Some(all_at_once)));
        plan.usage[slot] = VtabConstraintUse {
            argument: Some(NonZeroU32::MIN),
            omit: all_at_once,
            ..VtabConstraintUse::default()
        };
    } else {
        plan.estimated_cost = 1_000.0;
        plan.estimated_rows = 1_000;
    }
    Ok(plan)
}

#[test]
fn comparison_collation_preserves_the_hosts_binary_identity() {
    for replace_binary in [false, true] {
        let mut host = Host {
            replace_binary,
            comparison_registers: Some(1),
            ..Host::default()
        };
        program(compile_first(
            b"SELECT 1 = 2;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                context.alloc_registers(NonZeroU32::MIN)?;
                let expr = Expr::new(ExprOp::Token(syntax::parse::TK_EQ), ExprOrigin::Offset(9));
                context.with_comparison_collation(&expr, |collation| {
                    assert_eq!(collation.name, b"BINARY");
                    assert_eq!(collation.is_builtin_binary, !replace_binary);
                    Ok(())
                })?;
                halt(context)
            }),
        ));
    }
}

#[test]
fn scoped_best_index_reads_rhs_lazily_and_resets_in_choices_per_callback() {
    let mut host = virtual_table_host();
    host.scoped_index = Some(|host, attempt| {
        let mut plan = host.best_index(INSTANCE, empty_vtab_request())?;
        plan.usage = (1..=attempt.request().constraints.len() as u32)
            .map(|arg| VtabConstraintUse {
                argument: NonZeroU32::new(arg),
                ..VtabConstraintUse::default()
            })
            .collect();
        if attempt.request().columns_used == 1 {
            let first = attempt.rhs_value(0)?.unwrap();
            let null = attempt.rhs_value(1)?.unwrap();
            assert!(null.is_null());
            assert!(attempt.rhs_value(2)?.is_none());
            assert!(attempt.rhs_value(0)?.is_some());
            assert!(attempt.in_constraint(0, Some(true)));
            assert!(attempt.in_constraint(1, Some(true)));
            assert!(attempt.in_constraint(1, Some(false)));
            assert!(attempt.in_constraint(31, Some(true)));
            assert!(!attempt.in_constraint(32, Some(true)));
            assert_eq!(first.copy_cell()?.value_ref()?, ValueRef::Integer(17));
        } else if attempt.request().columns_used == 2 {
            assert!(attempt.in_constraint(0, None));
        } else {
            assert!(matches!(attempt.rhs_value(33), Err(e) if e.code == ResultCode::MISUSE));
            attempt.rhs_value(3)?;
        }
        Ok(plan)
    });

    program(compile_first(
        b"SELECT * FROM v;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            use syntax::parse::{TK_INTEGER, TK_NULL, TK_STRING, TK_VARIABLE};

            let instance = context.connect_vtab(DbId::MAIN, TABLE)?;
            let mut rhs = [TK_INTEGER, TK_NULL, TK_VARIABLE, TK_STRING]
                .map(|op| Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0)));
            rhs[0].literal = core::sqliteint::ExprLiteral::Integer(17);
            rhs[3].literal = core::sqliteint::ExprLiteral::Token(Box::from(b"too long".as_slice()));
            let constraints: [_; 33] = std::array::from_fn(|_| VtabConstraint {
                column: 0,
                op: 2,
                usable: true,
                rhs: None,
                supports_in: true,
            });
            let reads = RefCell::new(Vec::new());
            let mut run = |columns_used| {
                context.best_index_scoped(
                    DbId::MAIN,
                    instance,
                    VtabPlanRequest {
                        constraints: &constraints,
                        columns_used,
                        ..empty_vtab_request()
                    },
                    |index| {
                        reads.borrow_mut().push(index);
                        Ok(rhs.get(index))
                    },
                    |_, _, _, _| panic!("reading RHS must not resolve a collation"),
                )
            };
            let first = run(1)?;
            assert!(first.usage[0].all_in);
            assert!(!first.usage[1].all_in);
            assert!(first.usage[31].all_in);
            assert!(!run(2)?.usage.iter().any(|entry| entry.all_in));
            assert_eq!(*reads.borrow(), [0, 1, 2]);
            assert!(matches!(run(3), Err(e) if e.code == ResultCode::TOOBIG));
            assert_eq!(*reads.borrow(), [0, 1, 2, 3]);
            halt(context)
        }),
    ));
}

#[test]
fn virtual_callback_metadata_preserves_constraint_ordinals_and_loads_collations_lazily() {
    let mut host = virtual_table_host();
    host.scoped_index = Some(|host, attempt| {
        assert_eq!(attempt.distinct(), VtabDistinct::Grouped);
        assert_eq!(attempt.collation(2, host)?, None);
        match attempt.request().columns_used {
            0 => {}
            1 => {
                attempt.collation(1, host)?;
            }
            _ => {
                let first = attempt.collation(0, host)?;
                assert_eq!(attempt.collation(1, host)?, Some(&b"RTRIM"[..]));
                assert_eq!(first, Some(&b"NOCASE"[..]));
                assert_eq!(attempt.collation(0, host)?, first);
            }
        }
        host.best_index(INSTANCE, empty_vtab_request())
    });
    let reads = RefCell::new(Vec::new());
    program(compile_first(
        b"SELECT * FROM v;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            let instance = context.connect_vtab(DbId::MAIN, TABLE)?;
            context.alloc_registers(NonZeroU32::MIN)?;
            let constraints = [false, true].map(|usable| VtabConstraint {
                column: i32::from(usable),
                op: 2,
                usable,
                rhs: None,
                supports_in: usable,
            });
            let mut run = |columns_used| {
                context.best_index_scoped(
                    DbId::MAIN,
                    instance,
                    VtabPlanRequest {
                        constraints: &constraints,
                        columns_used,
                        distinct: VtabDistinct::Grouped,
                        ..empty_vtab_request()
                    },
                    |_| panic!("reading metadata must not evaluate an RHS"),
                    |index, parse, _, _| {
                        assert_eq!(parse.registers, 1);
                        reads.borrow_mut().push(index);
                        if columns_used == 1 {
                            return Err(DbError::new(
                                ResultCode::ERROR_MISSING_COLLSEQ,
                                "missing constraint collation",
                            ));
                        }
                        Ok(Box::from([&b"NOCASE"[..], &b"RTRIM"[..]][index]))
                    },
                )
            };
            run(0)?;
            assert!(reads.borrow().is_empty());
            run(3)?;
            run(3)?;
            assert_eq!(*reads.borrow(), [0, 1, 0, 1]);
            assert!(matches!(run(1), Err(e) if e.code == ResultCode::ERROR_MISSING_COLLSEQ));
            assert_eq!(*reads.borrow(), [0, 1, 0, 1, 1]);
            halt(context)
        }),
    ));
}

fn empty_vtab_request() -> VtabPlanRequest<'static> {
    VtabPlanRequest {
        constraints: &[],
        order_by: &[],
        columns_used: 0,
        distinct: VtabDistinct::Ordered,
    }
}

#[test]
fn owned_planning_descriptors_outlive_callbacks_but_reject_stale_generations() {
    let mut host = with_attached_schemas(virtual_table_host());
    host.scoped_index = Some(|host, _| {
        host.extra_schemas[1].generation += 1;
        Err(DbError::new(ResultCode::CONSTRAINT, "unusable plan"))
    });
    let output = compile_first(
        b"SELECT * FROM v;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            let before_connect = context.catalog_table_owned(DbId::MAIN, TABLE)?;
            let instance = context.connect_vtab(DbId::MAIN, TABLE)?;
            assert!(before_connect.columns.is_empty());
            let connected = context.catalog_table_owned(DbId::MAIN, TABLE)?;
            assert_eq!(connected.columns[0].name.as_ref(), b"value");
            context.catalog_schema(DbId::new(2).unwrap())?;
            context.best_index_scoped(
                DbId::MAIN,
                instance,
                empty_vtab_request(),
                |_| Ok(None),
                |_, _, _, _| panic!("no constraints"),
            )?;
            panic!("must not retry with outdated catalog data");
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
}

#[test]
fn planner_schema_intent_verifies_temp_once_and_propagates_only_existing_writes() {
    let mut host = with_attached_schemas(virtual_table_host());
    host.scoped_index = Some(|host, attempt| {
        attempt.require_all_schemas();
        host.best_index(INSTANCE, empty_vtab_request())
    });
    program(compile_first(
        b"SELECT * FROM v;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            let attached = DbId::new(2).unwrap();
            let instance = context.connect_vtab(DbId::MAIN, TABLE)?;
            context.mark_table_for_reanalysis(DbId::MAIN, TABLE)?;
            context.best_index_scoped(
                DbId::MAIN,
                instance,
                empty_vtab_request(),
                |_| Ok(None),
                |_, _, _, _| panic!("no constraints"),
            )?;
            context.with_parse(|parse| {
                assert!(parse.cookie_mask.test(attached));
                assert!(parse.cookie_mask.test(DbId::TEMP));
                assert!(parse.write_mask.is_empty());
                Ok(())
            })?;
            context.begin_write_operation(DbId::MAIN, false)?;
            context.vtab_uses_all_schemas()?;
            context.with_parse(|parse| {
                assert!(parse.write_mask.test(attached));
                assert!(parse.write_mask.test(DbId::TEMP));
                assert!(!parse.multi_write);
                Ok(())
            })?;
            halt(context)
        }),
    ));
    assert_eq!(host.temp_opens, 1);
    assert!(host
        .table(TABLE)
        .unwrap()
        .flags
        .contains(TableFlags::MAYBE_REANALYZE));
}

#[test]
fn virtual_insert_uses_the_connected_instance_without_planning() {
    let mut host = catalog_virtual_table();
    host.vtab_writable = true;
    let sql = b"INSERT INTO v VALUES(7);";
    let compiled = program(prepare_first(sql, &mut host, options()));
    let ops = compiled.program.instructions();
    let update = ops.iter().find(|op| op.opcode == Opcode::VUpdate).unwrap();
    assert!(matches!(update.p4, P4::VirtualTable(id) if id == INSTANCE));
    assert_eq!(update.p2, vm::Operand::Int(3));
    assert!(ops.iter().any(|op| op.opcode == Opcode::VBegin
        && matches!(op.p4, P4::VirtualTable(INSTANCE))));
    assert_eq!(host.vtab_calls, [VtabCall::Connect(TABLE)]);
    assert!(host.planned_instance.is_none());

    let mut host = catalog_virtual_table();
    let error = DbError::new(ResultCode::IOERR_NOMEM, "could not connect virtual table");
    host.connect_failure = Some(error.clone());
    let failed = prepare_first(sql, &mut host, options());
    assert!(matches!(failed.result, Err(actual) if actual.error == error));
    assert_eq!(host.vtab_calls, [VtabCall::Connect(TABLE)]);
    assert!(host.planned_instance.is_none());
}

#[test]
fn two_pass_virtual_delete_passes_unpacked_primary_keys_to_xupdate() {
    let mut host = catalog_virtual_table();
    host.instance = Some(INSTANCE);
    host.vtab_writable = true;
    host.databases[0].btree = Some(BtreeId(1));
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host.scoped_index = Some(|host, attempt| virtual_in_plan(host, attempt, true));

    let (declared, primary) = parse_vtab_declaration(
        b"CREATE TABLE v(value INTEGER PRIMARY KEY) WITHOUT ROWID",
        &mut host,
        options(),
    )
    .unwrap();
    let table = host.table_mut(TABLE);
    table.flags.insert(declared.flags);
    table.columns = declared.columns;
    table.non_virtual_columns = declared.non_virtual_columns;
    table.indexes.push(INDEX);
    let mut primary = primary.unwrap();
    primary.table = TABLE;
    primary.schema = SCHEMA;
    host.index = Some(primary);

    let code = program(prepare_first(
        b"DELETE FROM v WHERE value IN (9, 7);",
        &mut host,
        options(),
    ));
    assert!(code
        .program
        .instructions()
        .iter()
        .any(|op| op.opcode == Opcode::IdxInsert));
    let updates =
        crate::delete::tests::execution::run_virtual_delete(&host.schema, INSTANCE, code.program)
            .unwrap();
    assert_eq!(updates, [vec![Some(7)], vec![Some(9)]]);
}

#[test]
fn virtual_update_passes_ignored_rowid_rhs_and_reordered_vector_fields_to_xupdate() {
    let mut host = catalog_virtual_table();
    host.instance = Some(INSTANCE);
    host.vtab_writable = true;
    host.scoped_index = Some(|host, attempt| {
        let mut plan = host.best_index(INSTANCE, empty_vtab_request())?;
        plan.usage.resize(attempt.request().constraints.len(), VtabConstraintUse::default());
        Ok(plan)
    });
    host.databases[0].btree = Some(BtreeId(1));
    host.ddl_collations = Some(Box::new(crate::delete::tests::Host::new()));
    host.table_mut(TABLE).columns = [b"a", b"b"].map(|name| {
        crate::delete::tests::column(name, Affinity::Integer)
    }).into();
    host.table_mut(TABLE).non_virtual_columns = 2;
    host.init.db = Some(DbId::MAIN);
    host.init.busy = SchemaLoadState::Loading;
    host.init.new_root_page = 2;
    host.schema_row = Some(SchemaLoadRow {
        object_type: Some(b"table"), name: Some(b"src"), table_name: Some(b"src"),
    });
    replay_schema(b"CREATE TABLE src(id INTEGER);", &mut host);
    host.init = SchemaInitInfo::default();
    let seed = program(prepare_first(b"INSERT INTO src VALUES (1);", &mut host, options())).program;

    for (sql, ignore_rowid, subqueries, expected) in [
        (
            b"UPDATE v SET rowid=9,a=20,b=10 WHERE rowid=1;".as_slice(),
            true, 0, [1, 9, 20, 10],
        ),
        (
            b"UPDATE v SET rowid=9,a=20,b=10 FROM src WHERE v.rowid=src.id;",
            true, 0, [1, 9, 20, 10],
        ),
        (
            b"UPDATE v SET (b,a)=(SELECT src.id+9,20) FROM src WHERE v.rowid=src.id;",
            false, 1, [1, 1, 20, 10],
        ),
        (
            b"UPDATE v SET (b,rowid,a)=(SELECT 10,src.id+8,20) FROM src WHERE v.rowid=src.id;",
            false, 1, [1, 9, 20, 10],
        ),
        (
            b"UPDATE v SET (b,a)=(SELECT 99,src.id+19),b=10 FROM src WHERE v.rowid=src.id;",
            false, 1, [1, 1, 20, 10],
        ),
    ] {
        host.ignored_virtual_rowids = ignore_rowid.then_some(0);
        let update = program(prepare_first(sql, &mut host, options())).program;
        assert_eq!(host.ignored_virtual_rowids, ignore_rowid.then_some(1));
        assert_eq!(
            update.instructions().iter().filter(|op| op.opcode == Opcode::BeginSubrtn).count(),
            subqueries,
        );
        let args = crate::delete::tests::execution::run_virtual_update(
            &host.schema, INSTANCE, Arc::clone(&seed), update,
        ).unwrap();
        assert_eq!(args, [expected.map(Some)]);
    }
}

#[test]
fn virtual_connect_rejects_an_instance_if_the_schema_changed_in_the_callback() {
    let mut host = virtual_table_host();
    host.callback_generation = Some(1);
    let output = compile_first(
        b"SELECT * FROM v;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            context.connect_vtab(DbId::MAIN, TABLE)?;
            panic!("a stale instance must not reach column resolution");
        }),
    );
    assert_eq!(host.instance, Some(INSTANCE));
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
}

#[test]
fn virtual_risk_uses_the_connected_instance_and_preserves_host_errors() {
    let error = DbError::new(ResultCode::IOERR_NOMEM, "could not read virtual-table risk");
    for expected in [Ok(VtabRisk::Low), Ok(VtabRisk::High), Err(error)] {
        let mut host = virtual_table_host();
        host.vtab_risk = Some(expected.clone());
        let output = compile_first(
            b"SELECT * FROM v;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                let instance = context.connect_vtab(DbId::MAIN, TABLE)?;
                let risk = context.vtab_risk(DbId::MAIN, instance)?;
                assert_eq!(Ok(risk), expected);
                halt(context)
            }),
        );
        match expected {
            Ok(_) => {
                program(output);
            }
            Err(error) => assert!(matches!(output.result, Err(actual) if actual.error == error)),
        }
    }
}

#[test]
fn virtual_risk_rejects_a_stale_schema_before_looking_up_the_instance() {
    let mut host = virtual_table_host();
    host.instance = Some(INSTANCE);
    host.callback_generation = Some(1);
    let output = compile_first(
        b"SELECT * FROM v;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            let instance = context.connect_vtab(DbId::MAIN, TABLE)?;
            context.authorize(AuthorizerRequest {
                action: 20,
                detail1: Some(b"v"),
                detail2: None,
                database: Some(b"main"),
                context: None,
            })?;
            context.vtab_risk(DbId::MAIN, instance)?;
            panic!("risk lookup must reject the changed schema");
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::SCHEMA));
}

#[test]
fn virtual_scalar_resolution_preserves_all_callback_outcomes() {
    let original = FuncDef {
        name: Arc::from(&b"custom"[..]),
        arity: -1,
        encoding: Encoding::Utf8,
        flags: Encoding::Utf8 as u32,
        implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {})),
        destructor: None,
    };
    let override_flags = original.flags | SQLITE_FUNC_EPHEM;
    let replacement = FuncDef {
        name: Arc::clone(&original.name),
        flags: override_flags,
        implementation: FunctionImplementation::Scalar(Arc::new(|_, _| {})),
        destructor: None,
        ..original
    };
    let error = DbError::new(ResultCode::IOERR_NOMEM, "xFindFunction failed");
    for (reply, expected) in [
        (Ok(Some(replacement)), Ok(Some(override_flags))),
        (Ok(None), Ok(None)),
        (Err(error.clone()), Err(error)),
    ] {
        let mut host = virtual_table_host();
        host.scalar_overload = Some(reply);
        let output = compile_first(
            b"SELECT custom(value, 1) FROM v;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                context.connect_vtab(DbId::MAIN, TABLE)?;
                let mut column = Expr::new(ExprOp::Column, ExprOrigin::Offset(14));
                column.detail = ExprDetail::Table(Some(TABLE));
                let flags = context
                    .overload_virtual_scalar(&original, 2, &column)?
                    .map(|function| function.flags);
                assert_eq!(Ok(flags), expected);
                halt(context)
            }),
        );
        assert!(host.scalar_overload.is_none());
        match expected {
            Ok(_) => {
                program(output);
            }
            Err(error) => assert!(matches!(output.result, Err(actual) if actual.error == error)),
        }
    }
}

#[test]
fn virtual_function_constraint_preserves_sql_spelling_and_raw_callback_outcomes() {
    let error = DbError::new(ResultCode::IOERR_NOMEM, "xFindFunction failed");
    for expected in [Ok(0), Ok(1), Ok(300), Err(error)] {
        let mut host = virtual_table_host();
        host.function_constraint = Some(expected.clone());
        let output = compile_first(
            b"SELECT CuStOm(value, 1) FROM v;",
            &mut host,
            options(),
            &mut on_finish(|context| {
                context.connect_vtab(DbId::MAIN, TABLE)?;
                let mut column = Expr::new(ExprOp::Column, ExprOrigin::Offset(14));
                column.detail = ExprDetail::Table(Some(TABLE));
                let code = context.vtab_function_constraint(b"CuStOm", 2, &column)?;
                assert_eq!(Ok(code), expected);
                halt(context)
            }),
        );
        assert!(host.function_constraint.is_none());
        match expected {
            Ok(_) => {
                program(output);
            }
            Err(error) => assert!(matches!(output.result, Err(actual) if actual.error == error)),
        }
    }
}

#[test]
fn reprepare_exposes_typed_values_and_records_binding_sensitive_plans() {
    let parameter = NonZeroU32::MIN;
    for (value, flags, old, expected) in [
        (
            Value::Integer(1),
            ConnectionFlags::default(),
            Some(OLD),
            BindReprepare::Any,
        ),
        (
            Value::Real(1.0),
            ConnectionFlags::default(),
            Some(OLD),
            BindReprepare::Any,
        ),
        (
            Value::Integer(1),
            ConnectionFlags::ENABLE_QPSG,
            Some(OLD),
            BindReprepare::None,
        ),
        (
            Value::Integer(1),
            ConnectionFlags::default(),
            None,
            BindReprepare::Any,
        ),
    ] {
        let mut host = Host {
            binding: Some(Mem::from_bound_value(
                value.clone(),
                ValueSettings::default(),
            )),
            flags,
            ..Host::default()
        };
        let mut opts = options();
        opts.reprepare = old;
        opts.reprepare_mode = old.map(|_| ReprepareMode::Normal);
        let needs_value = old.is_some() && expected == BindReprepare::Any;
        let compiled = program(compile_first(
            b"SELECT ?1;",
            &mut host,
            opts,
            &mut on_finish(|context| {
                let binding = context.planning_binding(parameter, false)?;
                if needs_value {
                    assert!(match (&value, binding.unwrap().value_ref()?) {
                        (Value::Integer(1), ValueRef::Integer(1)) => true,
                        (Value::Real(real), ValueRef::Real(bound)) => *real == bound,
                        _ => false,
                    });
                } else {
                    assert!(binding.is_none());
                }
                context.tail().variables = 1;
                halt(context)
            }),
        ));
        assert_eq!(host.binding_reads.get(), usize::from(needs_value));
        assert_eq!(
            compiled.reprepare_on_bind.policy(parameter.get()).unwrap(),
            expected
        );
    }
}

#[test]
fn canonical_expression_ids_and_copies_are_shared_with_nested_reductions() {
    let output = compile_first(
        b"SELECT 1;",
        &mut Host::default(),
        options(),
        &mut on_finish(|outer| {
            let origin = ExprOrigin::Offset(7);
            let mut live = Expr::new(ExprOp::Column, origin);
            live.table_or_register = 3;
            let canonical = outer.store_expr(Expr::new(live.op, live.origin))?;
            let retained = outer.retain_expr_copy(&live, |source| {
                let mut copy = Expr::new(source.op, source.origin);
                copy.table_or_register = source.table_or_register;
                Ok(copy)
            })?;
            assert_ne!(canonical, retained);
            live.table_or_register = 5;

            outer.compile_nested(
                b"SELECT 2;",
                &mut on_finish(|inner| {
                    let other = inner.store_expr(Expr::new(live.op, live.origin))?;
                    assert_ne!(other, canonical);
                    inner.expr_mut(canonical)?.table_or_register = live.table_or_register;
                    assert_eq!(inner.expr(retained)?.table_or_register, 3);
                    Ok(())
                }),
            )?;
            assert_eq!(outer.expr(canonical)?.table_or_register, 5);
            assert_eq!(outer.expr(retained)?.table_or_register, 3);
            assert_eq!(
                outer.expr(ExprId(u32::MAX)).unwrap_err().code,
                ResultCode::INTERNAL
            );

            let error = DbError::new(ResultCode::NOMEM, "could not duplicate expression");
            assert_eq!(
                outer.retain_expr_copy(&live, |_| Err(error.clone())),
                Err(error)
            );
            assert_eq!(
                outer
                    .retain_expr_copy(&live, |source| {
                        let mut reduced = Expr::new(source.op, source.origin);
                        reduced.flags.insert(ExprFlags::REDUCED);
                        Ok(reduced)
                    })
                    .unwrap_err()
                    .code,
                ResultCode::INTERNAL
            );
            halt(outer)
        }),
    );
    program(output);
}

#[test]
fn transient_tables_and_cte_uses_are_shared_only_within_the_statement() {
    let mut host = Host {
        table: Some(ordinary_table()),
        ..Host::default()
    };
    let mut ids = None;
    program(compile_first(
        b"SELECT 1;",
        &mut host,
        options(),
        &mut on_finish(|outer| {
            let mut descriptor = ordinary_table();
            descriptor.root = SchemaRoot::Unassigned;
            descriptor.flags.insert(TableFlags::EPHEMERAL);
            let table = outer.store_transient_table(descriptor)?;
            let usage = outer.store_cte_use(CteUse::default())?;
            ids = Some((table, usage));
            let sibling = outer.store_transient_table(ordinary_table())?;
            assert!(CompileContext::is_transient_table_id(table));
            assert!(!CompileContext::is_transient_table_id(TABLE));
            assert_eq!(
                outer.transient_table(TABLE).unwrap_err().code,
                ResultCode::INTERNAL
            );
            assert_eq!(
                outer.catalog_table(DbId::MAIN, TABLE)?.root,
                SchemaRoot::Page(5)
            );

            outer.compile_nested(
                b"SELECT 2;",
                &mut on_finish(|inner| {
                    assert_ne!(inner.store_transient_table(ordinary_table())?, table);
                    assert_ne!(inner.store_cte_use(CteUse::default())?, usage);
                    assert_eq!(inner.transient_table(table)?.root, SchemaRoot::Unassigned);
                    inner.transient_table_mut(table)?.row_estimate = 42;
                    inner.cte_use_mut(usage)?.materialize_entry = Some(Pc(9));
                    Ok(())
                }),
            )?;
            assert_eq!(outer.transient_table(table)?.row_estimate, 42);
            assert_eq!(outer.take_transient_table(table)?.row_estimate, 42);
            assert_eq!(
                outer.transient_table_mut(table).unwrap_err().code,
                ResultCode::INTERNAL
            );
            assert_eq!(
                outer.take_transient_table(table).unwrap_err().code,
                ResultCode::INTERNAL
            );
            assert_eq!(outer.transient_table(sibling)?.root, SchemaRoot::Page(5));
            assert_ne!(outer.store_transient_table(ordinary_table())?, table);
            assert_eq!(outer.cte_use(usage)?.materialize_entry, Some(Pc(9)));
            halt(outer)
        }),
    ));

    let (table, usage) = ids.unwrap();
    program(compile_first(
        b"SELECT 3;",
        &mut host,
        options(),
        &mut on_finish(|context| {
            assert_eq!(
                context.transient_table(table).unwrap_err().code,
                ResultCode::INTERNAL
            );
            assert_eq!(
                context.cte_use(usage).unwrap_err().code,
                ResultCode::INTERNAL
            );
            halt(context)
        }),
    ));
}

#[test]
fn subquery_depth_is_shared_and_restored_on_errors_and_at_the_limit() {
    let mut host = Host::default();
    host.limits[3] = 3;
    let prepare_error = DbError::new(ResultCode::NOMEM, "subquery preparation failed");

    program(compile_first(
        b"SELECT 1;",
        &mut host,
        options(),
        &mut on_finish(|outer| {
            assert_eq!(outer.subquery_nesting_depth(), 0);
            outer.with_subquery_nesting(|outer| {
                outer
                    .compile_nested(
                        b"SELECT 2;",
                        &mut on_finish(|inner| {
                            assert_eq!(inner.subquery_nesting_depth(), 1);
                            Ok(())
                        }),
                    )
                    .map_err(|error| error.error)?;
                let result = outer.with_subquery_nesting(|inner| {
                    assert_eq!(inner.subquery_nesting_depth(), 2);
                    let limit = inner
                        .with_subquery_nesting::<()>(|_| {
                            panic!("must not enter an over-limit scope")
                        })
                        .unwrap_err();
                    assert_eq!(limit.code, ResultCode::ERROR);
                    assert_eq!(
                        limit.message_bytes(),
                        b"VIEWs and/or subqueries nested too deep"
                    );
                    assert_eq!(inner.subquery_nesting_depth(), 2);
                    Err::<(), _>(prepare_error.clone())
                });
                assert_eq!(result, Err(prepare_error.clone()));
                assert_eq!(outer.subquery_nesting_depth(), 1);
                Ok(())
            })?;
            assert_eq!(outer.subquery_nesting_depth(), 0);
            halt(outer)
        }),
    ));
}

#[test]
fn aggregate_lookup_returns_selected_host_id_and_flags() {
    let encoding = Encoding::Utf16Le;
    let flags = SQLITE_FUNC_NEEDCOLL | SQLITE_SUBTYPE | encoding as u32;
    let id = FunctionId(42);
    let mut host = Host {
        function: Some((
            FuncDef {
                name: Arc::from(&b"combine"[..]),
                arity: 2,
                encoding,
                flags,
                implementation: FunctionImplementation::Aggregate {
                    step: Arc::new(|_, _| {}),
                    finalize: Arc::new(|_| {}),
                    window: None,
                },
                destructor: None,
            },
            Ok(id),
        )),
        ..Host::default()
    };
    let sql = b"SELECT combine(1, 2);";
    program(compile_first(
        sql,
        &mut host,
        options(),
        &mut on_finish(|context| {
            assert_eq!(
                context.resolve_aggregate(b"COMBINE", 2, encoding)?,
                (id, flags)
            );
            assert_eq!(
                context
                    .resolve_aggregate(b"combine", 1, encoding)
                    .unwrap_err()
                    .code,
                ResultCode::INTERNAL
            );
            halt(context)
        }),
    ));

    let error = DbError::new(ResultCode::SCHEMA, "aggregate registration changed");
    host.function.as_mut().unwrap().1 = Err(error.clone());
    let output = compile_first(
        sql,
        &mut host,
        options(),
        &mut on_finish(|context| {
            context.resolve_aggregate(b"combine", 2, encoding)?;
            halt(context)
        }),
    );
    assert!(matches!(output.result, Err(actual) if actual.error == error));

    host.function.as_mut().unwrap().0.implementation =
        FunctionImplementation::Scalar(Arc::new(|_, _| {}));
    let output = compile_first(
        sql,
        &mut host,
        options(),
        &mut on_finish(|context| {
            context.resolve_aggregate(b"combine", 2, encoding)?;
            halt(context)
        }),
    );
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::INTERNAL));
}

#[test]
fn nested_parse_appends_to_the_draft_and_restores_the_outer_token_scope() {
    let mut host = Host::default();
    let output = compile_first(
        b"SELECT ?1; SELECT !;",
        &mut host,
        options(),
        &mut on_finish(|outer| {
            assert!(!outer.is_nested());
            outer.find_function(b"length", 1, Encoding::Utf8);
            let token = outer.tail().last_token;
            outer.tail().variables = 1;
            let register = outer.alloc_registers(NonZeroU32::MIN)?;
            outer
                .with_vdbe(|draft| draft.code().emit_op2(Opcode::Integer, 1, register.0 as i32))?;
            let generated = Vec::from(&b"SELECT 2; SELECT 3;"[..]);
            let mut nested_count = 0;
            outer.compile_nested(
                &generated,
                &mut on_finish(|inner| {
                    assert!(inner.is_nested());
                    assert_eq!(inner.tail().sql_tail, generated);
                    inner.with_parse(|parse| {
                        assert_eq!(parse.nested, 1);
                        assert_eq!(parse.tail.variables, nested_count);
                        parse.tail.variables += 1;
                        Ok(())
                    })?;
                    nested_count += 1;
                    inner.find_function(b"length", 1, Encoding::Utf8);
                    let register = inner.alloc_registers(NonZeroU32::MIN)?;
                    inner.with_vdbe(|draft| {
                        draft.code().emit_op2(
                            Opcode::Integer,
                            i32::from(nested_count) + 1,
                            register.0 as i32,
                        )
                    })?;
                    Ok(())
                }),
            )?;
            drop(generated);
            assert_eq!(nested_count, 2);
            assert_eq!(outer.tail().last_token, token);
            assert_eq!(outer.tail().variables, 1);
            assert!(!outer
                .connection()
                .db_flags
                .intersects(DbFlags::PREFER_BUILTIN));
            outer.find_function(b"length", 1, Encoding::Utf8);
            outer.with_vdbe(|draft| {
                assert_eq!(draft.parser().nested, 0);
                assert_eq!(draft.code().next_pc(), Pc(4));
                assert!(draft.code().metadata.sql.is_none());
                Ok(())
            })?;
            halt(outer)
        }),
    );
    assert_eq!(output.tail, b" SELECT !;");
    let compiled = program(output);
    assert_eq!(compiled.program.layout().registers, 3);
    assert_eq!(compiled.program.layout().parameters, 1);
    assert_eq!(compiled.program.instructions().len(), 5);
    assert_eq!(*host.lookup_preference.borrow(), [false, true, true, false]);
}

#[test]
fn nested_explain_uses_top_level_mode_and_scopes_parent_changes() {
    let output = compile_first(
        b"EXPLAIN QUERY PLAN SELECT 1;",
        &mut Host::default(),
        options(),
        &mut on_finish(|outer| {
            outer.tail().explain = 2;
            let root = outer
                .with_vdbe(|draft| draft.explain(true, false, Arc::from(&b"root"[..])))?
                .unwrap();
            outer.compile_nested(
                b"SELECT 2;",
                &mut on_finish(|inner| {
                    assert_eq!(inner.tail().explain, 0);
                    inner.tail().explain = 1;
                    assert_eq!(inner.explain_mode(), 2);
                    assert_eq!(inner.explain_parent(), Some(root));
                    let child = inner
                        .with_vdbe(|draft| draft.explain(true, false, Arc::from(&b"child"[..])))?
                        .unwrap();
                    assert_eq!(inner.tail().explain, 1);
                    inner.compile_nested(
                        b"SELECT 3;",
                        &mut on_finish(|grandchild| {
                            assert_eq!(grandchild.explain_mode(), 2);
                            assert_eq!(grandchild.explain_parent(), Some(child));
                            grandchild.with_vdbe(|draft| {
                                draft.explain(true, false, Arc::from(&b"grandchild"[..]))
                            })?;
                            Ok(())
                        }),
                    )?;
                    assert_eq!(inner.explain_parent(), Some(child));
                    Ok(())
                }),
            )?;
            assert_eq!(outer.explain_parent(), Some(root));
            outer.with_vdbe(|draft| draft.explain(false, false, Arc::from(&b"sibling"[..])))?;
            halt(outer)
        }),
    );
    let compiled = program(output);
    assert_eq!(
        compiled.explain,
        Some(ExplainMode::QueryPlan {
            include_triggers: false
        })
    );
    let links: Vec<_> = compiled
        .program
        .instructions()
        .iter()
        .filter(|op| op.opcode == Opcode::Explain)
        .map(|op| (op.p1.as_address().unwrap(), op.p2.as_address().unwrap()))
        .collect();
    assert_eq!(
        links,
        [
            (Pc(1), Pc(0)),
            (Pc(2), Pc(1)),
            (Pc(3), Pc(2)),
            (Pc(4), Pc(1))
        ]
    );
}

#[test]
fn nested_local_explain_does_not_enable_query_plan_output() {
    let output = compile_first(
        b"SELECT 1;",
        &mut Host::default(),
        options(),
        &mut on_finish(|outer| {
            outer.compile_nested(
                b"EXPLAIN QUERY PLAN SELECT 2;",
                &mut on_finish(|inner| {
                    inner.tail().explain = 2;
                    assert_eq!(inner.explain_mode(), 0);
                    assert_eq!(inner.explain_parent(), None);
                    let explain = inner
                        .with_vdbe(|draft| draft.explain(true, false, Arc::from(&b"child"[..])))?;
                    assert_eq!(explain, None);
                    Ok(())
                }),
            )?;
            halt(outer)
        }),
    );
    assert_eq!(program(output).explain, None);
}

#[test]
fn failed_nested_parse_restores_scope_and_prevents_publication() {
    let mut host = Host::default();
    let output = compile_first(
        b"SELECT 1;",
        &mut host,
        options(),
        &mut on_finish(|outer| {
            let token = Token {
                bytes: &outer.tail().sql_tail[..6],
                offset: 0,
            };
            outer.tail().name_token = Some(token);
            outer.tail().explain = 2;
            let root = outer
                .with_vdbe(|draft| draft.explain(true, false, Arc::from(&b"root"[..])))?
                .unwrap();
            let error = outer
                .compile_nested(
                    b"SELECT 2; SELECT !;",
                    &mut on_finish(|inner| {
                        inner.find_function(b"length", 1, Encoding::Utf8);
                        let register = inner.alloc_registers(NonZeroU32::MIN)?;
                        inner.with_vdbe(|draft| {
                            draft.code().emit_op2(Opcode::Integer, 2, register.0 as i32)
                        })?;
                        let child = inner.with_vdbe(|draft| {
                            draft.explain(true, false, Arc::from(&b"child"[..]))
                        })?;
                        assert_ne!(child, Some(root));
                        assert_eq!(inner.explain_parent(), Some(child.unwrap()));
                        Ok(())
                    }),
                )
                .unwrap_err();
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(error.span, None);
            assert_eq!(outer.tail().name_token, Some(token));
            assert_eq!(outer.explain_parent(), Some(root));
            outer.find_function(b"length", 1, Encoding::Utf8);
            outer.with_parse(|parse| {
                assert_eq!(parse.nested, 0);
                assert_eq!(parse.error.as_ref(), Some(&error.error));
                Ok(())
            })?;
            halt(outer)
        }),
    );
    assert_eq!(*host.lookup_preference.borrow(), [true, false]);
    assert!(matches!(output.result, Err(error) if error.error.code == ResultCode::ERROR));
}
