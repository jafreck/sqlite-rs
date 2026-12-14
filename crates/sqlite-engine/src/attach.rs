//! Attachment statements and database binding for persistent schema objects.

#![forbid(unsafe_code)]

use std::num::NonZeroU32;
use std::sync::{Arc, LazyLock};

use core::malloc::DbMemory;
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    AuthorizerDecision, BtreeId, ConnectionFlags, ConnectionView, Db, DbError, DbFixer, DbId,
    DbResult, Encoding, Expr, ExprArguments, ExprDetail, ExprFlags, ExprList, ExprLiteral, ExprOp,
    FileName, FrameBound, FuncDef, FunctionImplementation, FunctionValue, InterruptFlag, NameFlags,
    OnOrUsing, Register, ResultCode, SchemaId, SchemaLoadState, Select, SourceArguments,
    SourceBinding, SrcList, Token, Trigger, TriggerStep, TriggerStepKind, Value, Window,
    SQLITE_DEFAULT_SYNCHRONOUS, SQLITE_FUNC_INTERNAL,
};
use storage::btmutex::BtreeLocks;
use storage::btree::{mutation, transaction, Btree, TransactionState};
use storage::pager::{ClosePolicy, LockingMode, PAGER_FLAGS_MASK, PAGER_SYNCHRONOUS_FULL};
use syntax::parse::{TK_ID, TK_NULL, TK_STRING, TK_VARIABLE};
use vfs::os::{vfs_find, OpenFlags};
use vm::{vdbeaux::part_01::VdbeBuilder, Opcode};

use crate::callback::{close_btree_with_schema, sqlite3_schema_get, SchemaCleanup};
use crate::legacy::{c_string, copy_bytes, join_sql};
use crate::main::part_01::sqlite3_parse_uri;

const LIMIT_ATTACHED: usize = 7;
const INITIAL_SAFETY_LEVEL: u8 = SQLITE_DEFAULT_SYNCHRONOUS + 1;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum AttachmentAction {
    Attach = 24,
    Detach = 25,
}

impl AttachmentAction {
    fn arity(self) -> u32 {
        match self {
            Self::Attach => 3,
            Self::Detach => 1,
        }
    }

    fn name(self) -> &'static [u8] {
        match self {
            Self::Attach => b"sqlite_attach",
            Self::Detach => b"sqlite_detach",
        }
    }
}

fn internal_function(action: AttachmentAction) -> Arc<FuncDef> {
    Arc::new(FuncDef {
        name: Arc::from(action.name()),
        arity: action.arity() as i16,
        encoding: Encoding::Utf8,
        flags: Encoding::Utf8 as u32 | SQLITE_FUNC_INTERNAL,
        // A missing VM host adapter is an error, not a successful no-op.
        implementation: FunctionImplementation::Scalar(Arc::new(|context, _| {
            context.set_error(internal("attachment scalar requires the scoped VM host"));
        })),
        destructor: None,
    })
}

static ATTACH_FUNCTION: LazyLock<Arc<FuncDef>> =
    LazyLock::new(|| internal_function(AttachmentAction::Attach));
static DETACH_FUNCTION: LazyLock<Arc<FuncDef>> =
    LazyLock::new(|| internal_function(AttachmentAction::Detach));

/// Supply this definition from `CompileHost::attachment_function`. It is not
/// registered for ordinary SQL function lookup.
pub fn attachment_function(attach: bool) -> Arc<FuncDef> {
    Arc::clone(if attach {
        &ATTACH_FUNCTION
    } else {
        &DETACH_FUNCTION
    })
}

/// Resolver and expression-emission services are scoped to one compiler draft.
pub trait AttachmentCodegen {
    /// Load the schema and surface any pending parse error before resolving.
    fn read_schema(&mut self) -> DbResult<()>;
    fn resolve_in_empty_scope(&mut self, expr: &mut Expr) -> DbResult<()>;
    fn authorize(
        &mut self,
        action: AttachmentAction,
        literal: Option<&[u8]>,
    ) -> DbResult<AuthorizerDecision>;
    fn allocate_registers(&mut self, count: NonZeroU32) -> DbResult<Register>;
    fn code_expr(&mut self, expr: Option<&Expr>, destination: Register) -> DbResult<()>;
    fn with_vdbe<T>(
        &mut self,
        emit: impl FnOnce(&mut VdbeBuilder<'_, 'static>) -> DbResult<T>,
    ) -> DbResult<T>;
}

fn resolve_attach_expr(
    compiler: &mut impl AttachmentCodegen,
    expr: Option<&mut Expr>,
) -> DbResult<()> {
    if let Some(expr) = expr {
        if expr.op == ExprOp::Token(TK_ID) {
            expr.op = ExprOp::Token(TK_STRING);
        } else {
            compiler.resolve_in_empty_scope(expr)?;
        }
    }
    Ok(())
}

fn code_attach(
    compiler: &mut impl AttachmentCodegen,
    action: AttachmentAction,
    mut args: [Option<Expr>; 3],
) -> DbResult<()> {
    compiler.read_schema()?;
    for expr in &mut args {
        resolve_attach_expr(compiler, expr.as_mut())?;
    }
    let attach = action == AttachmentAction::Attach;
    let authorized = args[if attach { 0 } else { 2 }].as_ref().and_then(|expr| {
        match (&expr.op, &expr.literal) {
            (ExprOp::Token(TK_STRING), ExprLiteral::Token(text)) => Some(text.as_ref()),
            _ => None,
        }
    });
    match compiler.authorize(action, authorized)? {
        AuthorizerDecision::Allow => {}
        AuthorizerDecision::Ignore => return Ok(()),
        AuthorizerDecision::Deny => return Err(DbError::new(ResultCode::AUTH, "not authorized")),
    }
    let first = compiler.allocate_registers(NonZeroU32::new(4).unwrap())?;
    for (offset, expr) in (0..).zip(&args) {
        compiler.code_expr(expr.as_ref(), Register(first.0 + offset))?;
    }
    let count = action.arity();
    let dest = Register(first.0 + 3);
    compiler.with_vdbe(|vdbe| {
        vdbe.add_function_call(
            attachment_function(attach),
            count,
            0,
            Some(Register(dest.0 - count)),
            dest,
            NameFlags::default(),
        )?;
        vdbe.code()
            .emit_op1(Opcode::Expire, i32::from(attach))
            .map(|_| ())
    })
}

pub fn sqlite3_attach(
    compiler: &mut impl AttachmentCodegen,
    filename: Expr,
    name: Expr,
    key: Option<Expr>,
) -> DbResult<()> {
    code_attach(
        compiler,
        AttachmentAction::Attach,
        [Some(filename), Some(name), key],
    )
}

pub fn sqlite3_detach(compiler: &mut impl AttachmentCodegen, name: Expr) -> DbResult<()> {
    code_attach(compiler, AttachmentAction::Detach, [None, None, Some(name)])
}

/// Connection-owned parallel database/B-tree arrays, borrowed under admission.
/// A slot's schema identity must not be reused, even if its array index moves.
pub struct AttachmentSlots<'a> {
    pub databases: &'a mut Vec<Db>,
    pub trees: &'a mut Vec<Option<Btree>>,
    pub next_schema_id: &'a mut u32,
    pub locks: &'a mut BtreeLocks,
}

impl AttachmentSlots<'_> {
    fn reserve(&mut self) -> DbResult<DbId> {
        let db = DbId::new(
            u8::try_from(self.databases.len()).map_err(|_| internal("invalid database count"))?,
        )
        .ok_or_else(|| internal("invalid attachment slot"))?;
        self.databases.try_reserve(1)?;
        self.trees.try_reserve(1)?;
        Ok(db)
    }

    fn new_schema_id(&mut self) -> DbResult<SchemaId> {
        let id = *self.next_schema_id;
        *self.next_schema_id = id
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "schema ID space exhausted"))?;
        Ok(SchemaId(id))
    }

    fn take_tree(&mut self, db: DbId) -> Option<Btree> {
        self.databases[db.index()].btree = None;
        self.trees[db.index()].take()
    }

    fn collapse(&mut self) {
        let mut slot = 0;
        self.trees.retain(|tree| {
            let keep = slot < 2 || tree.is_some();
            slot += 1;
            keep
        });
        compiler::build::catalog::collapse_database_array(self.databases);
    }
}

pub struct AttachmentOptions<'a> {
    pub vfs_name: &'a [u8],
    pub open_flags: u32,
    pub locking_mode: LockingMode,
    pub close_policy: ClosePolicy,
    pub temp_in_memory: bool,
    pub mmap_limit: i64,
}

/// Effects supplied by the admitted engine connection, not by VM registers.
pub trait AttachmentHost {
    type Catalog: SchemaCleanup;

    fn attachment_view(&self) -> ConnectionView<'_>;
    fn attachment_options(&self) -> AttachmentOptions<'_>;
    fn attachment_slots(&mut self) -> AttachmentSlots<'_>;
    fn attachment_close_parts(&mut self) -> (&mut BtreeLocks, &mut Self::Catalog);
    fn attachment_memory(&self) -> &DbMemory;
    fn attachment_interrupt(&self) -> Arc<InterruptFlag>;
    /// Validate the TEMP catalog references before applying the infallible visitor.
    fn visit_temp_triggers(&mut self, visit: impl FnMut(&mut Trigger)) -> DbResult<()>;
    /// Set the init database to main and clear SCHEMA_KNOWN_OK.
    fn invalidate_attachment_schema_cache(&mut self);
    /// Initialize all schemas under ordered B-tree admission, without holding
    /// B-tree data guards across reentrant schema-loading callbacks.
    fn load_attachment_schemas(&mut self) -> DbResult<()>;
    /// Reset or mark schemas for deferred reset, and expire existing statements.
    fn reset_attachment_schemas(&mut self) -> DbResult<()>;
    fn clear_eponymous_tables(&mut self) -> DbResult<()>;
    fn expire_attachment_statements_advisory(&mut self);
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn message(code: ResultCode, parts: &[&[u8]]) -> DbError {
    match join_sql(parts) {
        Ok(bytes) => DbError::from_bytes(code, bytes),
        Err(error) => error,
    }
}

fn note_oom(host: &impl AttachmentHost, error: &DbError) {
    if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
        host.attachment_memory().memory().oom_fault();
    }
}

fn log_error(error: &DbError) {
    sqlite3_log(
        error.code,
        b"%s",
        &[PrintfArg::Text(Some(error.message_bytes()))],
        &mut PrintfContext::default(),
    )
    .expect("fixed log format");
}

pub fn sqlite3_db_is_named(databases: &[Db], db: DbId, name: &[u8]) -> bool {
    let name = c_string(name);
    databases.get(db.index()).is_some_and(|slot| {
        c_string(&slot.schema_name).eq_ignore_ascii_case(name)
            || (db == DbId::MAIN && name.eq_ignore_ascii_case(b"main"))
    })
}

fn find_database(databases: &[Db], name: &[u8], open_only: bool) -> Option<DbId> {
    let mut ids =
        (0..databases.len()).filter_map(|index| u8::try_from(index).ok().and_then(DbId::new));
    let matches = |db: &DbId| {
        (!open_only || databases[db.index()].btree.is_some())
            && sqlite3_db_is_named(databases, *db, name)
    };
    if open_only {
        ids.find(matches)
    } else {
        ids.rfind(matches)
    }
}

fn detach_temp_triggers(host: &mut impl AttachmentHost, schema: SchemaId) -> DbResult<()> {
    host.visit_temp_triggers(|trigger| {
        if trigger.table_schema == schema {
            trigger.table_schema = trigger.schema;
        }
    })
}

fn close_tree(host: &mut impl AttachmentHost, tree: Btree) {
    let policy = host.attachment_options().close_policy;
    let interrupt = host.attachment_interrupt();
    let (locks, catalog) = host.attachment_close_parts();
    if let Err(error) = close_btree_with_schema(locks, tree, policy, &interrupt, catalog) {
        log_error(&error);
    }
}

fn configure_tree(
    host: &mut impl AttachmentHost,
    db: DbId,
    mode: LockingMode,
    flags: ConnectionFlags,
    encoding: Encoding,
) -> DbResult<()> {
    let slots = host.attachment_slots();
    let tree = slots.trees[db.index()]
        .as_ref()
        .ok_or_else(|| internal("attachment has no B-tree"))?;
    let main = slots.trees[DbId::MAIN.index()]
        .as_ref()
        .ok_or_else(|| internal("main database has no B-tree"))?;
    let guard = slots.locks.enter_all();
    let encoding_matches = sqlite3_schema_get(tree, &guard, |schema| {
        schema.file_format == 0 || schema.encoding == Some(encoding)
    })?;
    transaction::locking_mode(tree, &guard, Some(mode))?;
    let secure = transaction::secure_delete(main, &guard, None)?;
    transaction::secure_delete(tree, &guard, Some(secure))?;
    transaction::set_pager_flags(
        tree,
        &guard,
        PAGER_SYNCHRONOUS_FULL | (flags.0 & u64::from(PAGER_FLAGS_MASK)) as u8,
    )?;
    if !encoding_matches {
        return Err(DbError::new(
            ResultCode::ERROR,
            "attached databases must use the same text encoding as main database",
        ));
    }
    Ok(())
}

fn tree_is_busy(tree: &Btree) -> bool {
    mutation::transaction_state(Some(tree)) != TransactionState::None
        || mutation::is_in_backup(tree)
}

pub(crate) fn open_private_memdb(locks: &mut BtreeLocks) -> DbResult<Option<Btree>> {
    let Some(vfs) = vfs_find(Some(b"memdb"))? else {
        return Ok(None);
    };
    let name = FileName {
        path: copy_bytes(b"x")?.into_boxed_slice(),
        parameters: Vec::new(),
    };
    transaction::open(locks, vfs, Some(&name), 0, OpenFlags::MAIN_DB).map(Some)
}

fn reopen_as_memdb(host: &mut impl AttachmentHost, db: DbId) -> DbResult<()> {
    let schema = {
        let slots = host.attachment_slots();
        let old = slots
            .trees
            .get(db.index())
            .and_then(Option::as_ref)
            .ok_or_else(|| internal("deserialize database has no B-tree"))?;
        if tree_is_busy(old) {
            return Err(DbError::new(ResultCode::BUSY, "database is locked"));
        }
        slots.databases[db.index()].schema
    };
    let Some(replacement) = open_private_memdb(host.attachment_slots().locks)? else {
        // Upstream leaves the existing slot alone if the memdb VFS is absent.
        return Ok(());
    };
    let prepare = (|| {
        let new_schema = {
            let mut slots = host.attachment_slots();
            let guard = replacement.enter(slots.locks)?;
            sqlite3_schema_get(&replacement, &guard, |_| ())?;
            drop(guard);
            slots.new_schema_id()?
        };
        detach_temp_triggers(host, schema)?;
        Ok(new_schema)
    })();
    let new_schema = match prepare {
        Ok(schema) => schema,
        Err(error) => {
            close_tree(host, replacement);
            return Err(error);
        }
    };
    let old = {
        let slots = host.attachment_slots();
        let entry = &mut slots.databases[db.index()];
        entry.schema = new_schema;
        entry.btree = Some(BtreeId(new_schema.0));
        entry.safety_level = INITIAL_SAFETY_LEVEL;
        slots.trees[db.index()]
            .replace(replacement)
            .expect("existing deserialize B-tree")
    };
    close_tree(host, old);
    let clear = if db == DbId::MAIN {
        host.clear_eponymous_tables()
    } else {
        Ok(())
    };
    host.expire_attachment_statements_advisory();
    clear?;
    let view = host.attachment_view();
    let (flags, encoding) = (view.flags, view.encoding);
    configure_tree(
        host,
        db,
        host.attachment_options().locking_mode,
        flags,
        encoding,
    )?;
    host.invalidate_attachment_schema_cache();
    Ok(())
}

fn failed_attachment(
    host: &mut impl AttachmentHost,
    failed_schema: Option<SchemaId>,
    filename: &[u8],
    error: DbError,
) -> DbError {
    if let Err(cleanup) = host.reset_attachment_schemas() {
        log_error(&cleanup);
    }
    if let Some(schema) = failed_schema {
        let slots = host.attachment_slots();
        // When reset is deferred by a schema lock, remove only the failed
        // attachment, not other closed slots whose indexes are still in use.
        if slots.databases.last().is_some_and(|db| db.schema == schema) {
            slots.databases.pop();
            slots.trees.pop();
        }
    }
    if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
        DbError::new(error.code, "out of memory")
    } else if error.message_bytes().is_empty() {
        message(error.code, &[b"unable to open database: ", filename])
    } else {
        error
    }
}

fn attach_database(host: &mut impl AttachmentHost, filename: &[u8], name: &[u8]) -> DbResult<()> {
    let view = host.attachment_view();
    if view.schema_load.reopen_memdb {
        return reopen_as_memdb(host, view.schema_load.db.unwrap_or(DbId::MAIN));
    }
    let limit = view.limits[LIMIT_ATTACHED];
    if view.databases.len().saturating_sub(2) >= limit as usize {
        return Err(DbError::new(
            ResultCode::ERROR,
            format!("too many attached databases - max {limit}"),
        ));
    }
    if find_database(view.databases, name, false).is_some() {
        return Err(message(
            ResultCode::ERROR,
            &[b"database ", name, b" is already in use"],
        ));
    }
    let (connection_flags, encoding) = (view.flags, view.encoding);
    let db = host.attachment_slots().reserve()?;
    let options = host.attachment_options();
    let (mode, temp_in_memory, mmap_limit) = (
        options.locking_mode,
        options.temp_in_memory,
        options.mmap_limit,
    );
    let mut flags = options.open_flags;
    let (vfs, path) = sqlite3_parse_uri(Some(options.vfs_name), filename, &mut flags).map_err(
        |error| match error.code {
            ResultCode::NOMEM => error,
            _ => message(ResultCode::ERROR, &[error.message_bytes()]),
        },
    )?;
    if !connection_flags.contains(ConnectionFlags::ATTACH_WRITE) {
        flags &= !(OpenFlags::CREATE | OpenFlags::READ_WRITE).bits();
        flags |= OpenFlags::READ_ONLY.bits();
    } else if !connection_flags.contains(ConnectionFlags::ATTACH_CREATE) {
        flags &= !OpenFlags::CREATE.bits();
    }
    let tree = match transaction::open_with_options(
        host.attachment_slots().locks,
        vfs,
        Some(&path),
        0,
        OpenFlags::from_bits(flags) | OpenFlags::MAIN_DB,
        temp_in_memory,
        mmap_limit,
    ) {
        Ok(tree) => tree,
        Err(error) => {
            let error = match error.code {
                ResultCode::CONSTRAINT => {
                    DbError::new(ResultCode::ERROR, "database is already attached")
                }
                ResultCode::NOMEM | ResultCode::IOERR_NOMEM => error,
                code => message(code, &[b"unable to open database: ", filename]),
            };
            return Err(failed_attachment(host, None, filename, error));
        }
    };
    let allocation = (|| {
        let name = copy_bytes(name)?.into_boxed_slice();
        let schema = host.attachment_slots().new_schema_id()?;
        Ok(Db {
            schema_name: name,
            btree: Some(BtreeId(schema.0)),
            safety_level: INITIAL_SAFETY_LEVEL,
            explicit_synchronous: false,
            schema,
        })
    })();
    match allocation {
        Ok(entry) => {
            let slots = host.attachment_slots();
            slots.databases.push(entry);
            slots.trees.push(Some(tree));
        }
        Err(error) => {
            close_tree(host, tree);
            return Err(failed_attachment(host, None, filename, error));
        }
    }
    let result = configure_tree(host, db, mode, connection_flags, encoding).and_then(|()| {
        host.invalidate_attachment_schema_cache();
        host.load_attachment_schemas()
    });
    if let Err(error) = result {
        let schema = host.attachment_view().databases[db.index()].schema;
        if let Some(tree) = host.attachment_slots().take_tree(db) {
            close_tree(host, tree);
        }
        return Err(failed_attachment(host, Some(schema), filename, error));
    }
    Ok(())
}

pub fn attach_func(
    host: &mut impl AttachmentHost,
    filename: Option<&[u8]>,
    name: Option<&[u8]>,
) -> DbResult<()> {
    attach_database(
        host,
        c_string(filename.unwrap_or_default()),
        c_string(name.unwrap_or_default()),
    )
    .inspect_err(|error| note_oom(host, error))
}

fn detach_error(prefix: &[u8], name: &[u8], suffix: &[u8]) -> DbError {
    // sqlite3_snprintf writes at most 127 bytes plus the terminator.
    let mut bytes = [0; 127];
    let mut written = 0;
    for part in [prefix, name, suffix] {
        let count = part.len().min(bytes.len() - written);
        bytes[written..written + count].copy_from_slice(&part[..count]);
        written += count;
    }
    message(ResultCode::ERROR, &[&bytes[..written]])
}

pub fn detach_func(host: &mut impl AttachmentHost, name: Option<&[u8]>) -> DbResult<()> {
    let name = c_string(name.unwrap_or_default());
    let view = host.attachment_view();
    let db = find_database(view.databases, name, true)
        .ok_or_else(|| detach_error(b"no such database: ", name, b""))?;
    if db == DbId::MAIN || db == DbId::TEMP {
        return Err(detach_error(b"cannot detach database ", name, b""));
    }
    let schema = view.databases[db.index()].schema;
    {
        let slots = host.attachment_slots();
        if let Some(tree) = &slots.trees[db.index()] {
            if tree_is_busy(tree) || slots.locks.is_admitted(tree.id())? {
                return Err(detach_error(b"database ", name, b" is locked"));
            }
        }
    }
    detach_temp_triggers(host, schema)?;
    let tree = host
        .attachment_slots()
        .take_tree(db)
        .ok_or_else(|| internal("detached database has no B-tree"))?;
    close_tree(host, tree);
    host.attachment_slots().collapse();
    Ok(())
}

pub(crate) fn is_attachment_scalar(function: &FuncDef) -> bool {
    function.flags & SQLITE_FUNC_INTERNAL != 0
        && matches!(
            (function.name.as_ref(), function.arity),
            (b"sqlite_attach", 3) | (b"sqlite_detach", 1)
        )
}

/// Dispatch from `VmHost::invoke_internal_scalar`, with no registration or
/// shared mutable connection captured in the scalar definition.
pub fn invoke_attachment_scalar(
    host: &mut impl AttachmentHost,
    function: &FuncDef,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<Value>> {
    if function.flags & SQLITE_FUNC_INTERNAL == 0 {
        return Ok(None);
    }
    let result = (|| {
        match (function.name.as_ref(), function.arity) {
            (b"sqlite_attach", 3) => {
                // The VM evaluates KEY, but this profile does not use it.
                let [file, name, _] = args else {
                    return Err(internal("invalid ATTACH argument count"));
                };
                let (mut file, mut name) = (file.copy_cell()?, name.copy_cell()?);
                attach_func(
                    host,
                    file.value_text(Encoding::Utf8)?,
                    name.value_text(Encoding::Utf8)?,
                )?;
            }
            (b"sqlite_detach", 1) => {
                let [name] = args else {
                    return Err(internal("invalid DETACH argument count"));
                };
                detach_func(host, name.copy_cell()?.value_text(Encoding::Utf8)?)?;
            }
            _ => return Ok(None),
        }
        Ok(Some(Value::Null))
    })();
    result.inspect_err(|error| note_oom(host, error))
}

/// Schema fixation keeps the database snapshot borrowed throughout the walk.
/// The compiler records returned diagnostics on its active parse.
pub struct SchemaFix<'db, 'sql> {
    fixer: DbFixer<'sql>,
    databases: &'db [Db],
    loading: bool,
}

pub fn sqlite3_fix_init<'db, 'sql>(
    view: &ConnectionView<'db>,
    db: DbId,
    kind: &'static str,
    name: Token<'sql>,
) -> DbResult<SchemaFix<'db, 'sql>> {
    let entry = view
        .databases
        .get(db.index())
        .ok_or_else(|| internal("invalid schema fixation slot"))?;
    Ok(SchemaFix {
        fixer: DbFixer {
            schema: entry.schema,
            temp: db == DbId::TEMP,
            database: copy_bytes(&entry.schema_name)?.into_boxed_slice(),
            object_kind: kind,
            object_name: name,
        },
        databases: view.databases,
        loading: view.schema_load.busy != SchemaLoadState::Idle,
    })
}

fn fix_expr_cb(fix: &SchemaFix<'_, '_>, expr: &mut Expr) -> DbResult<()> {
    if !fix.fixer.temp {
        expr.flags.insert(ExprFlags::FROM_DDL);
    }
    if expr.op == ExprOp::Token(TK_VARIABLE) {
        if !fix.loading {
            return Err(message(
                ResultCode::ERROR,
                &[fix.fixer.object_kind.as_bytes(), b" cannot use variables"],
            ));
        }
        expr.op = ExprOp::Token(TK_NULL);
    }
    Ok(())
}

fn fix_select_cb(fix: &SchemaFix<'_, '_>, source: &mut SrcList) -> DbResult<()> {
    let db = find_database(fix.databases, &fix.fixer.database, false);
    for item in &mut source.0 {
        if !fix.fixer.temp && !matches!(item.binding, SourceBinding::Subquery(_)) {
            if let SourceBinding::Database(name) = &item.binding {
                if db != find_database(fix.databases, name, false) {
                    return Err(message(
                        ResultCode::ERROR,
                        &[
                            fix.fixer.object_kind.as_bytes(),
                            b" ",
                            fix.fixer.object_name.bytes,
                            b" cannot reference objects in database ",
                            c_string(name),
                        ],
                    ));
                }
                item.not_cte = true;
                item.had_schema = true;
            }
            item.binding = SourceBinding::FixedSchema(fix.fixer.schema);
            item.from_ddl = true;
        }
        if let OnOrUsing::On(expr) = &mut item.on_or_using {
            sqlite3_fix_expr(fix, expr)?;
        }
    }
    Ok(())
}

fn fix_optional(fix: &SchemaFix<'_, '_>, expr: Option<&mut Expr>) -> DbResult<()> {
    expr.map_or(Ok(()), |expr| sqlite3_fix_expr(fix, expr))
}

fn fix_list(fix: &SchemaFix<'_, '_>, list: &mut ExprList) -> DbResult<()> {
    for item in &mut list.0 {
        sqlite3_fix_expr(fix, &mut item.expr)?;
    }
    Ok(())
}

fn fix_window(fix: &SchemaFix<'_, '_>, window: &mut Window) -> DbResult<()> {
    fix_list(fix, &mut window.order_by)?;
    fix_list(fix, &mut window.partition)?;
    fix_optional(fix, window.filter.as_deref_mut())?;
    for bound in [&mut window.start, &mut window.end] {
        if let FrameBound::Preceding(expr) | FrameBound::Following(expr) = bound {
            sqlite3_fix_expr(fix, expr)?;
        }
    }
    Ok(())
}

pub fn sqlite3_fix_expr(fix: &SchemaFix<'_, '_>, mut expr: &mut Expr) -> DbResult<()> {
    loop {
        fix_expr_cb(fix, expr)?;
        if expr
            .flags
            .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
        {
            return Ok(());
        }
        fix_optional(fix, expr.left.as_deref_mut())?;
        if let Some(right) = &mut expr.right {
            expr = right;
            continue;
        }
        match &mut expr.arguments {
            ExprArguments::Select(select) => return sqlite3_fix_select(fix, select),
            ExprArguments::List(list) => fix_list(fix, list)?,
            ExprArguments::None => {}
        }
        if let ExprDetail::Window(window) = &mut expr.detail {
            fix_window(fix, window)?;
        }
        return Ok(());
    }
}

fn fix_from(fix: &SchemaFix<'_, '_>, source: &mut SrcList) -> DbResult<()> {
    for item in &mut source.0 {
        if let SourceBinding::Subquery(query) = &mut item.binding {
            sqlite3_fix_select(fix, &mut query.select)?;
        }
        if let SourceArguments::TableFunction(arguments) = &mut item.arguments {
            fix_list(fix, arguments)?;
        }
    }
    Ok(())
}

pub fn sqlite3_fix_select(fix: &SchemaFix<'_, '_>, select: &mut Select) -> DbResult<()> {
    let mut next = Some(select);
    while let Some(term) = next {
        fix_select_cb(fix, &mut term.source)?;
        if let Some(with) = &mut term.with {
            for cte in &mut with.ctes {
                sqlite3_fix_select(fix, &mut cte.query)?;
            }
        }
        fix_list(fix, &mut term.result)?;
        fix_optional(fix, term.predicate.as_mut())?;
        fix_list(fix, &mut term.group_by)?;
        fix_optional(fix, term.having.as_mut())?;
        fix_list(fix, &mut term.order_by)?;
        fix_optional(fix, term.limit.as_mut())?;
        for window in &mut term.window_defs {
            fix_window(fix, window)?;
        }
        fix_from(fix, &mut term.source)?;
        next = term.prior.as_deref_mut();
    }
    Ok(())
}

pub fn sqlite3_fix_src_list(fix: &SchemaFix<'_, '_>, source: &mut SrcList) -> DbResult<()> {
    fix_select_cb(fix, source)?;
    fix_from(fix, source)
}

pub fn sqlite3_fix_trigger_step(
    fix: &SchemaFix<'_, '_>,
    steps: &mut [TriggerStep],
) -> DbResult<()> {
    for step in steps {
        match &mut step.kind {
            TriggerStepKind::Select(query) | TriggerStepKind::Insert { values: query, .. } => {
                sqlite3_fix_select(fix, query)?;
            }
            TriggerStepKind::Update { set, predicate } => {
                fix_optional(fix, predicate.as_mut())?;
                fix_list(fix, set)?;
            }
            TriggerStepKind::Delete { predicate } => fix_optional(fix, predicate.as_mut())?,
            TriggerStepKind::Returning(list) => fix_list(fix, list)?,
        }
        sqlite3_fix_src_list(fix, &mut step.source)?;
        if let TriggerStepKind::Insert { upsert, .. } = &mut step.kind {
            for clause in upsert {
                if let Some(target) = &mut clause.target {
                    fix_list(fix, target)?;
                }
                fix_optional(fix, clause.target_where.as_mut())?;
                if let Some(set) = &mut clause.set {
                    fix_list(fix, set)?;
                }
                fix_optional(fix, clause.predicate.as_mut())?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use compiler::build::catalog::SchemaObjects;
    use core::malloc::Heap;
    use core::sqliteint::{
        ConflictAction, ConnectionId, Cte, DbFlags, ExprOrigin, FKey, Index, IndexId, OpenState,
        Pc, Schema, SchemaInitInfo, SrcItem, Table, TableId, TriggerId, TriggerOp, TriggerTiming,
        Upsert, With,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::{Mem, ValueSettings};
    use storage::btree::TransactionRequest;

    fn slot(name: &[u8], id: u32, open: bool) -> Db {
        Db {
            schema_name: name.into(),
            btree: open.then_some(BtreeId(id)),
            safety_level: INITIAL_SAFETY_LEVEL,
            explicit_synchronous: false,
            schema: SchemaId(id),
        }
    }

    struct Host {
        dbs: Vec<Db>,
        trees: Vec<Option<Btree>>,
        next_schema: u32,
        locks: BtreeLocks,
        memory: DbMemory,
        interrupt: Arc<InterruptFlag>,
        limits: [i32; HARD_LIMITS.len()],
        open_flags: u32,
        flags: ConnectionFlags,
        init: SchemaInitInfo,
        db_flags: DbFlags,
        catalog: Catalog,
        triggers: Vec<Trigger>,
        events: Vec<&'static str>,
        load_error: Option<DbError>,
    }

    impl Host {
        fn new() -> Self {
            let interrupt = Arc::new(InterruptFlag::default());
            let mut locks = BtreeLocks::default();
            let name = FileName {
                path: b":memory:".as_slice().into(),
                parameters: Vec::new(),
            };
            let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::URI;
            let main = transaction::open(
                &mut locks,
                vfs_find(Some(b"unix")).unwrap().unwrap(),
                Some(&name),
                0,
                flags | OpenFlags::MAIN_DB,
            )
            .unwrap();
            let guard = main.enter(&locks).unwrap();
            transaction::secure_delete(&main, &guard, Some(2)).unwrap();
            drop(guard);
            Self {
                dbs: vec![slot(b"renamed", 0, true), slot(b"temp", 1, false)],
                trees: vec![Some(main), None],
                next_schema: 2,
                locks,
                memory: DbMemory::new(Heap::new(false), Arc::clone(&interrupt)),
                interrupt,
                limits: HARD_LIMITS,
                open_flags: flags.bits(),
                flags: ConnectionFlags::ATTACH_CREATE.union(ConnectionFlags::ATTACH_WRITE),
                init: SchemaInitInfo::default(),
                db_flags: DbFlags::SCHEMA_KNOWN_OK,
                catalog: Catalog,
                triggers: Vec::new(),
                events: Vec::new(),
                load_error: None,
            }
        }

        fn begin_read(&mut self, db: DbId) {
            let tree = self.trees[db.index()].as_mut().unwrap();
            let guard = tree.enter(&self.locks).unwrap();
            transaction::begin_transaction(
                tree,
                &guard,
                TransactionRequest::Read,
                None,
                Default::default(),
            )
            .unwrap();
        }

        fn end_read(&mut self, db: DbId) {
            let tree = self.trees[db.index()].as_mut().unwrap();
            let guard = tree.enter(&self.locks).unwrap();
            transaction::rollback(tree, &guard, ResultCode::OK, false, false).unwrap();
        }

        fn temp_trigger(&mut self, table_schema: SchemaId) {
            self.triggers.push(Trigger {
                name: b"trigger".as_slice().into(),
                table: b"t".as_slice().into(),
                op: TriggerOp::Insert,
                timing: TriggerTiming::AFTER,
                returning: false,
                next_select_id: 0,
                when: None,
                columns: None,
                schema: SchemaId(1),
                table_schema,
                steps: Vec::new(),
            });
        }
    }

    impl Drop for Host {
        fn drop(&mut self) {
            for tree in self.trees.iter_mut().filter_map(Option::take) {
                transaction::close(
                    &mut self.locks,
                    tree,
                    ClosePolicy::NoCheckpoint,
                    &self.interrupt,
                )
                .unwrap();
            }
        }
    }

    struct Catalog;

    impl SchemaObjects for Catalog {
        fn release_table(&mut self, _: TableId) -> DbResult<Option<Table>> {
            Err(internal("unexpected table release"))
        }
        fn table_mut(&mut self, _: TableId) -> DbResult<&mut Table> {
            Err(internal("unexpected table access"))
        }
        fn take_index(&mut self, _: IndexId) -> DbResult<Index> {
            Err(internal("unexpected index release"))
        }
        fn unlink_foreign_keys(&mut self, _: &mut Schema, _: TableId, _: &[FKey]) {}
        fn clear_vtab(&mut self, _: TableId) {}
        fn reset_views(&mut self, _: &mut Schema) {}
    }

    impl SchemaCleanup for Catalog {
        fn release_trigger(&mut self, _: TriggerId) -> DbResult<()> {
            Err(internal("unexpected trigger release"))
        }
    }

    impl AttachmentHost for Host {
        type Catalog = Catalog;

        fn attachment_view(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &self.dbs,
                encoding: Encoding::Utf8,
                flags: self.flags,
                db_flags: self.db_flags,
                disabled_optimizations: 0,
                limits: &self.limits,
                schema_load: &self.init,
                in_autocommit: false,
                open_state: OpenState::Open,
            }
        }
        fn attachment_options(&self) -> AttachmentOptions<'_> {
            AttachmentOptions {
                vfs_name: b"unix",
                open_flags: self.open_flags,
                locking_mode: LockingMode::Exclusive,
                close_policy: ClosePolicy::NoCheckpoint,
                temp_in_memory: true,
                mmap_limit: 0,
            }
        }
        fn attachment_slots(&mut self) -> AttachmentSlots<'_> {
            AttachmentSlots {
                databases: &mut self.dbs,
                trees: &mut self.trees,
                next_schema_id: &mut self.next_schema,
                locks: &mut self.locks,
            }
        }
        fn attachment_close_parts(&mut self) -> (&mut BtreeLocks, &mut Catalog) {
            (&mut self.locks, &mut self.catalog)
        }
        fn attachment_memory(&self) -> &DbMemory {
            &self.memory
        }
        fn attachment_interrupt(&self) -> Arc<InterruptFlag> {
            Arc::clone(&self.interrupt)
        }
        fn visit_temp_triggers(&mut self, visit: impl FnMut(&mut Trigger)) -> DbResult<()> {
            self.triggers.iter_mut().for_each(visit);
            Ok(())
        }
        fn invalidate_attachment_schema_cache(&mut self) {
            self.init.db = Some(DbId::MAIN);
            self.db_flags.remove(DbFlags::SCHEMA_KNOWN_OK);
            self.events.push("invalidate");
        }
        fn load_attachment_schemas(&mut self) -> DbResult<()> {
            self.events.push("load");
            self.load_error.take().map_or(Ok(()), Err)
        }
        fn reset_attachment_schemas(&mut self) -> DbResult<()> {
            self.events.push("reset");
            Ok(())
        }
        fn clear_eponymous_tables(&mut self) -> DbResult<()> {
            self.events.push("clear eponymous");
            Ok(())
        }
        fn expire_attachment_statements_advisory(&mut self) {
            self.events.push("expire advisory");
        }
    }

    #[test]
    fn attaches_with_inherited_pager_modes_and_detaches_only_unlocked_slots() {
        let mut host = Host::new();
        let db = DbId::new(2).unwrap();
        let file = Mem::from_value(
            Value::Text {
                bytes: b":memory:".to_vec(),
                encoding: Encoding::Utf8,
            },
            ValueSettings::default(),
        );
        let name = Mem::from_value(Value::Integer(42), ValueSettings::default());
        let key = Mem::default();
        let function = attachment_function(true);
        assert!(matches!(
            invoke_attachment_scalar(
                &mut host,
                &function,
                &[
                    file.callback_value(),
                    name.callback_value(),
                    key.callback_value()
                ]
            )
            .unwrap(),
            Some(Value::Null)
        ));
        assert_eq!(&*host.dbs[2].schema_name, b"42");
        assert_eq!(host.events, ["invalidate", "load"]);
        let tree = host.trees[2].as_ref().unwrap();
        let guard = tree.enter(&host.locks).unwrap();
        assert_eq!(
            transaction::locking_mode(tree, &guard, None).unwrap(),
            LockingMode::Exclusive
        );
        assert_eq!(transaction::secure_delete(tree, &guard, None).unwrap(), 2);
        drop(guard);
        assert_eq!(
            attach_func(&mut host, Some(b":memory:"), Some(b"MAIN"))
                .unwrap_err()
                .message_bytes(),
            b"database MAIN is already in use"
        );
        assert_eq!(
            detach_func(&mut host, Some(b"ReNaMeD"))
                .unwrap_err()
                .message_bytes(),
            b"cannot detach database ReNaMeD"
        );
        host.limits[LIMIT_ATTACHED] = 1;
        assert_eq!(
            attach_func(&mut host, Some(b":memory:"), Some(b"extra"))
                .unwrap_err()
                .message_bytes(),
            b"too many attached databases - max 1"
        );
        host.limits[LIMIT_ATTACHED] = 2;
        attach_func(&mut host, Some(b":memory:"), Some(b"extra")).unwrap();
        let (old, remaining) = (host.dbs[2].schema, host.dbs[3].schema);
        host.temp_trigger(old);
        host.temp_trigger(remaining);
        host.begin_read(db);
        let blocked = detach_func(&mut host, Some(b"42")).unwrap_err();
        assert_eq!(
            blocked,
            DbError::new(ResultCode::ERROR, "database 42 is locked")
        );
        assert_eq!(host.triggers[0].table_schema, old);
        host.end_read(db);
        detach_func(&mut host, Some(b"42\0ignored")).unwrap();
        assert_eq!(host.triggers[0].table_schema, SchemaId(1));
        assert_eq!(host.triggers[1].table_schema, remaining);
        assert_eq!(host.dbs[2].schema, remaining);
        assert_eq!(host.trees.len(), 3);
        let unknown = [0xff; 150];
        let error = detach_func(&mut host, Some(&unknown)).unwrap_err();
        assert_eq!(error.message_bytes().len(), 127);
        assert_eq!(&error.message_bytes()[18..], &unknown[..109]);
    }

    #[test]
    fn uri_failure_precedes_schema_effects_and_failed_schema_load_removes_the_slot() {
        let mut host = Host::new();
        host.open_flags &= !OpenFlags::CREATE.bits();
        let error =
            attach_func(&mut host, Some(b"file:missing?mode=rwc"), Some(b"aux")).unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::ERROR, "access mode not allowed: rwc")
        );
        assert!(host.events.is_empty());
        assert_eq!(host.dbs.len(), 2);
        host.load_error = Some(DbError::new(
            ResultCode::IOERR_NOMEM,
            "pager allocation failure",
        ));
        let error = attach_func(&mut host, Some(b":memory:"), Some(b"aux")).unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::IOERR_NOMEM, "out of memory")
        );
        assert!(host.memory.malloc_failed());
        assert_eq!(host.events, ["invalidate", "load", "reset"]);
        assert_eq!(host.dbs.len(), 2);
        assert_eq!(host.trees.len(), 2);
    }

    #[test]
    fn shared_cache_reports_duplicate_file_and_rejects_an_incompatible_loaded_schema() {
        let mut host = Host::new();
        host.flags.remove(ConnectionFlags::ATTACH_WRITE);
        let file = Some(b"file:attach-policy?mode=memory&cache=shared".as_slice());
        attach_func(&mut host, file, Some(b"first")).unwrap();
        let tree = host.trees[2].as_ref().unwrap();
        assert!(mutation::is_readonly(tree));
        let guard = tree.enter(&host.locks).unwrap();
        sqlite3_schema_get(tree, &guard, |schema| {
            schema.file_format = 1;
            schema.encoding = Some(Encoding::Utf16Le);
        })
        .unwrap();
        drop(guard);
        let error = attach_func(&mut host, file, Some(b"alias")).unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::ERROR, "database is already attached")
        );
        assert_eq!(host.dbs.len(), 3);
        assert_eq!(host.events, ["invalidate", "load", "reset"]);
        let mut other = Host::new();
        let error = attach_func(&mut other, file, Some(b"first")).unwrap_err();
        assert_eq!(
            error,
            DbError::new(
                ResultCode::ERROR,
                "attached databases must use the same text encoding as main database"
            )
        );
        assert_eq!(other.events, ["reset"]);
        assert_eq!(other.dbs.len(), 2);
        assert!(host.trees[2].is_some());
    }

    #[test]
    fn deserialize_replaces_main_in_place_without_loading_its_schema() {
        let mut host = Host::new();
        storage::memdb::memdb_init().unwrap();
        host.temp_trigger(SchemaId(0));
        host.init.reopen_memdb = true;
        host.init.db = Some(DbId::MAIN);
        host.begin_read(DbId::MAIN);
        let error = attach_func(&mut host, None, None).unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        assert!(host.events.is_empty());
        assert_eq!(host.dbs[0].schema, SchemaId(0));
        host.end_read(DbId::MAIN);
        attach_func(&mut host, None, None).unwrap();
        assert_eq!(host.dbs.len(), 2);
        assert_eq!(&*host.dbs[0].schema_name, b"renamed");
        assert_ne!(host.dbs[0].schema, SchemaId(0));
        assert_eq!(host.triggers[0].table_schema, SchemaId(1));
        assert_eq!(
            host.events,
            ["clear eponymous", "expire advisory", "invalidate"]
        );
    }

    struct Codegen {
        decision: AuthorizerDecision,
        authorized: Option<(u8, Option<Vec<u8>>)>,
        expressions: Vec<(Option<ExprOp>, Register)>,
        instructions: Vec<vm::Instruction>,
    }

    impl AttachmentCodegen for Codegen {
        fn read_schema(&mut self) -> DbResult<()> {
            Ok(())
        }
        fn resolve_in_empty_scope(&mut self, expr: &mut Expr) -> DbResult<()> {
            if expr
                .left
                .as_ref()
                .is_some_and(|left| left.op == ExprOp::Token(TK_ID))
            {
                return Err(DbError::new(ResultCode::ERROR, "no such column: nested"));
            }
            Ok(())
        }
        fn authorize(
            &mut self,
            action: AttachmentAction,
            literal: Option<&[u8]>,
        ) -> DbResult<AuthorizerDecision> {
            self.authorized = Some((action as u8, literal.map(<[u8]>::to_vec)));
            Ok(self.decision)
        }
        fn allocate_registers(&mut self, count: NonZeroU32) -> DbResult<Register> {
            assert_eq!(count.get(), 4);
            Ok(Register(8))
        }
        fn code_expr(&mut self, expr: Option<&Expr>, destination: Register) -> DbResult<()> {
            self.expressions.push((expr.map(|e| e.op), destination));
            Ok(())
        }
        fn with_vdbe<T>(
            &mut self,
            emit: impl FnOnce(&mut VdbeBuilder<'_, 'static>) -> DbResult<T>,
        ) -> DbResult<T> {
            let mut parse = core::sqliteint::Parse::default();
            let mut builder = VdbeBuilder::new(&mut parse, 100)?;
            let result = emit(&mut builder)?;
            for i in [1, 2] {
                self.instructions
                    .push(builder.code().instruction_mut(Pc(i))?.clone());
            }
            Ok(result)
        }
    }

    fn ident(name: &[u8]) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_ID), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Token(name.into());
        expr
    }

    #[test]
    fn compiles_root_identifiers_only_and_sets_action_specific_call_and_expiry() {
        let mut compiler = Codegen {
            decision: AuthorizerDecision::Allow,
            authorized: None,
            expressions: Vec::new(),
            instructions: Vec::new(),
        };
        let mut nested = Expr::new(
            ExprOp::Token(syntax::parse::TK_CONCAT),
            ExprOrigin::Offset(0),
        );
        nested.left = Some(Box::new(ident(b"nested")));
        assert!(sqlite3_attach(&mut compiler, nested, ident(b"aux"), None).is_err());
        assert!(compiler.authorized.is_none());
        sqlite3_attach(&mut compiler, ident(b"filename"), ident(b"aux"), None).unwrap();
        assert_eq!(compiler.authorized, Some((24, Some(b"filename".to_vec()))));
        assert_eq!(
            compiler.expressions,
            [
                (Some(ExprOp::Token(TK_STRING)), Register(8)),
                (Some(ExprOp::Token(TK_STRING)), Register(9)),
                (None, Register(10))
            ]
        );
        sqlite3_detach(&mut compiler, ident(b"aux")).unwrap();
        assert_eq!(compiler.authorized, Some((25, Some(b"aux".to_vec()))));
        for (pair, arity, arg, expire) in [
            (&compiler.instructions[..2], 3, 8, 1),
            (&compiler.instructions[2..], 1, 10, 0),
        ] {
            assert_eq!(pair[0].opcode, Opcode::Function);
            let function = match &pair[0].p4 {
                vm::P4::Function(function) => function,
                vm::P4::FunctionCall { function, argc } => {
                    assert_eq!(*argc, arity);
                    function
                }
                _ => panic!("missing attachment function"),
            };
            assert_eq!(u32::try_from(function.arity).unwrap(), arity);
            assert_eq!(pair[0].p2.as_register().unwrap(), Register(arg));
            assert_eq!(pair[0].p3.as_register().unwrap(), Register(11));
            assert_eq!(pair[1].opcode, Opcode::Expire);
            assert_eq!(pair[1].p1.as_i32().unwrap(), expire);
        }
        compiler.decision = AuthorizerDecision::Ignore;
        sqlite3_detach(&mut compiler, ident(b"aux")).unwrap();
        assert_eq!(compiler.instructions.len(), 4);
        compiler.decision = AuthorizerDecision::Deny;
        assert_eq!(
            sqlite3_detach(&mut compiler, ident(b"aux"))
                .unwrap_err()
                .code,
            ResultCode::AUTH
        );
    }

    fn variable() -> Expr {
        Expr::new(ExprOp::Token(TK_VARIABLE), ExprOrigin::Offset(0))
    }

    #[test]
    fn schema_fixer_checks_ctes_and_marks_only_persistent_objects() {
        let host = Host::new();
        let token = Token {
            bytes: b"[my view]",
            offset: 0,
        };
        let fix = sqlite3_fix_init(&host.attachment_view(), DbId::MAIN, "view", token).unwrap();
        let source = |name: &[u8]| SrcItem {
            binding: SourceBinding::Database(name.into()),
            ..Default::default()
        };
        let mut query = Select {
            source: SrcList(vec![source(b"MAIN"), SrcItem::default()]),
            with: Some(With {
                ctes: vec![Cte {
                    name: b"cte".as_slice().into(),
                    columns: ExprList::default(),
                    query: Box::new(Select {
                        source: SrcList(vec![source(b"missing")]),
                        ..Default::default()
                    }),
                    circular_error: None,
                    usage: None,
                    materialization: Default::default(),
                }],
                ..Default::default()
            }),
            ..Default::default()
        };
        let error = sqlite3_fix_select(&fix, &mut query).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"view [my view] cannot reference objects in database missing"
        );
        assert!(query.source.0[0].not_cte && query.source.0[0].had_schema);
        assert!(!query.source.0[1].not_cte);
        assert!(query
            .source
            .0
            .iter()
            .all(|item| item.from_ddl
                && matches!(item.binding, SourceBinding::FixedSchema(SchemaId(0)))));
        let temp = sqlite3_fix_init(&host.attachment_view(), DbId::TEMP, "view", token).unwrap();
        let mut sources = SrcList(vec![source(b"MAIN")]);
        sqlite3_fix_src_list(&temp, &mut sources).unwrap();
        assert!(matches!(sources.0[0].binding, SourceBinding::Database(_)));
        assert!(!sources.0[0].from_ddl);
        let mut param = variable();
        assert_eq!(
            sqlite3_fix_expr(&temp, &mut param)
                .unwrap_err()
                .message_bytes(),
            b"view cannot use variables"
        );
        assert!(!param.flags.contains(ExprFlags::FROM_DDL));
    }

    #[test]
    fn schema_reload_nullifies_variables_in_joins_and_later_upsert_clauses() {
        let mut host = Host::new();
        host.init.busy = SchemaLoadState::Loading;
        let fix = sqlite3_fix_init(
            &host.attachment_view(),
            DbId::MAIN,
            "trigger",
            Token {
                bytes: b"t",
                offset: 0,
            },
        )
        .unwrap();
        let upsert = || Upsert {
            target: None,
            target_where: None,
            set: None,
            predicate: Some(variable()),
            duplicate: false,
            index: None,
            source: None,
            data_register: None,
            data_cursor: None,
            index_cursor: None,
        };
        let mut steps = [
            TriggerStep {
                kind: TriggerStepKind::Select(Select::default()),
                target: None,
                source: SrcList(vec![SrcItem {
                    on_or_using: OnOrUsing::On(Box::new(variable())),
                    ..Default::default()
                }]),
                conflict: ConflictAction::Default,
                span: Box::default(),
            },
            TriggerStep {
                kind: TriggerStepKind::Insert {
                    values: Select::default(),
                    columns: None,
                    upsert: vec![upsert(), upsert()],
                },
                target: None,
                source: SrcList::default(),
                conflict: ConflictAction::Default,
                span: Box::default(),
            },
        ];
        sqlite3_fix_trigger_step(&fix, &mut steps).unwrap();
        let OnOrUsing::On(join) = &steps[0].source.0[0].on_or_using else {
            panic!("missing join")
        };
        let TriggerStepKind::Insert { upsert, .. } = &steps[1].kind else {
            panic!("missing insert")
        };
        for expr in std::iter::once(join.as_ref()).chain(
            upsert
                .iter()
                .map(|clause| clause.predicate.as_ref().unwrap()),
        ) {
            assert_eq!(expr.op, ExprOp::Token(TK_NULL));
            assert!(expr.flags.contains(ExprFlags::FROM_DDL));
        }
    }
}
