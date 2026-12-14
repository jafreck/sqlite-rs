//! Prepare-time authorization and connection-local authorizer registration.

use std::{mem, sync::Arc};

use core::malloc::DbMemory;
use core::printf::{sqlite3_vmprintf_for_connection, PrintfArg, PrintfContext};
use core::sqliteint::{
    AuthContext, Authorizer, AuthorizerDecision, AuthorizerRequest, ConnectionHooks, CursorId,
    DbError, DbId, DbResult, Expr, ExprOp, ParseTail, ResultCode, SchemaId, SchemaLoadState,
    SrcList, Table, TableId,
};
use syntax::parse::{TK_NULL, TK_TRIGGER};

use crate::spine::CompileContext;

pub(crate) const SQLITE_READ: i32 = 20;
pub(crate) const SQLITE_FUNCTION: i32 = 31;
const LENGTH_LIMIT: usize = 0;

/// The connection holds prepare admission while replacing the hook and
/// expiring its statements. Running statements may finish before reprepare.
pub fn set_authorizer(
    hooks: &mut ConnectionHooks,
    authorizer: Option<Authorizer>,
    expire_prepared_statements: impl FnOnce(bool),
) {
    let previous = mem::replace(&mut hooks.authorizer, authorizer);
    expire_prepared_statements(true);
    drop(previous);
}

fn auth_bad_return_code() -> DbError {
    DbError::new(ResultCode::ERROR, "authorizer malfunction")
}

pub(crate) fn record_error(context: &mut CompileContext<'_, '_, '_>, error: DbError) -> DbResult<()> {
    context.with_parse(|parse| {
        parse.errors = parse.errors.wrapping_add(1);
        parse.tail.with = None;
        parse.error = Some(error);
        Ok(())
    })
}

fn record_failure<T>(context: &mut CompileContext<'_, '_, '_>, error: DbError) -> DbResult<T> {
    context.mark_authorizer_failed();
    record_error(context, error.clone())?;
    Err(error)
}

fn invoke_authorizer(
    context: &mut CompileContext<'_, '_, '_>,
    action: i32,
    detail1: Option<&[u8]>,
    detail2: Option<&[u8]>,
    database: Option<&[u8]>,
) -> DbResult<AuthorizerDecision> {
    let name = context.tail().auth_context.clone();
    context.authorize(AuthorizerRequest {
        action,
        detail1,
        detail2,
        database,
        context: name.as_deref(),
    })
}

fn authorization_enabled(context: &CompileContext<'_, '_, '_>) -> bool {
    context.has_authorizer() && context.connection().schema_load.busy == SchemaLoadState::Idle
}

/// A denied check latches a parse error as well as returning `Deny`, so
/// lowering can follow the same decision branches as a successful callback.
pub(crate) fn auth_check(
    context: &mut CompileContext<'_, '_, '_>,
    action: i32,
    detail1: Option<&[u8]>,
    detail2: Option<&[u8]>,
    database: Option<&[u8]>,
) -> DbResult<AuthorizerDecision> {
    if !authorization_enabled(context) {
        return Ok(AuthorizerDecision::Allow);
    }
    real_auth_check(context, action, detail1, detail2, database)
}

fn real_auth_check(
    context: &mut CompileContext<'_, '_, '_>,
    action: i32,
    detail1: Option<&[u8]>,
    detail2: Option<&[u8]>,
    database: Option<&[u8]>,
) -> DbResult<AuthorizerDecision> {
    if context.tail().mode.is_special() {
        return Ok(AuthorizerDecision::Allow);
    }
    match invoke_authorizer(context, action, detail1, detail2, database) {
        Ok(AuthorizerDecision::Deny) => {
            record_error(context, DbError::new(ResultCode::AUTH, "not authorized"))?;
            Ok(AuthorizerDecision::Deny)
        }
        // The raw callback adapter represents out-of-range returns as this error.
        Err(error) if error == auth_bad_return_code() => {
            record_error(context, error)?;
            Ok(AuthorizerDecision::Deny)
        }
        Err(error) => record_failure(context, error),
        decision => decision,
    }
}

/// Check a read even when no expression is available to rewrite. SQL denials
/// and malformed callback returns latch a diagnostic; host failures return it.
pub(crate) fn auth_read_col(
    context: &mut CompileContext<'_, '_, '_>,
    table: &[u8],
    column: &[u8],
    db: DbId,
) -> DbResult<AuthorizerDecision> {
    if !authorization_enabled(context) {
        return Ok(AuthorizerDecision::Allow);
    }
    read_column(context, table, column, db)
}

fn read_column(
    context: &mut CompileContext<'_, '_, '_>,
    table: &[u8],
    column: &[u8],
    db: DbId,
) -> DbResult<AuthorizerDecision> {
    // Drop the catalog borrow before calling back into the connection.
    let database = copy_name(
        &context
            .connection()
            .databases
            .get(db.index())
            .ok_or_else(missing_database)?
            .schema_name,
    )?;
    match invoke_authorizer(
        context,
        SQLITE_READ,
        Some(table),
        Some(column),
        Some(&database),
    ) {
        Ok(AuthorizerDecision::Deny) => {
            let qualifier = (db != DbId::MAIN || context.connection().databases.len() > 2)
                .then_some(database.as_slice());
            match column_denial(context, qualifier, table, column) {
                Ok(error) => record_error(context, error)?,
                Err(error) => return record_failure(context, error),
            }
            Ok(AuthorizerDecision::Deny)
        }
        Err(error) if error == auth_bad_return_code() => {
            record_error(context, error)?;
            Ok(AuthorizerDecision::Deny)
        }
        Err(error) => record_failure(context, error),
        decision => decision,
    }
}

/// Check a resolved column, or an OLD/NEW trigger reference. A missing schema
/// denotes a transient table, not a catalog lookup.
pub(crate) fn auth_read(
    context: &mut CompileContext<'_, '_, '_>,
    expr: &mut Expr,
    schema: Option<SchemaId>,
    sources: &SrcList,
    trigger_table: Option<TableId>,
) -> DbResult<()> {
    if !authorization_enabled(context) || context.tail().mode.in_rename_object() {
        return Ok(());
    }
    let Some(schema) = schema else {
        return Ok(());
    };
    let table = match expr.op {
        ExprOp::Token(TK_TRIGGER) => trigger_table,
        ExprOp::Column => {
            let cursor = u32::try_from(expr.table_or_register).ok().map(CursorId);
            cursor.and_then(|cursor| {
                sources
                    .0
                    .iter()
                    .find(|source| source.cursor == Some(cursor))
                    .and_then(|source| source.table)
            })
        }
        _ => {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "expected a resolved column",
            ))
        }
    };
    let Some(table) = table else {
        return Ok(());
    };
    let db = context
        .connection()
        .databases
        .iter()
        .position(|db| db.schema == schema)
        .and_then(|index| u8::try_from(index).ok())
        .and_then(DbId::new)
        .ok_or_else(missing_database)?;
    let table = context.catalog_table(db, table)?;
    let column = copy_name(column_name(table, expr.column_or_variable)?)?;
    let table = copy_name(&table.name)?;
    if read_column(context, &table, &column, db)? == AuthorizerDecision::Ignore {
        expr.op = ExprOp::Token(TK_NULL);
    }
    Ok(())
}

fn column_name(table: &Table, column: i16) -> DbResult<&[u8]> {
    let index = u16::try_from(column)
        .ok()
        .or(table.integer_primary_key_column);
    match index {
        Some(index) => table
            .columns
            .get(usize::from(index))
            .map(|column| column.name.as_ref())
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "authorization column out of range")),
        None => Ok(b"ROWID"),
    }
}

fn copy_name(name: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(name.len())?;
    copy.extend_from_slice(name);
    Ok(copy)
}

fn missing_database() -> DbError {
    DbError::new(ResultCode::SCHEMA, "authorization database is not attached")
}

fn column_denial(
    context: &CompileContext<'_, '_, '_>,
    database: Option<&[u8]>,
    table: &[u8],
    column: &[u8],
) -> DbResult<DbError> {
    let maximum = u32::try_from(context.connection().limits[LENGTH_LIMIT])
        .map_err(|_| DbError::new(ResultCode::INTERNAL, "negative length limit"))?;
    let memory = context
        .connection_memory()
        .cloned()
        .unwrap_or_else(|| DbMemory::default().memory());
    let message = sqlite3_vmprintf_for_connection(
        &memory,
        maximum,
        b"access to %s%s%s.%s is prohibited",
        &[
            PrintfArg::Text(database),
            PrintfArg::Text(database.map(|_| b".".as_slice())),
            PrintfArg::Text(Some(table)),
            PrintfArg::Text(Some(column)),
        ],
        &mut PrintfContext::default(),
    );
    match message {
        Ok(message) => Ok(DbError::from_bytes(ResultCode::AUTH, copy_name(&message)?)),
        Err(error) if error.code == ResultCode::TOOBIG => {
            Ok(DbError::new(ResultCode::AUTH, "authorization denied"))
        }
        Err(error) => Err(error),
    }
}

pub(crate) fn auth_context_push(tail: &mut ParseTail<'_>, name: Option<Arc<[u8]>>) -> AuthContext {
    AuthContext(mem::replace(&mut tail.auth_context, name))
}

pub(crate) fn auth_context_pop(tail: &mut ParseTail<'_>, saved: AuthContext) {
    tail.auth_context = saved.0;
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        CollationHost, Column, ColumnType, ConnectionId, ConnectionView, Db, DiagnosticHost,
        Encoding, ExprOrigin, FunctionResolution, Index, IndexId, IndexSample, OpenState, Parse,
        ParseMode, Schema, SchemaInitInfo, SchemaRoot, SqlHost, SrcItem, StatementId, TableKind,
        Trigger, TriggerId, VirtualTableId, With, SQLITE_N_LIMIT,
    };
    use core::vdbemem::Mem;
    use std::num::NonZeroU32;
    use syntax::tokenize::ParseOptions;

    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;

    const SELECT: i32 = 21;
    const SCHEMA: SchemaId = SchemaId(1);
    const TABLE: TableId = TableId(8);

    #[derive(Debug, PartialEq, Eq)]
    struct Call(i32, [Option<Vec<u8>>; 4]);

    struct Host {
        databases: Vec<Db>,
        limits: [i32; SQLITE_N_LIMIT],
        init: SchemaInitInfo,
        schema: Schema,
        table: Table,
        reply: Option<DbResult<AuthorizerDecision>>,
        calls: Vec<Call>,
    }

    impl Host {
        fn new() -> Self {
            let db = |name: &[u8], schema| Db {
                schema_name: name.into(),
                btree: None,
                safety_level: 0,
                explicit_synchronous: false,
                schema,
            };
            Self {
                databases: vec![db(b"main", SCHEMA), db(b"temp", SchemaId(2))],
                limits: core::sqlitelimit::HARD_LIMITS,
                init: SchemaInitInfo::default(),
                schema: Schema::default(),
                table: Table {
                    name: b"original"[..].into(),
                    columns: vec![Column {
                        name: b"id"[..].into(),
                        declared_type: None,
                        standard_type: ColumnType::Custom,
                        collation: None,
                        affinity: Default::default(),
                        not_null: Default::default(),
                        size_estimate: 0,
                        name_hash: 0,
                        default_index: None,
                        flags: Default::default(),
                    }],
                    indexes: Vec::new(),
                    affinities: Vec::new(),
                    checks_or_view_column_names: Default::default(),
                    root: SchemaRoot::Unassigned,
                    flags: Default::default(),
                    integer_primary_key_column: Some(0),
                    non_virtual_columns: 1,
                    row_estimate: 0,
                    row_size_estimate: 0,
                    key_conflict: Default::default(),
                    kind: TableKind::Ordinary {
                        add_column_offset: 0,
                        foreign_keys: Vec::new(),
                        defaults: Default::default(),
                    },
                    triggers: Vec::new(),
                    schema: SCHEMA,
                    column_hashes: [0; 16],
                },
                reply: Some(Ok(AuthorizerDecision::Allow)),
                calls: Vec::new(),
            }
        }
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &self.databases,
                encoding: Encoding::Utf8,
                flags: Default::default(),
                db_flags: Default::default(),
                disabled_optimizations: 0,
                limits: &self.limits,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            Ok(CatalogSchema {
                id: self.databases[db.index()].schema,
                schema: &self.schema,
                shared_cache: false,
            })
        }

        fn table(&self, id: TableId) -> DbResult<&Table> {
            assert_eq!(id, TABLE);
            Ok(&self.table)
        }

        fn has_authorizer(&self) -> bool {
            self.reply.is_some()
        }

        fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            let args = [
                request.detail1,
                request.detail2,
                request.database,
                request.context,
            ];
            self.calls.push(Call(
                request.action,
                args.map(|arg| arg.map(<[u8]>::to_vec)),
            ));
            self.reply
                .clone()
                .expect("unregistered authorizer dispatched")
        }

        fn index(&self, _: IndexId) -> DbResult<&Index> {
            unreachable!()
        }
        fn trigger(&self, _: TriggerId) -> DbResult<&Trigger> {
            unreachable!()
        }
        fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
            unreachable!()
        }
        fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()> {
            unreachable!()
        }
        fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>> {
            unreachable!()
        }
        fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_> {
            unreachable!()
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            unreachable!()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            unreachable!()
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId> {
            unreachable!()
        }
        fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
            unreachable!()
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unreachable!()
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unreachable!()
        }
        fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
            unreachable!()
        }
        fn set_connection_flags(
            &mut self,
            _: core::sqliteint::ConnectionFlags,
            _: core::sqliteint::ConnectionFlags,
        ) -> DbResult<()> {
            unreachable!()
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            unreachable!()
        }
    }

    fn prepare(host: &mut Host, test: impl FnOnce(&mut CompileContext<'_, '_, '_>)) {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 100);
        let mut context =
            CompileContext::new(&mut state, ParseOptions::default(), Default::default(), 0);
        test(&mut context);
    }

    fn check_parse_error(
        context: &mut CompileContext<'_, '_, '_>,
        code: ResultCode,
        message: &[u8],
    ) {
        context
            .with_parse(|parse| {
                assert_eq!(parse.errors, 1);
                let error = parse.error.as_ref().unwrap();
                assert_eq!(error.code, code);
                assert_eq!(error.message_bytes(), message);
                assert!(parse.tail.with.is_none());
                Ok(())
            })
            .unwrap();
    }

    #[test]
    fn registration_replaces_and_clears_the_hook_with_advisory_expiration() {
        let mut hooks = ConnectionHooks::default();
        let mut expiry = Vec::new();
        let check = |hooks: &ConnectionHooks| {
            hooks
                .authorize(
                    &mut Parse::default(),
                    AuthorizerRequest {
                        action: SELECT,
                        detail1: None,
                        detail2: None,
                        database: None,
                        context: None,
                    },
                )
                .unwrap()
        };
        let ignore: Authorizer = Arc::new(|_| Ok(AuthorizerDecision::Ignore));
        set_authorizer(&mut hooks, Some(ignore), |deferred| expiry.push(deferred));
        assert_eq!(check(&hooks), AuthorizerDecision::Ignore);
        let deny: Authorizer = Arc::new(|_| Ok(AuthorizerDecision::Deny));
        set_authorizer(&mut hooks, Some(deny), |deferred| expiry.push(deferred));
        assert_eq!(check(&hooks), AuthorizerDecision::Deny);
        set_authorizer(&mut hooks, None, |deferred| expiry.push(deferred));
        assert_eq!(check(&hooks), AuthorizerDecision::Allow);
        assert_eq!(expiry, [true; 3]);
    }

    #[test]
    fn nested_authorization_contexts_restore_the_callback_arguments() {
        let mut host = Host::new();
        host.reply = Some(Ok(AuthorizerDecision::Ignore));
        prepare(&mut host, |context| {
            let outer = auth_context_push(context.tail(), Some(Arc::from(&b"view\xff"[..])));
            let inner = auth_context_push(context.tail(), Some(Arc::from(&b"trigger"[..])));
            assert_eq!(
                auth_check(context, SELECT, None, Some(b"arg"), Some(b"db")).unwrap(),
                AuthorizerDecision::Ignore,
            );
            auth_context_pop(context.tail(), inner);
            auth_check(context, SELECT, None, None, None).unwrap();
            auth_context_pop(context.tail(), outer);
            auth_check(context, SELECT, None, None, None).unwrap();
        });
        assert_eq!(
            host.calls,
            [
                Call(
                    SELECT,
                    [
                        None,
                        Some(b"arg".to_vec()),
                        Some(b"db".to_vec()),
                        Some(b"trigger".to_vec())
                    ]
                ),
                Call(SELECT, [None, None, None, Some(b"view\xff".to_vec())]),
                Call(SELECT, [None, None, None, None]),
            ]
        );
    }

    #[test]
    fn general_checks_bypass_missing_authorizers_schema_load_and_special_parses() {
        let mut host = Host::new();
        host.reply = None;
        prepare(&mut host, |context| {
            assert_eq!(
                auth_check(context, SELECT, None, None, None).unwrap(),
                AuthorizerDecision::Allow
            );
        });
        host.reply = Some(Ok(AuthorizerDecision::Deny));
        for state in [SchemaLoadState::Loading, SchemaLoadState::StrictAlterReload] {
            host.init.busy = state;
            prepare(&mut host, |context| {
                assert_eq!(
                    auth_check(context, SELECT, None, None, None).unwrap(),
                    AuthorizerDecision::Allow
                );
                assert_eq!(
                    auth_read_col(context, b"t", b"c", DbId::MAIN).unwrap(),
                    AuthorizerDecision::Allow
                );
            });
        }
        host.init.busy = SchemaLoadState::Idle;
        prepare(&mut host, |context| {
            for mode in [ParseMode::DeclareVtab, ParseMode::Rename, ParseMode::Unmap] {
                context.tail().mode = mode;
                assert_eq!(
                    auth_check(context, SELECT, None, None, None).unwrap(),
                    AuthorizerDecision::Allow
                );
            }
        });
        assert!(host.calls.is_empty());
    }

    #[test]
    fn denial_and_malformed_callback_results_latch_distinct_errors() {
        let mut host = Host::new();
        host.reply = Some(Ok(AuthorizerDecision::Deny));
        prepare(&mut host, |context| {
            context.tail().with = Some(With::default());
            assert_eq!(
                auth_check(context, SELECT, None, None, None).unwrap(),
                AuthorizerDecision::Deny
            );
            check_parse_error(context, ResultCode::AUTH, b"not authorized");
        });
        host.reply = Some(AuthorizerDecision::try_from(9));
        prepare(&mut host, |context| {
            assert_eq!(
                auth_check(context, SELECT, None, None, None).unwrap(),
                AuthorizerDecision::Deny
            );
            check_parse_error(context, ResultCode::ERROR, b"authorizer malfunction");
        });
        prepare(&mut host, |context| {
            assert_eq!(
                auth_read_col(context, b"t", b"c", DbId::MAIN).unwrap(),
                AuthorizerDecision::Deny
            );
            check_parse_error(context, ResultCode::ERROR, b"authorizer malfunction");
        });
        host.reply = Some(Err(DbError::new(ResultCode::IOERR_NOMEM, "host error")));
        prepare(&mut host, |context| {
            let error = auth_check(context, SELECT, None, None, None).unwrap_err();
            assert_eq!(error.code, ResultCode::IOERR_NOMEM);
            check_parse_error(context, ResultCode::IOERR_NOMEM, b"host error");
        });
    }

    #[test]
    fn read_denial_qualifies_temp_and_main_with_an_attachment_and_keeps_raw_names() {
        let mut host = Host::new();
        host.reply = Some(Ok(AuthorizerDecision::Deny));
        for (db, message) in [
            (DbId::MAIN, &b"access to t\xff.c is prohibited"[..]),
            (DbId::TEMP, &b"access to temp.t\xff.c is prohibited"[..]),
        ] {
            prepare(&mut host, |context| {
                assert_eq!(
                    auth_read_col(context, b"t\xff", b"c", db).unwrap(),
                    AuthorizerDecision::Deny
                );
                check_parse_error(context, ResultCode::AUTH, message);
            });
        }
        host.databases.push(Db {
            schema_name: b"alias"[..].into(),
            schema: SCHEMA,
            btree: None,
            safety_level: 0,
            explicit_synchronous: false,
        });
        prepare(&mut host, |context| {
            assert_eq!(
                auth_read_col(context, b"t\xff", b"c", DbId::MAIN).unwrap(),
                AuthorizerDecision::Deny
            );
            check_parse_error(
                context,
                ResultCode::AUTH,
                b"access to main.t\xff.c is prohibited",
            );
        });
    }

    #[test]
    fn read_denial_preserves_auth_when_the_detail_exceeds_the_connection_limit() {
        let mut host = Host::new();
        host.table.name = vec![b't'; 100].into_boxed_slice();
        host.reply = Some(Ok(AuthorizerDecision::Deny));
        host.limits[LENGTH_LIMIT] = 50;
        prepare(&mut host, |context| {
            let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(7));
            let sources = SrcList(vec![SrcItem {
                table: Some(TABLE),
                cursor: Some(CursorId(0)),
                ..SrcItem::default()
            }]);
            auth_read(context, &mut expr, Some(SCHEMA), &sources, None).unwrap();
            check_parse_error(context, ResultCode::AUTH, b"authorization denied");
        });
        assert_eq!(host.calls[0].1[0].as_deref(), Some(host.table.name.as_ref()));
    }

    #[test]
    fn resolved_reads_use_rowid_names_and_only_ignore_rewrites_the_opcode() {
        let mut host = Host::new();
        host.reply = Some(Ok(AuthorizerDecision::Ignore));
        host.databases.push(Db {
            schema_name: b"attached"[..].into(),
            schema: SCHEMA,
            btree: None,
            safety_level: 0,
            explicit_synchronous: false,
        });
        let sources = SrcList(vec![SrcItem {
            cursor: Some(CursorId(6)),
            table: Some(TABLE),
            alias: Some(b"alias"[..].into()),
            ..SrcItem::default()
        }]);
        let origin = ExprOrigin::Offset(9);
        let mut expr = Expr::new(ExprOp::Column, origin);
        expr.column_or_variable = -1;
        expr.table_or_register = 6;

        prepare(&mut host, |context| {
            auth_read(context, &mut expr, None, &sources, None).unwrap();
            assert_eq!(expr.op, ExprOp::Column);
            auth_read(context, &mut expr, Some(SCHEMA), &SrcList::default(), None).unwrap();
            assert_eq!(expr.op, ExprOp::Column);
            auth_read(context, &mut expr, Some(SCHEMA), &sources, None).unwrap();
            assert_eq!(expr.op, ExprOp::Token(TK_NULL));
            assert_eq!(expr.origin, origin);
        });

        host.table.integer_primary_key_column = None;
        expr.op = ExprOp::Token(TK_TRIGGER);
        prepare(&mut host, |context| {
            auth_read(
                context,
                &mut expr,
                Some(SCHEMA),
                &SrcList::default(),
                Some(TABLE),
            )
            .unwrap();
            assert_eq!(expr.op, ExprOp::Token(TK_NULL));
        });
        assert_eq!(
            host.calls,
            [b"id".as_slice(), b"ROWID".as_slice()].map(|column| {
                Call(
                    SQLITE_READ,
                    [
                        Some(b"original".to_vec()),
                        Some(column.to_vec()),
                        Some(b"main".to_vec()),
                        None,
                    ],
                )
            }),
        );

        host.reply = Some(AuthorizerDecision::try_from(-1));
        expr.op = ExprOp::Column;
        expr.column_or_variable = 0;
        prepare(&mut host, |context| {
            auth_read(context, &mut expr, Some(SCHEMA), &sources, None).unwrap();
            assert_eq!(expr.op, ExprOp::Column);
            check_parse_error(context, ResultCode::ERROR, b"authorizer malfunction");
        });

        host.reply = Some(Ok(AuthorizerDecision::Deny));
        prepare(&mut host, |context| {
            auth_read(context, &mut expr, Some(SCHEMA), &sources, None).unwrap();
            assert_eq!(expr.op, ExprOp::Column);
            check_parse_error(
                context,
                ResultCode::AUTH,
                b"access to main.original.id is prohibited",
            );
        });
    }
}
