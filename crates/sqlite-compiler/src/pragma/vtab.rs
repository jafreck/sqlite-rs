use std::num::NonZeroU32;

use core::printf::{
    sqlite3_mprintf, sqlite3_str_accum_finish, sqlite3_str_accum_init, sqlite3_str_append,
    sqlite3_str_appendf, FormattedString, PrintfArg, PrintfContext,
};
use core::sqliteint::{
    DbError, DbResult, Encoding, FunctionContext, ModuleId, PrepareFlags, ResultCode, SqlHost,
    StatementId, StepOutcome, Value,
};
use core::vdbemem::{Mem, ValueRef};

use crate::host::{VtabConstraintUse, VtabPlan, VtabPlanRequest};

const SQLITE_INDEX_CONSTRAINT_EQ: u8 = 2;
const EXPENSIVE_SCAN: i32 = i32::MAX;

/// The eponymous-table portion of a PRAGMA descriptor from the compiler's catalog.
#[derive(Clone, Copy)]
pub struct PragmaVtabSpec {
    pub name: &'static [u8],
    pub result_columns: &'static [&'static [u8]],
    pub result0: bool,
    pub result1: bool,
    pub has_schema: bool,
}

/// The read-only, eponymous-only module and its registration data.
#[derive(Clone, Copy)]
pub struct PragmaVtabModule(PragmaVtabSpec);

/// Register through the connection's normal virtual-table registry. `locate`
/// is the same case-insensitive lookup used to compile a PRAGMA statement.
pub fn pragma_vtab_register(
    name: &[u8],
    locate: impl FnOnce(&[u8]) -> Option<PragmaVtabSpec>,
    register: impl FnOnce(&[u8], PragmaVtabModule) -> DbResult<Option<ModuleId>>,
) -> DbResult<Option<ModuleId>> {
    let Some((prefix, suffix)) = name.split_at_checked(b"pragma_".len()) else {
        return Ok(None);
    };
    if !prefix.eq_ignore_ascii_case(b"pragma_") {
        return Ok(None);
    }
    match locate(suffix) {
        Some(spec) if spec.result0 || spec.result1 => register(name, PragmaVtabModule(spec)),
        _ => Ok(None),
    }
}

impl PragmaVtabModule {
    pub const VERSION: i32 = 0;

    pub fn connect(self, declare: impl FnOnce(&[u8]) -> DbResult<()>) -> DbResult<PragmaVtab> {
        let spec = self.0;
        let fallback = [spec.name];
        let columns = if spec.result_columns.is_empty() {
            &fallback
        } else {
            spec.result_columns
        };
        let mut sql = sqlite3_str_accum_init(None, 200, 0);
        let mut printf = PrintfContext::default();
        sqlite3_str_append(&mut sql, b"CREATE TABLE x(")?;
        for (index, name) in columns.iter().enumerate() {
            if index != 0 {
                sqlite3_str_append(&mut sql, b",")?;
            }
            sqlite3_str_appendf(
                &mut sql,
                b"\"%w\"",
                &[PrintfArg::Text(Some(name))],
                &mut printf,
            )?;
        }
        if spec.result1 {
            sqlite3_str_append(&mut sql, b",arg HIDDEN")?;
        }
        if spec.has_schema {
            sqlite3_str_append(&mut sql, b",schema HIDDEN")?;
        }
        sqlite3_str_append(&mut sql, b")")?;
        let sql = sqlite3_str_accum_finish(sql)?.ok_or_else(out_of_memory)?;
        declare(&sql)?;

        Ok(PragmaVtab {
            module: self,
            first_hidden: columns.len(),
            hidden_count: usize::from(spec.result1) + usize::from(spec.has_schema),
        })
    }
}

#[derive(Clone)]
pub struct PragmaVtab {
    module: PragmaVtabModule,
    first_hidden: usize,
    hidden_count: usize,
}

impl PragmaVtab {
    /// Consume the table instance; it owns no connection resources.
    pub fn disconnect(self) {}

    pub fn best_index(&self, request: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
        let mut seen = [None; 2];
        if self.hidden_count != 0 {
            for (index, constraint) in request.constraints.iter().enumerate() {
                if constraint.column < 0 || constraint.op != SQLITE_INDEX_CONSTRAINT_EQ {
                    continue;
                }
                let Some(slot) = (constraint.column as usize).checked_sub(self.first_hidden) else {
                    continue;
                };
                if !constraint.usable {
                    return Err(DbError::new(
                        ResultCode::CONSTRAINT,
                        "unusable PRAGMA virtual table argument",
                    ));
                }
                if slot >= self.hidden_count {
                    return Err(DbError::new(
                        ResultCode::RANGE,
                        "invalid PRAGMA constraint column",
                    ));
                }
                seen[slot] = Some(index);
            }
        }

        let mut usage = Vec::new();
        usage.try_reserve_exact(request.constraints.len())?;
        usage.resize(request.constraints.len(), VtabConstraintUse::default());
        let (estimated_cost, estimated_rows) = if self.hidden_count == 0 {
            (1.0, 25)
        } else if seen[0].is_none() {
            (f64::from(EXPENSIVE_SCAN), i64::from(EXPENSIVE_SCAN))
        } else {
            for (index, argument) in seen
                .into_iter()
                .zip([NonZeroU32::new(1), NonZeroU32::new(2)])
            {
                if let Some(index) = index {
                    usage[index].argument = argument;
                    usage[index].omit = true;
                }
            }
            (20.0, 20)
        };
        Ok(VtabPlan {
            usage,
            index_number: 0,
            index_string: None,
            order_consumed: false,
            estimated_cost,
            estimated_rows,
            unique: false,
            explain_index_hex: false,
        })
    }

    pub fn open(&self) -> PragmaVtabCursor {
        PragmaVtabCursor {
            table: self.clone(),
            statement: None,
            rowid: 0,
            args: [None, None],
        }
    }
}

/// A scan and its nested statement. All callbacks must use the SQL host for the
/// same connection; the cursor is closed by the host even on a failed scan.
pub struct PragmaVtabCursor {
    table: PragmaVtab,
    statement: Option<StatementId>,
    rowid: i64,
    args: [Option<FormattedString>; 2],
}

impl PragmaVtabCursor {
    fn clear(&mut self, host: &mut dyn SqlHost) -> DbResult<()> {
        let result = self
            .statement
            .take()
            .map_or(Ok(()), |stmt| host.finalize(stmt));
        self.rowid = 0;
        self.args = [None, None];
        result
    }

    pub fn close(mut self, host: &mut dyn SqlHost) {
        // xClose does not publish the previous scan's finalization status.
        let _ = self.clear(host);
    }

    /// PRAGMA scans do not use an index number or string. The limit is the
    /// connection's current SQLITE_LIMIT_SQL_LENGTH, not its result limit.
    pub fn filter(
        &mut self,
        host: &mut dyn SqlHost,
        sql_length_limit: u32,
        args: &mut [Mem<'_>],
    ) -> DbResult<()> {
        let _ = self.clear(host);
        if args.len() > self.table.hidden_count {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "too many PRAGMA virtual table arguments",
            ));
        }
        let spec = self.table.module.0;
        let numeric = match args.first() {
            Some(value) => matches!(
                value.value_ref()?,
                ValueRef::Integer(_) | ValueRef::IntReal(_) | ValueRef::Real(_)
            ),
            None => false,
        };
        let mut printf = PrintfContext::default();
        for (slot, value) in self.args[usize::from(!spec.result1)..].iter_mut().zip(args) {
            if let Some(bytes) = value.value_text(Encoding::Utf8)? {
                *slot = Some(
                    sqlite3_mprintf(b"%s", &[PrintfArg::Text(Some(bytes))], &mut printf)
                        .map_err(sql_accum_error)?,
                );
            }
        }

        let sql = self
            .scan_sql(sql_length_limit, numeric)
            .map_err(sql_accum_error)?;
        self.statement = Some(
            host.prepare(&sql, PrepareFlags::default())?
                .ok_or_else(|| {
                    DbError::new(
                        ResultCode::INTERNAL,
                        "PRAGMA virtual table prepared no statement",
                    )
                })?,
        );
        self.next(host)
    }

    fn scan_sql(&self, limit: u32, numeric: bool) -> DbResult<FormattedString> {
        let mut sql = sqlite3_str_accum_init(None, limit, 0);
        let mut printf = PrintfContext::default();
        sqlite3_str_append(&mut sql, b"PRAGMA ")?;
        if let Some(schema) = self.args[1].as_deref() {
            sqlite3_str_appendf(
                &mut sql,
                b"%Q.",
                &[PrintfArg::Text(Some(schema))],
                &mut printf,
            )?;
        }
        sqlite3_str_append(&mut sql, self.table.module.0.name)?;
        if let Some(arg) = self.args[0].as_deref() {
            let format = if numeric { b"=%s" } else { b"=%Q" };
            sqlite3_str_appendf(&mut sql, format, &[PrintfArg::Text(Some(arg))], &mut printf)?;
        }
        sqlite3_str_accum_finish(sql)?.ok_or_else(out_of_memory)
    }

    pub fn next(&mut self, host: &mut dyn SqlHost) -> DbResult<()> {
        let stmt = self.current_statement()?;
        self.rowid = self.rowid.wrapping_add(1);
        match host.step(stmt) {
            Ok(StepOutcome::Row) => Ok(()),
            Ok(StepOutcome::Done) => self.clear(host),
            // Prefer the statement's saved diagnostic, but host-side row
            // materialization can fail without recording an execution error.
            Err(error) => self.clear(host).and(Err(error)),
        }
    }

    pub fn eof(&self) -> bool {
        self.statement.is_none()
    }

    /// For an active nested row, the host reports a missing cell as RANGE.
    /// Visible columns beyond the nested result are SQL NULL.
    pub fn column(
        &self,
        host: &dyn SqlHost,
        column: usize,
        ctx: &mut dyn FunctionContext,
    ) -> DbResult<()> {
        let stmt = self.current_statement()?;
        if column < self.table.first_hidden {
            match host.column_value(stmt, column) {
                Ok(value) => ctx.set_result_value(value),
                // A VFS override can return fewer columns than the declaration.
                Err(error) if error.code == ResultCode::RANGE => ctx.set_result(Value::Null),
                Err(error) => return Err(error),
            }
        } else {
            let hidden = column - self.table.first_hidden;
            if hidden >= self.table.hidden_count {
                return Err(DbError::new(
                    ResultCode::RANGE,
                    "invalid PRAGMA virtual table column",
                ));
            }
            match self.args[hidden + usize::from(!self.table.module.0.result1)].as_deref() {
                Some(bytes) => ctx.set_result_transient(bytes, Some(Encoding::Utf8)),
                None => ctx.set_result(Value::Null),
            }
        }
        Ok(())
    }

    pub fn rowid(&self) -> i64 {
        self.rowid
    }

    fn current_statement(&self) -> DbResult<StatementId> {
        self.statement.ok_or_else(|| {
            DbError::new(
                ResultCode::MISUSE,
                "PRAGMA virtual table cursor has no current row",
            )
        })
    }
}

fn out_of_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn sql_accum_error(error: DbError) -> DbError {
    if error.code == ResultCode::TOOBIG {
        // SQLite reports NOMEM when the SQL accumulator cannot produce a string.
        out_of_memory()
    } else {
        error
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::{VtabConstraint, VtabDistinct};
    use core::sqliteint::{
        BlobId, BlobMode, FuncDestructor, FunctionValue, ResolvedCollation, VariableNumber,
    };
    use std::any::Any;

    const TABLE_INFO: PragmaVtabSpec = PragmaVtabSpec {
        name: b"table_info",
        result_columns: &[b"cid", b"name"],
        result0: false,
        result1: true,
        has_schema: true,
    };
    const SCHEMA_VERSION: PragmaVtabSpec = PragmaVtabSpec {
        name: b"schema_version",
        result_columns: &[],
        result0: true,
        result1: false,
        has_schema: true,
    };

    fn table(spec: PragmaVtabSpec) -> PragmaVtab {
        PragmaVtabModule(spec).connect(|_| Ok(())).unwrap()
    }

    #[test]
    fn registration_uses_the_catalog_and_declares_visible_and_hidden_columns() {
        let locate = |name: &[u8]| {
            if name.eq_ignore_ascii_case(TABLE_INFO.name) {
                Some(TABLE_INFO)
            } else if name == b"optimize" {
                Some(PragmaVtabSpec {
                    name: b"optimize",
                    result1: false,
                    ..TABLE_INFO
                })
            } else {
                None
            }
        };
        let id = pragma_vtab_register(b"PrAgMa_TABLE_INFO", locate, |name, module| {
            assert_eq!(name, b"PrAgMa_TABLE_INFO");
            module
                .connect(|sql| {
                    assert_eq!(
                        sql,
                        b"CREATE TABLE x(\"cid\",\"name\",arg HIDDEN,schema HIDDEN)"
                    );
                    Ok(())
                })?
                .disconnect();
            Ok(Some(ModuleId(1)))
        });
        assert_eq!(id.unwrap(), Some(ModuleId(1)));
        for name in [
            b"table_info".as_slice(),
            b"pragma_optimize",
            b"pragma_unknown",
        ] {
            assert_eq!(
                pragma_vtab_register(name, locate, |_, _| unreachable!()).unwrap(),
                None
            );
        }

        let error = DbError::new(ResultCode::AUTH, "declaration denied");
        let result = PragmaVtabModule(SCHEMA_VERSION).connect(|sql| {
            assert_eq!(sql, b"CREATE TABLE x(\"schema_version\",schema HIDDEN)");
            Err(error.clone())
        });
        assert_eq!(result.err(), Some(error));
    }

    fn constraint(column: i32, op: u8, usable: bool) -> VtabConstraint<'static> {
        VtabConstraint {
            column,
            op,
            usable,
            rhs: None,
            supports_in: false,
        }
    }

    fn request<'a>(constraints: &'a [VtabConstraint<'a>]) -> VtabPlanRequest<'a> {
        VtabPlanRequest {
            constraints,
            order_by: &[],
            columns_used: 0,
            distinct: VtabDistinct::Ordered,
        }
    }

    #[test]
    fn planning_requires_usable_equalities_and_assigns_slots_in_hidden_column_order() {
        let with_hidden = table(TABLE_INFO);
        let eq = SQLITE_INDEX_CONSTRAINT_EQ;
        let constraints = [
            constraint(3, eq, true),
            constraint(2, eq, true),
            constraint(0, eq, false),
            constraint(2, 4, false),
            constraint(2, eq, true),
        ];
        let plan = with_hidden.best_index(request(&constraints)).unwrap();
        assert_eq!((plan.estimated_cost, plan.estimated_rows), (20.0, 20));
        assert_eq!(
            plan.usage
                .iter()
                .map(|usage| usage.argument.map(NonZeroU32::get))
                .collect::<Vec<_>>(),
            [Some(2), None, None, None, Some(1)]
        );
        assert!(plan.usage[0].omit && plan.usage[4].omit);
        assert!(!plan.order_consumed);
        let plan = with_hidden.best_index(request(&constraints[..1])).unwrap();
        assert_eq!(
            (plan.estimated_cost, plan.estimated_rows),
            (2147483647.0, 2147483647)
        );
        assert_eq!(plan.usage[0], VtabConstraintUse::default());
        let result = with_hidden.best_index(request(&[
            constraint(2, eq, true),
            constraint(2, eq, false),
        ]));
        assert_eq!(result.err().unwrap().code, ResultCode::CONSTRAINT);

        let no_hidden = table(PragmaVtabSpec {
            has_schema: false,
            ..SCHEMA_VERSION
        });
        let plan = no_hidden
            .best_index(request(&[constraint(0, eq, false)]))
            .unwrap();
        assert_eq!((plan.estimated_cost, plan.estimated_rows), (1.0, 25));
        assert_eq!(plan.usage[0], VtabConstraintUse::default());
    }

    fn value(value: Value) -> Mem<'static> {
        Mem::from_value(value, Default::default())
    }

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    #[test]
    fn scan_quotes_text_and_schema_and_preserves_hidden_and_live_row_values() {
        let mut cursor = table(TABLE_INFO).open();
        let mut host = TestHost {
            remaining: 2,
            result: value(Value::Integer(-7)),
            ..TestHost::default()
        };
        host.result.set_subtype(Some(42));
        let mut args = [value(Value::Integer(i64::MIN)), value(text(b"odd'schema"))];
        cursor.filter(&mut host, 1000, &mut args).unwrap();
        assert_eq!(
            host.sql,
            b"PRAGMA 'odd''schema'.table_info=-9223372036854775808"
        );
        assert_eq!(cursor.rowid(), 1);

        let mut result = TestResult {
            value: Value::Null,
            subtype: None,
        };
        cursor.column(&host, 0, &mut result).unwrap();
        assert_eq!(
            (&result.value, result.subtype),
            (&Value::Integer(-7), Some(42))
        );
        cursor.column(&host, 2, &mut result).unwrap();
        assert_eq!(result.value, text(b"-9223372036854775808"));
        cursor.column(&host, 3, &mut result).unwrap();
        assert_eq!(result.value, text(b"odd'schema"));

        cursor.next(&mut host).unwrap();
        assert_eq!(cursor.rowid(), 2);
        host.remaining = 1;
        let mut args = [value(text(b"a'\xff\0tail")), value(Value::Null)];
        cursor.filter(&mut host, 1000, &mut args).unwrap();
        assert_eq!(host.finalized, 1);
        assert_eq!(host.sql, b"PRAGMA table_info='a''\xff'");
        assert_eq!(cursor.rowid(), 1);
        cursor.column(&host, 2, &mut result).unwrap();
        assert_eq!(result.value, text(b"a'\xff"));
        cursor.column(&host, 3, &mut result).unwrap();
        assert_eq!(result.value, Value::Null);
        cursor.next(&mut host).unwrap();
        assert!(cursor.eof());
        assert_eq!(cursor.rowid(), 0);
        cursor.close(&mut host);
        assert_eq!(host.finalized, 2);
    }

    #[test]
    fn schema_only_scan_maps_its_first_argument_to_the_schema_column() {
        let mut cursor = table(SCHEMA_VERSION).open();
        let mut host = TestHost {
            remaining: 1,
            ..TestHost::default()
        };
        let mut args = [value(Value::Integer(3))];
        cursor.filter(&mut host, 1000, &mut args).unwrap();
        assert_eq!(host.sql, b"PRAGMA '3'.schema_version");
        let mut result = TestResult {
            value: Value::Null,
            subtype: None,
        };
        cursor.column(&host, 1, &mut result).unwrap();
        assert_eq!(result.value, text(b"3"));
        cursor.close(&mut host);
        assert_eq!(host.finalized, 1);
    }

    #[test]
    fn visible_columns_past_a_one_column_vfs_override_are_null() {
        let mut cursor = table(PragmaVtabSpec {
            result_columns: &[b"cid", b"name", b"type", b"notnull", b"dflt_value", b"pk"],
            ..TABLE_INFO
        })
        .open();
        let mut host = TestHost {
            remaining: 1,
            result: value(text(b"vendor payload")),
            ..TestHost::default()
        };
        cursor
            .filter(&mut host, 1000, &mut [value(text(b"t"))])
            .unwrap();
        assert_eq!(host.sql, b"PRAGMA table_info='t'");
        let mut result = TestResult {
            value: Value::Null,
            subtype: None,
        };
        cursor.column(&host, 0, &mut result).unwrap();
        assert_eq!(result.value, text(b"vendor payload"));
        cursor.column(&host, 5, &mut result).unwrap();
        assert_eq!(result.value, Value::Null);
        cursor.column(&host, 6, &mut result).unwrap();
        assert_eq!(result.value, text(b"t"));

        let failure = DbError::new(ResultCode::IOERR, "nested cell unavailable");
        host.column_error = Some(failure.clone());
        assert_eq!(cursor.column(&host, 0, &mut result), Err(failure));
        cursor.close(&mut host);
    }

    #[test]
    fn scan_enforces_the_sql_length_limit_and_propagates_nested_errors() {
        let mut cursor = table(SCHEMA_VERSION).open();
        let mut host = TestHost::default();
        let sql_len = b"PRAGMA schema_version".len() as u32;
        let error = cursor.filter(&mut host, sql_len, &mut []).unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(host.sql.is_empty());
        assert!(cursor.eof());

        let denied = DbError::new(ResultCode::AUTH, "PRAGMA denied");
        host.prepare_error = Some(denied.clone());
        assert_eq!(cursor.filter(&mut host, sql_len + 1, &mut []), Err(denied));
        assert!(cursor.eof());
        assert_eq!(host.finalized, 0);

        let extended = DbError::new(ResultCode(266), "read failed");
        host.step_error = Some(DbError::new(extended.code.primary(), "step error"));
        host.finalize_error = Some(extended.clone());
        assert_eq!(
            cursor.filter(&mut host, sql_len + 1, &mut []),
            Err(extended)
        );
        assert!(cursor.eof());
        assert_eq!(cursor.rowid(), 0);
        assert_eq!(host.finalized, 1);
    }

    #[test]
    fn scan_preserves_host_step_error_when_finalization_succeeds() {
        let mut cursor = table(SCHEMA_VERSION).open();
        let mut host = TestHost {
            remaining: 1,
            ..TestHost::default()
        };
        cursor.filter(&mut host, 1000, &mut []).unwrap();

        let error = DbError::new(ResultCode::NOMEM, "could not copy PRAGMA row");
        host.step_error = Some(error.clone());
        assert_eq!(cursor.next(&mut host), Err(error));
        assert!(cursor.eof());
        assert_eq!(cursor.rowid(), 0);
        cursor.close(&mut host);
        assert_eq!(host.finalized, 1);
    }

    #[derive(Default)]
    struct TestHost {
        sql: Vec<u8>,
        active: bool,
        finalized: usize,
        remaining: usize,
        result: Mem<'static>,
        prepare_error: Option<DbError>,
        step_error: Option<DbError>,
        finalize_error: Option<DbError>,
        column_error: Option<DbError>,
    }

    impl SqlHost for TestHost {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            assert!(!self.active);
            assert_eq!(flags, PrepareFlags::default());
            self.sql = sql.to_vec();
            if let Some(error) = self.prepare_error.take() {
                return Err(error);
            }
            self.active = true;
            Ok(Some(StatementId(1)))
        }
        fn step(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
            assert!(self.active);
            assert_eq!(statement, StatementId(1));
            if let Some(error) = self.step_error.take() {
                return Err(error);
            }
            if self.remaining == 0 {
                return Ok(StepOutcome::Done);
            }
            self.remaining -= 1;
            Ok(StepOutcome::Row)
        }
        fn column_value(
            &self,
            statement: StatementId,
            column: usize,
        ) -> DbResult<FunctionValue<'_>> {
            assert!(self.active);
            assert_eq!(statement, StatementId(1));
            if column != 0 {
                return Err(DbError::new(ResultCode::RANGE, "column index out of range"));
            }
            if let Some(error) = &self.column_error {
                return Err(error.clone());
            }
            Ok(self.result.callback_value())
        }
        fn finalize(&mut self, statement: StatementId) -> DbResult<()> {
            assert!(self.active);
            assert_eq!(statement, StatementId(1));
            self.active = false;
            self.finalized += 1;
            self.finalize_error.take().map_or(Ok(()), Err)
        }
        fn bind(&mut self, _: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
            unreachable!()
        }
        fn column(&self, _: StatementId, _: usize) -> DbResult<&Value> {
            unreachable!()
        }
        fn column_blob(&mut self, _: StatementId, _: usize) -> DbResult<Option<&[u8]>> {
            unreachable!()
        }
        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn changes(&self) -> i64 {
            unreachable!()
        }
        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }
        fn set_last_insert_rowid(&mut self, _: i64) {
            unreachable!()
        }
        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            _: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            unreachable!()
        }
        fn blob_reopen(&mut self, _: BlobId, _: i64) -> DbResult<()> {
            unreachable!()
        }
        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            unreachable!()
        }
        fn blob_read(&mut self, _: BlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            unreachable!()
        }
    }

    struct TestResult {
        value: Value,
        subtype: Option<u8>,
    }

    impl FunctionContext for TestResult {
        fn set_result(&mut self, value: Value) {
            self.value = value;
            self.subtype = None;
        }
        fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>) {
            assert_eq!(encoding, Some(Encoding::Utf8));
            self.set_result(text(bytes));
        }
        fn set_result_subtype(&mut self, subtype: u8) {
            self.subtype = Some(subtype);
        }
        fn set_result_pointer(
            &mut self,
            _: Box<dyn Any + Send + Sync>,
            _: &[u8],
            _: Option<FuncDestructor>,
        ) {
            unreachable!()
        }
        fn argument_subtype(&self, _: usize) -> Option<u8> {
            unreachable!()
        }
        fn set_error(&mut self, error: DbError) {
            panic!("{error}");
        }
        fn set_error_nomem(&mut self) {
            unreachable!()
        }
        fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
            unreachable!()
        }
        fn collation(&self) -> Option<ResolvedCollation<'_>> {
            unreachable!()
        }
    }
}
