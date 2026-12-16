#![forbid(unsafe_code)]

use core::global::is_space;
use core::sqliteint::{DbError, DbResult, ResultCode, StatementId, StepOutcome};

/// Statement operations on an admitted connection. A statement ID remains
/// live across the callback, but no borrow of the VM does.
pub trait ExecHost {
    fn with_exec<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T;
    fn check_exec_connection(&self) -> DbResult<()>;
    fn clear_exec_error(&mut self);
    fn exec_api_exit(&mut self, error: Option<DbError>) -> DbResult<()>;
    fn set_exec_code(&mut self, code: ResultCode);
    fn prepare_exec(&mut self, sql: &[u8]) -> DbResult<(Option<StatementId>, usize)>;
    fn step_exec(&mut self, statement: StatementId) -> DbResult<StepOutcome>;
    fn finish_exec(&mut self, statement: StatementId) -> DbResult<()>;
    fn exec_column_count(&self, statement: StatementId) -> usize;
    fn exec_column_name(&mut self, statement: StatementId, column: usize) -> DbResult<&[u8]>;
    fn exec_column_text(
        &mut self,
        statement: StatementId,
        column: usize,
    ) -> DbResult<Option<&[u8]>>;
    fn empty_result_callbacks(&self) -> bool;
}

pub type ExecValues = [Option<Vec<u8>>];
pub type ExecCallback<'a, H> = dyn FnMut(&mut H, &[Vec<u8>], Option<&ExecValues>) -> bool + 'a;
pub type FallibleExecCallback<'a, H> =
    dyn FnMut(&mut H, &[Vec<u8>], Option<&ExecValues>) -> DbResult<bool> + 'a;

pub enum ExecError {
    InvalidConnection(DbError),
    Execution(DbError),
}

pub(crate) fn c_string(bytes: &[u8]) -> &[u8] {
    bytes.split(|byte| *byte == 0).next().unwrap_or(bytes)
}

pub(crate) fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut result = Vec::new();
    result.try_reserve_exact(bytes.len())?;
    result.extend_from_slice(bytes);
    Ok(result)
}

pub(crate) fn out_of_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

pub(crate) fn join_sql(parts: &[&[u8]]) -> DbResult<Vec<u8>> {
    let length = parts
        .iter()
        .try_fold(0usize, |n, part| n.checked_add(part.len()))
        .ok_or_else(out_of_memory)?;
    let mut sql = Vec::new();
    sql.try_reserve_exact(length)?;
    for part in parts {
        sql.extend_from_slice(part);
    }
    Ok(sql)
}

pub(crate) fn quote_sql(text: &[u8], quote: u8) -> DbResult<Vec<u8>> {
    let len = text
        .len()
        .checked_add(text.iter().filter(|&&byte| byte == quote).count())
        .and_then(|n| n.checked_add(2))
        .ok_or_else(out_of_memory)?;
    let mut quoted = Vec::new();
    quoted.try_reserve_exact(len)?;
    quoted.push(quote);
    for &byte in text {
        if byte == quote {
            quoted.push(byte);
        }
        quoted.push(byte);
    }
    quoted.push(quote);
    Ok(quoted)
}

/// Execute all statements. `None` values on a row are SQL NULL; `None`
/// instead of the row is SQLite's optional empty-result callback.
pub fn sqlite3_exec<H: ExecHost>(
    host: &mut H,
    sql: Option<&[u8]>,
    callback: Option<&mut ExecCallback<'_, H>>,
) -> DbResult<()> {
    let result = match callback {
        Some(callback) => sqlite3_exec_fallible(
            host,
            || sql,
            Some(&mut |host, names, values| Ok(callback(host, names, values))),
        ),
        None => sqlite3_exec_fallible(host, || sql, None),
    };
    result.map_err(|error| match error {
        ExecError::InvalidConnection(error) | ExecError::Execution(error) => error,
    })
}

/// Validate the connection before reading SQL, and distinguish rejection
/// from errors that reach the execution epilogue.
pub fn sqlite3_exec_fallible<'sql, H: ExecHost>(
    host: &mut H,
    sql: impl FnOnce() -> Option<&'sql [u8]>,
    mut callback: Option<&mut FallibleExecCallback<'_, H>>,
) -> Result<(), ExecError> {
    host.with_exec(|host| {
        host.check_exec_connection()
            .map_err(ExecError::InvalidConnection)?;
        host.clear_exec_error();
        let result = execute(host, c_string(sql().unwrap_or_default()), &mut callback);
        host.exec_api_exit(result.err())
            .map_err(ExecError::Execution)
    })
}

fn execute<H: ExecHost>(
    host: &mut H,
    mut sql: &[u8],
    callback: &mut Option<&mut FallibleExecCallback<'_, H>>,
) -> DbResult<()> {
    while !sql.is_empty() {
        let (statement, tail) = host.prepare_exec(sql)?;
        let rest = sql.get(tail..).filter(|_| tail != 0).ok_or_else(|| {
            DbError::new(
                ResultCode::INTERNAL,
                "exec prepare did not advance its SQL tail",
            )
        });
        if let Some(statement) = statement {
            let result = rest
                .as_ref()
                .map_err(|error| (error.clone(), false))
                .and_then(|_| run_statement(host, statement, callback));
            let finalized = host.finish_exec(statement);
            // Finalize supplies the detailed result for a failed step, but
            // cannot replace an explicit callback abort or a conversion OOM.
            if let Err((error, from_step)) = result {
                return if from_step {
                    finalized.and(Err(error))
                } else {
                    Err(error)
                };
            }
            finalized?;
        }
        sql = rest?;
        if statement.is_some() {
            while sql.first().is_some_and(|&byte| is_space(byte)) {
                sql = &sql[1..];
            }
        }
    }
    Ok(())
}

fn run_statement<H: ExecHost>(
    host: &mut H,
    statement: StatementId,
    callback: &mut Option<&mut FallibleExecCallback<'_, H>>,
) -> Result<(), (DbError, bool)> {
    let mut names = None;
    let mut values = Vec::new();
    loop {
        let step = host.step_exec(statement).map_err(|error| (error, true))?;
        if let Some(callback) = callback.as_deref_mut() {
            if step == StepOutcome::Row || (names.is_none() && host.empty_result_callbacks()) {
                if names.is_none() {
                    names = Some(column_names(host, statement).map_err(|error| (error, false))?);
                }
                let columns = names.as_deref().unwrap_or_default();
                let row = if step == StepOutcome::Row {
                    values.clear();
                    values
                        .try_reserve_exact(columns.len())
                        .map_err(|_| (out_of_memory(), false))?;
                    for column in 0..columns.len() {
                        let text = host
                            .exec_column_text(statement, column)
                            .and_then(|value| {
                                value.map(|bytes| copy_bytes(c_string(bytes))).transpose()
                            })
                            .map_err(|error| (error, false))?;
                        values.push(text);
                    }
                    Some(values.as_slice())
                } else {
                    None
                };
                if callback(host, columns, row).map_err(|error| (error, false))? {
                    return Err((DbError::new(ResultCode::ABORT, "query aborted"), false));
                }
            }
        }
        if step == StepOutcome::Done {
            return Ok(());
        }
    }
}

fn column_names(host: &mut impl ExecHost, statement: StatementId) -> DbResult<Vec<Vec<u8>>> {
    let count = host.exec_column_count(statement);
    let mut names = Vec::new();
    names.try_reserve_exact(count)?;
    for column in 0..count {
        names.push(copy_bytes(c_string(
            host.exec_column_name(statement, column)?,
        ))?);
    }
    Ok(names)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::collections::{BTreeMap, VecDeque};

    type TestRow = Vec<Option<&'static [u8]>>;

    pub(crate) struct Script {
        pub(crate) sql: &'static [u8],
        pub(crate) columns: &'static [&'static [u8]],
        pub(crate) rows: VecDeque<DbResult<TestRow>>,
        pub(crate) final_error: Option<DbError>,
    }

    impl Script {
        pub(crate) fn new<const N: usize>(
            sql: &'static [u8],
            columns: &'static [&'static [u8]],
            rows: [TestRow; N],
        ) -> Self {
            Self {
                sql,
                columns,
                rows: rows.into_iter().map(Ok).collect(),
                final_error: None,
            }
        }
    }

    pub(crate) struct ExecFixture {
        pending: VecDeque<Script>,
        active: BTreeMap<StatementId, (Script, TestRow)>,
        next: u32,
        pub(crate) finalized: Vec<u32>,
        pub(crate) empty_callbacks: bool,
        pub(crate) code: ResultCode,
    }

    impl ExecFixture {
        pub(crate) fn new(scripts: impl IntoIterator<Item = Script>) -> Self {
            Self {
                pending: scripts.into_iter().collect(),
                active: BTreeMap::new(),
                next: 0,
                finalized: Vec::new(),
                empty_callbacks: false,
                code: ResultCode::OK,
            }
        }

        pub(crate) fn assert_finished(&self) {
            assert!(self.pending.is_empty());
            assert!(self.active.is_empty());
        }
    }

    impl ExecHost for ExecFixture {
        fn with_exec<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            run(self)
        }

        fn check_exec_connection(&self) -> DbResult<()> {
            Ok(())
        }

        fn clear_exec_error(&mut self) {
            self.code = ResultCode::OK;
        }

        fn exec_api_exit(&mut self, error: Option<DbError>) -> DbResult<()> {
            self.code = error.as_ref().map_or(ResultCode::OK, |error| error.code);
            error.map_or(Ok(()), Err)
        }

        fn set_exec_code(&mut self, code: ResultCode) {
            self.code = code;
        }

        fn prepare_exec(&mut self, sql: &[u8]) -> DbResult<(Option<StatementId>, usize)> {
            let script = self.pending.pop_front().expect("unexpected prepare");
            assert!(sql.starts_with(script.sql), "{sql:?} != {:?}", script.sql);
            let tail = script.sql.len();
            if script.sql.starts_with(b"--") {
                return Ok((None, tail));
            }
            let id = StatementId(self.next);
            self.next += 1;
            self.active.insert(id, (script, Vec::new()));
            Ok((Some(id), tail))
        }

        fn step_exec(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
            let (script, row) = self.active.get_mut(&statement).unwrap();
            if let Some(next) = script.rows.pop_front() {
                *row = next?;
                Ok(StepOutcome::Row)
            } else {
                Ok(StepOutcome::Done)
            }
        }

        fn finish_exec(&mut self, statement: StatementId) -> DbResult<()> {
            self.finalized.push(statement.0);
            self.active
                .remove(&statement)
                .unwrap()
                .0
                .final_error
                .map_or(Ok(()), Err)
        }

        fn exec_column_count(&self, statement: StatementId) -> usize {
            self.active[&statement].0.columns.len()
        }

        fn exec_column_name(&mut self, statement: StatementId, column: usize) -> DbResult<&[u8]> {
            Ok(self.active[&statement].0.columns[column])
        }

        fn exec_column_text(
            &mut self,
            statement: StatementId,
            column: usize,
        ) -> DbResult<Option<&[u8]>> {
            Ok(self.active[&statement].1[column])
        }

        fn empty_result_callbacks(&self) -> bool {
            self.empty_callbacks
        }
    }

    #[test]
    fn skips_empty_sql_and_reenters_without_borrowing_outer_row() {
        let mut host = ExecFixture::new([
            Script::new(b"SELECT 1;", &[b"n", b"v"], [vec![None, Some(b"x\0y")]]),
            Script::new(b"SELECT 9;", &[b"inner"], [vec![Some(b"9")]]),
            Script::new(b"-- trailing", &[], []),
        ]);
        let mut calls = 0;
        sqlite3_exec(
            &mut host,
            Some(b"SELECT 1; \t-- trailing\0ignored"),
            Some(&mut |host, names, values| {
                calls += 1;
                assert_eq!(names, [b"n".to_vec(), b"v".to_vec()]);
                sqlite3_exec(host, Some(b"SELECT 9;"), None).unwrap();
                assert_eq!(values.unwrap(), [None, Some(b"x".to_vec())]);
                false
            }),
        )
        .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(host.finalized, [1, 0]);
        host.assert_finished();
    }

    #[test]
    fn callback_abort_finalizes_but_does_not_expose_finalization_error() {
        let mut query = Script::new(b"SELECT;", &[b"n"], [vec![Some(b"1")]]);
        query.final_error = Some(DbError::new(ResultCode::BUSY, "finalize failure"));
        let mut host = ExecFixture::new([query]);
        let error = sqlite3_exec(
            &mut host,
            Some(b"SELECT; unreachable"),
            Some(&mut |_, _, _| true),
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::ABORT);
        assert_eq!(host.finalized, [0]);
        host.assert_finished();
    }

    #[test]
    fn failed_step_prefers_detailed_finalize_error() {
        let mut query = Script::new(b"SELECT;", &[b"n"], []);
        query
            .rows
            .push_back(Err(DbError::new(ResultCode::ERROR, "step status")));
        let detailed = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "trigger detail");
        query.final_error = Some(detailed.clone());
        let mut host = ExecFixture::new([query]);
        let error = sqlite3_exec(&mut host, Some(b"SELECT;"), None).unwrap_err();
        assert_eq!(error, detailed);
        host.assert_finished();
    }
}
