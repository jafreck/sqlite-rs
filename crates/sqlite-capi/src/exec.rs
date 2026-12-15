use crate::connection::Handle;
use crate::library::{
    alloc_string, c_bytes, import_temp_directory, misuse, publish_temp_directory, sqlite3_free,
    sqlite3_malloc64, terminated,
};
use crate::sqlite3::{sqlite3, sqlite3_callback};
use crate::statement::HandleStmt;
use core::sqliteint::{DbError, DbResult, ResultCode, StatementId, StepOutcome};
use engine::legacy::{sqlite3_exec_fallible, ExecHost, ExecValues};
use engine::main::part_01::sqlite3_set_errmsg;
use engine::table::{self, GetTableOutcome};
use std::ffi::{c_char, c_int, c_void};
use std::ptr;
use std::sync::Arc;

struct Exec<'a> {
    db: &'a Arc<Handle>,
    column: Vec<u8>,
    statement: Option<Box<HandleStmt>>,
}

impl Exec<'_> {
    fn copy_column(&mut self, bytes: &[u8]) -> DbResult<&[u8]> {
        self.column.clear();
        self.column.try_reserve_exact(bytes.len())?;
        self.column.extend_from_slice(bytes);
        Ok(&self.column)
    }
}

impl ExecHost for Exec<'_> {
    fn with_exec<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        // Keep serialized admission, but release the Rust data borrow between
        // calls so the row callback may execute SQL on the same connection.
        let _admission = self.db.admit();
        run(self)
    }

    fn check_exec_connection(&self) -> DbResult<()> {
        self.db.lock().runtime.check_exec_connection()
    }

    fn clear_exec_error(&mut self) {
        self.db.lock().runtime.clear_exec_error();
    }

    fn exec_api_exit(&mut self, error: Option<DbError>) -> DbResult<()> {
        self.db.lock().runtime.exec_api_exit(error)
    }

    fn set_exec_code(&mut self, code: ResultCode) {
        self.db.lock().runtime.set_exec_code(code);
    }

    fn prepare_exec(&mut self, sql: &[u8]) -> DbResult<(Option<StatementId>, usize)> {
        let mut state = self.db.lock();
        let previous = import_temp_directory();
        let prepared = state.runtime.prepare_exec(sql);
        if let Err(error) = publish_temp_directory(previous.as_deref()) {
            if let Ok((Some(id), _)) = prepared {
                let _ = state.runtime.finish_exec(id);
            }
            return Err(error);
        }
        let (id, tail) = prepared?;
        if let Some(id) = id {
            match HandleStmt::new(Arc::clone(self.db), id, &state.runtime) {
                Ok(handle) => self.statement = Some(Box::new(handle)),
                Err(error) => {
                    let _ = state.runtime.finish_exec(id);
                    return Err(error);
                }
            }
        }
        Ok((id, tail))
    }

    fn step_exec(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
        let handle = self.statement.as_ref().expect("prepared exec handle");
        debug_assert_eq!(statement, handle.id);
        handle.step()
    }

    fn finish_exec(&mut self, statement: StatementId) -> DbResult<()> {
        self.statement.take().expect("prepared exec handle")
            .with_trace(|runtime| runtime.finish_exec(statement))
    }

    fn exec_column_count(&self, statement: StatementId) -> usize {
        self.db.lock().runtime.exec_column_count(statement)
    }

    fn exec_column_name(&mut self, statement: StatementId, column: usize) -> DbResult<&[u8]> {
        let mut state = self.db.lock();
        self.copy_column(state.runtime.exec_column_name(statement, column)?)
    }

    fn exec_column_text(
        &mut self,
        statement: StatementId,
        column: usize,
    ) -> DbResult<Option<&[u8]>> {
        let mut state = self.db.lock();
        state
            .runtime
            .exec_column_text(statement, column)?
            .map(|bytes| self.copy_column(bytes))
            .transpose()
    }

    fn empty_result_callbacks(&self) -> bool {
        self.db.lock().runtime.empty_result_callbacks()
    }
}

fn c_columns<'a>(
    columns: impl ExactSizeIterator<Item = Option<&'a [u8]>>,
) -> DbResult<(Vec<Vec<u8>>, Vec<*mut c_char>)> {
    let mut buffers = Vec::new();
    let mut pointers = Vec::new();
    buffers.try_reserve_exact(columns.len())?;
    pointers.try_reserve_exact(columns.len())?;
    for column in columns {
        if let Some(bytes) = column {
            let mut buffer = terminated(bytes)?;
            pointers.push(buffer.as_mut_ptr().cast());
            buffers.push(buffer);
        } else {
            pointers.push(ptr::null_mut());
        }
    }
    Ok((buffers, pointers))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_exec(
    db: *mut sqlite3,
    sql: *const c_char,
    callback: sqlite3_callback,
    arg: *mut c_void,
    error: *mut *mut c_char,
) -> c_int {
    if !error.is_null() {
        unsafe { error.write(ptr::null_mut()) };
    }
    if db.is_null() {
        return misuse("exec requires a connection");
    }
    let db = unsafe { Handle::retain(db) };
    let _admission = db.admit();
    let mut exec = Exec {
        db: &db,
        column: Vec::new(),
        statement: None,
    };
    let sql = unsafe { c_bytes(sql) };
    let result = if let Some(callback) = callback {
        sqlite3_exec_fallible(
            &mut exec,
            sql,
            Some(&mut |_, names, values: Option<&ExecValues>| {
                let (_names, mut names) =
                    c_columns(names.iter().map(|name| Some(name.as_slice())))?;
                let (_values, mut values) = values
                    .map(|row| c_columns(row.iter().map(Option::as_deref)))
                    .transpose()?
                    .unwrap_or_default();
                let values = if values.is_empty() {
                    ptr::null_mut()
                } else {
                    values.as_mut_ptr()
                };
                Ok(unsafe { callback(arg, names.len() as c_int, values, names.as_mut_ptr()) } != 0)
            }),
        )
    } else {
        sqlite3_exec_fallible(&mut exec, sql, None)
    };
    let Err(failure) = result else {
        return ResultCode::OK.0;
    };
    if !error.is_null() && failure.code != ResultCode::MISUSE {
        let message = alloc_string(failure.message_bytes());
        if message.is_null() {
            sqlite3_set_errmsg(db.lock().runtime.connection_mut(), ResultCode::NOMEM, None);
            return ResultCode::NOMEM.0;
        }
        unsafe { error.write(message) };
    }
    failure.code.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_get_table(
    db: *mut sqlite3,
    sql: *const c_char,
    result: *mut *mut *mut c_char,
    rows: *mut c_int,
    columns: *mut c_int,
    error: *mut *mut c_char,
) -> c_int {
    if result.is_null() {
        return misuse("get_table requires a result pointer");
    }
    unsafe {
        result.write(ptr::null_mut());
        if !rows.is_null() {
            rows.write(0);
        }
        if !columns.is_null() {
            columns.write(0);
        }
        if !error.is_null() {
            error.write(ptr::null_mut());
        }
    }
    if db.is_null() {
        return misuse("get_table requires a connection");
    }
    let db = unsafe { Handle::retain(db) };
    let _admission = db.admit();
    let mut exec = Exec { db: &db, column: Vec::new(), statement: None };
    let table = match table::sqlite3_get_table(&mut exec, unsafe { c_bytes(sql) }) {
        Ok(GetTableOutcome::Table(table)) => table,
        outcome => {
            let (rc, diagnostic) = match outcome {
                Ok(GetTableOutcome::Aborted { diagnostic }) => (ResultCode::OK, diagnostic),
                Err(error) => (error.code, error),
                Ok(GetTableOutcome::Table(_)) => unreachable!(),
            };
            if !error.is_null() {
                let message = alloc_string(diagnostic.message_bytes());
                if message.is_null() {
                    sqlite3_set_errmsg(db.lock().runtime.connection_mut(), ResultCode::NOMEM, None);
                    return ResultCode::NOMEM.0;
                }
                unsafe { error.write(message) };
            }
            return rc.0;
        }
    };
    let sizes = || {
        let rows = c_int::try_from(table.rows).ok()?;
        let columns = c_int::try_from(table.columns).ok()?;
        let pointers = table.cells.len().checked_add(1)?
            .checked_mul(size_of::<*mut c_char>())?;
        let total = table.cells.iter().flatten().try_fold(pointers, |size, cell| {
            size.checked_add(cell.len())?.checked_add(1)
        })?;
        Some((rows, columns, pointers, total))
    };
    let output = sizes().and_then(|(rows, columns, pointers, total)| {
        let result = sqlite3_malloc64(total as u64).cast::<*mut c_char>();
        (!result.is_null()).then_some((result, rows, columns, pointers))
    });
    let Some((output, row_count, column_count, pointers)) = output else {
        sqlite3_set_errmsg(db.lock().runtime.connection_mut(), ResultCode::NOMEM, None);
        return ResultCode::NOMEM.0;
    };
    unsafe {
        let mut next = output.cast::<c_char>().add(pointers);
        for (index, cell) in table.cells.iter().enumerate() {
            let text = if let Some(bytes) = cell {
                let text = next;
                ptr::copy_nonoverlapping(bytes.as_ptr().cast(), text, bytes.len());
                next = text.add(bytes.len());
                next.write(0);
                next = next.add(1);
                text
            } else {
                ptr::null_mut()
            };
            output.add(index).write(text);
        }
        output.add(table.cells.len()).write(ptr::null_mut());
        result.write(output);
        if !rows.is_null() {
            rows.write(row_count);
        }
        if !columns.is_null() {
            columns.write(column_count);
        }
    }
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_free_table(result: *mut *mut c_char) {
    unsafe { sqlite3_free(result.cast()) };
}
