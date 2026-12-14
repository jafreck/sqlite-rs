#![forbid(unsafe_code)]

use core::sqliteint::{DbError, DbResult, ResultCode};

use super::legacy::{copy_bytes, out_of_memory, sqlite3_exec, ExecHost, ExecValues};

/// Flat, owned C-API result order: headers followed by row data, with NULLs
/// represented separately from empty strings. The C adapter owns the ABI
/// allocation header and NUL terminators.
#[derive(Debug)]
pub struct TabResult {
    pub cells: Vec<Option<Vec<u8>>>,
    pub rows: u32,
    pub columns: u32,
}

fn sqlite3_get_table_cb(
    result: &mut TabResult,
    columns: &[Vec<u8>],
    values: Option<&ExecValues>,
) -> DbResult<()> {
    let columns_count = u32::try_from(columns.len()).map_err(|_| out_of_memory())?;
    let need = if result.rows == 0 && values.is_some() {
        columns.len().checked_mul(2).ok_or_else(out_of_memory)?
    } else {
        columns.len()
    };
    result
        .cells
        .len()
        .checked_add(need)
        .and_then(|sum| sum.checked_add(1))
        .and_then(|sum| u32::try_from(sum).ok())
        .ok_or_else(out_of_memory)?;
    if result.cells.capacity() - result.cells.len() < need {
        let capacity = result
            .cells
            .capacity()
            .checked_mul(2)
            .and_then(|size| size.checked_add(need))
            .ok_or_else(out_of_memory)?;
        result
            .cells
            .try_reserve_exact(capacity - result.cells.len())?;
    }

    // SQLite keys this on the first *data row*, not the first callback.
    // Consecutive empty-result callbacks can contribute multiple headers.
    if result.rows == 0 {
        result.columns = columns_count;
        for column in columns {
            result.cells.push(Some(copy_bytes(column)?));
        }
    } else if result.columns != columns_count {
        return Err(DbError::new(
            ResultCode::ERROR,
            "sqlite3_get_table() called with two or more incompatible queries",
        ));
    }

    if let Some(values) = values {
        for value in values {
            result
                .cells
                .push(value.as_deref().map(copy_bytes).transpose()?);
        }
        result.rows = result.rows.checked_add(1).ok_or_else(out_of_memory)?;
    }
    Ok(())
}

#[derive(Debug)]
pub enum GetTableOutcome {
    Table(TabResult),
    /// An execution abort independent of the accumulator. The API returns
    /// SQLITE_OK and no table, but still delivers sqlite3_exec's diagnostic.
    Aborted {
        diagnostic: DbError,
    },
}

pub fn sqlite3_get_table(
    host: &mut impl ExecHost,
    sql: Option<&[u8]>,
) -> DbResult<GetTableOutcome> {
    host.check_exec_connection()?;
    let mut result = TabResult {
        cells: Vec::new(),
        rows: 0,
        columns: 0,
    };
    if result.cells.try_reserve_exact(19).is_err() {
        host.set_exec_code(ResultCode::NOMEM);
        return Err(out_of_memory());
    }
    let mut callback_error = None;
    let executed = sqlite3_exec(
        host,
        sql,
        Some(&mut |_, columns, values| {
            callback_error = sqlite3_get_table_cb(&mut result, columns, values).err();
            callback_error.is_some()
        }),
    );
    match (executed, callback_error) {
        (Ok(()), _) => Ok(GetTableOutcome::Table(result)),
        (Err(error), callback_error) if error.code.primary() == ResultCode::ABORT => {
            host.set_exec_code(
                callback_error
                    .as_ref()
                    .map_or(ResultCode::OK, |error| error.code),
            );
            callback_error.map_or(Ok(GetTableOutcome::Aborted { diagnostic: error }), Err)
        }
        (Err(error), _) => Err(error),
    }
}

pub fn sqlite3_free_table(result: Option<TabResult>) {
    drop(result);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::legacy::tests::{ExecFixture, Script};

    #[test]
    fn keeps_empty_callback_headers_until_the_first_data_row() {
        let mut host = ExecFixture::new([
            Script::new(b"empty;", &[b"unused"], []),
            Script::new(b"rows;", &[b"a", b"b"], [vec![None, Some(b"")]]),
            Script::new(b"more;", &[b"c", b"d"], [vec![Some(b"value"), None]]),
        ]);
        host.empty_callbacks = true;
        let GetTableOutcome::Table(table) =
            sqlite3_get_table(&mut host, Some(b"empty;rows;more;")).unwrap()
        else {
            panic!("expected a result table");
        };
        assert_eq!((table.rows, table.columns), (2, 2));
        assert_eq!(
            table.cells,
            [
                Some(b"unused".to_vec()),
                Some(b"a".to_vec()),
                Some(b"b".to_vec()),
                None,
                Some(Vec::new()),
                Some(b"value".to_vec()),
                None,
            ]
        );
        sqlite3_free_table(Some(table));
        host.assert_finished();
    }

    #[test]
    fn incompatible_result_after_a_data_row_replaces_callback_abort() {
        let mut host = ExecFixture::new([
            Script::new(b"one;", &[b"a"], [vec![Some(b"1")]]),
            Script::new(b"two;", &[b"a", b"b"], [vec![Some(b"1"), Some(b"2")]]),
        ]);
        let error = sqlite3_get_table(&mut host, Some(b"one;two;")).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(host.code, ResultCode::ERROR);
        assert!(error.message_bytes().ends_with(b"incompatible queries"));
        host.assert_finished();
    }

    #[test]
    fn execution_abort_does_not_publish_a_partially_accumulated_table() {
        let mut query = Script::new(b"rows;", &[b"n"], [vec![Some(b"1")]]);
        let abort = DbError::from_bytes(ResultCode::ABORT, b"statement aborted: \xff".as_slice());
        query.rows.push_back(Err(abort.clone()));
        query.final_error = Some(abort);
        let mut host = ExecFixture::new([query]);
        let GetTableOutcome::Aborted { diagnostic } =
            sqlite3_get_table(&mut host, Some(b"rows;")).unwrap()
        else {
            panic!("execution abort published a partial result");
        };
        assert_eq!(diagnostic.message_bytes(), b"statement aborted: \xff");
        assert_eq!(host.code, ResultCode::OK);
        host.assert_finished();
    }
}
