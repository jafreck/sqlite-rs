use core::printf::{sqlite3_record_error_byte_offset, ErrorOffset};
use core::sqliteint::{DbError, ResultCode, Token};
use syntax::parse::part_01::ParseError;

use crate::CompileContext;

pub mod sources_txn;

/// The current `sqlite_schema` row's `type`, `name`, and `tbl_name` columns.
/// A NULL column is distinct from an empty name and can occur in a corrupt schema.
#[derive(Clone, Copy, Debug)]
pub struct SchemaLoadRow<'a> {
    pub object_type: Option<&'a [u8]>,
    pub name: Option<&'a [u8]>,
    pub table_name: Option<&'a [u8]>,
}
pub mod catalog;
pub mod indexes;
pub mod tables;

pub(super) fn token_error<T>(
    context: &mut CompileContext<'_, '_, '_>,
    token: Token<'_>,
    error: DbError,
) -> Result<T, ParseError> {
    if error.code == ResultCode::NOMEM {
        return Err(error.into());
    }
    let mut offset = ErrorOffset::Searching;
    if !context.is_nested() {
        sqlite3_record_error_byte_offset(&mut offset, context.tail().sql_tail, token);
    }
    let span = match offset {
        ErrorOffset::Located(start) => start.checked_add(token.bytes.len()).map(|end| start..end),
        _ => None,
    };
    context.with_diagnostics(|_, diagnostics| {
        diagnostics.record_error_byte_offset(span.as_ref().map(|range| range.start));
        Ok(())
    })?;
    Err(ParseError { error, span })
}
