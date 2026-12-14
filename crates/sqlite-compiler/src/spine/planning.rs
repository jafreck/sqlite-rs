use core::sqliteint::{Column, DbResult, Index, IndexSample, KeyCollation, Table};

use super::select_row::Snapshot;
use crate::whereint::PlanningTable;

impl Snapshot for Column {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(Self {
            name: self.name.snapshot()?,
            declared_type: self.declared_type.snapshot()?,
            standard_type: self.standard_type,
            collation: self.collation.snapshot()?,
            affinity: self.affinity,
            not_null: self.not_null,
            size_estimate: self.size_estimate,
            name_hash: self.name_hash,
            default_index: self.default_index,
            flags: self.flags,
        })
    }
}

impl Snapshot for KeyCollation {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::IntrinsicBinary => Self::IntrinsicBinary,
            Self::Named(name) => Self::Named(name.snapshot()?),
        })
    }
}

impl Snapshot for Index {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(Self {
            name: self.name.snapshot()?,
            columns: copy_slice(&self.columns)?,
            row_estimates: copy_slice(&self.row_estimates)?,
            table: self.table,
            affinities: copy_slice(&self.affinities)?,
            schema: self.schema,
            sort_orders: copy_slice(&self.sort_orders)?,
            collations: self.collations.snapshot()?,
            predicate: self.predicate.snapshot()?,
            expressions: self.expressions.snapshot()?,
            root: self.root,
            row_size_estimate: self.row_size_estimate,
            key_columns: self.key_columns,
            on_error: self.on_error,
            kind: self.kind,
            unordered: self.unordered,
            unique_not_null: self.unique_not_null,
            resized: self.resized,
            covering: self.covering,
            no_skip_scan: self.no_skip_scan,
            has_stat1: self.has_stat1,
            no_query: self.no_query,
            ascending_key_bug: self.ascending_key_bug,
            has_virtual_column: self.has_virtual_column,
            has_expression: self.has_expression,
            not_indexed_columns: self.not_indexed_columns,
        })
    }
}

pub(super) fn table_snapshot(table: &Table) -> DbResult<PlanningTable> {
    Ok(PlanningTable {
        name: table.name.snapshot()?,
        columns: table.columns.snapshot()?,
        indexes: copy_slice(&table.indexes)?,
        root: table.root,
        schema: table.schema,
        flags: table.flags,
        integer_primary_key_column: table.integer_primary_key_column,
        non_virtual_columns: table.non_virtual_columns,
        row_estimate: table.row_estimate,
        row_size_estimate: table.row_size_estimate,
        is_view: table.is_view(),
        is_virtual: table.is_virtual(),
    })
}

pub(super) fn sample_snapshots(samples: &[IndexSample]) -> DbResult<Vec<IndexSample>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(samples.len())?;
    for sample in samples {
        copy.push(IndexSample {
            record: copy_slice(&sample.record)?,
            equal: copy_slice(&sample.equal)?,
            less_than: copy_slice(&sample.less_than)?,
            distinct_less_than: copy_slice(&sample.distinct_less_than)?,
        });
    }
    Ok(copy)
}

fn copy_slice<T: Copy>(values: &[T]) -> DbResult<Vec<T>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(values.len())?;
    copy.extend_from_slice(values);
    Ok(copy)
}
