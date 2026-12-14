use std::rc::Rc;

use core::sqliteint::{
    Cte, DbError, DbResult, Expr, ExprArguments, ExprDetail, ExprId, ExprList, ExprListItem,
    ExprLiteral, ExprOp, FrameBound, IdList, IdListItem, OnOrUsing, Register, ResultCode, Select,
    SourceArguments, SourceBinding, SrcItem, SrcList, Subquery, Window, With,
};
use syntax::parse::TK_SELECT;

/// The resolved query and, once emitted, its RIGHT JOIN depth and first register.
pub(crate) type Materialization = (Rc<Expr>, Option<(u8, Register)>);

pub(super) fn result(expr: &Expr) -> DbResult<&[ExprListItem]> {
    match (&expr.op, &expr.arguments) {
        (ExprOp::Token(TK_SELECT), ExprArguments::Select(query)) => Ok(&query.result.0),
        _ => Err(DbError::new(
            ResultCode::INTERNAL,
            "missing SELECT expression body",
        )),
    }
}

pub(crate) fn width_error(expected: u32, actual: usize) -> DbError {
    DbError::new(
        ResultCode::ERROR,
        format!("{expected} columns assigned {actual} values"),
    )
}

pub(super) fn copy_expr(expr: &Expr) -> DbResult<Expr> {
    expr.snapshot()
}

// Keep one owned snapshot of the resolved occurrence without re-resolving its
// catalog, cursor, window, or CTE references.
pub(super) trait Snapshot: Sized {
    fn snapshot(&self) -> DbResult<Self>;
}

impl<T: Snapshot> Snapshot for Option<T> {
    fn snapshot(&self) -> DbResult<Self> {
        self.as_ref().map(Snapshot::snapshot).transpose()
    }
}

impl<T: Snapshot> Snapshot for Box<T> {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(Box::new((**self).snapshot()?))
    }
}

impl<T: Snapshot> Snapshot for Vec<T> {
    fn snapshot(&self) -> DbResult<Self> {
        let mut copy = Vec::new();
        copy.try_reserve_exact(self.len())?;
        for item in self {
            copy.push(item.snapshot()?);
        }
        Ok(copy)
    }
}

impl Snapshot for Box<[u8]> {
    fn snapshot(&self) -> DbResult<Self> {
        let mut copy = Vec::new();
        copy.try_reserve_exact(self.len())?;
        copy.extend_from_slice(self);
        Ok(copy.into_boxed_slice())
    }
}

impl Snapshot for ExprId {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(*self)
    }
}

macro_rules! snapshot_fields {
    ($ty:ident { $($owned:ident),*; $($scalar:ident),* $(; $reset:ident)? }) => {
        impl Snapshot for $ty {
            fn snapshot(&self) -> DbResult<Self> {
                let Self { $($owned,)* $($scalar,)* $($reset: _,)? } = self;
                Ok(Self {
                    $($owned: $owned.snapshot()?,)*
                    $($scalar: *$scalar,)*
                    $($reset: None,)?
                })
            }
        }
    };
}

snapshot_fields!(Expr {
    literal, left, right, arguments, detail;
    op, affinity, op2, flags, height, table_or_register, column_or_variable,
    aggregate_index, origin, aggregate;
    aggregate_column_source
});
snapshot_fields!(ExprListItem {
    expr, name;
    name_kind, sort_flags, done, reusable, sorter_ref, explicit_nulls_order, used,
    using_term, star_name, no_expand, reference
});
snapshot_fields!(IdListItem { name; });
snapshot_fields!(Select {
    result, source, predicate, group_by, having, order_by, prior, limit, with,
    window_exprs, window_defs;
    compound_op, row_estimate, flags, limit_register, offset_register, id
});
snapshot_fields!(SrcItem {
    name, alias, arguments, on_or_using, binding;
    table, join, not_indexed, correlated, materialized, via_coroutine, recursive,
    from_ddl, not_cte, was_on, synthesized_using, had_schema, from_exists, cursor,
    col_used, rowid_used, cte_use
});
snapshot_fields!(Subquery {
    select;
    materialize_entry, return_register, result_register
});
snapshot_fields!(With { ctes; outermost_view });
snapshot_fields!(Cte { name, columns, query, circular_error; usage, materialization });
snapshot_fields!(Window {
    name, base, partition, order_by, start, end, filter;
    frame, implicit_frame, exclude, function, owner, cursor, accumulator, result,
    app_cursor, app_register, partition_registers, buffer_columns, argument_column,
    one_register, start_rowid, end_rowid, defer_argument_evaluation
});

impl Snapshot for ExprList {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(Self(self.0.snapshot()?))
    }
}

impl Snapshot for IdList {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(Self(self.0.snapshot()?))
    }
}

impl Snapshot for SrcList {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(Self(self.0.snapshot()?))
    }
}

impl Snapshot for ExprLiteral {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::None => Self::None,
            Self::Token(token) => Self::Token(token.snapshot()?),
            Self::Integer(n) => Self::Integer(*n),
        })
    }
}

impl Snapshot for ExprArguments {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::None => Self::None,
            Self::List(list) => Self::List(list.snapshot()?),
            Self::Select(query) => Self::Select(query.snapshot()?),
        })
    }
}

impl Snapshot for ExprDetail {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::None => Self::None,
            Self::Table(table) => Self::Table(*table),
            Self::Window(window) => Self::Window(window.snapshot()?),
            Self::RegisterCount(n) => Self::RegisterCount(*n),
            Self::Subroutine { entry, ret } => Self::Subroutine {
                entry: *entry,
                ret: *ret,
            },
        })
    }
}

impl Snapshot for OnOrUsing {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::None => Self::None,
            Self::On(expr) => Self::On(expr.snapshot()?),
            Self::Using(list) => Self::Using(list.snapshot()?),
        })
    }
}

impl Snapshot for SourceArguments {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::None => Self::None,
            Self::IndexedBy { name, index } => Self::IndexedBy {
                name: name.snapshot()?,
                index: *index,
            },
            Self::TableFunction(args) => Self::TableFunction(args.snapshot()?),
            Self::ValuesRowCount(count) => Self::ValuesRowCount(*count),
        })
    }
}

impl Snapshot for SourceBinding {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::Unqualified => Self::Unqualified,
            Self::Database(name) => Self::Database(name.snapshot()?),
            Self::FixedSchema(id) => Self::FixedSchema(*id),
            Self::Subquery(query) => Self::Subquery(query.snapshot()?),
        })
    }
}

impl Snapshot for FrameBound {
    fn snapshot(&self) -> DbResult<Self> {
        Ok(match self {
            Self::Unbounded => Self::Unbounded,
            Self::Current => Self::Current,
            Self::Preceding(expr) => Self::Preceding(expr.snapshot()?),
            Self::Following(expr) => Self::Following(expr.snapshot()?),
        })
    }
}
