//! SQL resolution, planning and bytecode lowering.

#![forbid(unsafe_code)]

mod actions;
pub(crate) mod dispatch;
mod host;
pub(crate) mod spine;

pub use dispatch::{
    compile_first, parse_vtab_declaration, prepare_first, CompileActions, CompileOptions,
    CompileOutput, CompileStatement, ReprepareMode,
};
pub use host::{
    CatalogSchema, CompileHost, SchemaObject, VtabConstraint, VtabConstraintUse, VtabDistinct,
    VtabOrderTerm, VtabPlan, VtabPlanRequest,
};
pub use spine::CompileContext;

pub mod alter;
pub mod analyze;
pub mod auth;
pub mod build;
pub mod delete;
#[cfg(test)]
mod dispatch_tests;
pub mod expr;
pub mod fkey;
pub mod insert;
pub mod pragma;
pub mod resolve;
pub mod select;
pub mod trigger;
pub mod update;
pub mod upsert;
pub mod walker;
pub(crate) mod where_plan;
pub(crate) mod wherecode;
pub(crate) mod whereexpr;
#[path = "whereint.rs"]
mod planner_state;

/// Types used by the compile host's planner callbacks.
///
/// The compiler's mutable lowering state is not part of this interface.
/// ```compile_fail
/// use compiler::whereint::{WhereInfo, WhereLoop};
/// ```
pub mod whereint {
    pub(crate) use crate::planner_state::*;
    pub use crate::planner_state::{ComparisonCollation, VtabPlanAttempt};
}

pub mod window;
