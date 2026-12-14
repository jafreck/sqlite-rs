//! Connection, statement and extension orchestration

#![forbid(unsafe_code)]
#![deny(dead_code)]

pub mod callback;

// Use the migration facade, not Cargo's reserved `src/main.rs` entry point.
#[path = "main/mod.rs"]
pub mod main;
pub mod legacy;
pub mod prepare;
pub mod table;
pub mod vacuum;
pub mod vtab;
pub mod attach;
pub mod loadext;
pub mod vdbeblob;

pub use main::part_01::{
    virtual_tables, ConnectionRuntime, PragmaFileControl, RuntimeOpenOutcome, RuntimeOpening,
    RuntimePrepared, RuntimeSessionScope,
};
