//! SQLite C ABI and foreign callback marshalling

#![deny(dead_code)]

mod backup;
mod connection;
mod exec;
mod functions;
mod hooks;
mod library;
mod statement;

pub mod sqlite3;
pub mod sqlite3ext;
