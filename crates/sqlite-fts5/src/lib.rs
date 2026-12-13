//! FTS5 query, tokenization and segment engine.
//!
//! The spine defines shared state and dispatch. Index, expression and storage
//! implementations stay in FTS5; SQL and incremental BLOB I/O use core's
//! connection-scoped `SqlHost`.

#![forbid(unsafe_code)]
#![deny(dead_code)]

pub mod aux;
pub mod buffer;
pub mod config;
pub mod expr;
pub mod hash;
pub mod index;
pub mod parse;
mod spine;
pub mod storage;
pub mod table;
pub mod tokenize;
pub mod types;
pub mod unicode;
pub mod varint;
pub mod vocab;

pub use aux::sqlite3_fts5_aux_init;
pub use buffer::*;
pub use config::{fts5_config_parse_rank, fts5_dequote, ConfigValueStatus};
pub use hash::Fts5Hash;
pub use spine::{
    Fts5Auxiliary, Fts5Column, Fts5Config, Fts5Content, Fts5CursorState, Fts5Detail, Fts5Plan,
    Fts5Posting, Fts5Settings, Fts5StorageHooks, Fts5Table, Fts5Token, Fts5TokenCallback,
    Fts5TokenizeInput, Fts5TokenizeMode, Fts5Tokenizer, Fts5TokenizerFactory, Fts5TransactionOp,
};
pub use types::*;
pub use unicode::{
    fts5_unicode_ascii, fts5_unicode_cat_parse, fts5_unicode_category, fts5_unicode_fold,
    fts5_unicode_is_diacritic,
};
pub use varint::{fts5_get_varint, fts5_get_varint32, fts5_get_varint_len, fts5_put_varint};
