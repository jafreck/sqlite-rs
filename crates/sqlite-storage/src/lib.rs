//! Database format, B-tree, pager, WAL and backup
//!
//! Connections use B-tree handles rather than acquiring storage page pins
//! or driving pager write and commit ordering directly.
//! ```compile_fail,E0603
//! use storage::pager::DbPage;
//! ```
//! ```compile_fail,E0603
//! use storage::pcache::PCache;
//! ```
//! ```compile_fail,E0603
//! use storage::pager::journal::JournalPager;
//! ```
//! Cursor clients use `BtCursor` methods rather than supplying a page loader.
//! ```compile_fail,E0603
//! use storage::btree::cursor::seek_index;
//! ```
//! ```compile_fail,E0603
//! use storage::btree::page::sqlite3_btree_cursor_restore;
//! ```

#![forbid(unsafe_code)]

pub mod bitvec;
pub mod btmutex;
pub mod btree;
pub mod btreeint;
pub mod memjournal;
pub mod pager;
pub mod pcache;
pub mod pcache1;
pub mod wal;
pub mod backup;
pub mod memdb;
