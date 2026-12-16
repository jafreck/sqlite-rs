# API and migration notes

## Embedding interfaces

For C consumers, use the matching SQLite 3.55.0 `generated/sqlite3.h` and link `sqlite3_capi`. Use the reference tree's `src/sqlite3ext.h` for loadable extension code. The Rust-side counterparts are [`sqlite3`](../crates/sqlite-capi/src/sqlite3.rs) (types, constants and declarations) and [`sqlite3ext`](../crates/sqlite-capi/src/sqlite3ext.rs) (the `sqlite3_api_routines` table). Use these versioned headers rather than substituting a system header from a different SQLite version.

| Area | Representative entry points |
| --- | --- |
| Connection and execution | `sqlite3_open`, `sqlite3_open_v2`, `sqlite3_exec`, `sqlite3_errmsg`, `sqlite3_extended_errcode`, `sqlite3_interrupt`, `sqlite3_close`, `sqlite3_close_v2` |
| Prepared statements | `sqlite3_prepare_v2`, `sqlite3_prepare_v3`, `sqlite3_bind_*`, `sqlite3_step`, `sqlite3_column_*`, `sqlite3_reset`, `sqlite3_finalize` |
| Registration and hooks | `sqlite3_create_function_v2`, `sqlite3_create_module_v2`, `sqlite3_set_authorizer`, `sqlite3_trace_v2`, `sqlite3_preupdate_hook`, `sqlite3_vfs_register` |
| Storage handles and images | `sqlite3_backup_init`, `sqlite3_backup_step`, `sqlite3_backup_finish`, `sqlite3_blob_*`, `sqlite3_serialize`, `sqlite3_deserialize` |
| Extensions and replication | `sqlite3_load_extension`, `sqlite3session_create`, `sqlite3changeset_start`, `sqlite3changeset_apply`, `sqlite3changegroup_new`, `sqlite3rebaser_create` |

Check `SQLITE_ROW` and `SQLITE_DONE` separately from errors when stepping. Column text and BLOB pointers are borrowed: copy bytes if they must survive a conversion that invalidates them, another step, reset or finalization. Pair SQLite-owned allocations with their documented free routine, e.g. `sqlite3_free` for a caller-owned `sqlite3_serialize` buffer. Close BLOB handles, finish backups and finalize statements before `sqlite3_close`; the `sqlite3_close_v2` path can defer destruction while dependent handles remain. Loadable extension entry points are called through the ABI adapter and are subject to the connection's extension-loading policy.

Rust callers within the workspace can use [`engine::ConnectionRuntime`](../crates/sqlite-engine/src/lib.rs) without FFI. `open` and `open_v2` return a `RuntimeOpenOutcome` with a result code and an optional connection; a failed open may still return a handle to close. `prepare_v2` and `prepare_v3` return a `RuntimePrepared` with an optional `StatementId` and a byte offset for the unconsumed SQL. Use `with_statement` for scoped statement access and `step`, `reset` and `finalize` on the runtime. These are native workspace interfaces, not C ABI types; C clients continue to use opaque `sqlite3*` and `sqlite3_stmt*` handles.

## Configuration and asset mapping

| Legacy input or asset | Rust target |
| --- | --- |
| C configure defines and compile-option queries | The single `safe-rust-unix-default` feature set is reported through [`core::ctime`](../crates/core/src/ctime.rs), `sqlite3_compileoption_get`, `sqlite3_compileoption_used` and `PRAGMA compile_options`. These strings do not imply use of a C compiler or pthread mutex backend in the native engine. |
| Runtime connection and storage settings | Use the SQLite APIs and PRAGMAs. The [PRAGMA descriptors](../crates/sqlite-compiler/src/pragma/descriptors.rs) include `foreign_keys`, `busy_timeout`, `journal_mode`, `synchronous` and `wal_autocheckpoint`. |
| Generated parser, keyword and opcode tables | Checked-in Rust parser tables in [`syntax::parse`](../crates/sqlite-syntax/src/parse), [`keywordhash.rs`](../crates/sqlite-syntax/src/keywordhash.rs) and [`opcodes.rs`](../crates/sqlite-vm/src/opcodes.rs). Regular Cargo builds do not run the C generator. The optional [grammar provenance check](../crates/sqlite-syntax/tests/grammar-provenance.md) uses the pinned source grammar as a reference. |
| Database pages, rollback journal, WAL and WAL-index | [`sqlite-storage`](../crates/sqlite-storage) keeps the SQLite encodings, including big-endian database/WAL fields and native-endian WAL-index fields. The default Unix VFS uses SQLite's `-journal`, `-wal` and `-shm` names. Format compatibility is distinct from the concurrent locking protocol. |
| Native temporary-file directories | The [Unix VFS](../crates/sqlite-vfs/src/os_unix/part_02.rs) considers a configured temp directory, then `SQLITE_TMPDIR`, then `TMPDIR`, then built-in candidates. This search does not set the rollback lock directory. |

Internally, Rust uses typed result codes and distinct step outcomes instead of overloading a C integer, and scoped borrows or owned values instead of sharing untyped pointers. The C boundary still uses SQLite's numeric results (including the low-byte primary code for extended errors), callback layouts and pointer/allocator conventions.

## Native VFS waiver

`vfs-safe-std-locking-and-shm` applies to `crates/sqlite-vfs`. The approved native backend uses safe `std::fs` file locking plus in-process and file-backed coordination, and file-backed WAL shared-memory regions instead of a raw OS `mmap`. Raw POSIX `fcntl` byte-range, `statfs` and proxy-conch syscalls are not required. The waiver retains SQLite's logical `NONE`, `SHARED`, `RESERVED`, `PENDING` and `EXCLUSIVE` lock states, eight WAL SHM lock slots, and `xRead` (zero-fill plus `SQLITE_IOERR_SHORT_READ`), `xWrite`, `xSync` and `xTruncate` behavior.

The native backend normally stores inode-keyed `PENDING` and `RESERVED` lock sidecars in `/tmp`. If creating a default gate there fails with a permission error, it falls back to the database's parent directory, alongside the journal, WAL and SHM files. No environment override is required. An explicit `SQLITE_VFS_LOCK_DIR` selects an existing absolute directory instead and disables that fallback. Cross-directory rendezvous through hard-link aliases is waived when `/tmp` is unwritable. Do not infer simultaneous-process lock interoperability with a stock POSIX SQLite VFS from identical file encodings or lock-state names.

## ABI checks

For the focused C ABI probes, supply a matching upstream source tree with both headers and a host C compiler (`CC`, or `cc` by default):

```sh
sh crates/sqlite-capi/tests/run_abi.sh /path/to/sqlite-source
```

The [runner](../crates/sqlite-capi/tests/run_abi.sh) builds `capi` offline, links C consumers against the Rust static library and exercises a loadable extension. An optional second argument is an upstream `libsqlite3.a`; the runner uses it for **separate** reference probe executables, not as a dependency of the Rust engine. These probes are not the upstream Tcl `testfixture` suite.
