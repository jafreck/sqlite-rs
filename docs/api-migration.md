# API and migration notes

## Embedding interfaces

For C consumers, use the matching SQLite 3.55.0 `generated/sqlite3.h` and link `sqlite3_capi`. Use the reference tree's `src/sqlite3ext.h` for loadable extension code. The Rust-side counterparts are [`sqlite3`](../crates/sqlite-capi/src/sqlite3.rs) (types, constants and declarations) and [`sqlite3ext`](../crates/sqlite-capi/src/sqlite3ext.rs) (the `sqlite3_api_routines` table). Use these versioned headers rather than substituting a system header from a different SQLite version.

| Area | Representative entry points |
| --- | --- |
| Version and connection | `sqlite3_libversion`, `sqlite3_sourceid`, `sqlite3_open`, `sqlite3_open_v2`, `sqlite3_exec`, `sqlite3_errmsg`, `sqlite3_extended_errcode`, `sqlite3_interrupt`, `sqlite3_close`, `sqlite3_close_v2` |
| Prepared statements | `sqlite3_prepare_v2`, `sqlite3_prepare_v3`, `sqlite3_bind_*`, `sqlite3_step`, `sqlite3_column_*`, `sqlite3_reset`, `sqlite3_finalize` |
| Registration and hooks | `sqlite3_create_function_v2`, `sqlite3_create_module_v2`, `sqlite3_set_authorizer`, `sqlite3_trace_v2`, `sqlite3_preupdate_hook`, `sqlite3_vfs_register` |
| Storage handles and images | `sqlite3_backup_init`, `sqlite3_backup_step`, `sqlite3_backup_finish`, `sqlite3_blob_*`, `sqlite3_serialize`, `sqlite3_deserialize` |
| Extension callbacks | `sqlite3_load_extension`, FTS3/4 `fts3_tokenizer`, the `fts5_api` callback table, `sqlite3_rtree_geometry_callback`, `sqlite3_rtree_query_callback` |
| Change capture and apply | `sqlite3session_create`, `sqlite3changeset_start`, `sqlite3changeset_apply`, `sqlite3changegroup_new`, `sqlite3rebaser_create` |

Check `SQLITE_ROW` and `SQLITE_DONE` separately from errors when stepping. Column text and BLOB pointers are borrowed: copy bytes if they must survive a conversion that invalidates them, another step, reset or finalization. Free a caller-owned [`sqlite3_serialize`](../crates/sqlite-capi/src/image.rs) result with `sqlite3_free`; do not free a borrowed `SQLITE_SERIALIZE_NOCOPY` view. With `SQLITE_DESERIALIZE_FREEONCLOSE`, `sqlite3_deserialize` takes ownership of a buffer allocated by SQLite, even if deserialization fails. Close BLOB handles, finish backups and finalize statements before `sqlite3_close`; `sqlite3_close_v2` can defer destruction while dependent handles remain.

To enable the C loader without also enabling the SQL `load_extension()` function, use `sqlite3_db_config` with `SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION`. `sqlite3_enable_load_extension` controls both paths. The [version ABI probe](../crates/sqlite-capi/tests/version_abi.c) exercises that distinction.

Rust callers within the workspace can use [`engine::ConnectionRuntime`](../crates/sqlite-engine/src/lib.rs) without FFI. `open` and `open_v2` return a `RuntimeOpenOutcome` with a result code and an optional connection; a failed open may still return a handle to close. On success, `prepare_v2` and `prepare_v3` return a `RuntimePrepared` with an optional `StatementId` and a byte offset for the unconsumed SQL. Use `with_statement` for scoped access to bindings and columns, and `step`, `reset` and `finalize` on the runtime. `step` returns `DbResult<StepOutcome>` with distinct `Row` and `Done` outcomes. These are native workspace interfaces, not C ABI types; C clients continue to use opaque `sqlite3*` and `sqlite3_stmt*` handles.

## Configuration and asset mapping

| Legacy input or asset | Rust target |
| --- | --- |
| C configure defines and compile-option queries | The single `safe-rust-unix-default` feature set is reported through [`core::ctime`](../crates/core/src/ctime.rs), `sqlite3_compileoption_get`, `sqlite3_compileoption_used` and `PRAGMA compile_options`. These strings do not imply use of a C compiler or pthread mutex backend in the native engine. |
| Runtime connection and storage settings | Use the SQLite APIs and PRAGMAs. The [PRAGMA descriptors](../crates/sqlite-compiler/src/pragma/descriptors.rs) include `foreign_keys`, `busy_timeout`, `journal_mode`, `synchronous` and `wal_autocheckpoint`. |
| Generated parser, keyword and opcode tables | Checked-in Rust parser tables in [`syntax::parse`](../crates/sqlite-syntax/src/parse), [`keywordhash.rs`](../crates/sqlite-syntax/src/keywordhash.rs) and [`opcodes.rs`](../crates/sqlite-vm/src/opcodes.rs). Regular Cargo builds do not run the C generator. The optional [grammar provenance check](../crates/sqlite-syntax/tests/grammar-provenance.md) uses the pinned source grammar as a reference. |
| Database pages, rollback journal, WAL and WAL-index | [`sqlite-storage`](../crates/sqlite-storage) keeps the SQLite encodings, including big-endian database/WAL fields and native-endian WAL-index fields. The default Unix VFS uses SQLite's `-journal`, `-wal` and `-shm` names. Format compatibility is distinct from the concurrent locking protocol. |
| Native temporary-file directories | The [Unix VFS](../crates/sqlite-vfs/src/os_unix/part_02.rs) considers a configured temp directory, then `SQLITE_TMPDIR`, then `TMPDIR`, then `/var/tmp`, `/usr/tmp`, `/tmp` and `.`. This search does not set the rollback lock directory. |

Internally, Rust uses typed result codes and distinct step outcomes instead of overloading a C integer, and scoped borrows or owned values instead of sharing untyped pointers. The C boundary still uses SQLite's numeric results (including the low-byte primary code for extended errors), callback layouts and pointer/allocator conventions. The adapter has separate `va_list` layouts for Unix x86-64, Linux AArch64 and Darwin ARM64; the profile name does not assert ABI support for arbitrary Unix targets.

## Native VFS waiver

`vfs-safe-std-locking-and-shm` applies to `crates/sqlite-vfs`. The approved native backend uses safe `std::fs` file locking plus in-process and file-backed coordination, and file-backed WAL shared-memory regions instead of a raw OS `mmap`. Raw POSIX `fcntl` byte-range, `statfs` and proxy-conch syscalls are not required. The waiver retains SQLite's logical `NONE`, `SHARED`, `RESERVED`, `PENDING` and `EXCLUSIVE` lock states, eight WAL SHM lock slots, and `xRead` (zero-fill plus `SQLITE_IOERR_SHORT_READ`), `xWrite`, `xSync` and `xTruncate` behavior.

The native backend normally stores inode-keyed `PENDING` and `RESERVED` lock sidecars in `/tmp`. If publishing a default gate there returns `PermissionDenied` (including `EPERM`), it falls back to the database's parent directory, alongside the journal, WAL and SHM files. No environment override is required. An explicit `SQLITE_VFS_LOCK_DIR` selects an existing absolute directory instead and disables that fallback. These coordination files persist across opens to keep their lock inodes stable; do not remove them while clients may be using the database. Cross-directory rendezvous through hard-link aliases is waived when `/tmp` is unwritable. Do not infer simultaneous-process lock interoperability with a stock POSIX SQLite VFS from identical file encodings or lock-state names.

## ABI checks

For the focused C ABI probes, supply a matching upstream source tree with both headers and a host C compiler (`CC`, or `cc` by default):

```sh
sh crates/sqlite-capi/tests/run_abi.sh /path/to/sqlite-source
```

The [runner](../crates/sqlite-capi/tests/run_abi.sh) builds `capi` offline and links C consumers against the Rust static library. Its probes cover version queries, loadable extensions, SQL execution, binding lifetimes, virtual-table callbacks, deserialization and VFS sync. An optional second argument is an upstream `libsqlite3.a`; the runner uses it for **separate** reference probe executables, not as a dependency of the Rust engine. The probes run their own assertions; the runner does not diff their output or run the upstream Tcl `testfixture` suite. Passing them alone is not evidence of full upstream parity.
