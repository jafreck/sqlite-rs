# Architecture

The native engine composes the SQL front end, compiler, VM and storage. The C adapter sits above that composition: it turns foreign pointers and callbacks into typed Rust requests, not calls to C SQLite. Unsafe Rust and foreign-call declarations belong only in `capi`.

## Workspace dependency graph

The table gives direct dependencies declared in the crate manifests, not runtime call direction. For example, `compiler` depends on `vm` to build bytecode; execution can request connection services through `VmHost` without importing `compiler` or `engine`.

| Package | Direct dependencies | Owns |
| --- | --- | --- |
| [`core`](../crates/core) | None | Result codes, SQL values and coercion, encoding and collation, schema descriptors, IDs and host contracts |
| [`syntax`](../crates/sqlite-syntax) | `core` | SQL tokenization, keyword tables, grammar reductions and statement completeness |
| [`compiler`](../crates/sqlite-compiler) | `core`, `storage`, `syntax`, `vfs`, `vm` | Name resolution, planning, schema and PRAGMA handling, bytecode lowering |
| [`vm`](../crates/sqlite-vm) | `core`, `storage`, `vfs` | Program construction and validation, statement state and VDBE execution |
| [`storage`](../crates/sqlite-storage) | `core`, `vfs` | B-tree pages and cursors, page cache, pager, rollback journal, WAL, backup and memory images |
| [`vfs`](../crates/sqlite-vfs) | `core` | File and lock protocols, Unix backend, WAL shared-memory access and platform services |
| [`functions`](../crates/sqlite-functions) | `core` | Built-in scalar, aggregate and window functions, including date/time and JSON/JSONB |
| [`fts3-fts4`](../crates/sqlite-fts3) | `core` | FTS3/4 tokenizers, query expressions, doclists, segment writes and virtual tables |
| [`fts5`](../crates/sqlite-fts5) | `core` | FTS5 grammar, tokenizer and auxiliary registries, index format and merges, virtual tables and vocabulary |
| [`rtree`](../crates/sqlite-rtree) | `core` | Spatial node encoding, traversal and geometry/query callback contracts |
| [`session`](../crates/sqlite-session) | `core` | Change capture, changeset iteration, apply, changegroups and rebasing |
| [`engine`](../crates/sqlite-engine) | `compiler`, `core`, `fts3-fts4`, `fts5`, `functions`, `rtree`, `storage`, `syntax`, `vfs`, `vm` | Connection lifecycle, attached catalogs, statement admission, callbacks and extension registration |
| [`capi`](../crates/sqlite-capi) | `compiler`, `core`, `engine`, `fts3-fts4`, `fts5`, `functions`, `rtree`, `session`, `storage`, `syntax`, `vfs`, `vm` | C handles and layouts, foreign callbacks, variadic entry points and the extension thunk table |

## Preparation and execution

1. **Parse.** The lexer works on SQL bytes. The [parser](../crates/sqlite-syntax/src/parse/part_01.rs) calls `GrammarActions` on reductions rather than importing compiler semantics; the compiler's [`ReductionAdapter`](../crates/sqlite-compiler/src/dispatch.rs) handles those reductions. The engine's [prepare adapter](../crates/sqlite-engine/src/prepare.rs) tracks consumed bytes so the caller can prepare the remaining SQL separately.
2. **Compile.** [`CompileHost`](../crates/sqlite-compiler/src/host.rs) exposes catalog views, schema-cookie probes, authorization and virtual-table planning without passing a concrete `Connection` into the compiler. `build`, `expr`, `select`, `where_plan` and `pragma` have their own compiler modules. Lowering emits bytecode and metadata such as parameter and result-column counts, database and lock masks, and scan status. Some PRAGMAs act during preparation, so preparation is not a pure parse operation.
3. **Execute.** [`ProgramBuilder`](../crates/sqlite-vm/src/program.rs) resolves labels and validates the typed `Instruction`s in a `Program`. The program holds immutable bytecode and references to subprograms; `VmState` owns the mutable program counter, registers, cursors and frames. [`VmHost`](../crates/sqlite-vm/src/vdbe/host.rs) supplies scoped connection services. The [runtime](../crates/sqlite-engine/src/runtime/mod.rs) checks the active statement out of its slot so a permitted callback can use another statement without aliasing the active VM. On reprepare, the runtime's compiler path replaces the program using saved SQL and transfers the bindings.

The `vdbe.c` execution split is under [`crates/sqlite-vm/src/exec`](../crates/sqlite-vm/src/exec): `control`, `registers`, `transaction_cursor`, `sorter_index_schema` and `aggregate_vtab_misc`. The [dispatcher](../crates/sqlite-vm/src/exec/dispatch.rs) clones the fetched instruction before mutating `VmState`. It hands the sorter/index/schema family a borrowed execution view, and handlers return `DbResult<Flow>` rather than managing the interpreter loop. The spine handles PC advancement, progress/interrupt checks, and exit processing. It distinguishes a jump with an interrupt check from a plain jump, trigger-frame return from statement halt, and a borrowed row from a retry that resumes at the same opcode. Unhandled opcodes return an error.

## Storage and extension boundaries

- **Values and pages.** `core` owns `Value`, VM cell representation `Mem`, and `DbResult<T>`. Storage implements `PayloadReader` through [`CursorPayloadReader`](../crates/sqlite-storage/src/btree/cursor.rs); a core value never contains a storage cursor. `Btree`, `BtCursor` and the bounded `BtreeReadView` expose storage operations without handing callers `PagePin`s. The pager controls journaling and sync order; storage owns backup page changes and `MemImage`, while the engine owns public backup/BLOB and database-image lifetimes.
- **File I/O and locking.** Connection admission, shared B-tree locks, pager state and VFS locks are separate layers. Storage uses [`Vfs` and `VfsFile`](../crates/sqlite-vfs/src/os.rs) for I/O and a scoped `ShmRegion` for WAL-index reads and writes. The WAL implementation distinguishes byte-order-dependent WAL checksums from native-endian WAL-index words. Platform services such as entropy are passed as capabilities (`VfsEntropy` implements core's `EntropySource`), not imported by `core`. The [migration notes](api-migration.md#native-vfs-waiver) explain the native lock protocol exception.
- **Extensions and callbacks.** The engine owns per-connection registrations. FTS and R-tree use scoped SQL host operations or adapters for shadow tables; FTS3/4 and FTS5 own separate tokenization and index formats. Native function callbacks use scoped arguments and a `FunctionContext` for state and results. Session capture uses the engine's `RuntimeSessionScope`; `capi` implements the session crate's `SessionHost` adapter, so the engine does not depend on `session`. The session code copies the old and new values it needs during preupdate, rather than borrowing them after the hook.
- **Foreign extensions.** The [engine](../crates/sqlite-engine/src/loadext.rs) owns loading policy and library lifetime through a typed loader capability. The [C adapter](../crates/sqlite-capi/src/extensions.rs) resolves native symbols and invokes foreign entry points with the extension thunk table. The engine does not import the thunk table or call a foreign address.

## Rust design patterns

Use typed IDs instead of addresses, owned state with scoped borrows, and enums for state transitions. Keep operation-specific errors in `DbResult<T>` and apply result-code masking at the API boundary, not during execution. Use byte slices where SQL, text or file data need not be UTF-8. Use checked sizes and `try_reserve` for fallible collection growth; ordinary `Box::new` and `Arc::new` do not provide a recoverable allocation API on stable Rust. Keep raw pointers, C layout and destructor sentinels in the adapter.
