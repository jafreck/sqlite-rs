# SQLite in Rust

> **Note:** This repository was migrated from C SQLite to Rust by [AAMF (Autonomous Agent Migration Framework)](https://github.com/jafreck/AAMF).

This workspace rewrites SQLite 3.55.0 in native Rust for embedding. SQL preparation and execution, B-tree and pager storage, and built-in extensions run without linking the original C SQLite library. Rust callers can use `engine::ConnectionRuntime`; C callers use the `sqlite3_*` interface from the `capi` package. The workspace builds libraries, not a `sqlite3` shell.

## Build and test

Use a current stable Rust toolchain with Cargo and a platform linker on the target Unix/macOS host. Install the Clippy component for linting. The workspace depends only on the Rust standard library and sibling crates; Cargo does not compile C SQLite or fetch crates.io dependencies. The C example and ABI probes also require a host C compiler and reference headers.

From the workspace root:

```sh
cargo build --offline --workspace
cargo test --offline --workspace
cargo clippy --offline --workspace --all-targets -- -D dead_code
```

The SQLite build profile is **`safe-rust-unix-default`**. It reports FTS3/4/5, math functions, percentile functions, the preupdate hook, R-tree, session, and `THREADSAFE=1` in its [compile options](crates/core/src/ctime.rs). This is a compatibility profile, not a Cargo `--profile` name or a feature flag. The [workspace manifest](Cargo.toml) sets `opt-level = 2` for development builds; `--release` selects Cargo's release build without changing the SQLite feature set. For the separate C consumer probes, see [ABI checks](docs/api-migration.md#abi-checks).

## Quick start: embed from C

The `capi` package builds `sqlite3_capi` as a static library, a shared library, and an `rlib`. This macOS example links the Rust static library using `generated/sqlite3.h` from a matching SQLite 3.55.0 reference tree; the header is not bundled here. Save the following as `hello.c`:

```c
#include <sqlite3.h>
#include <stdio.h>

int main(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    int rc = sqlite3_open(":memory:", &db);
    if (rc == SQLITE_OK)
        rc = sqlite3_prepare_v2(db, "SELECT abs(?1) AS answer", -1, &stmt, NULL);
    if (rc == SQLITE_OK)
        rc = sqlite3_bind_int(stmt, 1, -42);
    if (rc == SQLITE_OK)
        rc = sqlite3_step(stmt);
    if (rc == SQLITE_ROW) {
        printf("%d\n", sqlite3_column_int(stmt, 0));
        rc = sqlite3_step(stmt);
    }

    int finish = sqlite3_finalize(stmt);
    if (rc == SQLITE_DONE)
        rc = finish;
    if (rc != SQLITE_OK)
        fprintf(stderr, "SQLite error %d: %s\n", rc, sqlite3_errstr(rc));
    int close = sqlite3_close(db);
    if (close != SQLITE_OK)
        fprintf(stderr, "SQLite close error %d: %s\n", close, sqlite3_errstr(close));
    return rc == SQLITE_OK && close == SQLITE_OK ? 0 : 1;
}
```

From the workspace root, with Cargo's default target directory:

```sh
cargo build --offline -p capi
SQLITE_SOURCE=/path/to/sqlite-source
cc -std=c99 -pthread -I "$SQLITE_SOURCE/generated" hello.c \
  target/debug/libsqlite3_capi.a -o hello
./hello
```

The program prints `42`. Do not also link upstream `libsqlite3` into the consumer. For a file-backed database, pass a database path instead of `:memory:` and review the [native VFS locking differences](docs/api-migration.md#native-vfs-waiver) before sharing that file with another implementation.

## Workspace layout

| Path | Responsibility |
| --- | --- |
| [`crates/core`](crates/core) | Shared result codes, values, schema and callback contracts |
| [`crates/sqlite-syntax`](crates/sqlite-syntax), [`crates/sqlite-compiler`](crates/sqlite-compiler), [`crates/sqlite-vm`](crates/sqlite-vm) | Tokenization, parsing, planning, bytecode generation and execution |
| [`crates/sqlite-storage`](crates/sqlite-storage), [`crates/sqlite-vfs`](crates/sqlite-vfs) | File format, B-tree, pager, WAL and Unix file I/O |
| [`crates/sqlite-functions`](crates/sqlite-functions), [`crates/sqlite-fts3`](crates/sqlite-fts3), [`crates/sqlite-fts5`](crates/sqlite-fts5), [`crates/sqlite-rtree`](crates/sqlite-rtree), [`crates/sqlite-session`](crates/sqlite-session) | Built-in SQL functions and extension implementations |
| [`crates/sqlite-engine`](crates/sqlite-engine), [`crates/sqlite-capi`](crates/sqlite-capi) | Native connection runtime and C ABI adapter |

See the [architecture guide](docs/architecture.md) and [API and migration notes](docs/api-migration.md). The upstream public-domain dedication is in [LICENSE.md](LICENSE.md).
