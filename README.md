# SQLite in Rust

This workspace rewrites SQLite 3.55.0 in native Rust. The Rust engine implements SQL preparation and execution, B-tree and pager storage, and built-in extensions without linking the original C SQLite library. The `capi` package provides the `sqlite3_*` C embedding interface. The workspace builds libraries, not a `sqlite3` shell.

## Build and test

Use a current stable Rust toolchain with Cargo and a platform linker on the target Unix/macOS host. Install the Clippy component for the lint command. The workspace depends only on the Rust standard library and sibling crates, so Cargo does not need crates.io access.

From the workspace root:

```sh
cargo build --offline --workspace
cargo test --offline --workspace
cargo clippy --offline --workspace --all-targets -- -D dead_code
```

The SQLite build profile is **`safe-rust-unix-default`**. It reports FTS3/4/5, math functions, percentile functions, the preupdate hook, R-tree, session, and `THREADSAFE=1` in its [compile options](crates/core/src/ctime.rs). This is a compatibility profile, not a Cargo `--profile` name or a feature flag. Cargo's default development build uses `opt-level = 2`; add `--release` to select Cargo's release build without changing the SQLite feature set.

## Quick start: embed from C

Build the `capi` package (library name `sqlite3_capi`). It produces a static library, a shared library, and an `rlib`. For a macOS static-link example, use the matching SQLite 3.55.0 reference tree for `generated/sqlite3.h`; the header is not bundled in this workspace. Save the following as `hello.c`:

```c
#include <sqlite3.h>
#include <stdio.h>

int main(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    int rc = sqlite3_open(":memory:", &db);
    if (rc == SQLITE_OK)
        rc = sqlite3_prepare_v2(db, "SELECT ?1 + 1", -1, &stmt, NULL);
    if (rc == SQLITE_OK)
        rc = sqlite3_bind_int(stmt, 1, 41);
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

With Cargo's default target directory:

```sh
cargo build --offline -p capi
cc -std=c99 -pthread -I /path/to/sqlite-source/generated hello.c \
  target/debug/libsqlite3_capi.a -o hello
./hello
```

The program prints `42`. Do not also link upstream `libsqlite3` into the consumer. For a file-backed database, pass a database path instead of `:memory:`.

## Workspace layout

| Path | Responsibility |
| --- | --- |
| [`crates/core`](crates/core) | Shared result codes, values, schema and callback contracts |
| [`crates/sqlite-syntax`](crates/sqlite-syntax), [`crates/sqlite-compiler`](crates/sqlite-compiler), [`crates/sqlite-vm`](crates/sqlite-vm) | Tokenization, parsing, planning, bytecode generation and execution |
| [`crates/sqlite-storage`](crates/sqlite-storage), [`crates/sqlite-vfs`](crates/sqlite-vfs) | File format, B-tree, pager, WAL and Unix file I/O |
| [`crates/sqlite-functions`](crates/sqlite-functions), [`crates/sqlite-fts3`](crates/sqlite-fts3), [`crates/sqlite-fts5`](crates/sqlite-fts5), [`crates/sqlite-rtree`](crates/sqlite-rtree), [`crates/sqlite-session`](crates/sqlite-session) | Built-in SQL functions and extension implementations |
| [`crates/sqlite-engine`](crates/sqlite-engine), [`crates/sqlite-capi`](crates/sqlite-capi) | Native connection runtime and C ABI adapter |

See the [architecture guide](docs/architecture.md) and [API and migration notes](docs/api-migration.md). The upstream public-domain dedication is in [LICENSE.md](LICENSE.md).
