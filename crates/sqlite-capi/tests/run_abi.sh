#!/bin/sh
set -eu

if [ "$#" -ne 1 ] || [ ! -f "$1/generated/sqlite3.h" ]; then
    echo "Usage: sh $0 <SQLite source root containing generated/sqlite3.h>" >&2
    exit 2
fi

tests_dir=$(cd "$(dirname "$0")" && pwd)
workspace=$(cd "$tests_dir/../../.." && pwd)
target_dir=${CARGO_TARGET_DIR:-"$workspace/target"}
cargo build --offline --manifest-path "$workspace/Cargo.toml" --target-dir "$target_dir" -p capi

consumer=$(mktemp "${TMPDIR:-/tmp}/sqlite-capi-abi.XXXXXX")
trap 'rm -f -- "$consumer"' EXIT
# A relocated Cargo cache can carry a dylib install name from another worktree.
"${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$1" \
    "$tests_dir/version_abi.c" "$target_dir/debug/libsqlite3_capi.a" -o "$consumer"
"$consumer"
