#!/bin/sh
set -eu

if [ "$#" -ne 1 ] || [ ! -f "$1/generated/sqlite3.h" ] || [ ! -f "$1/src/sqlite3ext.h" ]; then
    echo "Usage: sh $0 <SQLite source root containing generated/sqlite3.h and src/sqlite3ext.h>" >&2
    exit 2
fi

tests_dir=$(cd "$(dirname "$0")" && pwd)
workspace=$(cd "$tests_dir/../../.." && pwd)
target_dir=${CARGO_TARGET_DIR:-"$workspace/target"}
header_root=$1
cargo build --offline --manifest-path "$workspace/Cargo.toml" --target-dir "$target_dir" -p capi

scratch=$(mktemp -d "${TMPDIR:-/tmp}/sqlite-capi-abi.XXXXXX")
consumer="$scratch/consumer"
case $(uname -s) in
    Darwin) extension="$scratch/libabiprobe.dylib"; set -- ;;
    Linux) extension="$scratch/libabiprobe.so"; set -- -ldl ;;
    *) extension="$scratch/libabiprobe.so"; set -- ;;
esac
cleanup() {
    rm -f -- "$consumer" "$extension" "$scratch/libabiprobe-db"
    for slot in "$scratch"/.sqlite-rs-*; do
        [ -d "$slot" ] || continue
        rm -f -- "$slot/gate"
        rmdir -- "$slot"
    done
    rmdir -- "$scratch"
}
trap cleanup EXIT
"${CC:-cc}" -std=c99 -Wall -Wextra -Werror -shared -fPIC -I"$header_root" -I"$header_root/generated" \
    "$tests_dir/extension_abi.c" -o "$extension"
# A relocated Cargo cache can carry a dylib install name from another worktree.
"${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -DSQLITE_ENABLE_PREUPDATE_HOOK \
    -I"$header_root" -I"$header_root/generated" \
    "$tests_dir/version_abi.c" "$target_dir/debug/libsqlite3_capi.a" "$@" -o "$consumer"
"$consumer" "$scratch/libabiprobe"
