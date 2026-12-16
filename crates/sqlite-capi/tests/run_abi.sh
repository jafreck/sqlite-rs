#!/bin/sh
set -eu

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ] || [ ! -f "$1/generated/sqlite3.h" ] || [ ! -f "$1/src/sqlite3ext.h" ]; then
    echo "Usage: sh $0 <SQLite source root containing generated/sqlite3.h and src/sqlite3ext.h> [upstream libsqlite3.a]" >&2
    exit 2
fi

tests_dir=$(cd "$(dirname "$0")" && pwd)
workspace=$(cd "$tests_dir/../../.." && pwd)
target_dir=${CARGO_TARGET_DIR:-"$workspace/target"}
header_root=$1
reference=${2:-}
cargo build --offline --manifest-path "$workspace/Cargo.toml" --target-dir "$target_dir" -p capi

scratch=$(mktemp -d "${TMPDIR:-/tmp}/sqlite-capi-abi.XXXXXX")
consumer="$scratch/consumer"
case $(uname -s) in
    Darwin) extension="$scratch/libabiprobe.dylib"; set -- ;;
    Linux) extension="$scratch/libabiprobe.so"; set -- -ldl ;;
    *) extension="$scratch/libabiprobe.so"; set -- ;;
esac
cleanup() {
    rm -f -- "$consumer" "$extension" "$scratch/libabiprobe-db" \
        "$scratch/native-parity" "$scratch/reference-parity" \
        "$scratch/native-vtab-parity" "$scratch/reference-vtab-parity" \
        "$scratch/native-deserialize-eponymous" "$scratch/reference-deserialize-eponymous" \
        "$scratch/native.db" "$scratch/native.db-journal" \
        "$scratch/reference.db" "$scratch/reference.db-journal"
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

"${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$header_root" \
    "$tests_dir/runtime_parity.c" "$target_dir/debug/libsqlite3_capi.a" "$@" -o "$scratch/native-parity"
"$scratch/native-parity" "$scratch/native.db"
"${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$header_root/generated" \
    "$tests_dir/vtab_parity.c" "$target_dir/debug/libsqlite3_capi.a" "$@" -o "$scratch/native-vtab-parity"
"$scratch/native-vtab-parity"
"${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$header_root/generated" \
    "$tests_dir/deserialize_eponymous.c" "$target_dir/debug/libsqlite3_capi.a" "$@" -o "$scratch/native-deserialize-eponymous"
"$scratch/native-deserialize-eponymous"
if [ -n "$reference" ]; then
    "${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$header_root" \
        "$tests_dir/runtime_parity.c" "$reference" "$@" -lm -o "$scratch/reference-parity"
    "$scratch/reference-parity" "$scratch/reference.db"
    "${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$header_root/generated" \
        "$tests_dir/vtab_parity.c" "$reference" "$@" -lm -o "$scratch/reference-vtab-parity"
    "$scratch/reference-vtab-parity"
    "${CC:-cc}" -std=c99 -Wall -Wextra -Werror -pthread -I"$header_root/generated" \
        "$tests_dir/deserialize_eponymous.c" "$reference" "$@" -lm -o "$scratch/reference-deserialize-eponymous"
    "$scratch/reference-deserialize-eponymous"
fi
