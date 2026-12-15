#include "src/sqlite3ext.h"

SQLITE_EXTENSION_INIT1

static void add_one(sqlite3_context *context, int argc, sqlite3_value **argv) {
    (void)argc;
    sqlite3_result_int(context, sqlite3_value_int(argv[0]) + 1);
}

int sqlite3_abiprobe_init(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)error;
    SQLITE_EXTENSION_INIT2(api);
    return sqlite3_create_function_v2(db, "abi_add_one", 1, SQLITE_UTF8, 0, add_one, 0, 0, 0);
}

int abi_reject(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)db;
    SQLITE_EXTENSION_INIT2(api);
    *error = sqlite3_mprintf("extension rejected: %d", 17);
    return SQLITE_ERROR;
}
