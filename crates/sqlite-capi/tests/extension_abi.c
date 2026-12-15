#include "src/sqlite3ext.h"

SQLITE_EXTENSION_INIT1

static void add_one(sqlite3_context *context, int argc, sqlite3_value **argv) {
    (void)argc;
    sqlite3_result_int(context, sqlite3_value_int(argv[0]) + 1);
}

int sqlite3_abiprobe_init(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)error;
    SQLITE_EXTENSION_INIT2(api);
    if (!api->get_autocommit || !api->db_mutex || !api->mutex_enter ||
        !api->mutex_leave || !api->compileoption_used) {
        return SQLITE_ERROR;
    }
    if (!sqlite3_get_autocommit(db) || !sqlite3_compileoption_used("THREADSAFE")) {
        return SQLITE_ERROR;
    }
    sqlite3_mutex *mutex = sqlite3_db_mutex(db);
    sqlite3_mutex_enter(mutex);
    int result = sqlite3_create_function_v2(db, "abi_add_one", 1, SQLITE_UTF8, 0, add_one, 0, 0, 0);
    sqlite3_mutex_leave(mutex);
    return result;
}

int abi_reject(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)db;
    SQLITE_EXTENSION_INIT2(api);
    *error = sqlite3_mprintf("extension rejected: %d", 17);
    return SQLITE_ERROR;
}
