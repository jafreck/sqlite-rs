#include "src/sqlite3ext.h"
#include <stddef.h>
#include <string.h>

SQLITE_EXTENSION_INIT1

static void add_one(sqlite3_context *context, int argc, sqlite3_value **argv) {
    (void)argc;
    sqlite3_result_int(context, sqlite3_value_int(argv[0]) + 1);
}

static void blob_value(sqlite3_context *context, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    char *buffer = sqlite3_realloc(NULL, 3);
    if (buffer == NULL) {
        sqlite3_result_error(context, "unable to allocate blob", -1);
        return;
    }
    buffer[0] = 'A';
    buffer[1] = '\0';
    buffer[2] = 'B';
    sqlite3_result_blob(context, buffer, 3, sqlite3_free);
}

static void utf16_error(sqlite3_context *context, int argc, sqlite3_value **argv) {
    (void)argc;
    const unsigned short message[] = {0x03bb, '!', 0};
    int length = sqlite3_value_int(argv[0]) ? 2 : -1;
    sqlite3_result_error16(context, message, length);
}

static int equal_text(void *arg, int left_len, const void *left, int right_len, const void *right) {
    (void)arg;
    (void)left_len;
    (void)left;
    (void)right_len;
    (void)right;
    return 0;
}

int sqlite3_abiprobe_init(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)error;
    SQLITE_EXTENSION_INIT2(api);
    if (!api->get_autocommit || !api->db_mutex || !api->mutex_enter ||
        !api->mutex_leave || !api->compileoption_used || !api->enable_shared_cache ||
        !api->realloc || !api->result_blob || !api->result_error16 || !api->db_name ||
        !api->vfs_find || !api->vfs_register || !api->vfs_unregister || !api->create_collation_v2) {
        return SQLITE_ERROR;
    }
    if (!sqlite3_get_autocommit(db) || !sqlite3_compileoption_used("THREADSAFE") ||
        strcmp(sqlite3_db_name(db, 0), "main") != 0 || !sqlite3_vfs_find(NULL)) {
        return SQLITE_ERROR;
    }
    sqlite3_mutex *mutex = sqlite3_db_mutex(db);
    sqlite3_mutex_enter(mutex);
    int result = sqlite3_create_function_v2(db, "abi_add_one", 1, SQLITE_UTF8, 0, add_one, 0, 0, 0);
    if (result == SQLITE_OK) {
        result = sqlite3_create_function_v2(db, "abi_blob", 0, SQLITE_UTF8, 0, blob_value, 0, 0, 0);
    }
    if (result == SQLITE_OK) {
        result = sqlite3_create_function_v2(db, "abi_utf16_error", 1, SQLITE_UTF8, 0, utf16_error, 0, 0, 0);
    }
    if (result == SQLITE_OK) {
        result = sqlite3_create_collation_v2(db, "abi_equal_text", SQLITE_UTF8, 0, equal_text, 0);
    }
    sqlite3_mutex_leave(mutex);
    return result;
}

int abi_reject(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)db;
    SQLITE_EXTENSION_INIT2(api);
    *error = sqlite3_mprintf("extension rejected: %d", 17);
    return SQLITE_ERROR;
}
