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

static void string_result(sqlite3_context *context, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    sqlite3_str *str = sqlite3_str_new(sqlite3_context_db_handle(context));
    const char bytes[] = {'x', '\0', 'y'};
    sqlite3_str_append(str, bytes, sizeof(bytes));
    sqlite3_result_str(context, str, SQLITE_XFER);
    if (sqlite3_str_length(str) != 0) {
        sqlite3_result_error(context, "string result did not detach its data", -1);
    }
    sqlite3_str_free(str);
}

static void append_format(sqlite3_str *str, const char *format, ...) {
    va_list args;
    va_start(args, format);
    sqlite3_str_vappendf(str, format, args);
    va_end(args);
}

static int check_text_apis(sqlite3 *db) {
    const unsigned short incomplete[] = {'S', 'E', 'L', 'E', 'C', 'T', ' ', '1', 0};
    const unsigned short ok[] = {'n', 'o', 't', ' ', 'a', 'n', ' ', 'e', 'r', 'r', 'o', 'r', 0};
    const void *message = sqlite3_api->errmsg16 ? sqlite3_errmsg16(db) : NULL;
    return sqlite3_api->complete16 && sqlite3_complete16(incomplete) == 0 &&
           sqlite3_api->strglob && sqlite3_strglob("v[0-9]", "v8") == 0 &&
           sqlite3_api->strlike && sqlite3_strlike("V_", "v8", 0) == 0 &&
           sqlite3_api->strnicmp && sqlite3_strnicmp("Token1", "tOKEN2", 5) == 0 &&
           message && memcmp(message, ok, sizeof(ok)) == 0;
}

static int check_builders(sqlite3 *db) {
    const char *params[] = {"flag", "oFf", "number", "0x2a", "unknown", "other"};
    sqlite3_filename name = sqlite3_create_filename("db", "journal", "wal", 3, params);
    int ok = name && sqlite3_uri_boolean(name, "flag", 1) == 0 &&
             sqlite3_uri_boolean(name, "unknown", -1) == 1 &&
             sqlite3_uri_boolean(name, "absent", 0) == 0 &&
             sqlite3_uri_int64(name, "number", 0) == 42 &&
             sqlite3_uri_int64(name, "unknown", -7) == -7;
    sqlite3_free_filename(name);

    sqlite3_str *str = sqlite3_str_new(db);
    int printed = -1;
    sqlite3_str_appendall(str, "tag");
    sqlite3_str_appendf(str, ":%d", 42);
    append_format(str, "%n", &printed);
    sqlite3_str_appendchar(str, 2, '!');
    sqlite3_str_truncate(str, 7);
    ok = ok && printed == 6 && sqlite3_str_errcode(str) == SQLITE_OK &&
         sqlite3_str_length(str) == 7 && strcmp(sqlite3_str_value(str), "tag:42!") == 0;
    if (ok) sqlite3_str_value(str)[7] = '?';
    char *text = sqlite3_str_finish(str);
    ok = ok && text && strcmp(text, "tag:42!") == 0;
    sqlite3_free(text);
    int previous = sqlite3_limit(db, SQLITE_LIMIT_LENGTH, 16);
    str = sqlite3_str_new(db);
    sqlite3_str_appendchar(str, 100, 'x');
    sqlite3_str_reset(str);
    sqlite3_str_appendall(str, "still empty");
    ok = ok && sqlite3_str_errcode(str) == SQLITE_TOOBIG && sqlite3_str_length(str) == 0;
    text = sqlite3_str_finish(str);
    ok = ok && text == NULL;
    sqlite3_free(text);
    sqlite3_limit(db, SQLITE_LIMIT_LENGTH, previous);
    return ok;
}

static int equal_text(void *arg, int left_len, const void *left, int right_len, const void *right) {
    (void)arg;
    (void)left_len;
    (void)left;
    (void)right_len;
    (void)right;
    return 0;
}

static void clear_marker(void *arg) {
    *(int *)arg = 0;
}

static int check_statement_and_client_data(sqlite3 *db) {
    static int marker;
    sqlite3_stmt *stmt = NULL;
    if (sqlite3_set_clientdata(db, "abi-marker", &marker, clear_marker) != SQLITE_OK ||
        sqlite3_get_clientdata(db, "abi-marker") != &marker ||
        sqlite3_overload_function(db, "abs", 1) != SQLITE_OK ||
        sqlite3_prepare_v2(db, "SELECT abs(-2) AS n", -1, &stmt, NULL) != SQLITE_OK) {
        return 0;
    }
    marker = 1;
    int ok = sqlite3_stmt_explain(stmt, 1) == SQLITE_OK &&
             sqlite3_stmt_isexplain(stmt) == 1 &&
             sqlite3_column_count(stmt) == 8 &&
             sqlite3_stmt_explain(stmt, 0) == SQLITE_OK &&
             sqlite3_column_count(stmt) == 1 &&
             sqlite3_step(stmt) == SQLITE_ROW &&
             sqlite3_column_int(stmt, 0) == 2;
    return sqlite3_finalize(stmt) == SQLITE_OK && ok;
}

static int check_column_metadata(sqlite3 *db) {
    sqlite3_stmt *stmt = NULL;
    if (sqlite3_exec(db, "CREATE TEMP TABLE abi_types(n INTEGER)", NULL, NULL, NULL) != SQLITE_OK ||
        sqlite3_prepare_v2(db, "SELECT n, n + 1 FROM abi_types", -1, &stmt, NULL) != SQLITE_OK) {
        return 0;
    }
    const unsigned short integer[] = {'I', 'N', 'T', 'E', 'G', 'E', 'R', 0};
    const char *type = sqlite3_column_decltype(stmt, 0);
    const void *type16 = sqlite3_column_decltype16(stmt, 0);
    int ok = type && strcmp(type, "INTEGER") == 0 &&
             type16 && memcmp(type16, integer, sizeof(integer)) == 0 &&
             sqlite3_column_decltype(stmt, 1) == NULL &&
             sqlite3_column_decltype16(stmt, -1) == NULL;
    return sqlite3_finalize(stmt) == SQLITE_OK &&
           sqlite3_exec(db, "DROP TABLE abi_types", NULL, NULL, NULL) == SQLITE_OK && ok;
}

int sqlite3_abiprobe_init(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)error;
    SQLITE_EXTENSION_INIT2(api);
    if (!api->get_autocommit || !api->db_mutex || !api->mutex_enter ||
        !api->mutex_leave || !api->compileoption_used || !api->enable_shared_cache ||
        !api->realloc || !api->result_blob || !api->result_error16 || !api->db_name ||
        !api->vfs_find || !api->vfs_register || !api->vfs_unregister || !api->create_collation_v2 ||
        !api->uri_boolean || !api->uri_int64 || !api->str_new || !api->str_appendall || !api->str_reset ||
        !api->str_append || !api->str_appendf || !api->str_vappendf ||
        !api->str_appendchar || !api->str_truncate ||
        !api->str_errcode || !api->str_length || !api->str_value || !api->str_finish ||
        !api->str_free || !api->result_str || !api->overload_function ||
        !api->stmt_explain || !api->stmt_isexplain || !api->get_clientdata ||
        !api->set_clientdata || !api->column_decltype || !api->column_decltype16) {
        return SQLITE_ERROR;
    }
    if (!sqlite3_get_autocommit(db) || !sqlite3_compileoption_used("THREADSAFE") ||
        strcmp(sqlite3_db_name(db, 0), "main") != 0 || !sqlite3_vfs_find(NULL) ||
        !check_text_apis(db) || !check_builders(db) || !check_statement_and_client_data(db) ||
        !check_column_metadata(db)) {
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
        result = sqlite3_create_function_v2(db, "abi_string", 0, SQLITE_UTF8, 0, string_result, 0, 0, 0);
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
