/* C consumer of the generated public header and the Rust library. */
#include "generated/sqlite3.h"
#define SQLITE_CORE
#include "src/sqlite3ext.h"
#undef SQLITE_CORE

#include <assert.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static void check_memory_api(void) {
    sqlite3_int64 current, highwater;
    assert(sqlite3_status64(SQLITE_STATUS_MEMORY_USED, &current, &highwater, 1) == SQLITE_OK);
    sqlite3_int64 baseline = current;
    void *block = sqlite3_malloc64(65);
    assert(block != NULL && ((uintptr_t)block & 7) == 0);
    memset(block, 0x5a, 65);
    sqlite3_uint64 size = sqlite3_msize(block);
    assert(size >= 65);
    assert(sqlite3_memory_used() == baseline + (sqlite3_int64)size);
    block = sqlite3_realloc(block, 257);
    assert(block != NULL && ((uintptr_t)block & 7) == 0);
    assert(sqlite3_msize(block) >= 257);
    assert(sqlite3_realloc64(block, UINT64_MAX) == NULL);
    for (size_t i = 0; i < 65; i++) {
        assert(((unsigned char *)block)[i] == 0x5a);
    }
    assert(sqlite3_realloc64(block, 0) == NULL);
    assert(sqlite3_memory_used() == baseline);
    assert(sqlite3_memory_highwater(0) >= baseline + (sqlite3_int64)size);
}

static void deprecated_alarm(void *arg, sqlite3_int64 used, int requested) {
    (void)used;
    (void)requested;
    ++*(int *)arg;
}

static void check_deprecated_exports(void) {
    int calls = 0;
    assert(sqlite3_global_recover() == SQLITE_OK);
    assert(sqlite3_memory_alarm(deprecated_alarm, &calls, 1) == SQLITE_OK);
    void *block = sqlite3_malloc(256);
    assert(block != NULL && calls == 0);
    sqlite3_free(block);
}

static void check_extended_result_codes(void) {
    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE u(id INTEGER PRIMARY KEY); INSERT INTO u VALUES (1);",
                       NULL, NULL, NULL) == SQLITE_OK);
    const char *conflict = "INSERT INTO u VALUES (1)";
    assert(sqlite3_exec(db, conflict, NULL, NULL, NULL) == SQLITE_CONSTRAINT);
    assert(sqlite3_extended_result_codes(db, 1) == SQLITE_OK);
    assert(sqlite3_exec(db, conflict, NULL, NULL, NULL) == SQLITE_CONSTRAINT_PRIMARYKEY);
    assert(sqlite3_extended_result_codes(db, 0) == SQLITE_OK);
    assert(sqlite3_exec(db, conflict, NULL, NULL, NULL) == SQLITE_CONSTRAINT);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_diagnostic_text(void) {
    const char prefix[] = {'A', 'b'};
    assert(sqlite3_strnicmp(prefix, "aBz", sizeof(prefix)) == 0);
    assert(sqlite3_strnicmp("abc", "ABE", 3) < 0);
    assert(sqlite3_strnicmp(NULL, "", 0) < 0);
    assert(sqlite3_strnicmp("", NULL, 0) > 0);
    assert(sqlite3_strnicmp("abc", "xyz", -1) == 0);

    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_set_errmsg(db, SQLITE_ERROR, "\xce\xbb\xf0\x9f\x99\x82") == SQLITE_OK);
    const uint16_t expected[] = {0x03bb, 0xd83d, 0xde42, 0};
    const void *actual = sqlite3_errmsg16(db);
    assert(actual != NULL && memcmp(actual, expected, sizeof(expected)) == 0);
    assert(sqlite3_errcode(db) == SQLITE_ERROR);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_statement_api(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    const char *sql = "SELECT :n + 1 AS answer, 'alpha', x'0001'; SELECT 2;";
    const char *tail = NULL;

    assert(sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_CREATE | SQLITE_OPEN_READWRITE, NULL) == SQLITE_OK);
    assert(sqlite3_complete(sql));
    assert(!sqlite3_complete("SELECT 1"));
    assert(sqlite3_prepare_v3(db, sql, -1, SQLITE_PREPARE_PERSISTENT, &stmt, &tail) == SQLITE_OK);
    assert(strcmp(tail, " SELECT 2;") == 0);
    assert(strncmp(sqlite3_sql(stmt), sql, (size_t)(tail - sql)) == 0);
    assert(sqlite3_db_handle(stmt) == db);
    assert(sqlite3_bind_parameter_count(stmt) == 1);
    assert(strcmp(sqlite3_bind_parameter_name(stmt, 1), ":n") == 0);
    assert(sqlite3_bind_int64(stmt, 1, 41) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_count(stmt) == 3);
    assert(strcmp(sqlite3_column_name(stmt, 0), "answer") == 0);
    assert(sqlite3_column_type(stmt, 0) == SQLITE_INTEGER);
    assert(sqlite3_column_int64(stmt, 0) == 42);
    const unsigned char *text = sqlite3_column_text(stmt, 1);
    assert(sqlite3_column_bytes(stmt, 1) == 5);
    const void *blob = sqlite3_column_blob(stmt, 2);
    assert(sqlite3_column_bytes(stmt, 2) == 2);
    assert(memcmp(blob, "\0\1", 2) == 0);
    assert(strcmp((const char *)text, "alpha") == 0);
    assert(sqlite3_step(stmt) == SQLITE_DONE);

    assert(sqlite3_reset(stmt) == SQLITE_OK);
    assert(sqlite3_close(db) == SQLITE_BUSY);
    assert(sqlite3_clear_bindings(stmt) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_type(stmt, 0) == SQLITE_NULL);
    assert(sqlite3_reset(stmt) == SQLITE_OK);
    assert(sqlite3_bind_int64(stmt, 1, 99) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_int64(stmt, 0) == 100);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    assert(sqlite3_prepare_v2(db, "SELECT FROM;", -1, &stmt, &tail) == SQLITE_ERROR);
    assert(stmt == NULL);
    assert(sqlite3_errcode(db) == SQLITE_ERROR);
    assert(strstr(sqlite3_errmsg(db), "syntax error") != NULL);
    assert(sqlite3_error_offset(db) == 7);
    const char nonterminated_sql[] = {'S', 'E', 'L', 'E', 'C', 'T', ' ', '2'};
    assert(sqlite3_prepare_v2(db, nonterminated_sql, sizeof(nonterminated_sql), &stmt, &tail) == SQLITE_OK);
    assert(tail == nonterminated_sql + sizeof(nonterminated_sql));
    assert(sqlite3_close_v2(db) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_int(stmt, 0) == 2);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

struct ClientDataCheck {
    sqlite3 *db;
    int *destroyed;
    int on_close;
};

static void destroy_client_data(void *arg) {
    struct ClientDataCheck *check = arg;
    assert(sqlite3_get_clientdata(check->db, "probe") == (check->on_close ? NULL : arg));
    ++*check->destroyed;
}

static void check_explain_and_client_data(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    int destroyed = 0;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    struct ClientDataCheck first = {db, &destroyed, 0}, second = first;
    assert(sqlite3_set_clientdata(db, "probe", &first, destroy_client_data) == SQLITE_OK);
    assert(sqlite3_get_clientdata(db, "Probe") == NULL);
    assert(sqlite3_set_clientdata(db, "probe", &second, destroy_client_data) == SQLITE_OK);
    assert(destroyed == 1 && sqlite3_get_clientdata(db, "probe") == &second);
    assert(sqlite3_set_clientdata(db, "probe", NULL, NULL) == SQLITE_OK);
    assert(destroyed == 2 && sqlite3_get_clientdata(db, "probe") == NULL);
    struct ClientDataCheck closing = {db, &destroyed, 1};
    assert(sqlite3_set_clientdata(db, "probe", &closing, destroy_client_data) == SQLITE_OK);

    assert(sqlite3_overload_function(db, "abs", 1) == SQLITE_OK);
    assert(sqlite3_prepare_v2(db, "SELECT abs(?1) AS answer", -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_bind_int(stmt, 1, -42) == SQLITE_OK);
    assert(strcmp(sqlite3_column_name(stmt, 0), "answer") == 0);
    assert(sqlite3_stmt_explain(stmt, 2) == SQLITE_OK);
    assert(sqlite3_stmt_isexplain(stmt) == 2 && sqlite3_column_count(stmt) == 4);
    assert(strcmp(sqlite3_column_name(stmt, 0), "id") == 0);
    assert(sqlite3_stmt_explain(stmt, 1) == SQLITE_OK);
    assert(sqlite3_stmt_isexplain(stmt) == 1 && sqlite3_column_count(stmt) == 8);
    assert(strcmp(sqlite3_column_name(stmt, 0), "addr") == 0);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_stmt_explain(stmt, 0) == SQLITE_BUSY);
    assert(sqlite3_reset(stmt) == SQLITE_OK);
    assert(sqlite3_stmt_explain(stmt, 0) == SQLITE_OK);
    assert(sqlite3_stmt_isexplain(stmt) == 0 && sqlite3_column_count(stmt) == 1);
    assert(strcmp(sqlite3_column_name(stmt, 0), "answer") == 0);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 42);
    assert(sqlite3_close(db) == SQLITE_BUSY);
    assert(destroyed == 2 && sqlite3_get_clientdata(db, "probe") == &closing);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(destroyed == 3);
}

static void check_compound_select_limit(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    const int limit = SQLITE_LIMIT_COMPOUND_SELECT;
    const int previous = sqlite3_limit(db, limit, -1);
    assert(previous >= 3);
    assert(sqlite3_limit(db, limit, 2) == previous);
    assert(sqlite3_limit(db, limit, -1) == 2);

    const char *sql = "SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT 3;";
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_ERROR);
    assert(stmt == NULL);
    assert(strcmp(sqlite3_errmsg(db), "too many terms in compound SELECT") == 0);
    assert(sqlite3_exec(db, "VALUES (1), (2), (3);", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_limit(db, limit, previous) == 2);
    assert(sqlite3_exec(db, sql, NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_json_render_respects_late_length_limit(void) {
    const char *queries[] = {"SELECT json_extract(?1, '$', NULL)", "SELECT json_group_array(?1)"};
    unsigned char label_only[36] = {0xcc, 0x22, 0xc9, 0x20};
    for (size_t i = 4; i < sizeof(label_only); i += 2) {
        label_only[i] = '\\';
        label_only[i + 1] = 'v';
    }

    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    for (size_t i = 0; i < sizeof(queries) / sizeof(*queries); ++i) {
        sqlite3_stmt *stmt = NULL;
        assert(sqlite3_prepare_v2(db, queries[i], -1, &stmt, NULL) == SQLITE_OK);
        assert(sqlite3_bind_blob(stmt, 1, label_only, sizeof(label_only), SQLITE_STATIC) == SQLITE_OK);
        int previous = sqlite3_limit(db, SQLITE_LIMIT_LENGTH, 99);
        assert(sqlite3_step(stmt) == SQLITE_TOOBIG);
        assert(sqlite3_finalize(stmt) == SQLITE_TOOBIG);
        assert(sqlite3_limit(db, SQLITE_LIMIT_LENGTH, previous) == 99);
    }
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void *finish_sort(void *arg) {
    sqlite3_stmt *stmt = arg;
    for (int expected = 2; expected <= 3; expected++) {
        assert(sqlite3_step(stmt) == SQLITE_ROW);
        assert(sqlite3_column_int(stmt, 0) == expected);
    }
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    return NULL;
}

static void check_sorter_handoff(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    const char *sql = "CREATE TABLE t(x); INSERT INTO t VALUES (3), (2), (1); SELECT x FROM t ORDER BY x;";
    assert(sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_CREATE | SQLITE_OPEN_READWRITE |
                           SQLITE_OPEN_FULLMUTEX, NULL) == SQLITE_OK);
    for (int i = 0; i < 2; i++) {
        const char *tail;
        assert(sqlite3_prepare_v2(db, sql, -1, &stmt, &tail) == SQLITE_OK);
        assert(sqlite3_step(stmt) == SQLITE_DONE);
        assert(sqlite3_finalize(stmt) == SQLITE_OK);
        sql = tail;
    }
    assert(sqlite3_total_changes64(db) == 3);
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_int(stmt, 0) == 1);
    pthread_t reader;
    assert(pthread_create(&reader, NULL, finish_sort, stmt) == 0);
    assert(pthread_join(reader, NULL) == 0);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static int releases;

static void release_binding(void *data) {
    ++releases;
    sqlite3_free(data);
}

static void check_byte_bindings(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_prepare_v2(db, "SELECT ?1, ?2, ?3;", -1, &stmt, NULL) == SQLITE_OK);
    char text[] = {'a', 0, 'b'};
    char utf16le[] = {'h', 0, 'i', 0};
    unsigned char *blob = sqlite3_malloc(2);
    assert(blob != NULL);
    memcpy(blob, "\0\1", 2);
    assert(sqlite3_bind_text64(stmt, 1, text, sizeof(text), SQLITE_TRANSIENT, SQLITE_UTF8) == SQLITE_OK);
    text[0] = 'z';
    assert(sqlite3_bind_text64(stmt, 2, utf16le, sizeof(utf16le), SQLITE_STATIC, SQLITE_UTF16LE) == SQLITE_OK);
    assert(sqlite3_bind_blob64(stmt, 3, blob, 2, release_binding) == SQLITE_OK);
    assert(releases == 0);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_bytes(stmt, 0) == 3);
    assert(memcmp(sqlite3_column_text(stmt, 0), "a\0b", 4) == 0);
    assert(strcmp((const char *)sqlite3_column_text(stmt, 1), "hi") == 0);
    assert(sqlite3_column_bytes(stmt, 2) == 2);
    assert(memcmp(sqlite3_column_blob(stmt, 2), "\0\1", 2) == 0);
    assert(sqlite3_reset(stmt) == SQLITE_OK);
    unsigned char *rejected = sqlite3_malloc(1);
    assert(rejected != NULL);
    assert(sqlite3_bind_blob64(stmt, 4, rejected, 1, release_binding) == SQLITE_RANGE);
    assert(releases == 1);
    assert(sqlite3_bind_text(stmt, 3, "new", -1, SQLITE_STATIC) == SQLITE_OK);
    assert(releases == 2);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(strcmp((const char *)sqlite3_column_text(stmt, 2), "new") == 0);
    assert(sqlite3_reset(stmt) == SQLITE_OK);
    char large[8192] = {0};
    sqlite3_int64 previous_limit = sqlite3_hard_heap_limit64(-1);
    sqlite3_hard_heap_limit64(sqlite3_memory_used());
    int rc = sqlite3_bind_blob64(stmt, 3, large, sizeof(large), SQLITE_TRANSIENT);
    sqlite3_hard_heap_limit64(previous_limit);
    assert(rc == SQLITE_NOMEM);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_drop_column_spans_multiple_btree_pages(void) {
    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    for (int without_rowid = 0; without_rowid < 2; without_rowid++) {
        const char *ddl = without_rowid
            ? "CREATE TABLE t(a INTEGER PRIMARY KEY, b, c) WITHOUT ROWID"
            : "CREATE TABLE t(a INTEGER PRIMARY KEY, b, c)";
        assert(sqlite3_exec(db, ddl, NULL, NULL, NULL) == SQLITE_OK);
        assert(sqlite3_exec(db, "WITH s(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM s WHERE i<2048) "
                               "INSERT INTO t SELECT i, zeroblob(32), i*3 FROM s;"
                               "ALTER TABLE t DROP COLUMN b;", NULL, NULL, NULL) == SQLITE_OK);
        sqlite3_stmt *stmt = NULL;
        assert(sqlite3_prepare_v2(db, "SELECT * FROM t ORDER BY a", -1, &stmt, NULL) == SQLITE_OK);
        assert(sqlite3_column_count(stmt) == 2);
        for (int i = 1; i <= 2048; i++) {
            assert(sqlite3_step(stmt) == SQLITE_ROW);
            assert(sqlite3_column_int(stmt, 0) == i);
            assert(sqlite3_column_int(stmt, 1) == i * 3);
        }
        assert(sqlite3_step(stmt) == SQLITE_DONE);
        assert(sqlite3_finalize(stmt) == SQLITE_OK);
        assert(sqlite3_exec(db, "DROP TABLE t", NULL, NULL, NULL) == SQLITE_OK);
    }
    assert(sqlite3_close(db) == SQLITE_OK);
}

static int abort_row(void *arg, int count, char **values, char **names) {
    sqlite3 *db = arg;
    assert(count == 2);
    assert(strcmp(names[0], "answer") == 0);
    assert(strcmp(values[0], "42") == 0 && values[1] == NULL);
    assert(sqlite3_exec(db, "INSERT INTO audit VALUES(7);", NULL, NULL, NULL) == SQLITE_OK);
    assert(strcmp(values[0], "42") == 0);
    return 1;
}

static void echo(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    int *calls = sqlite3_user_data(ctx);
    ++*calls;
    assert(argc == 1 && sqlite3_value_type(argv[0]) == SQLITE_INTEGER);
    assert(sqlite3_value_int64(argv[0]) == 42);
    const unsigned char *text = sqlite3_value_text(argv[0]);
    assert(sqlite3_value_bytes(argv[0]) == 2);
    sqlite3_result_text64(ctx, (const char *)text, 2, SQLITE_TRANSIENT, SQLITE_UTF8);
}

static void callback_changes(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    sqlite3 *db = sqlite3_user_data(ctx);
    (void)argv;
    assert(argc == 0);
    sqlite3_int64 count = sqlite3_changes64(db);
    assert(sqlite3_changes(db) == count);
    sqlite3_result_int64(ctx, count);
}

static void check_callback_changes(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_create_function(db, "callback_changes", 0, SQLITE_UTF8, db,
                                   callback_changes, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_exec(db,
        "CREATE TABLE src(id INTEGER PRIMARY KEY, n);"
        "CREATE TABLE child(n); CREATE TABLE audit(n);"
        "INSERT INTO src VALUES (1,NULL),(2,NULL),(3,NULL);"
        "CREATE TRIGGER tr AFTER UPDATE ON src BEGIN "
        "  INSERT INTO child VALUES (1),(2),(3);"
        "  INSERT INTO audit VALUES (callback_changes());"
        "END;"
        "INSERT INTO child VALUES (1),(2);"
        "UPDATE src SET n=callback_changes();",
        NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_changes64(db) == 3);
    assert(sqlite3_prepare_v2(db,
        "SELECT src.n, audit.n FROM src JOIN audit ON src.id=audit.rowid ORDER BY src.id;",
        -1, &stmt, NULL) == SQLITE_OK);
    for (int i = 0; i < 3; i++) {
        assert(sqlite3_step(stmt) == SQLITE_ROW);
        assert(sqlite3_column_int(stmt, 0) == 2);
        assert(sqlite3_column_int(stmt, 1) == 3);
    }
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static int deny_delete(void *arg, int action, const char *table, const char *unused,
                       const char *schema, const char *context) {
    (void)unused;
    (void)context;
    if (action == SQLITE_DELETE) {
        assert(strcmp(table, "audit") == 0 && strcmp(schema, "main") == 0);
        ++*(int *)arg;
        return SQLITE_DENY;
    }
    return SQLITE_OK;
}

static int count_commit(void *arg) {
    ++*(int *)arg;
    return 0;
}

static void update_row(void *arg, int op, const char *schema, const char *table, sqlite3_int64 rowid) {
    assert(op == SQLITE_INSERT && rowid == 1);
    assert(strcmp(schema, "main") == 0 && strcmp(table, "audit") == 0);
    ++*(int *)arg;
}

static int interrupt_progress(void *arg) {
    ++*(int *)arg;
    return 1;
}

static void add_to_sum(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    assert(argc == 1);
    sqlite3_int64 *sum = sqlite3_aggregate_context(ctx, sizeof(*sum));
    if (sum) {
        *sum += sqlite3_value_int64(argv[0]);
    }
}

static void finish_sum(sqlite3_context *ctx) {
    sqlite3_int64 *sum = sqlite3_aggregate_context(ctx, 0);
    if (sum) {
        sqlite3_result_int64(ctx, *sum);
    } else {
        sqlite3_result_null(ctx);
    }
}

static void check_exec_and_callbacks(void) {
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    int calls = 0, commits = 0, updates = 0, deletes = 0, progress = 0;
    char *message = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE audit(n);", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_create_function(db, "echo_int", 1, SQLITE_UTF8, &calls, echo, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_commit_hook(db, count_commit, &commits) == NULL);
    assert(sqlite3_update_hook(db, update_row, &updates) == NULL);
    assert(sqlite3_exec(db, "SELECT echo_int(42) answer, NULL;", abort_row, db, &message) == SQLITE_ABORT);
    assert(calls == 1 && commits == 1 && updates == 1);
    assert(message != NULL && strcmp(message, "query aborted") == 0);
    sqlite3_free(message);
    assert(sqlite3_commit_hook(db, NULL, NULL) == &commits);
    assert(sqlite3_update_hook(db, NULL, NULL) == &updates);

    assert(sqlite3_set_authorizer(db, deny_delete, &deletes) == SQLITE_OK);
    assert(sqlite3_exec(db, "DELETE FROM audit;", NULL, NULL, &message) == SQLITE_AUTH);
    assert(deletes == 1 && strcmp(message, "not authorized") == 0);
    sqlite3_free(message);
    assert(sqlite3_set_authorizer(db, NULL, NULL) == SQLITE_OK);

    sqlite3_progress_handler(db, 1, interrupt_progress, &progress);
    assert(sqlite3_exec(db, "SELECT n FROM audit;", NULL, NULL, &message) == SQLITE_INTERRUPT);
    assert(progress > 0 && strcmp(message, "interrupted") == 0);
    sqlite3_free(message);
    sqlite3_progress_handler(db, 0, NULL, NULL);

    assert(sqlite3_exec(db, "INSERT INTO audit VALUES(5);", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_create_function(db, "host_sum", 1, SQLITE_UTF8, NULL, NULL, add_to_sum, finish_sum) == SQLITE_OK);
    assert(sqlite3_prepare_v2(db, "SELECT host_sum(n) FROM audit;", -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int64(stmt, 0) == 12);
    assert(sqlite3_reset(stmt) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int64(stmt, 0) == 12);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    unsigned int version;
    assert(sqlite3_file_control(db, "main", SQLITE_FCNTL_DATA_VERSION, &version) == SQLITE_OK);
    assert(sqlite3_file_control(db, "missing", SQLITE_FCNTL_DATA_VERSION, &version) == SQLITE_ERROR);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_backup_api(void) {
    sqlite3 *source = NULL, *destination = NULL;
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_open(":memory:", &source) == SQLITE_OK);
    assert(sqlite3_open(":memory:", &destination) == SQLITE_OK);
    assert(sqlite3_exec(source, "CREATE TABLE t(x); INSERT INTO t VALUES(71);", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_backup_init(source, "main", source, "main") == NULL);
    assert(sqlite3_errcode(source) == SQLITE_ERROR);
    sqlite3_backup *backup = sqlite3_backup_init(destination, "main", source, "main");
    assert(backup != NULL);
    assert(sqlite3_backup_step(backup, 1) == SQLITE_OK);
    assert(sqlite3_backup_pagecount(backup) >= 2 && sqlite3_backup_remaining(backup) >= 1);
    assert(sqlite3_close(source) == SQLITE_BUSY);
    assert(sqlite3_close_v2(source) == SQLITE_OK);
    assert(sqlite3_backup_step(backup, -1) == SQLITE_DONE);
    assert(sqlite3_backup_remaining(backup) == 0);
    assert(sqlite3_backup_finish(backup) == SQLITE_OK);
    assert(sqlite3_prepare_v2(destination, "SELECT x FROM t", -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 71);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_close(destination) == SQLITE_OK);
}

static char *format_from_va_list(const char *format, ...) {
    va_list args;
    va_start(args, format);
    char *result = sqlite3_vmprintf(format, args);
    va_end(args);
    return result;
}

static void check_variadic_api(void) {
    char buffer[10];
    char unterminated[] = {'a', '\''};
    int count = -1;
    assert(sqlite3_snprintf(sizeof(buffer), buffer, "%.*q/%lld%n", 2, unterminated, 4294967296LL, &count)
           == buffer);
    assert(strcmp(buffer, "a''/42949") == 0 && count == 9);
    char *part = sqlite3_mprintf("%Q", "test's");
    assert(part != NULL);
    char *text = format_from_va_list("%z: %.1f %d %d %d %d %d %d", part, 1.5, 1, 2, 3, 4, 5, 6);
    assert(text != NULL && strcmp(text, "'test''s': 1.5 1 2 3 4 5 6") == 0);
    sqlite3_free(text);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_PENDING_BYTE, 0u) == 0x40000000);

    sqlite3 *db = NULL;
    int enabled = -1;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_FKEY, 1, &enabled) == SQLITE_OK);
    assert(enabled == 1);
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_FKEY, 0, NULL) == SQLITE_OK);
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_FKEY, -1, &enabled) == SQLITE_OK);
    assert(enabled == 0);

    int digits = -1;
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_FP_DIGITS, 17, &digits) == SQLITE_ERROR);
    assert(digits == -1);

    sqlite3_limit(db, SQLITE_LIMIT_LENGTH, 64);
    sqlite3_str *str = sqlite3_str_new(db);
    char format[65 + sizeof("%n")];
    memset(format, 'x', sizeof(format) - sizeof("%n"));
    memcpy(format + sizeof(format) - sizeof("%n"), "%n", sizeof("%n"));
    int after = -1;
    sqlite3_str_appendf(str, format, &after);
    assert(after == 0 && sqlite3_str_errcode(str) == SQLITE_TOOBIG);
    assert(sqlite3_str_finish(str) == NULL);

    str = sqlite3_str_new(db);
    sqlite3_str_appendall(str, "pre");
    int before = -1;
    after = -1;
    sqlite3_str_appendf(str, "%d%n%*s%.*n", 42, &before, 64, "", 3, &after);
    assert(before == 5 && after == 0 && sqlite3_str_length(str) == 0);
    assert(sqlite3_str_errcode(str) == SQLITE_TOOBIG && sqlite3_str_finish(str) == NULL);

    str = sqlite3_str_new(db);
    after = -1;
    sqlite3_str_appendf(str, "%.1100000000d%n", 1, &after);
    assert(after == -1 && sqlite3_str_errcode(str) == SQLITE_TOOBIG);
    assert(sqlite3_str_finish(str) == NULL);

    str = sqlite3_str_new(db);
    after = -1;
    sqlite3_str_appendf(str, "%.*d%n", 128, 1, &after);
    assert(after == -1 && sqlite3_str_errcode(str) == SQLITE_TOOBIG);
    assert(sqlite3_str_finish(str) == NULL);

    str = sqlite3_str_new(db);
    after = -1;
    sqlite3_str_appendf(str, "%*s%n", 1100000000, "", &after);
    assert(after == 0 && sqlite3_str_errcode(str) == SQLITE_TOOBIG);
    assert(sqlite3_str_finish(str) == NULL);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static int equal_collation(void *arg, int na, const void *a, int nb, const void *b) {
    (void)arg;
    assert(na == 1 && nb == 1 && memcmp(a, b, 1) != 0);
    return 0;
}

static void count_collation_release(void *arg) {
    ++*(int *)arg;
}

static void supply_collation(void *arg, sqlite3 *db, int encoding, const char *name) {
    ++*(int *)arg;
    assert(encoding == SQLITE_UTF8 && strcmp(name, "equal_text") == 0);
    assert(sqlite3_create_collation(db, name, encoding, NULL, equal_collation) == SQLITE_OK);
}

struct TraceCheck {
    sqlite3 *db;
    sqlite3_stmt *stmt;
    unsigned seen;
};

static int trace_callback(unsigned type, void *arg, void *subject, void *detail) {
    struct TraceCheck *trace = arg;
    if (type == SQLITE_TRACE_CLOSE) {
        assert(subject == trace->db && detail == NULL);
    } else {
        sqlite3_stmt *stmt = subject;
        assert(stmt != NULL && sqlite3_db_handle(stmt) == trace->db);
        assert(strncmp(sqlite3_sql(stmt), "SELECT ", 7) == 0);
        if (type == SQLITE_TRACE_STMT) {
            assert(strncmp((const char *)detail, "SELECT ", 7) == 0);
            assert(sqlite3_column_count(stmt) == 1);
            trace->stmt = stmt;
        } else {
            assert(stmt == trace->stmt);
            assert((detail == NULL) == (type == SQLITE_TRACE_ROW));
        }
    }
    trace->seen |= type;
    return 0;
}

static int wal_callback(void *arg, sqlite3 *db, const char *schema, int frames) {
    assert(arg == db && strcmp(schema, "main") == 0 && frames > 0);
    return SQLITE_OK;
}

static void check_connection_hooks(void) {
    struct TraceCheck trace = {0};
    int collation_calls = 0;
    int releases[3] = {0};
    assert(sqlite3_open(":memory:", &trace.db) == SQLITE_OK);
    assert(sqlite3_create_collation_v2(trace.db, "owned", SQLITE_UTF8, &releases[0],
                                       equal_collation, count_collation_release) == SQLITE_OK);
    assert(sqlite3_create_collation_v2(trace.db, "owned", 0, &releases[1],
                                       equal_collation, count_collation_release) == SQLITE_MISUSE);
    assert(releases[0] == 0 && releases[1] == 0);
    assert(sqlite3_create_collation_v2(trace.db, "owned", SQLITE_UTF8, &releases[2],
                                       equal_collation, count_collation_release) == SQLITE_OK);
    assert(releases[0] == 1 && releases[2] == 0);
    assert(sqlite3_collation_needed(trace.db, &collation_calls, supply_collation) == SQLITE_OK);
    sqlite3_wal_hook(trace.db, wal_callback, trace.db);
    assert(sqlite3_wal_hook(trace.db, NULL, NULL) == trace.db);
    unsigned mask = SQLITE_TRACE_STMT | SQLITE_TRACE_ROW | SQLITE_TRACE_PROFILE | SQLITE_TRACE_CLOSE;
    assert(sqlite3_trace_v2(trace.db, mask, trace_callback, &trace) == SQLITE_OK);
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(trace.db, "SELECT 'a' COLLATE equal_text = 'b';", -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 1);
    assert(trace.stmt == stmt);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_exec(trace.db, "SELECT 2;", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_close(trace.db) == SQLITE_OK);
    assert(trace.seen == mask && collation_calls == 1);
    assert(releases[0] == 1 && releases[1] == 0 && releases[2] == 1);
}

static int deny_page_count(void *arg, int action, const char *name, const char *value,
                           const char *schema, const char *context) {
    (void)value;
    (void)context;
    if (action == SQLITE_PRAGMA && strcmp(name, "page_count") == 0) {
        assert(strcmp(schema, "main") == 0);
        ++*(int *)arg;
        return SQLITE_DENY;
    }
    return SQLITE_OK;
}

static void check_blob_and_image(void) {
    sqlite3 *db = NULL, *clone = NULL;
    sqlite3_blob *blob = NULL;
    char bytes[4] = {0};
    sqlite3_int64 size;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE t(b); INSERT INTO t VALUES(x'616263'), (x'646566');",
                       NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_blob_open(db, "main", "t", "b", 1, 1, &blob) == SQLITE_OK);
    assert(sqlite3_blob_bytes(blob) == 3 && sqlite3_close(db) == SQLITE_BUSY);
    assert(sqlite3_blob_read(blob, bytes, 3, 0) == SQLITE_OK && strcmp(bytes, "abc") == 0);
    assert(sqlite3_blob_reopen(blob, 2) == SQLITE_OK);
    assert(sqlite3_blob_write(blob, "X", 1, 1) == SQLITE_OK);
    assert(sqlite3_blob_read(blob, bytes, 3, 1) == SQLITE_ERROR);
    assert(sqlite3_blob_read(blob, bytes, 3, 0) == SQLITE_OK && strcmp(bytes, "dXf") == 0);
    assert(sqlite3_blob_close(blob) == SQLITE_OK);

    int denied = 0;
    assert(sqlite3_set_authorizer(db, deny_page_count, &denied) == SQLITE_OK);
    assert(sqlite3_serialize(db, "main", &size, 0) == NULL && size == -1 && denied == 1);
    assert(sqlite3_set_authorizer(db, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_serialize(db, NULL, &size, SQLITE_SERIALIZE_NOCOPY) == NULL && size > 0);
    unsigned char *data = sqlite3_serialize(db, NULL, &size, 0);
    assert(data != NULL && size > 0 && memcmp(data, "SQLite format 3", 15) == 0);
    assert(sqlite3_open(":memory:", &clone) == SQLITE_OK);
    assert(sqlite3_deserialize(clone, NULL, data, size, size, 0) == SQLITE_OK);
    assert(sqlite3_serialize(clone, "main", NULL, SQLITE_SERIALIZE_NOCOPY) == data);
    assert(sqlite3_close(db) == SQLITE_OK);

    assert(sqlite3_blob_open(clone, NULL, "t", "b", 2, 1, &blob) == SQLITE_OK);
    assert(sqlite3_blob_read(blob, bytes, 3, 0) == SQLITE_OK && strcmp(bytes, "dXf") == 0);
    assert(sqlite3_blob_write(blob, "Y", 1, 1) == SQLITE_OK);
    assert(sqlite3_blob_close(blob) == SQLITE_OK);
    assert(sqlite3_serialize(clone, NULL, NULL, SQLITE_SERIALIZE_NOCOPY) == data);
    assert(sqlite3_blob_open(clone, NULL, "t", "b", 2, 0, &blob) == SQLITE_OK);
    assert(sqlite3_close_v2(clone) == SQLITE_OK);
    assert(sqlite3_blob_read(blob, bytes, 3, 0) == SQLITE_OK && strcmp(bytes, "dYf") == 0);
    assert(sqlite3_blob_close(blob) == SQLITE_OK);
    sqlite3_free(data);
}

static int auto_calls;

static int auto_probe(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)error;
    assert(api != NULL && api->normalized_sql == NULL);
    assert(api->libversion_number() == SQLITE_VERSION_NUMBER);
    assert(api->incomplete("SELECT 1;") == 0);
    ++auto_calls;
    return api->exec(db, "CREATE TABLE abi_automatic(x); INSERT INTO abi_automatic VALUES(31)",
                     NULL, NULL, NULL);
}

static int auto_reject(sqlite3 *db, char **error, const sqlite3_api_routines *api) {
    (void)db;
    *error = api->mprintf("automatic rejection");
    return SQLITE_ERROR;
}

static int read_int(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    int result = sqlite3_column_int(stmt, 0);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    return result;
}

struct aggregate_probe {
    sqlite3 *db;
    int steps;
    int finals;
};

static void nested_sum_step(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    struct aggregate_probe *probe = sqlite3_user_data(ctx);
    ++probe->steps;
    assert(argc == 1);
    sqlite3_int64 *sum = sqlite3_aggregate_context(ctx, sizeof(*sum));
    assert(sum != NULL);
    *sum += sqlite3_value_int64(argv[0]) + read_int(probe->db, "SELECT 2");
}

static void nested_sum_final(sqlite3_context *ctx) {
    struct aggregate_probe *probe = sqlite3_user_data(ctx);
    ++probe->finals;
    sqlite3_int64 *sum = sqlite3_aggregate_context(ctx, 0);
    sqlite3_result_int64(ctx, (sum ? *sum : 0) + read_int(probe->db, "SELECT 4"));
}

static void check_reentrant_aggregate(void) {
    struct aggregate_probe probe = {0};
    assert(sqlite3_open(":memory:", &probe.db) == SQLITE_OK);
    assert(sqlite3_create_function(probe.db, "nested_sum", 1, SQLITE_UTF8, &probe,
                                   NULL, nested_sum_step, nested_sum_final) == SQLITE_OK);
    assert(read_int(probe.db, "WITH t(n) AS (VALUES (7),(11)) SELECT nested_sum(n) FROM t") == 26);
    assert(probe.steps == 2 && probe.finals == 1);
    assert(sqlite3_exec(probe.db,
        "WITH t(n) AS (VALUES(3),(-9223372036854775808)) SELECT nested_sum(abs(n)) FROM t",
        NULL, NULL, NULL) == SQLITE_ERROR);
    assert(probe.steps == 3 && probe.finals == 2);
    assert(sqlite3_close(probe.db) == SQLITE_OK);
}

static void subtract_from_sum(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    assert(argc == 1);
    sqlite3_int64 *sum = sqlite3_aggregate_context(ctx, 0);
    assert(sum != NULL);
    *sum -= sqlite3_value_int64(argv[0]);
}

static void check_additional_exports(void) {
    const uint16_t name[] = {':','m','e','m','o','r','y',':',0};
    const uint16_t sql[] = {'S','E','L','E','C','T',' ','4','2',';',' ','-', '-',0};
    const uint16_t complete[] = {'S','E','L','E','C','T',' ','4','2',';',0};
    const void *tail = NULL;
    sqlite3 *db = NULL;
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_complete16(complete) == 1);
    assert(sqlite3_complete16(sql) == sqlite3_complete("SELECT 42; --"));
    assert(sqlite3_strglob("test[1-3]", "test3") == 0);
    assert(sqlite3_strglob("test[1-3]", "Test3") != 0);
    assert(sqlite3_strlike("TEST!_%", "test_value", '!') == 0);
    assert(sqlite3_strlike("TEST!_%", "test-value", '!') != 0);
    assert(sqlite3_open16(name, &db) == SQLITE_OK);
    sqlite3_mutex *mutex = sqlite3_db_mutex(db);
    assert(mutex != NULL);
    assert(sqlite3_mutex_try(mutex) == SQLITE_OK);
    assert(sqlite3_prepare16_v2(db, sql, -1, &stmt, &tail) == SQLITE_OK);
    assert(tail == sql + 10);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 42);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    sqlite3_mutex_leave(mutex);

    assert(sqlite3_get_autocommit(db));
    assert(sqlite3_exec(db, "BEGIN", NULL, NULL, NULL) == SQLITE_OK);
    assert(!sqlite3_get_autocommit(db));
    assert(sqlite3_exec(db, "ROLLBACK", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_get_autocommit(db));

    char **table = NULL;
    int rows, cols;
    assert(sqlite3_get_table(db, "SELECT 'x' AS a, NULL AS b UNION ALL SELECT '', 5",
                             &table, &rows, &cols, NULL) == SQLITE_OK);
    assert(rows == 2 && cols == 2);
    assert(strcmp(table[0], "a") == 0 && strcmp(table[1], "b") == 0);
    assert(strcmp(table[2], "x") == 0 && table[3] == NULL);
    assert(strcmp(table[4], "") == 0 && strcmp(table[5], "5") == 0);
    sqlite3_free_table(table);

    assert(sqlite3_create_window_function(db, "moving_sum", 1, SQLITE_UTF8, NULL,
               add_to_sum, finish_sum, finish_sum, subtract_from_sum, NULL) == SQLITE_OK);
    assert(sqlite3_prepare_v2(db, "WITH t(n) AS (VALUES(3),(7),(11)) "
           "SELECT moving_sum(n) OVER (ORDER BY n ROWS 1 PRECEDING) FROM t", -1, &stmt, NULL) == SQLITE_OK);
    int expected[] = {3, 10, 18};
    for (size_t i = 0; i < sizeof(expected) / sizeof(*expected); ++i) {
        assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == expected[i]);
    }
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_compileoption_used("SQLITE_ENABLE_FTS5"));
    assert(!sqlite3_compileoption_used("SQLITE_ENABLE_NORMALIZE"));
    assert(sqlite3_compileoption_get(-1) == NULL);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_file_control(const char *prefix) {
    sqlite3 *db = NULL;
    char *filename = sqlite3_mprintf("%s-db", prefix);
    assert(filename != NULL);
    int fd = open(filename, O_WRONLY | O_CREAT | O_EXCL, 0600);
    assert(fd >= 0);
    assert(close(fd) == 0);
    assert(sqlite3_open(filename, &db) == SQLITE_OK);
    int persist = -1;
    assert(sqlite3_file_control(db, NULL, SQLITE_FCNTL_PERSIST_WAL, &persist) == SQLITE_OK);
    assert(persist == 0);
    persist = 1;
    assert(sqlite3_file_control(db, "main", SQLITE_FCNTL_PERSIST_WAL, &persist) == SQLITE_OK);
    persist = -1;
    assert(sqlite3_file_control(db, "main", SQLITE_FCNTL_PERSIST_WAL, &persist) == SQLITE_OK);
    assert(persist == 1);
    assert(sqlite3_file_control(db, "missing", SQLITE_FCNTL_PERSIST_WAL, &persist) == SQLITE_ERROR);
    assert(sqlite3_file_control(db, "missing", 9999, NULL) == SQLITE_ERROR);
    assert(sqlite3_file_control(db, "main", 9999, NULL) == SQLITE_NOTFOUND);
    char *vfs = NULL;
    assert(sqlite3_file_control(db, "main", SQLITE_FCNTL_VFSNAME, &vfs) == SQLITE_OK);
    assert(vfs != NULL && vfs[0] != '\0');
    sqlite3_vfs *active = NULL;
    assert(sqlite3_file_control(db, "main", SQLITE_FCNTL_VFS_POINTER, &active) == SQLITE_OK);
    assert(active == sqlite3_vfs_find(vfs));
    sqlite3_free(vfs);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(remove(filename) == 0);
    sqlite3_free(filename);
}

static sqlite3_vfs *base_vfs;
static int vfs_main_opens;
static enum { RETAIN_SHM, DOWNGRADE_SHM, CLEAR_SHM_MAP } vfs_shm;
static const sqlite3_io_methods *base_file_methods;
static sqlite3_io_methods forwarding_file_methods;

struct FileControlCheck {
    sqlite3 *db;
    const char *errmsg;
    int errcode;
    int autocommit;
    sqlite3_int64 total;
    sqlite3_int64 rowid;
    int readonly;
    int result;
};

static int forwarding_control(sqlite3_file *file, int op, void *arg) {
    if (op == 9999) {
        struct FileControlCheck *check = arg;
        assert(sqlite3_errcode(check->db) == check->errcode);
        assert(strcmp(sqlite3_errmsg(check->db), check->errmsg) == 0);
        const uint16_t *message = sqlite3_errmsg16(check->db);
        assert(message != NULL);
        for (size_t i = 0; i <= strlen(check->errmsg); i++) {
            assert(message[i] == (unsigned char)check->errmsg[i]);
        }
        assert(sqlite3_get_autocommit(check->db) == check->autocommit);
        assert(sqlite3_total_changes(check->db) == check->total);
        assert(sqlite3_total_changes64(check->db) == check->total);
        assert(sqlite3_last_insert_rowid(check->db) == check->rowid);
        assert(sqlite3_db_readonly(check->db, "MAIN") == check->readonly);
        assert(sqlite3_db_readonly(check->db, "missing") == -1);
        check->result = 0x514;
        return SQLITE_OK;
    }
    return base_file_methods->xFileControl(file, op, arg);
}

static int forwarding_open(sqlite3_vfs *vfs, const char *name, sqlite3_file *file,
                           int flags, int *out_flags) {
    assert(vfs == sqlite3_vfs_find("abi-forwarding"));
    if (flags & SQLITE_OPEN_MAIN_DB) {
        const char *probe = sqlite3_uri_parameter(name, "probe");
        assert(probe != NULL && strcmp(probe, "kept") == 0);
        vfs_main_opens++;
    }
    int rc = base_vfs->xOpen(base_vfs, name, file, flags, out_flags);
    if (rc == SQLITE_OK && (flags & SQLITE_OPEN_MAIN_DB)) {
        base_file_methods = file->pMethods;
        forwarding_file_methods = *base_file_methods;
        forwarding_file_methods.xFileControl = forwarding_control;
        if (vfs_shm == DOWNGRADE_SHM) {
            forwarding_file_methods.iVersion = 1;
            forwarding_file_methods.xShmMap = NULL;
            forwarding_file_methods.xShmLock = NULL;
            forwarding_file_methods.xShmBarrier = NULL;
            forwarding_file_methods.xShmUnmap = NULL;
        } else if (vfs_shm == CLEAR_SHM_MAP) {
            assert(forwarding_file_methods.iVersion >= 2);
            assert(forwarding_file_methods.xShmMap != NULL);
            forwarding_file_methods.xShmMap = NULL;
        }
        file->pMethods = &forwarding_file_methods;
    }
    return rc;
}

static void check_vfs_registry(const char *prefix) {
    base_vfs = sqlite3_vfs_find(NULL);
    assert(base_vfs != NULL && sqlite3_vfs_find(base_vfs->zName) == base_vfs);
    sqlite3_vfs forwarding = *base_vfs;
    forwarding.zName = "abi-forwarding";
    forwarding.xOpen = forwarding_open;
    assert(sqlite3_vfs_register(&forwarding, 1) == SQLITE_OK);
    assert(sqlite3_vfs_find(NULL) == &forwarding);

    char *filename = sqlite3_mprintf("%s-db", prefix);
    char *uri = sqlite3_mprintf("file:%s?probe=kept", filename);
    assert(filename != NULL && uri != NULL);
    sqlite3 *db = NULL;
    assert(sqlite3_open_v2(uri, &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_URI |
                           SQLITE_OPEN_FULLMUTEX, forwarding.zName) == SQLITE_OK);
    assert(vfs_main_opens == 1);
    sqlite3_vfs *active = NULL;
    assert(sqlite3_file_control(db, NULL, SQLITE_FCNTL_VFS_POINTER, &active) == SQLITE_OK);
    assert(active == &forwarding);
    assert(sqlite3_exec(db, "SELECT * FROM missing_vfs_table", NULL, NULL, NULL) == SQLITE_ERROR);
    struct FileControlCheck custom = {db, "no such table: missing_vfs_table", SQLITE_ERROR, 1, 0, 0, 0, 0};
    assert(sqlite3_file_control(db, NULL, 9999, &custom) == SQLITE_OK && custom.result == 0x514);
    assert(sqlite3_exec(db, "BEGIN", NULL, NULL, NULL) == SQLITE_OK);
    custom = (struct FileControlCheck){db, "not an error", SQLITE_OK, 0, 0, 0, 0, 0};
    assert(sqlite3_file_control(db, NULL, 9999, &custom) == SQLITE_OK && custom.result == 0x514);
    assert(sqlite3_exec(db, "ROLLBACK", NULL, NULL, NULL) == SQLITE_OK);
    sqlite3_stmt *mode = NULL;
    assert(sqlite3_prepare_v2(db, "PRAGMA journal_mode=WAL", -1, &mode, NULL) == SQLITE_OK);
    assert(sqlite3_step(mode) == SQLITE_ROW);
    assert(strcmp((const char *)sqlite3_column_text(mode, 0), "wal") == 0);
    assert(sqlite3_finalize(mode) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE v(x); INSERT INTO v(rowid,x) VALUES (37,42)", NULL, NULL, NULL) == SQLITE_OK);
    assert(read_int(db, "SELECT x FROM v") == 42);
    custom = (struct FileControlCheck){db, "not an error", SQLITE_OK, 1, 1, 37, 0, 0};
    assert(sqlite3_file_control(db, NULL, 9999, &custom) == SQLITE_OK && custom.result == 0x514);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(sqlite3_open_v2(uri, &db, SQLITE_OPEN_READONLY | SQLITE_OPEN_URI, forwarding.zName) == SQLITE_OK);
    assert(vfs_main_opens == 2);
    custom = (struct FileControlCheck){db, "not an error", SQLITE_OK, 1, 0, 0, 1, 0};
    assert(sqlite3_file_control(db, NULL, 9999, &custom) == SQLITE_OK && custom.result == 0x514);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(remove(filename) == 0);
    for (vfs_shm = DOWNGRADE_SHM; vfs_shm <= CLEAR_SHM_MAP; ++vfs_shm) {
        assert(sqlite3_open_v2(uri, &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_URI,
                               forwarding.zName) == SQLITE_OK);
        assert(vfs_main_opens == (int)vfs_shm + 2);
        assert(sqlite3_prepare_v2(db, "PRAGMA journal_mode=WAL", -1, &mode, NULL) == SQLITE_OK);
        assert(sqlite3_step(mode) == SQLITE_ROW);
        assert(strcmp((const char *)sqlite3_column_text(mode, 0), "delete") == 0);
        assert(sqlite3_finalize(mode) == SQLITE_OK);
        assert(sqlite3_close(db) == SQLITE_OK);
        assert(remove(filename) == 0);
    }
    vfs_shm = RETAIN_SHM;
    assert(sqlite3_vfs_unregister(&forwarding) == SQLITE_OK);
    assert(sqlite3_vfs_find(forwarding.zName) == NULL && sqlite3_vfs_find(NULL) == base_vfs);
    sqlite3_free(uri);
    sqlite3_free(filename);
}

static void check_sql_extension(const char *path) {
    sqlite3 *db = NULL;
    char *error = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    char *sql = sqlite3_mprintf("SELECT load_extension(%Q)", path);
    assert(sql != NULL);
    assert(sqlite3_exec(db, sql, NULL, NULL, &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "not authorized") == 0);
    sqlite3_free(error);
    int enabled = 0;
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION, 1, &enabled) == SQLITE_OK);
    assert(enabled == 1);
    assert(sqlite3_exec(db, sql, NULL, NULL, &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "not authorized") == 0);
    sqlite3_free(error);
    assert(sqlite3_enable_load_extension(db, 1) == SQLITE_OK);
    char *rejected = sqlite3_mprintf("SELECT load_extension(%Q, 'abi_reject')", path);
    assert(rejected != NULL);
    assert(sqlite3_exec(db, rejected, NULL, NULL, &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "error during initialization: extension rejected: 17") == 0);
    sqlite3_free(error);
    sqlite3_free(rejected);
    assert(sqlite3_exec(db, sql, NULL, NULL, &error) == SQLITE_OK && error == NULL);
    sqlite3_free(sql);
    assert(read_int(db, "SELECT abi_add_one(41)") == 42);
    assert(read_int(db, "SELECT hex(abi_string()) = '780079'") == 1);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void check_extensions(const char *path) {
    sqlite3 *db = NULL;
    char *error = NULL;
    assert(sqlite3_auto_extension((void (*)(void))auto_probe) == SQLITE_OK);
    assert(sqlite3_auto_extension((void (*)(void))auto_probe) == SQLITE_OK);
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(auto_calls == 1 && read_int(db, "SELECT x FROM abi_automatic") == 31);
    assert(sqlite3_cancel_auto_extension((void (*)(void))auto_probe) == 1);
    assert(sqlite3_cancel_auto_extension((void (*)(void))auto_probe) == 0);

    assert(sqlite3_load_extension(db, path, NULL, &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "not authorized") == 0);
    sqlite3_free(error);
    assert(sqlite3_enable_load_extension(db, 1) == SQLITE_OK);
    assert(sqlite3_load_extension(db, path, "abi_reject", &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "error during initialization: extension rejected: 17") == 0);
    sqlite3_free(error);
    assert(sqlite3_load_extension(db, path, NULL, &error) == SQLITE_OK);
    assert(error == NULL && read_int(db, "SELECT abi_add_one(41)") == 42);
    assert(read_int(db, "SELECT 'left' COLLATE abi_equal_text = 'right'") == 1);
    const char *main_name = sqlite3_db_name(db, 0);
    assert(main_name != NULL && strcmp(main_name, "main") == 0);
    assert(sqlite3_db_name(db, -1) == NULL && sqlite3_db_name(db, 2) == NULL);
    assert(sqlite3_db_name(db, 0) == main_name);
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, "SELECT abi_blob()", -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_type(stmt, 0) == SQLITE_BLOB);
    assert(sqlite3_column_bytes(stmt, 0) == 3);
    assert(memcmp(sqlite3_column_blob(stmt, 0), "A\0B", 3) == 0);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_exec(db, "SELECT abi_utf16_error(0)", NULL, NULL, &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "\xce\xbb!") == 0);
    sqlite3_free(error);
    assert(sqlite3_exec(db, "SELECT abi_utf16_error(1)", NULL, NULL, &error) == SQLITE_ERROR);
    assert(error != NULL && strcmp(error, "\xce\xbb") == 0);
    sqlite3_free(error);
    assert(sqlite3_close(db) == SQLITE_OK);

    assert(sqlite3_auto_extension((void (*)(void))auto_reject) == SQLITE_OK);
    assert(sqlite3_open(":memory:", &db) == SQLITE_ERROR);
    assert(strcmp(sqlite3_errmsg(db), "automatic extension loading failed: automatic rejection") == 0);
    assert(sqlite3_close(db) == SQLITE_OK);
    sqlite3_reset_auto_extension();
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(auto_calls == 1);
    assert(sqlite3_close(db) == SQLITE_OK);
}

static void preupdate_probe(void *arg, sqlite3 *db, int op, const char *schema,
                            const char *table, sqlite3_int64 oldid, sqlite3_int64 newid) {
    sqlite3_value *old = NULL, *new = NULL, *id = NULL;
    assert(op == SQLITE_UPDATE && strcmp(schema, "main") == 0 && strcmp(table, "tracked") == 0);
    assert(oldid == 7 && newid == 8);
    assert(sqlite3_preupdate_count(db) == 2 && sqlite3_preupdate_depth(db) == 0);
    assert(sqlite3_preupdate_blobwrite(db) == -1);
    assert(sqlite3_preupdate_old(db, 1, &old) == SQLITE_OK);
    assert(sqlite3_preupdate_new(db, 1, &new) == SQLITE_OK);
    assert(sqlite3_preupdate_new(db, 0, &id) == SQLITE_OK);
    assert(sqlite3_value_int64(id) == newid);
    assert(strcmp((const char *)sqlite3_value_text(old), "before") == 0);
    assert(strcmp((const char *)sqlite3_value_text(new), "after") == 0);
    ++*(int *)arg;
}

static void check_preupdate(void) {
    sqlite3 *db = NULL;
    int calls = 0;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE tracked(id INTEGER PRIMARY KEY, value);"
                       "INSERT INTO tracked VALUES(7,'before')", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_preupdate_hook(db, preupdate_probe, &calls) == NULL);
    assert(sqlite3_exec(db, "UPDATE tracked SET id=8, value='after'", NULL, NULL, NULL) == SQLITE_OK);
    assert(calls == 1);
    assert(sqlite3_preupdate_hook(db, NULL, NULL) == &calls);
    assert(sqlite3_preupdate_count(db) == 0 && sqlite3_preupdate_blobwrite(db) == -1);
    assert(sqlite3_close(db) == SQLITE_OK);
}

typedef struct {
    int callbacks;
    int cursor_drops;
    int registration_drops;
} RtreeProbe;

static void rtree_cursor_drop(void *arg) {
    ++((RtreeProbe *)arg)->cursor_drops;
}

static void rtree_registration_drop(void *arg) {
    ++((RtreeProbe *)arg)->registration_drops;
}

static int rtree_geometry_probe(sqlite3_rtree_geometry *geometry, int ncoord,
                                sqlite3_rtree_dbl *coords, int *found) {
    assert(geometry->nParam == 1 && geometry->aParam[0] == 3.0 && ncoord == 2);
    ++*(int *)geometry->pContext;
    *found = coords[0] <= 3.0;
    return SQLITE_OK;
}

static int rtree_query_probe(sqlite3_rtree_query_info *query) {
    RtreeProbe *probe = query->pContext;
    assert(query->nParam == 1 && query->aParam[0] == 3.0 && query->nCoord == 2);
    assert(sqlite3_value_int(query->apSqlParam[0]) == 3);
    if (query->pUser == NULL) {
        query->pUser = probe;
        query->xDelUser = rtree_cursor_drop;
    } else {
        assert(query->pUser == probe);
    }
    ++probe->callbacks;
    query->eWithin = query->aCoord[0] <= 3.0 ? PARTLY_WITHIN : NOT_WITHIN;
    query->rScore = query->aCoord[0];
    return SQLITE_OK;
}

static void check_rtree_queries(void) {
    sqlite3 *db = NULL;
    RtreeProbe probe = {0};
    int geometry_calls = 0;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_rtree_query_callback(db, "probe", rtree_query_probe, &probe,
                                        rtree_registration_drop) == SQLITE_OK);
    assert(sqlite3_rtree_geometry_callback(db, "geom", rtree_geometry_probe,
                                           &geometry_calls) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE VIRTUAL TABLE spatial USING rtree(id, lo, hi);"
                       "INSERT INTO spatial VALUES(1,1,2),(2,4,5)", NULL, NULL, NULL) == SQLITE_OK);
    assert(read_int(db, "SELECT id FROM spatial WHERE id MATCH probe(3)") == 1);
    assert(probe.callbacks >= 2 && probe.cursor_drops == 1 && probe.registration_drops == 0);
    assert(read_int(db, "SELECT id FROM spatial WHERE id MATCH geom(3)") == 1);
    assert(geometry_calls >= 2);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(probe.registration_drops == 1);
}

static sqlite3_mutex_methods base_mutexes;
static int configured_mutex_inits;
static int configured_recursive_mutexes;
static int configured_vfs3_mutexes;

static int configured_mutex_init(void) {
    ++configured_mutex_inits;
    return base_mutexes.xMutexInit();
}

static sqlite3_mutex *configured_mutex_alloc(int kind) {
    if (kind == SQLITE_MUTEX_RECURSIVE) ++configured_recursive_mutexes;
    if (kind == SQLITE_MUTEX_STATIC_VFS3) ++configured_vfs3_mutexes;
    return base_mutexes.xMutexAlloc(kind);
}

static void check_mutex_configuration(void) {
    sqlite3_mutex_methods before;
    assert(sqlite3_config(SQLITE_CONFIG_GETMUTEX, &before) == SQLITE_OK);
    assert(before.xMutexAlloc == NULL);
    assert(sqlite3_initialize() == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_GETMUTEX, &before) == SQLITE_MISUSE);
    assert(sqlite3_shutdown() == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_GETMUTEX, &base_mutexes) == SQLITE_OK);
    assert(base_mutexes.xMutexAlloc && base_mutexes.xMutexInit);

    sqlite3_mutex_methods configured = base_mutexes;
    configured.xMutexAlloc = configured_mutex_alloc;
    configured.xMutexInit = configured_mutex_init;
    assert(sqlite3_config(SQLITE_CONFIG_MUTEX, &configured) == SQLITE_OK);
    memset(&configured, 0, sizeof(configured));
    assert(sqlite3_config(SQLITE_CONFIG_GETMUTEX, &configured) == SQLITE_OK);
    assert(configured.xMutexAlloc == configured_mutex_alloc);
    assert(configured.xMutexInit == configured_mutex_init);

    sqlite3 *db = NULL;
    assert(sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE |
                           SQLITE_OPEN_FULLMUTEX, NULL) == SQLITE_OK);
    sqlite3_mutex *mutex = sqlite3_db_mutex(db);
    assert(mutex && configured_mutex_inits > 0 && configured_recursive_mutexes > 0);
    sqlite3_mutex_enter(mutex);
    assert(sqlite3_mutex_try(mutex) == SQLITE_OK);
    sqlite3_mutex_leave(mutex);
    sqlite3_mutex_leave(mutex);
    assert(sqlite3_close(db) == SQLITE_OK);
    sqlite3_mutex *first = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_VFS3);
    assert(first && first == sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_VFS3));
    int allocations = configured_vfs3_mutexes;
    assert(sqlite3_shutdown() == SQLITE_OK);
    assert(sqlite3_initialize() == SQLITE_OK);
    assert(sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_VFS3));
    assert(configured_vfs3_mutexes > allocations);
    assert(sqlite3_shutdown() == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_MUTEX, &before) == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_GETMUTEX, &configured) == SQLITE_OK);
    assert(configured.xMutexAlloc == NULL);
}

static void check_caller_page_cache(void) {
    enum { SLOT_SIZE = 8192, SLOT_COUNT = 4 };
    static sqlite3_uint64 pool[SLOT_SIZE * SLOT_COUNT / sizeof(sqlite3_uint64)];
    memset(pool, 0xAB, sizeof(pool));
    assert(sqlite3_config(SQLITE_CONFIG_PAGECACHE, pool, SLOT_SIZE, SLOT_COUNT) == SQLITE_OK);
    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE cache_probe(x);"
                       "WITH rows(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM rows WHERE i<8)"
                       "INSERT INTO cache_probe SELECT zeroblob(3600) FROM rows",
                       NULL, NULL, NULL) == SQLITE_OK);
    int used, high;
    assert(sqlite3_status(SQLITE_STATUS_PAGECACHE_USED, &used, &high, 0) == SQLITE_OK);
    assert(used > 0 && used <= SLOT_COUNT);
    int overflow;
    assert(sqlite3_status(SQLITE_STATUS_PAGECACHE_OVERFLOW, &overflow, &high, 0) == SQLITE_OK);
    assert(overflow > 0);
    sqlite3_uint64 untouched = UINT64_C(0xABABABABABABABAB);
    int touched = 0;
    for (size_t i = 0; i < sizeof(pool) / sizeof(*pool); ++i) {
        if (pool[i] != untouched) touched = 1;
    }
    assert(touched);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(sqlite3_shutdown() == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_PAGECACHE, NULL, 0, 0) == SQLITE_OK);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    const char *version = sqlite3_libversion();
    if (version != sqlite3_version) {
        fputs("sqlite3_libversion() did not return sqlite3_version storage\n", stderr);
        return 1;
    }
    if (strcmp(version, SQLITE_VERSION) != 0) {
        fputs("sqlite3_version did not match SQLITE_VERSION\n", stderr);
        return 1;
    }
    if (sqlite3_libversion_number() != SQLITE_VERSION_NUMBER) {
        fputs("sqlite3_libversion_number() did not match SQLITE_VERSION_NUMBER\n", stderr);
        return 1;
    }
    const char *source_id = sqlite3_sourceid();
    if (source_id == NULL || strcmp(source_id, SQLITE_SOURCE_ID) != 0) {
        fputs("sqlite3_sourceid() did not match SQLITE_SOURCE_ID\n", stderr);
        return 1;
    }
    int cache_header_size = 0;
    assert(sqlite3_config(SQLITE_CONFIG_PCACHE_HDRSZ, &cache_header_size) == SQLITE_OK);
    assert(cache_header_size > 0);
    int (*volatile os_init_symbol)(void) = sqlite3_os_init;
    int (*volatile os_end_symbol)(void) = sqlite3_os_end;
    assert(os_init_symbol != NULL && os_end_symbol != NULL);
    check_mutex_configuration();
    check_caller_page_cache();
    assert(sqlite3_initialize() == SQLITE_OK);
    check_memory_api();
    check_deprecated_exports();
    check_extended_result_codes();
    check_diagnostic_text();
    check_statement_api();
    check_explain_and_client_data();
    check_compound_select_limit();
    check_json_render_respects_late_length_limit();
    check_sorter_handoff();
    check_byte_bindings();
    check_drop_column_spans_multiple_btree_pages();
    check_exec_and_callbacks();
    check_callback_changes();
    check_backup_api();
    check_variadic_api();
    check_connection_hooks();
    check_blob_and_image();
    check_reentrant_aggregate();
    check_additional_exports();
    check_file_control(argv[1]);
    check_vfs_registry(argv[1]);
    check_extensions(argv[1]);
    check_sql_extension(argv[1]);
    check_preupdate();
    check_rtree_queries();
    assert(sqlite3_temp_directory == NULL && sqlite3_data_directory == NULL);
    assert(sqlite3_shutdown() == SQLITE_OK);
    sqlite3_vfs unregistered = {0};
    assert(sqlite3_vfs_unregister(&unregistered) == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_SERIALIZED) == SQLITE_MISUSE);
    assert(sqlite3_shutdown() == SQLITE_OK);
    return 0;
}
