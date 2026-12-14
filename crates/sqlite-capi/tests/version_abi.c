/* C consumer of the generated public header and the Rust library. */
#include "generated/sqlite3.h"

#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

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
    sqlite3_free(block);
    assert(sqlite3_memory_used() == baseline);
    assert(sqlite3_memory_highwater(0) >= baseline + (sqlite3_int64)size);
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

int main(void) {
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
    assert(sqlite3_initialize() == SQLITE_OK);
    check_memory_api();
    check_statement_api();
    check_sorter_handoff();
    check_byte_bindings();
    check_exec_and_callbacks();
    check_backup_api();
    assert(sqlite3_shutdown() == SQLITE_OK);
    return 0;
}
