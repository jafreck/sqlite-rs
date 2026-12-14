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
    assert(sqlite3_shutdown() == SQLITE_OK);
    return 0;
}
