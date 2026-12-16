/* Run the same binding and pointer result regressions against the native and upstream builds. */
#include "sqlite3.h"

#include <assert.h>
#include <stddef.h>

struct probe {
    sqlite3 *db;
    int releases;
};

struct input {
    char byte;
    struct probe *probe;
    int order;
};

static void record_release(void *data) {
    struct input *input = data;
    assert(++input->probe->releases == input->order);
}

static void release_binding(void *data) {
    struct input *input = data;
    assert(sqlite3_get_autocommit(input->probe->db) == 1);
    record_release(data);
}

static void release_function(void *data) {
    struct input *input = data;
    assert(++input->probe->releases == 10);
}

static void has_empty_tag(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    assert(argc == 1);
    sqlite3_result_int(ctx, sqlite3_value_pointer(argv[0], "") == sqlite3_user_data(ctx));
}

static sqlite3_stmt *prepare(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    return stmt;
}

static void release_result(void *arg) {
    ++*(int *)arg;
}

static void make_pointer(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    sqlite3_result_pointer(ctx, sqlite3_user_data(ctx), NULL, release_result);
}

static void check_pointer(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    assert(argc == 1);
    int *releases = sqlite3_user_data(ctx);
    sqlite3_result_int(ctx, sqlite3_value_type(argv[0]) == SQLITE_NULL &&
                       sqlite3_value_pointer(argv[0], "") == releases && *releases == 0);
}

int main(void) {
    struct probe probe = {NULL, 0};
    struct input inputs[9];
    for (int i = 0; i < 9; ++i) {
        inputs[i] = (struct input){'x', &probe, i + 1};
    }

    assert(sqlite3_open_v2(":memory:", &probe.db, SQLITE_OPEN_READWRITE |
                           SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX, NULL) == SQLITE_OK);
    int result_releases = 0;
    assert(sqlite3_create_function(probe.db, "make_pointer", 0, SQLITE_UTF8, &result_releases,
                                   make_pointer, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_create_function(probe.db, "check_pointer", 1, SQLITE_UTF8, &result_releases,
                                   check_pointer, NULL, NULL) == SQLITE_OK);
    sqlite3_stmt *stmt = prepare(probe.db, "SELECT check_pointer(make_pointer())");
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 1);
    assert(sqlite3_finalize(stmt) == SQLITE_OK && result_releases == 1);

    stmt = prepare(probe.db, "SELECT ?1, ?2");
    sqlite3_stmt *source = prepare(probe.db, "SELECT 42");
    assert(sqlite3_step(source) == SQLITE_ROW);
    assert(sqlite3_bind_pointer(stmt, 1, &inputs[0], "probe", release_binding) == SQLITE_OK);
    assert(probe.releases == 0);
    assert(sqlite3_bind_int(stmt, 1, 7) == SQLITE_OK && probe.releases == 1);
    assert(sqlite3_bind_blob(stmt, 1, &inputs[1], 1, release_binding) == SQLITE_OK);
    assert(sqlite3_bind_value(stmt, 1, sqlite3_column_value(source, 0)) == SQLITE_OK);
    assert(probe.releases == 2);
    assert(sqlite3_bind_text(stmt, 1, &inputs[2].byte, 1, release_binding) == SQLITE_OK);
    assert(sqlite3_bind_pointer(stmt, 1, &inputs[5], "probe", release_binding) == SQLITE_OK);
    assert(probe.releases == 3);
    assert(sqlite3_bind_blob(stmt, 3, &inputs[3], 1, release_binding) == SQLITE_RANGE);
    assert(probe.releases == 4);
    assert(sqlite3_bind_pointer(stmt, 3, &inputs[4], "probe", release_binding) == SQLITE_RANGE);
    assert(probe.releases == 5);
    assert(sqlite3_bind_blob64(stmt, 2, &inputs[6], 1, release_binding) == SQLITE_OK);
    assert(sqlite3_finalize(stmt) == SQLITE_OK && probe.releases == 7);
    assert(sqlite3_finalize(source) == SQLITE_OK);

    assert(sqlite3_create_function_v2(probe.db, "has_empty_tag", 1, SQLITE_UTF8,
                                      &inputs[7], has_empty_tag, NULL, NULL,
                                      release_function) == SQLITE_OK);
    stmt = prepare(probe.db, "SELECT has_empty_tag(?1)");
    assert(sqlite3_bind_pointer(stmt, 1, &inputs[7], NULL, release_binding) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 1);
    assert(sqlite3_reset(stmt) == SQLITE_OK && probe.releases == 7);
    assert(sqlite3_clear_bindings(stmt) == SQLITE_OK && probe.releases == 8);

    assert(sqlite3_bind_pointer(stmt, 1, &inputs[8], NULL, record_release) == SQLITE_OK);
    assert(sqlite3_close_v2(probe.db) == SQLITE_OK && probe.releases == 8);
    assert(sqlite3_finalize(stmt) == SQLITE_OK && probe.releases == 10);
    return 0;
}
