/* Run the same public-API regressions against the native and upstream builds. */
#include "generated/sqlite3.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static void exec_ok(sqlite3 *db, const char *sql) {
    int rc = sqlite3_exec(db, sql, NULL, NULL, NULL);
    if (rc != SQLITE_OK) fprintf(stderr, "%s: %s\n", sql, sqlite3_errmsg(db));
    assert(rc == SQLITE_OK);
}

static sqlite3_stmt *prepare(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt = NULL;
    int rc = sqlite3_prepare_v2(db, sql, -1, &stmt, NULL);
    if (rc != SQLITE_OK) fprintf(stderr, "%s: %s\n", sql, sqlite3_errmsg(db));
    assert(rc == SQLITE_OK);
    return stmt;
}

static void check_prepare_error_offsets(sqlite3 *db) {
    sqlite3_stmt *stmt = NULL;
    const struct {
        const char *sql;
        int offset;
    } cases[] = {
        {"SELECT t.missing FROM t", 7},
        {"SELECT * FROM error_offset_view", -1},
        {"/* \xc3\xa9 */ SELECT missing_fn()", 16},
        {"SELECT * FROM missing_table", -1},
        {"@", 0},
    };
    exec_ok(db, "CREATE TEMP VIEW error_offset_view AS SELECT missing FROM t");
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        assert(sqlite3_prepare_v2(db, cases[i].sql, -1, &stmt, NULL) == SQLITE_ERROR);
        assert(stmt == NULL);
        assert(sqlite3_error_offset(db) == cases[i].offset);
    }
    stmt = prepare(db, "SELECT 1");
    assert(sqlite3_error_offset(db) == -1);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    exec_ok(db, "DROP VIEW error_offset_view");
}

static sqlite3_int64 current(sqlite3 *db, int op, int reset) {
    sqlite3_int64 value = -1, peak = -1;
    assert(sqlite3_db_status64(db, op, &value, &peak, reset) == SQLITE_OK);
    assert(peak == 0);
    return value;
}

static int has_module(sqlite3 *db, const char *name) {
    sqlite3_stmt *stmt = prepare(db, "PRAGMA module_list");
    int found = 0, rc;
    while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
        found |= strcmp((const char *)sqlite3_column_text(stmt, 0), name) == 0;
    }
    assert(rc == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    return found;
}

static void fail_returning(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    sqlite3_result_error(ctx, "abort", -1);
}

static void fail_with_misuse(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    sqlite3_result_error_code(ctx, SQLITE_MISUSE);
}

static void check_exec_misuse(void) {
    char sentinel = 0, *error = &sentinel;
    assert(sqlite3_exec(NULL, NULL, NULL, NULL, &error) == SQLITE_MISUSE);
    assert(error == &sentinel);

    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_create_function(db, "fail_with_misuse", 0, SQLITE_UTF8, NULL,
                                   fail_with_misuse, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_exec(db, "SELECT fail_with_misuse()", NULL, NULL, &error) == SQLITE_MISUSE);
    assert(error != NULL && error != &sentinel);
    char *owned_error = error;
    assert(sqlite3_exec(db, NULL, NULL, NULL, &error) == SQLITE_OK);
    assert(error == NULL);
    assert(strcmp(owned_error, "bad parameter or other API misuse") == 0);
    sqlite3_free(owned_error);

    sqlite3_stmt *stmt = prepare(db, "SELECT 1");
    assert(sqlite3_close_v2(db) == SQLITE_OK);
    error = &sentinel;
    assert(sqlite3_exec(db, NULL, NULL, NULL, &error) == SQLITE_MISUSE);
    assert(error == &sentinel);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

static void active_stmt_bytes(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    sqlite3_result_int64(ctx, current(sqlite3_context_db_handle(ctx), SQLITE_DBSTATUS_STMT_USED, 0));
}

static void count_collation_needed(void *arg, sqlite3 *db, int encoding, const char *name) {
    (void)db;
    (void)encoding;
    (void)name;
    ++*(int *)arg;
}

static void check_busy_commit(const char *path, sqlite3 *writer) {
    const char *begin[] = {"BEGIN IMMEDIATE", "SAVEPOINT outer"};
    const char *commit[] = {"COMMIT", "RELEASE outer"};
    sqlite3 *reader = NULL;
    assert(sqlite3_open(path, &reader) == SQLITE_OK);
    exec_ok(writer, "PRAGMA journal_mode=delete;"
                    "CREATE TABLE busy_commit(x); INSERT INTO busy_commit VALUES(0)");
    for (int i = 0; i < 2; ++i) {
        sqlite3_stmt *read = prepare(reader, "SELECT x FROM busy_commit");
        assert(sqlite3_step(read) == SQLITE_ROW && sqlite3_column_int(read, 0) == i);
        exec_ok(writer, begin[i]);
        exec_ok(writer, "UPDATE busy_commit SET x = x + 1");
        assert(sqlite3_exec(writer, commit[i], NULL, NULL, NULL) == SQLITE_BUSY);
        assert(!sqlite3_get_autocommit(writer));
        assert(sqlite3_finalize(read) == SQLITE_OK);
        exec_ok(writer, commit[i]);
        assert(sqlite3_get_autocommit(writer));
    }
    sqlite3_stmt *read = prepare(reader, "SELECT x FROM busy_commit");
    assert(sqlite3_step(read) == SQLITE_ROW && sqlite3_column_int(read, 0) == 2);
    assert(sqlite3_finalize(read) == SQLITE_OK);
    assert(sqlite3_close(reader) == SQLITE_OK);
}

static void check_transient_predicate_collations(sqlite3 *db) {
    exec_ok(db, "CREATE TABLE collated(a TEXT COLLATE NOCASE, b TEXT COLLATE NOCASE);"
                "CREATE INDEX collated_ab ON collated(a,b);"
                "CREATE INDEX collated_expr ON collated((a||'') COLLATE NOCASE);"
                "INSERT INTO collated VALUES ('A','C'), ('A','a'), ('A','B'), ('a','b'), ('z','a');");

    sqlite3_stmt *stmt = prepare(db,
        "WITH c(x,y) AS MATERIALIZED (SELECT 'a' COLLATE NOCASE, 'b' COLLATE NOCASE)"
        " SELECT t.rowid FROM c CROSS JOIN collated AS t INDEXED BY collated_ab"
        " WHERE (c.x,c.y) < (t.a,t.b) ORDER BY t.rowid");
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 1);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 5);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    stmt = prepare(db,
        "WITH c(x) AS MATERIALIZED (SELECT 'a' COLLATE NOCASE)"
        " SELECT t.rowid FROM collated AS t INDEXED BY collated_expr"
        " WHERE (t.a||'') IN (SELECT c.x FROM c) ORDER BY t.rowid");
    for (int rowid = 1; rowid <= 4; ++rowid) {
        assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == rowid);
    }
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    exec_ok(db, "CREATE TABLE case_sensitive(x TEXT COLLATE BINARY, y NUMERIC);"
                "INSERT INTO case_sensitive VALUES ('a',2), ('a',3);"
                "CREATE INDEX case_sensitive_xy ON case_sensitive(x COLLATE NOCASE,y);");
    stmt = prepare(db,
        "WITH c(x,y) AS MATERIALIZED (SELECT 'A' COLLATE NOCASE, 2)"
        " SELECT t.y FROM c CROSS JOIN case_sensitive AS t INDEXED BY case_sensitive_xy"
        " WHERE (c.x,c.y) < (t.x,t.y) ORDER BY t.y");
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 3);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

static void check_trigger_error_offset(sqlite3 *db) {
    exec_ok(db, "CREATE TABLE trigger_target(x);"
                "CREATE TEMP TRIGGER tr AFTER INSERT ON main.trigger_target"
                " BEGIN SELECT missing; END;");
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, "INSERT INTO trigger_target VALUES(1)", -1, &stmt, NULL) == SQLITE_ERROR);
    assert(stmt == NULL);
    assert(strcmp(sqlite3_errmsg(db), "no such column: missing") == 0);
    assert(sqlite3_error_offset(db) == -1);
}

int main(int argc, char **argv) {
    sqlite3 *db = NULL, *peer = NULL;
    sqlite3_stmt *stmt = NULL;
    assert(argc == 2);
    check_exec_misuse();
    assert(sqlite3_open(argv[1], &db) == SQLITE_OK);
    exec_ok(db, "CREATE TABLE t(x); INSERT INTO t VALUES(1), (2)");

    for (int op = 0; op <= SQLITE_DBSTATUS_MAX; ++op) {
        int value, peak;
        sqlite3_int64 wide, wide_peak;
        assert(sqlite3_db_status(db, op, &value, &peak, 0) == SQLITE_OK);
        assert(sqlite3_db_status64(db, op, &wide, &wide_peak, 0) == SQLITE_OK);
    }
    assert(current(db, SQLITE_DBSTATUS_SCHEMA_USED, 1) > 0);
    assert(current(db, SQLITE_DBSTATUS_CACHE_HIT, 1) > 0);
    assert(current(db, SQLITE_DBSTATUS_CACHE_HIT, 0) == 0);
    assert(current(db, SQLITE_DBSTATUS_CACHE_WRITE, 1) > 0);
    assert(current(db, SQLITE_DBSTATUS_CACHE_WRITE, 0) == 0);
    assert(current(db, SQLITE_DBSTATUS_STMT_USED, 0) == 0);
    stmt = prepare(db, "SELECT x FROM t UNION ALL SELECT x FROM t");
    assert(sqlite3_extended_result_codes(db, 1) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(current(db, SQLITE_DBSTATUS_STMT_USED, 1) > 0);
    int dqs;
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_DQS_DML, -1, &dqs) == SQLITE_OK);
    assert(sqlite3_db_config(db, SQLITE_DBCONFIG_DQS_DML, !dqs, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ABORT_ROLLBACK);
    assert(sqlite3_finalize(stmt) == SQLITE_ABORT_ROLLBACK);
    assert(current(db, SQLITE_DBSTATUS_STMT_USED, 0) == 0);

    assert(sqlite3_create_function(db, "active_stmt_bytes", 0, SQLITE_UTF8, NULL,
                                   active_stmt_bytes, NULL, NULL) == SQLITE_OK);
    stmt = prepare(db, "SELECT active_stmt_bytes()");
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_int64(stmt, 0) > 0);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    assert(sqlite3_prepare(db, "INSERT INTO t VALUES(3)", -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_open(argv[1], &peer) == SQLITE_OK);
    exec_ok(peer, "CREATE TABLE another(y)");
    assert(sqlite3_step(stmt) == SQLITE_ERROR);
    assert(sqlite3_changes64(db) == 2);
    assert(sqlite3_finalize(stmt) == SQLITE_SCHEMA);
    assert(sqlite3_close(peer) == SQLITE_OK);

    assert(sqlite3_create_function(db, "fail_returning", 0, SQLITE_UTF8, NULL,
                                   fail_returning, NULL, NULL) == SQLITE_OK);
    exec_ok(db, "BEGIN");
    stmt = prepare(db, "INSERT INTO t VALUES(3) RETURNING fail_returning()");
    assert(sqlite3_step(stmt) == SQLITE_ERROR);
    assert(sqlite3_changes64(db) == 0);
    assert(sqlite3_total_changes64(db) == 2);
    assert(sqlite3_finalize(stmt) == SQLITE_ERROR);
    exec_ok(db, "ROLLBACK");

    exec_ok(db, "CREATE VIRTUAL TABLE docs USING fts5(body); INSERT INTO docs VALUES('one');"
                "SAVEPOINT outer_sp; SAVEPOINT inner_sp; ALTER TABLE docs RENAME TO renamed;"
                "INSERT INTO renamed VALUES('two'); ROLLBACK TO inner_sp;"
                "RELEASE inner_sp; RELEASE outer_sp");
    stmt = prepare(db, "SELECT count(*) FROM docs");
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 1);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    exec_ok(db, "PRAGMA temp_store=FILE; PRAGMA temp.cache_size=5; CREATE TEMP TABLE tmp(x);"
                "WITH r(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM r WHERE i<32)"
                "INSERT INTO tmp SELECT zeroblob(3500) FROM r");
    assert(current(db, SQLITE_DBSTATUS_TEMPBUF_SPILL, 1) > 0);
    assert(current(db, SQLITE_DBSTATUS_TEMPBUF_SPILL, 0) == 0);

    assert(has_module(db, "fts3tokenize"));
    const char *keep[] = {"fts4", NULL};
    assert(sqlite3_drop_modules(db, keep) == SQLITE_OK);
    assert(has_module(db, "fts4") && !has_module(db, "fts3tokenize"));
    assert(sqlite3_prepare_v2(db, "SELECT * FROM fts3tokenize", -1, &stmt, NULL) == SQLITE_ERROR);
    assert(strcmp(sqlite3_errmsg(db), "no such table: fts3tokenize") == 0);
    check_busy_commit(argv[1], db);
    assert(sqlite3_close(db) == SQLITE_OK);

    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    check_trigger_error_offset(db);
    check_transient_predicate_collations(db);
    exec_ok(db, "CREATE TABLE t(x); INSERT INTO t VALUES(3), (4)");
    check_prepare_error_offsets(db);
    assert(sqlite3_create_collation(db, "BINARY", SQLITE_UTF8, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_create_collation(db, "BINARY", SQLITE_UTF16LE, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_create_collation(db, "BINARY", SQLITE_UTF16BE, NULL, NULL) == SQLITE_OK);
    stmt = prepare(db, "SELECT max(1,2), nullif(1,2), (SELECT max(x+0) FROM t)");
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_int(stmt, 0) == 2);
    assert(sqlite3_column_int(stmt, 1) == 1);
    assert(sqlite3_column_int(stmt, 2) == 4);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    int calls = 0;
    assert(sqlite3_collation_needed(db, &calls, count_collation_needed) == SQLITE_OK);
    stmt = prepare(db, "SELECT x+1 FROM t GROUP BY x+1 HAVING (x+1) = 4");
    assert(calls == 0);
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 4);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_close(db) == SQLITE_OK);
    return 0;
}
