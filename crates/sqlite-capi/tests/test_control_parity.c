/* Run the same ABI assertions against the Rust library and the reference. */
#include "sqlite3.h"

#include <assert.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static sqlite3_mutex_methods default_mutexes;
static int mutex_inits;
static int fail_mutex_init;

static int count_mutex_init(void) {
    ++mutex_inits;
    return fail_mutex_init ? SQLITE_NOMEM : default_mutexes.xMutexInit();
}

static void check_mutex_autoinit(void) {
    assert(sqlite3_initialize() == SQLITE_OK);
    assert(sqlite3_shutdown() == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_GETMUTEX, &default_mutexes) == SQLITE_OK);
    sqlite3_mutex_methods methods = default_mutexes;
    methods.xMutexInit = count_mutex_init;
    assert(sqlite3_config(SQLITE_CONFIG_MUTEX, &methods) == SQLITE_OK);

    fail_mutex_init = 1;
    assert(sqlite3_mutex_alloc(SQLITE_MUTEX_FAST) == NULL);
    assert(mutex_inits == 1);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ISINIT) == SQLITE_ERROR);
    fail_mutex_init = 0;
    /* Upstream can reenter initialization while registering its VFSes. */
    mutex_inits = 0;
    assert(sqlite3_initialize() == SQLITE_OK);
    int explicit_inits = mutex_inits;
    assert(explicit_inits > 0);
    assert(sqlite3_shutdown() == SQLITE_OK);

    mutex_inits = 0;
    sqlite3_mutex *mutex = sqlite3_mutex_alloc(SQLITE_MUTEX_RECURSIVE);
    assert(mutex != NULL);
    sqlite3_mutex_free(mutex);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ISINIT) == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_URI, 1) == SQLITE_MISUSE);
    assert(sqlite3_initialize() == SQLITE_OK);
    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(mutex_inits == explicit_inits);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(sqlite3_shutdown() == SQLITE_OK);
    assert(sqlite3_config(SQLITE_CONFIG_MUTEX, &default_mutexes) == SQLITE_OK);
}

static sqlite3_stmt *prepare(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    return stmt;
}

static void expire_main(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    (void)argc;
    (void)argv;
    assert(sqlite3_test_control(SQLITE_TESTCTRL_EXPIRE_STMTS,
                                sqlite3_context_db_handle(ctx), 0) == SQLITE_OK);
    sqlite3_result_int(ctx, 1);
}

static void check_connection_controls(sqlite3 *db) {
    sqlite3_stmt *stmt = prepare(db, "SELECT 1.23456789012345");
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    int digits = -1;
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FP_DIGITS, db, -1, &digits) == SQLITE_OK);
    assert(digits == 17);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FP_DIGITS, db, 4, (int *)NULL) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FP_DIGITS, db, 24, &digits) == SQLITE_OK);
    assert(digits == 4);
    assert(strcmp((const char *)sqlite3_column_text(stmt, 0), "1.235") == 0);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FP_DIGITS, (sqlite3 *)NULL, 4, &digits) == SQLITE_OK);
    assert(digits == 0);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FP_DIGITS, db, 17, (int *)NULL) == SQLITE_OK);

    sqlite3_uint64 mask = (UINT64_C(1) << 63) | 2;
    sqlite3_uint64 saved, actual;
    assert(sqlite3_test_control(SQLITE_TESTCTRL_GETOPT, db, &saved) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_OPTIMIZATIONS, db, mask) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_GETOPT, db, &actual) == SQLITE_OK);
    assert(actual == mask);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_OPTIMIZATIONS, db, saved) == SQLITE_OK);

    assert(sqlite3_exec(db, "CREATE TABLE main.t(x); INSERT INTO main.t VALUES (19);"
                            "CREATE TABLE temp.t(x);",
                        NULL, NULL, NULL) == SQLITE_OK);
    sqlite3_stmt *main_stmt = prepare(db, "SELECT x FROM main.t");
    sqlite3_stmt *temp_stmt = prepare(db, "SELECT x FROM temp.t");
    assert(sqlite3_test_control(SQLITE_TESTCTRL_EXPIRE_STMTS, db, 2) == SQLITE_OK);
    assert(!sqlite3_expired(main_stmt) && !sqlite3_expired(temp_stmt));
    assert(sqlite3_test_control(SQLITE_TESTCTRL_EXPIRE_STMTS, db, 1) == SQLITE_OK);
    assert(!sqlite3_expired(main_stmt) && sqlite3_expired(temp_stmt));
    assert(sqlite3_test_control(SQLITE_TESTCTRL_EXPIRE_STMTS, db, -1) == SQLITE_OK);
    assert(sqlite3_expired(main_stmt));
    assert(sqlite3_finalize(main_stmt) == SQLITE_OK);
    assert(sqlite3_finalize(temp_stmt) == SQLITE_OK);

    assert(sqlite3_create_function(db, "expire_main", 0, SQLITE_UTF8, NULL,
                                   expire_main, NULL, NULL) == SQLITE_OK);
    stmt = prepare(db, "SELECT expire_main(), x FROM main.t");
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 1) == 19);
    assert(sqlite3_expired(stmt));
    assert(sqlite3_finalize(stmt) == SQLITE_OK);

    stmt = prepare(db, "SELECT rootpage FROM main.sqlite_schema WHERE name='t'");
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    int root = sqlite3_column_int(stmt, 0);
    assert(root > 0 && sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_IMPOSTER, db, "main", 2, root) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE unmasked(x);", NULL, NULL, NULL) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_IMPOSTER, db, "main", 0, 0) == SQLITE_OK);
    stmt = prepare(db, "SELECT x FROM main.unmasked");
    assert(sqlite3_step(stmt) == SQLITE_ROW && sqlite3_column_int(stmt, 0) == 19);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_IMPOSTER, db, "main", 0, root) == SQLITE_OK);
    assert(sqlite3_prepare_v2(db, "SELECT x FROM main.unmasked", -1, &stmt, NULL) == SQLITE_ERROR);
    assert(stmt == NULL);
}

static int fault_calls;

static int fault_probe(int id) {
    assert(id == 0);
    ++fault_calls;
    return SQLITE_IOERR;
}

static int alternate_localtime(const void *time, void *result) {
    assert(*(const time_t *)time == 946684800);
    struct tm *tm = result;
    tm->tm_year = 100;
    tm->tm_mon = 0;
    tm->tm_mday = 1;
    tm->tm_hour = 2;
    tm->tm_min = 3;
    tm->tm_sec = 4;
    return 0;
}

static void intreal(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
    assert(argc == 1);
    sqlite3_result_int64(ctx, sqlite3_value_int64(argv[0]));
    assert(sqlite3_test_control(SQLITE_TESTCTRL_RESULT_INTREAL, ctx) == SQLITE_OK);
}

static void check_other_controls(sqlite3 *db) {
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ALWAYS, -17) == -17);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ALWAYS, 0) == 0);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ASSERT, 17) == 0);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_VDBE_COVERAGE) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_PARSER_COVERAGE) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_JSON_SELFCHECK) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_TUNE) == SQLITE_OK);

    int estimate, round_trip;
    sqlite3_uint64 integer;
    assert(sqlite3_test_control(SQLITE_TESTCTRL_LOGEST, 1024.0, &estimate, &integer,
                                &round_trip) == SQLITE_OK);
    assert(estimate == 100 && integer == 1024 && round_trip == estimate);
    double real;
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ATOF, "-2.5 trailing", &real) < 0);
    assert(real == -2.5);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_ATOF, "0.125", &real) > 0);
    assert(real == 0.125);

    int program[] = {1, 2, 1, 2, 5, 1, 8, 1, 0};
    assert(sqlite3_test_control(SQLITE_TESTCTRL_BITVEC_TEST, 16, program) == 8);
    assert(program[1] == 0 && program[2] == 5 && program[5] == 0 && program[6] == 9);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FAULT_INSTALL, fault_probe) == SQLITE_IOERR);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_FAULT_INSTALL, (int (*)(int))NULL) == SQLITE_OK);
    assert(fault_calls == 1);

    assert(sqlite3_test_control(SQLITE_TESTCTRL_LOCALTIME_FAULT, 2, alternate_localtime) == SQLITE_OK);
    sqlite3_stmt *stmt = prepare(db, "SELECT datetime(946684800, 'unixepoch', 'localtime')");
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(strcmp((const char *)sqlite3_column_text(stmt, 0), "2000-01-01 02:03:04") == 0);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
    assert(sqlite3_test_control(SQLITE_TESTCTRL_LOCALTIME_FAULT, 0) == SQLITE_OK);

    assert(sqlite3_create_function(db, "intreal", 1, SQLITE_UTF8, NULL,
                                   intreal, NULL, NULL) == SQLITE_OK);
    stmt = prepare(db, "SELECT intreal(42)");
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_type(stmt, 0) == SQLITE_FLOAT);
    assert(sqlite3_column_int64(stmt, 0) == 42);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

int main(void) {
    check_mutex_autoinit();
    sqlite3 *db = NULL;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    check_connection_controls(db);
    check_other_controls(db);
    assert(sqlite3_close(db) == SQLITE_OK);
    assert(sqlite3_shutdown() == SQLITE_OK);
    return 0;
}
