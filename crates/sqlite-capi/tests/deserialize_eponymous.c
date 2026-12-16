#include "sqlite3.h"

#include <assert.h>
#include <stddef.h>
#include <string.h>

typedef struct DisconnectProbe {
    sqlite3_vtab base;
    int disconnects;
} DisconnectProbe;

static int connect_probe(sqlite3 *db, void *aux, int argc, const char *const *argv,
                         sqlite3_vtab **table, char **error) {
    (void)argc;
    (void)argv;
    (void)error;
    *table = &((DisconnectProbe *)aux)->base;
    return sqlite3_declare_vtab(db, "CREATE TABLE x(value)");
}

static int plan_probe(sqlite3_vtab *table, sqlite3_index_info *info) {
    (void)table;
    (void)info;
    return SQLITE_OK;
}

static int disconnect_probe(sqlite3_vtab *table) {
    ((DisconnectProbe *)table)->disconnects++;
    return SQLITE_OK;
}

static void prepare_and_finalize(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

static void check_pragma(sqlite3 *db, const char *sql, const char *expected) {
    sqlite3_stmt *stmt = NULL;
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(strcmp((const char *)sqlite3_column_text(stmt, 0), expected) == 0);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

static void check_attached_pager_defaults(sqlite3 *db) {
    sqlite3_int64 size = 0;
    assert(sqlite3_exec(db, "ATTACH ':memory:' AS aux; CREATE TABLE aux.payload(x);"
                            "PRAGMA aux.synchronous=OFF; PRAGMA main.secure_delete=FAST;"
                            "PRAGMA aux.secure_delete=OFF; PRAGMA locking_mode=EXCLUSIVE;",
                       NULL, NULL, NULL) == SQLITE_OK);
    unsigned char *image = sqlite3_serialize(db, "aux", &size, 0);
    assert(image != NULL && size > 0);
    assert(sqlite3_deserialize(db, "aux", image, size, size,
                               SQLITE_DESERIALIZE_FREEONCLOSE | SQLITE_DESERIALIZE_READONLY)
           == SQLITE_OK);
    check_pragma(db, "PRAGMA aux.synchronous", "2");
    check_pragma(db, "PRAGMA aux.locking_mode", "exclusive");
    check_pragma(db, "PRAGMA aux.secure_delete", "2");
}

static void check_json_value(sqlite3 *db, int expected) {
    sqlite3_stmt *stmt = NULL;
    const char *sql = "SELECT j.value FROM documents AS d, json_each(d.body) AS j";
    assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) == SQLITE_OK);
    assert(sqlite3_step(stmt) == SQLITE_ROW);
    assert(sqlite3_column_int(stmt, 0) == expected);
    assert(sqlite3_step(stmt) == SQLITE_DONE);
    assert(sqlite3_finalize(stmt) == SQLITE_OK);
}

int main(void) {
    static const sqlite3_module named_module = {
        .iVersion = 1,
        .xCreate = connect_probe,
        .xConnect = connect_probe,
        .xBestIndex = plan_probe,
        .xDisconnect = disconnect_probe,
        .xDestroy = disconnect_probe,
    };
    static const sqlite3_module eponymous_module = {
        .iVersion = 1,
        .xConnect = connect_probe,
        .xBestIndex = plan_probe,
        .xDisconnect = disconnect_probe,
    };
    DisconnectProbe named = {0}, eponymous = {0};
    sqlite3 *db = NULL;
    sqlite3_int64 size = 0;
    assert(sqlite3_open(":memory:", &db) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE TABLE documents(body);"
                            "INSERT INTO documents VALUES('[42]');",
                       NULL, NULL, NULL) == SQLITE_OK);
    unsigned char *image = sqlite3_serialize(db, NULL, &size, 0);
    assert(image != NULL && size > 0);
    assert(sqlite3_exec(db, "UPDATE documents SET body = '[7]'",
                       NULL, NULL, NULL) == SQLITE_OK);

    check_json_value(db, 7);
    assert(sqlite3_create_module(db, "named_probe", &named_module, &named) == SQLITE_OK);
    assert(sqlite3_create_module(db, "eponymous_probe", &eponymous_module, &eponymous) == SQLITE_OK);
    assert(sqlite3_exec(db, "CREATE VIRTUAL TABLE old_probe USING named_probe",
                       NULL, NULL, NULL) == SQLITE_OK);
    prepare_and_finalize(db, "SELECT value FROM old_probe");
    prepare_and_finalize(db, "SELECT value FROM eponymous_probe");
    assert(named.disconnects == 0 && eponymous.disconnects == 0);
    assert(sqlite3_deserialize(db, NULL, image, size, size,
                               SQLITE_DESERIALIZE_FREEONCLOSE | SQLITE_DESERIALIZE_READONLY)
           == SQLITE_OK);
    assert(named.disconnects == 0 && eponymous.disconnects == 0);
    char *vfs_name = NULL;
    assert(sqlite3_file_control(db, "main", SQLITE_FCNTL_VFSNAME, &vfs_name) == SQLITE_OK);
    char *expected = sqlite3_mprintf("memdb(%p,%lld)", (void *)image, size);
    assert(vfs_name != NULL && expected != NULL);
    assert(strcmp(vfs_name, expected) == 0);
    assert(sqlite3_msize(vfs_name) > strlen(vfs_name));
    sqlite3_free(expected);
    sqlite3_free(vfs_name);

    assert(named.disconnects == 0 && eponymous.disconnects == 0);
    check_json_value(db, 42);
    assert(named.disconnects == 1 && eponymous.disconnects == 1);
    check_attached_pager_defaults(db);
    assert(sqlite3_close(db) == SQLITE_OK);
    return 0;
}
