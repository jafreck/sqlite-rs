#include "sqlite3.h"

#include <assert.h>
#include <stddef.h>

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
    assert(sqlite3_deserialize(db, NULL, image, size, size,
                               SQLITE_DESERIALIZE_FREEONCLOSE | SQLITE_DESERIALIZE_READONLY)
           == SQLITE_OK);
    check_json_value(db, 42);
    assert(sqlite3_close(db) == SQLITE_OK);
    return 0;
}
