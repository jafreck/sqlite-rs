/* Compile with -I<SQLite source root> and link directly to libsqlite3_capi. */
#include "generated/sqlite3.h"

#include <stdio.h>
#include <string.h>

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
    return 0;
}
