/* Exercise sqlite3PagerSync's notification, argument and return-code contract. */
#include "sqlite3.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static sqlite3_vfs *parent;
static sqlite3_file *main_file;
static const sqlite3_io_methods *parent_io;
static sqlite3_io_methods methods;
static char *super_journal;
static char events[8];
static size_t event_count;
static int recording;
static int control_result;

static void record(char event) {
    assert(event_count < sizeof(events) - 1);
    events[event_count++] = event;
    events[event_count] = '\0';
}

static int observe_sync(sqlite3_file *file, int flags) {
    if (recording) record('S');
    return parent_io->xSync(file, flags);
}

static int observe_control(sqlite3_file *file, int op, void *arg) {
    if (recording && op == SQLITE_FCNTL_SYNC) {
        record('C');
        if (super_journal) {
            assert(arg && strcmp(arg, super_journal) == 0);
        } else {
            assert(arg == NULL);
        }
        int rc = control_result;
        control_result = SQLITE_NOTFOUND;
        return rc;
    }
    return parent_io->xFileControl(file, op, arg);
}

static int open_file(sqlite3_vfs *vfs, sqlite3_filename name, sqlite3_file *file,
                     int flags, int *out_flags) {
    (void)vfs;
    int rc = parent->xOpen(parent, name, file, flags, out_flags);
    if (rc == SQLITE_OK && (flags & SQLITE_OPEN_MAIN_DB) && !main_file) {
        main_file = file;
        parent_io = file->pMethods;
        methods = *parent_io;
        methods.xSync = observe_sync;
        methods.xFileControl = observe_control;
        file->pMethods = &methods;
    } else if (rc == SQLITE_OK && (flags & SQLITE_OPEN_SUPER_JOURNAL)) {
        assert(super_journal == NULL);
        super_journal = sqlite3_mprintf("%s", name);
        assert(super_journal);
    }
    return rc;
}

static void exec_ok(sqlite3 *db, const char *sql) {
    int rc = sqlite3_exec(db, sql, NULL, NULL, NULL);
    if (rc != SQLITE_OK) fprintf(stderr, "%s: %s\n", sql, sqlite3_errmsg(db));
    assert(rc == SQLITE_OK);
}

static void check_commit(sqlite3 *db, int control_rc, int expected_rc, const char *expected_events) {
    events[0] = '\0';
    event_count = 0;
    control_result = control_rc;
    recording = 1;
    int rc = sqlite3_exec(db, "COMMIT", NULL, NULL, NULL);
    recording = 0;
    if (rc != expected_rc || strcmp(events, expected_events) != 0) {
        fprintf(stderr, "COMMIT with xFileControl returning %d: rc=%d, events=%s; expected %d, %s\n",
                control_rc, rc, events, expected_rc, expected_events);
    }
    assert(rc == expected_rc);
    assert(strcmp(events, expected_events) == 0);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    parent = sqlite3_vfs_find(NULL);
    assert(parent);
    sqlite3_vfs vfs = *parent;
    vfs.zName = "sync-observer";
    vfs.xOpen = open_file;
    assert(sqlite3_vfs_register(&vfs, 0) == SQLITE_OK);

    sqlite3 *db = NULL;
    assert(sqlite3_open_v2(argv[1], &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE,
                           vfs.zName) == SQLITE_OK);
    assert(sqlite3_extended_result_codes(db, 1) == SQLITE_OK);
    exec_ok(db, "PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL; CREATE TABLE t(x)");
    exec_ok(db, "BEGIN; INSERT INTO t VALUES(1)");
    check_commit(db, SQLITE_NOTFOUND, SQLITE_OK, "CS");

    exec_ok(db, "PRAGMA synchronous=OFF; BEGIN; INSERT INTO t VALUES(2)");
    check_commit(db, SQLITE_OK, SQLITE_OK, "C");
    exec_ok(db, "BEGIN; INSERT INTO t VALUES(3)");
    /* The failed COMMIT and the ensuing journal playback both notify the VFS. */
    check_commit(db, SQLITE_IOERR_FSYNC, SQLITE_IOERR_FSYNC, "CC");

    char *attach = sqlite3_mprintf("ATTACH %Q AS aux", argv[2]);
    assert(attach);
    exec_ok(db, attach);
    sqlite3_free(attach);
    exec_ok(db, "PRAGMA main.synchronous=FULL; PRAGMA aux.synchronous=FULL;"
                "CREATE TABLE aux.t(x); BEGIN; INSERT INTO t VALUES(4);"
                "INSERT INTO aux.t VALUES(4)");
    check_commit(db, SQLITE_OK, SQLITE_OK, "CS");
    assert(super_journal);

    assert(sqlite3_close(db) == SQLITE_OK);
    assert(sqlite3_vfs_unregister(&vfs) == SQLITE_OK);
    sqlite3_free(super_journal);
    return 0;
}
