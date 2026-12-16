#include "sqlite3.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static void exec(sqlite3 *db, const char *sql){
  int rc = sqlite3_exec(db, sql, NULL, NULL, NULL);
  if( rc!=SQLITE_OK ) fprintf(stderr, "%s: %s (%d)\n", sql, sqlite3_errmsg(db), rc);
  assert(rc==SQLITE_OK);
}

static void expect_text(sqlite3 *db, const char *sql, const char *expected){
  sqlite3_stmt *stmt = NULL;
  assert(sqlite3_prepare_v2(db, sql, -1, &stmt, NULL)==SQLITE_OK);
  assert(sqlite3_step(stmt)==SQLITE_ROW);
  assert(strcmp((const char *)sqlite3_column_text(stmt, 0), expected)==0);
  assert(sqlite3_step(stmt)==SQLITE_DONE);
  assert(sqlite3_finalize(stmt)==SQLITE_OK);
}

typedef struct Probe {
  sqlite3_vtab base;
  const char *message;
  int updated;
  int collation_checked;
} Probe;

static int connect(sqlite3 *db, void *aux, int argc, const char *const *argv,
                   sqlite3_vtab **table, char **error){
  Probe *probe = aux;
  int rc;
  (void)argc;
  (void)argv;
  (void)error;
  assert(sqlite3_vtab_config(db, 0)==SQLITE_MISUSE);
  assert(sqlite3_errcode(db)==SQLITE_MISUSE);
  rc = sqlite3_vtab_config(db, SQLITE_VTAB_CONSTRAINT_SUPPORT, 1);
  if( rc==SQLITE_OK ) rc = sqlite3_declare_vtab(db, "CREATE TABLE x(value)");
  if( rc==SQLITE_OK ) *table = &probe->base;
  return rc;
}

static int best_index(sqlite3_vtab *table, sqlite3_index_info *info){
  (void)table;
  (void)info;
  return SQLITE_OK;
}

static int disconnect(sqlite3_vtab *table){
  (void)table;
  return SQLITE_OK;
}

static int update(sqlite3_vtab *table, int argc, sqlite3_value **argv, sqlite3_int64 *rowid){
  Probe *probe = (Probe *)table;
  (void)argc;
  (void)argv;
  (void)rowid;
  if( probe->message ) table->zErrMsg = sqlite3_mprintf("%s", probe->message);
  probe->updated = 1;
  return SQLITE_CONSTRAINT_UNIQUE;
}

static int progress(void *arg){
  return ((Probe *)arg)->updated;
}

static void check_update_diagnostic(sqlite3 *db){
  static const sqlite3_module module = {
    .iVersion = 1,
    .xCreate = connect,
    .xConnect = connect,
    .xBestIndex = best_index,
    .xDisconnect = disconnect,
    .xDestroy = disconnect,
    .xUpdate = update,
  };
  static const char *const messages[] = { NULL, "", "explicit xUpdate diagnostic" };
  Probe probe = {0};
  assert(sqlite3_create_module(db, "probe", &module, &probe)==SQLITE_OK);
  exec(db, "CREATE VIRTUAL TABLE vt USING probe");
  for( size_t i=0; i<sizeof(messages)/sizeof(messages[0]); ++i ){
    sqlite3_stmt *stmt = NULL;
    const char *expected = messages[i] ? messages[i] : "interrupted";
    probe.message = messages[i];
    probe.updated = 0;
    assert(sqlite3_prepare_v2(db, "INSERT OR IGNORE INTO vt VALUES (1)", -1, &stmt, NULL)==SQLITE_OK);
    sqlite3_progress_handler(db, 1, progress, &probe);
    assert(sqlite3_step(stmt)==SQLITE_INTERRUPT);
    assert(probe.updated);
    assert(strcmp(sqlite3_errmsg(db), expected)==0);
    sqlite3_progress_handler(db, 0, NULL, NULL);
    assert(sqlite3_finalize(stmt)==SQLITE_INTERRUPT);
  }
  exec(db, "DROP TABLE vt");
  assert(sqlite3_create_module(db, "probe", NULL, NULL)==SQLITE_OK);
}

static int check_nocase_constraint(sqlite3_vtab *table, sqlite3_index_info *info){
  Probe *probe = (Probe *)table;
  for( int i=0; i<info->nConstraint; ++i ){
    if( info->aConstraint[i].iColumn==0 && info->aConstraint[i].usable
        && info->aConstraint[i].op==SQLITE_INDEX_CONSTRAINT_EQ ){
      const char *collation = sqlite3_vtab_collation(info, i);
      assert(collation && strcmp(collation, "NOCASE")==0);
      info->aConstraintUsage[i].argvIndex = 1;
      probe->collation_checked = 1;
      return SQLITE_OK;
    }
  }
  return SQLITE_CONSTRAINT;
}

static void check_best_index_collation(sqlite3 *db){
  static const sqlite3_module module = {
    .iVersion = 1,
    .xCreate = connect,
    .xConnect = connect,
    .xBestIndex = check_nocase_constraint,
    .xDisconnect = disconnect,
    .xDestroy = disconnect,
  };
  static const char *const queries[] = {
    "SELECT value FROM stored CROSS JOIN coll_vt ON stored.x=coll_vt.value",
    "WITH c(x) AS MATERIALIZED (SELECT 'a' COLLATE NOCASE)"
    " SELECT value FROM c CROSS JOIN coll_vt ON c.x=coll_vt.value",
  };
  Probe probe = {0};
  assert(sqlite3_create_module(db, "coll_probe", &module, &probe)==SQLITE_OK);
  exec(db, "CREATE VIRTUAL TABLE coll_vt USING coll_probe;"
           "CREATE TABLE stored(x COLLATE NOCASE);");
  for( size_t i=0; i<sizeof(queries)/sizeof(queries[0]); ++i ){
    sqlite3_stmt *stmt = NULL;
    probe.collation_checked = 0;
    assert(sqlite3_prepare_v2(db, queries[i], -1, &stmt, NULL)==SQLITE_OK);
    assert(probe.collation_checked);
    assert(sqlite3_finalize(stmt)==SQLITE_OK);
  }
  exec(db, "DROP TABLE coll_vt");
  assert(sqlite3_create_module(db, "coll_probe", NULL, NULL)==SQLITE_OK);
}

static void check_fts5(sqlite3 *db){
  const char *duplicate = "INSERT INTO docs(rowid, body) VALUES (1, 'duplicate')";
  exec(db, "CREATE VIRTUAL TABLE docs USING fts5(body);"
           "INSERT INTO docs(rowid, body) VALUES (1, 'original');");
  assert(sqlite3_exec(db, duplicate, NULL, NULL, NULL)==SQLITE_CONSTRAINT);
  assert(strcmp(sqlite3_errmsg(db), "constraint failed")==0);
  exec(db, "BEGIN; INSERT INTO docs VALUES ('pending'); DROP TABLE docs; ROLLBACK;");
  exec(db, "BEGIN; INSERT INTO docs VALUES ('pending'); ALTER TABLE docs RENAME TO renamed;");
  expect_text(db, "SELECT body FROM renamed WHERE renamed MATCH 'pending'", "pending");
  exec(db, "ROLLBACK");
  expect_text(db, "SELECT body FROM docs WHERE docs MATCH 'original OR pending'", "original");
  exec(db, "CREATE TABLE writes(body);"
           "CREATE TRIGGER docs_guard BEFORE INSERT ON docs_content BEGIN"
           " INSERT INTO writes VALUES(new.c0);"
           " SELECT CASE WHEN new.c0='reject' THEN raise(ABORT,'shadow trigger rejected') END;"
           "END;"
           "BEGIN;"
           "INSERT INTO docs VALUES('alpha');"
           "INSERT OR IGNORE INTO docs VALUES('reject');"
           "INSERT INTO docs VALUES('beta');"
           "COMMIT;");
  expect_text(db, "SELECT group_concat(body, ',') FROM (SELECT body FROM writes ORDER BY rowid)",
              "alpha,beta");
}

static int deny_node_reads(void *arg, int action, const char *table, const char *column,
                           const char *schema, const char *source){
  (void)arg;
  (void)column;
  (void)schema;
  (void)source;
  return action==SQLITE_READ && strcmp(table, "r_node")==0 ? SQLITE_DENY : SQLITE_OK;
}

typedef struct RtreeTrace {
  sqlite3_stmt *scan;
  int statements;
  int profiles;
} RtreeTrace;

static int trace_rtree(unsigned event, void *arg, void *stmt, void *detail){
  RtreeTrace *trace = arg;
  (void)detail;
  assert(stmt==trace->scan);
  if( event==SQLITE_TRACE_STMT ) ++trace->statements;
  if( event==SQLITE_TRACE_PROFILE ) ++trace->profiles;
  return 0;
}

static void check_rtree_node_reads(sqlite3 *db){
  const char *scan = "SELECT id FROM r WHERE lo=0 AND hi=1";
  RtreeTrace trace = {0};
  exec(db, "CREATE VIRTUAL TABLE r USING rtree(id,lo,hi); INSERT INTO r VALUES(1,0,1);");
  assert(sqlite3_set_authorizer(db, deny_node_reads, NULL)==SQLITE_OK);
  assert(sqlite3_exec(db, "SELECT data FROM r_node", NULL, NULL, NULL)==SQLITE_AUTH);
  expect_text(db, scan, "1");
  assert(sqlite3_set_authorizer(db, NULL, NULL)==SQLITE_OK);

  assert(sqlite3_prepare_v2(db, scan, -1, &trace.scan, NULL)==SQLITE_OK);
  assert(sqlite3_trace_v2(db, SQLITE_TRACE_STMT | SQLITE_TRACE_PROFILE, trace_rtree, &trace)==SQLITE_OK);
  assert(sqlite3_step(trace.scan)==SQLITE_ROW);
  assert(sqlite3_step(trace.scan)==SQLITE_DONE);
  assert(sqlite3_finalize(trace.scan)==SQLITE_OK);
  assert(trace.statements==1 && trace.profiles==1);
  assert(sqlite3_trace_v2(db, 0, NULL, NULL)==SQLITE_OK);

  /* blobSeekToRow accepts TEXT and BLOB, but not NULL or numeric types. */
  exec(db, "UPDATE r_node SET data=CAST(data AS TEXT) WHERE nodeno=1");
  expect_text(db, scan, "1");
  exec(db, "CREATE TABLE saved_node AS SELECT * FROM r_node;");
  assert(sqlite3_extended_result_codes(db, 1)==SQLITE_OK);
  exec(db, "UPDATE r_node SET data=NULL WHERE nodeno=1");
  assert(sqlite3_exec(db, scan, NULL, NULL, NULL)==SQLITE_CORRUPT_VTAB);
  exec(db, "UPDATE r_node SET data=123 WHERE nodeno=1");
  assert(sqlite3_exec(db, scan, NULL, NULL, NULL)==SQLITE_CORRUPT_VTAB);
  exec(db, "DROP TABLE r_node;"
           "CREATE TABLE r_node(nodeno INTEGER PRIMARY KEY, data BLOB) WITHOUT ROWID;"
           "INSERT INTO r_node SELECT nodeno, CAST(data AS BLOB) FROM saved_node;");
  assert(sqlite3_exec(db, scan, NULL, NULL, NULL)==SQLITE_CORRUPT_VTAB);
  assert(sqlite3_extended_result_codes(db, 0)==SQLITE_OK);
}

int main(void){
  sqlite3 *db = NULL;
  int defensive = -1;
  assert(sqlite3_open(":memory:", &db)==SQLITE_OK);
  assert(sqlite3_db_config(db, SQLITE_DBCONFIG_DEFENSIVE, 0, &defensive)==SQLITE_OK);
  assert(defensive==0);
  check_fts5(db);
  check_update_diagnostic(db);
  check_best_index_collation(db);
  check_rtree_node_reads(db);
  assert(sqlite3_close(db)==SQLITE_OK);
  return 0;
}
