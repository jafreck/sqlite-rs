use super::*;
use crate::main::part_01::{sqlite3_errcode, sqlite3_errmsg, sqlite3_extended_errcode};
use core::sqliteint::{
    AuthorizerDecision, AuthorizerRequest, ChangeOp, DbId, FunctionContext, FunctionValue,
    PreUpdate,
};
use fts3_fts4::fts3_tokenizer::TokenizerModuleRef;
use fts5::types::{Fts5Context, Fts5Registration};
use std::sync::Mutex;
use vfs::os::OpenFlags;

fn memory() -> ConnectionRuntime {
    let result = ConnectionRuntime::open(Some(b":memory:"));
    assert_eq!(result.code, ResultCode::OK);
    result.connection.unwrap()
}

#[test]
fn live_sql_backup_reloads_rows_and_column_metadata() {
    use crate::main::part_02::{sqlite3_file_control, FileControlRequest, TableColumnMetadata};
    use storage::backup::BackupStep;

    let mut source = memory();
    let mut destination = memory();
    let changes = Arc::new(Mutex::new(Vec::new()));
    let recorded = Arc::clone(&changes);
    super::super::sqlite3_update_hook(
        source.connection_mut(),
        Some(Arc::new(move |event| {
            recorded.lock().unwrap().push((
                event.op,
                event.database.to_vec(),
                event.table.to_vec(),
                event.rowid,
            ));
        })),
    );
    source
        .exec(
            Some(
                b"CREATE TABLE t(id INTEGER PRIMARY KEY, label TEXT COLLATE NOCASE NOT NULL);
                  INSERT INTO t VALUES(7, 'backed up');
                  CREATE TEMP TABLE t(label BLOB);",
            ),
            None,
        )
        .unwrap();
    assert_eq!(
        *changes.lock().unwrap(),
        [(ChangeOp::Insert, b"main".to_vec(), b"t".to_vec(), 7)]
    );
    let mut metadata = TableColumnMetadata::default();
    assert_eq!(
        source.table_column_metadata(None, b"t", Some(b"LABEL"), &mut metadata),
        ResultCode::OK
    );
    assert_eq!(metadata.declared_type.as_deref(), Some(b"BLOB".as_slice()));
    destination
        .exec(Some(b"CREATE TABLE obsolete(old INTEGER)"), None)
        .unwrap();
    assert_eq!(
        destination.table_column_metadata(None, b"obsolete", Some(b"old"), &mut metadata),
        ResultCode::OK
    );

    let mut version = u32::MAX;
    sqlite3_file_control(
        source.connection_mut(),
        Some(b"main"),
        FileControlRequest::DataVersion(&mut version),
    )
    .unwrap();
    assert_ne!(version, u32::MAX);

    let mut backup = Some(
        ConnectionBackup::init(
            destination.connection_mut(),
            b"main",
            source.connection_mut(),
            b"main",
        )
        .unwrap(),
    );
    assert_eq!(
        destination.backup_step(&mut source, backup.as_mut().unwrap(), -1).unwrap(),
        BackupStep::Done
    );
    assert_eq!(
        destination.table_column_metadata(None, b"obsolete", Some(b"old"), &mut metadata),
        ResultCode::ERROR
    );
    assert_eq!(
        destination.table_column_metadata(Some(b"main"), b"t", Some(b"label"), &mut metadata),
        ResultCode::OK
    );
    assert_eq!(source.close_v2(), ResultCode::OK);
    assert!(!source.is_closed());
    destination.backup_finish(&mut source, &mut backup).unwrap();
    assert!(source.is_closed());

    assert_eq!(
        destination.table_column_metadata(Some(b"MAIN"), b"t", Some(b"label"), &mut metadata),
        ResultCode::OK
    );
    assert_eq!(
        metadata,
        TableColumnMetadata {
            declared_type: Some(b"TEXT".to_vec()),
            collation: Some(b"NOCASE".to_vec()),
            not_null: true,
            ..Default::default()
        }
    );
    let crate::table::GetTableOutcome::Table(result) = crate::table::sqlite3_get_table(
        &mut destination,
        Some(b"SELECT label FROM t WHERE id=7"),
    )
    .unwrap()
    else {
        panic!("expected the copied row");
    };
    assert_eq!(result.cells, [Some(b"label".to_vec()), Some(b"backed up".to_vec())]);

    assert_eq!(
        destination.table_column_metadata(None, b"t", Some(b"missing"), &mut metadata),
        ResultCode::ERROR
    );
    assert_eq!(metadata, TableColumnMetadata::default());
    assert_eq!(
        sqlite3_errmsg(Some(destination.connection())),
        b"no such table column: t.missing"
    );
    assert_eq!(destination.close(), ResultCode::OK);
}

#[test]
fn live_rollback_hook_runs_for_data_only_transactions() {
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x)"), None).unwrap();
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let hook_calls = Arc::clone(&calls);
    super::super::sqlite3_rollback_hook(db.connection_mut(), Some(Arc::new(move || {
        hook_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    })));
    db.exec(Some(b"BEGIN; INSERT INTO t VALUES(1); ROLLBACK"), None).unwrap();
    assert_eq!(calls.load(std::sync::atomic::Ordering::Relaxed), 1);
    let stmt = db.prepare_v2(Some(b"SELECT * FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_autocommit_waits_for_the_last_active_writer() {
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x)"), None).unwrap();
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let hook_calls = Arc::clone(&calls);
    super::super::sqlite3_commit_hook(db.connection_mut(), Some(Arc::new(move || {
        hook_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        false
    })));

    let stmt = db.prepare_v2(Some(b"INSERT INTO t VALUES(1) RETURNING x"), -1)
        .unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    db.exec(Some(b"INSERT INTO t VALUES(2)"), None).unwrap();
    assert_eq!(calls.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    assert_eq!(calls.load(std::sync::atomic::Ordering::Relaxed), 1);
    db.finalize(stmt).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

struct RuntimeTestFile(std::path::PathBuf);

impl RuntimeTestFile {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("sqlite-runtime-{}-{name}.db", std::process::id()));
        std::fs::OpenOptions::new().write(true).create_new(true).open(&path).unwrap();
        Self(path)
    }

    fn open(&self, flags: u32) -> ConnectionRuntime {
        use std::os::unix::ffi::OsStrExt;
        let outcome = ConnectionRuntime::open_v2(Some(self.0.as_os_str().as_bytes()), flags, None);
        assert_eq!(outcome.code, ResultCode::OK);
        outcome.connection.unwrap()
    }
}

impl Drop for RuntimeTestFile {
    fn drop(&mut self) {
        std::fs::remove_file(&self.0).unwrap();
    }
}

#[test]
fn live_serialize_uses_geometry_from_the_page_count_snapshot() {
    use storage::memdb::SerializeMode;

    let file = RuntimeTestFile::new("serialize-width");
    let mut reader = file.open(6);
    let mut writer = file.open(6);
    writer.exec(Some(b"PRAGMA page_size=8192; CREATE TABLE t(x); INSERT INTO t VALUES(9)"), None)
        .unwrap();
    assert_eq!(writer.close(), ResultCode::OK);

    let mut size = -1;
    let bytes = reader.serialize(None, SerializeMode::Copy, &mut size).unwrap().unwrap();
    assert_eq!(bytes.as_ref(), std::fs::read(&file.0).unwrap());
    assert_eq!(&bytes.as_ref()[16..18], &8192_u16.to_be_bytes());
    assert_eq!(bytes.as_ref().len() as i64, size);
    assert_eq!(reader.close(), ResultCode::OK);
}

#[test]
fn live_shared_cache_drop_retires_only_inactive_peer_virtual_tables() {
    use crate::vtab::{self, VtabHost};

    let file = RuntimeTestFile::new("shared-vtab-drop");
    let shared = 6 | 0x0002_0000;
    let mut db = file.open(shared);
    assert!(storage::btree::mutation::is_sharable(db.tree(DbId::MAIN).unwrap()));
    db.exec(Some(b"CREATE VIRTUAL TABLE solo USING rtree(id,lo,hi); DROP TABLE solo"), None)
        .unwrap();
    db.exec(Some(b"CREATE VIRTUAL TABLE r USING rtree(id,lo,hi); INSERT INTO r VALUES(1,2,3)"), None)
        .unwrap();
    let mut peer = file.open(shared);
    assert_eq!(db.tree(DbId::MAIN).unwrap().id(), peer.tree(DbId::MAIN).unwrap().id());
    let stmt = peer.prepare_v2(Some(b"SELECT * FROM r"), -1).unwrap().statement.unwrap();
    assert_eq!(peer.step(stmt).unwrap(), StepOutcome::Row);
    let table = db.find_vtab_table(DbId::MAIN, b"r").unwrap().unwrap();
    assert_eq!(db.retire_peer_vtab_instances(table).unwrap_err().code, ResultCode::LOCKED);
    let peer_table = peer.find_vtab_table(DbId::MAIN, b"r").unwrap().unwrap();
    let peer_id = vtab::sqlite3_get_vtable(&mut peer, peer_table).unwrap();
    peer.finalize(stmt).unwrap();
    db.exec(Some(b"DROP TABLE r"), None).unwrap();
    assert!(peer.vtabs.registry.instance(peer_id).is_some());
    peer.exec(Some(b"SELECT 1"), None).unwrap();
    assert!(peer.vtabs.registry.instance(peer_id).is_none());
    assert_eq!(db.close(), ResultCode::OK);
    assert_eq!(peer.close(), ResultCode::OK);
}

#[derive(Clone)]
struct TransactionProbe {
    calls: Arc<Mutex<Vec<crate::vtab::VtabCall>>>,
    fail_release: Arc<std::sync::atomic::AtomicBool>,
    sync_message: Arc<Mutex<Option<&'static [u8]>>>,
}

impl crate::virtual_tables::RuntimeVtabModule for TransactionProbe {
    fn construct(
        &self,
        db: &mut ConnectionRuntime,
        _: core::sqliteint::VirtualTableId,
        _: bool,
        _: &[&[u8]],
    ) -> DbResult<Arc<dyn crate::virtual_tables::RuntimeVtabTable>> {
        db.declare_virtual_table(b"CREATE TABLE x(value)")?;
        Ok(Arc::new(self.clone()))
    }
}

impl crate::virtual_tables::RuntimeVtabTable for TransactionProbe {
    fn best_index(
        &self,
        _: &mut ConnectionRuntime,
        _: &compiler::VtabPlanRequest<'_>,
    ) -> DbResult<compiler::VtabPlan> {
        panic!("this probe exercises virtual writes only")
    }

    fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn crate::virtual_tables::RuntimeVtabCursor>> {
        panic!("this probe exercises virtual writes only")
    }

    fn lifecycle(&self, _: &mut ConnectionRuntime, call: crate::vtab::VtabCall) -> DbResult<()> {
        self.calls.lock().unwrap().push(call);
        if matches!(call, crate::vtab::VtabCall::Savepoint(core::sqliteint::SavepointOp::Release, _))
            && self.fail_release.load(std::sync::atomic::Ordering::Relaxed)
        {
            return Err(DbError::new(ResultCode::IOERR, "probe savepoint release failed"));
        }
        Ok(())
    }

    fn sync(&self, db: &mut ConnectionRuntime) -> (DbResult<()>, Option<std::borrow::Cow<'static, [u8]>>) {
        (
            self.lifecycle(db, crate::vtab::VtabCall::Sync),
            self.sync_message.lock().unwrap().take().map(Into::into),
        )
    }

    fn supports_rename(&self) -> bool {
        true
    }

    fn rename(&self, db: &mut ConnectionRuntime, _: &[u8]) -> DbResult<()> {
        assert_eq!(db.connection().savepoints.len(), 2);
        db.exec(Some(b"INSERT INTO shadow VALUES(2), (3)"), None)
    }

    fn update(
        &self,
        _: &mut ConnectionRuntime,
        args: &mut [Mem<'static>],
        _: core::sqliteint::ConflictAction,
    ) -> Result<i64, vm::exec::exit::AbortError> {
        if args.last().and_then(Mem::as_integer) == Some(-1) {
            return Err(DbError::new(ResultCode::IOERR, "probe write I/O failed").into());
        }
        Ok(1)
    }
}

fn transaction_probe(db: &mut ConnectionRuntime) -> TransactionProbe {
    use crate::vtab::{Constructor, VtabMethods, VtabRegistration};
    let probe = TransactionProbe {
        calls: Arc::new(Mutex::new(Vec::new())),
        fail_release: Arc::new(std::sync::atomic::AtomicBool::new(false)),
        sync_message: Arc::new(Mutex::new(None)),
    };
    db.register_virtual_table_module(
        b"tx_probe",
        Some(VtabRegistration {
            callbacks: Arc::new(probe.clone()),
            methods: VtabMethods {
                version: 2,
                constructor: Constructor::Separate,
                update: true,
                destroy: true,
                begin: true,
                sync: true,
                commit: true,
                rollback: true,
                savepoint: false,
                release: true,
                rollback_to: false,
            },
            destructor: None,
        }),
    )
    .unwrap();
    db.exec(Some(b"CREATE VIRTUAL TABLE probe USING tx_probe"), None).unwrap();
    probe.calls.lock().unwrap().clear();
    probe
}

#[test]
fn live_vtab_rename_shares_user_savepoints_with_nested_sql() {
    let mut db = memory();
    transaction_probe(&mut db);
    db.exec(
        Some(b"CREATE TABLE shadow(x); SAVEPOINT outer_sp; INSERT INTO shadow VALUES(1);
               SAVEPOINT inner_sp; ALTER TABLE probe RENAME TO renamed;"),
        None,
    )
    .unwrap();
    assert_eq!(live_pragma_rows(&mut db, b"SELECT count(*) FROM shadow"), [[b"3"]]);
    db.exec(Some(b"ROLLBACK TO inner_sp; RELEASE inner_sp; RELEASE outer_sp"), None)
        .unwrap();
    assert_eq!(live_pragma_rows(&mut db, b"SELECT x FROM shadow"), [[b"1"]]);
}

#[test]
fn live_close_rolls_back_virtual_writes_before_returning_busy_or_zombie() {
    use crate::vtab::VtabCall;

    for deferred in [false, true] {
        let mut db = memory();
        let probe = transaction_probe(&mut db);
        db.exec(Some(b"BEGIN; INSERT INTO probe VALUES(7)"), None).unwrap();
        let stmt = db.prepare_v2(Some(b"SELECT 1"), -1).unwrap().statement.unwrap();
        let result = if deferred { db.close_v2() } else { db.close() };
        assert_eq!(result, if deferred { ResultCode::OK } else { ResultCode::BUSY });
        assert_eq!(*probe.calls.lock().unwrap(), [VtabCall::Begin, VtabCall::Rollback, VtabCall::Disconnect]);
        assert!(!db.is_closed());
        db.finalize(stmt).unwrap();
        if !deferred {
            assert_eq!(db.close(), ResultCode::OK);
        }
        assert!(db.is_closed());
    }
}

#[test]
fn live_busy_close_preserves_a_prepared_virtual_table_scan() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE VIRTUAL TABLE r USING rtree(id,lo,hi); INSERT INTO r VALUES(1,2,3)"),
        None,
    )
    .unwrap();
    let stmt = db.prepare_v2(Some(b"SELECT * FROM r"), -1).unwrap().statement.unwrap();
    assert_eq!(db.close(), ResultCode::BUSY);
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(db.close_v2(), ResultCode::OK);
    db.finalize(stmt).unwrap();
    assert!(db.is_closed());
}

#[test]
fn live_commit_lock_precedes_hook_and_busy_preserves_successful_xsync_diagnostic() {
    for veto in [false, true] {
        check_commit_lock_xsync_retry(veto);
    }
}

fn check_commit_lock_xsync_retry(veto: bool) {
    use crate::vtab::VtabCall;
    use std::sync::atomic::{AtomicUsize, Ordering};

    const CONSTRAINT_COMMITHOOK: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (2 << 8));
    let file = RuntimeTestFile::new("commit-lock");
    let mut writer = file.open(6);
    writer.connection_mut().set_extended_results(true);
    let mut reader = file.open(6);
    let probe = transaction_probe(&mut writer);
    writer.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1)"), None).unwrap();
    let stmt = reader.prepare_v2(Some(b"SELECT x FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(reader.step(stmt).unwrap(), StepOutcome::Row);
    let hooks = Arc::new(AtomicUsize::new(0));
    let hook_calls = Arc::clone(&hooks);
    super::super::sqlite3_commit_hook(writer.connection_mut(), Some(Arc::new(move || {
        hook_calls.fetch_add(1, Ordering::Relaxed);
        veto
    })));
    let busy = Arc::new(AtomicUsize::new(0));
    let busy_calls = Arc::clone(&busy);
    super::super::sqlite3_busy_handler(writer.connection_mut(), Some(Box::new(move |_| {
        busy_calls.fetch_add(1, Ordering::Relaxed);
        false
    })));
    writer.exec(Some(b"BEGIN; INSERT INTO t VALUES(2); INSERT INTO probe VALUES(3)"), None).unwrap();
    *probe.sync_message.lock().unwrap() = Some(b"sync detail \xff");
    let commit = writer.prepare_v2(Some(b"COMMIT"), -1).unwrap().statement.unwrap();
    for attempt in 1..=2 {
        let error = writer.step(commit).unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        assert_eq!(error.message_bytes(), b"sync detail \xff");
        assert_eq!(sqlite3_errmsg(Some(writer.connection())), b"sync detail \xff");
        assert_eq!(busy.load(Ordering::Relaxed), attempt);
        assert_eq!(hooks.load(Ordering::Relaxed), 0);
        assert!(!writer.connection().auto_commit);
    }

    reader.finalize(stmt).unwrap();
    let final_call = if veto {
        let error = writer.step(commit).unwrap_err();
        assert_eq!(error.code, CONSTRAINT_COMMITHOOK);
        assert_eq!(error.message_bytes(), b"sync detail \xff");
        assert_eq!(sqlite3_extended_errcode(Some(writer.connection())), CONSTRAINT_COMMITHOOK);
        assert_eq!(sqlite3_errmsg(Some(writer.connection())), b"sync detail \xff");
        assert_eq!(writer.finalize(commit).unwrap_err().code, CONSTRAINT_COMMITHOOK);
        VtabCall::Rollback
    } else {
        assert_eq!(writer.step(commit).unwrap(), StepOutcome::Done);
        writer.finalize(commit).unwrap();
        VtabCall::Commit
    };
    assert_eq!(hooks.load(Ordering::Relaxed), 1);
    assert_eq!(
        *probe.calls.lock().unwrap(),
        [VtabCall::Begin, VtabCall::Sync, VtabCall::Sync, VtabCall::Sync, final_call]
    );
    assert_eq!(writer.close(), ResultCode::OK);
    assert_eq!(reader.close(), ResultCode::OK);
}

#[test]
fn resetting_a_busy_commit_preserves_the_transaction() {
    for (begin, commit) in [
        (b"BEGIN IMMEDIATE".as_slice(), b"COMMIT".as_slice()),
        (b"SAVEPOINT outer", b"RELEASE outer"),
    ] {
        let file = RuntimeTestFile::new("reset-busy-commit");
        let mut writer = file.open(6);
        let mut reader = file.open(6);
        writer
            .exec(
                Some(b"PRAGMA journal_mode=delete; CREATE TABLE t(x); INSERT INTO t VALUES(1)"),
                None,
            )
            .unwrap();
        let read = reader
            .prepare_v2(Some(b"SELECT x FROM t"), -1)
            .unwrap()
            .statement
            .unwrap();
        assert_eq!(reader.step(read).unwrap(), StepOutcome::Row);
        writer.exec(Some(begin), None).unwrap();
        writer.exec(Some(b"UPDATE t SET x = 2"), None).unwrap();

        let commit = writer
            .prepare_v2(Some(commit), -1)
            .unwrap()
            .statement
            .unwrap();
        assert_eq!(writer.step(commit).unwrap_err().code, ResultCode::BUSY);
        assert!(!writer.connection().auto_commit);
        assert_eq!(writer.reset(commit).unwrap_err().code, ResultCode::BUSY);
        assert!(!writer.connection().auto_commit);

        assert_eq!(writer.step(commit).unwrap_err().code, ResultCode::BUSY);
        reader.reset(read).unwrap();
        assert_eq!(writer.step(commit).unwrap(), StepOutcome::Done);
        assert!(writer.connection().auto_commit);
        writer.finalize(commit).unwrap();
        assert_eq!(reader.step(read).unwrap(), StepOutcome::Row);
        assert_eq!(
            reader
                .with_statement(read, |stmt, host| stmt.column_int64(host, 0))
                .unwrap(),
            2
        );
        reader.finalize(read).unwrap();
        assert_eq!(writer.close(), ResultCode::OK);
        assert_eq!(reader.close(), ResultCode::OK);
    }
}

#[test]
fn live_insert_calls_busy_handler_during_rollback_journal_spill() {
    for storage in ["", " WITHOUT ROWID"] {
        check_insert_spill_busy_handler(storage);
    }
}

fn check_insert_spill_busy_handler(storage: &str) {
    let file = RuntimeTestFile::new("insert-spill");
    let mut writer = file.open(6);
    let setup = format!(
        "PRAGMA page_size=1024; PRAGMA cache_size=8;
         CREATE TABLE t(id INTEGER PRIMARY KEY, x){storage}; INSERT INTO t VALUES(1,1); BEGIN;"
    );
    writer
        .exec(Some(setup.as_bytes()), None)
        .unwrap();
    let mut reader = file.open(6);
    let read = reader.prepare_v2(Some(b"SELECT x FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(reader.step(read).unwrap(), StepOutcome::Row);
    let calls = Arc::new(Mutex::new(Vec::new()));
    let busy_calls = Arc::clone(&calls);
    super::super::sqlite3_busy_handler(writer.connection_mut(), Some(Box::new(move |count| {
        busy_calls.lock().unwrap().push(count);
        false
    })));
    writer
        .exec(
            Some(b"WITH s(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM s WHERE i<32)
                   INSERT INTO t SELECT i+1, zeroblob(900) FROM s;"),
            None,
        )
        .unwrap();
    assert_eq!(calls.lock().unwrap().first(), Some(&0), "{storage}");
    assert!(!writer.connection().auto_commit);
    reader.finalize(read).unwrap();
    writer.exec(Some(b"COMMIT"), None).unwrap();
    assert_eq!(writer.close(), ResultCode::OK);
    assert_eq!(reader.close(), ResultCode::OK);
}

#[test]
fn live_delete_calls_busy_handler_during_rollback_journal_spill() {
    let file = RuntimeTestFile::new("delete-spill");
    let mut writer = file.open(6);
    writer.exec(Some(b"PRAGMA page_size=1024; PRAGMA cache_size=8;
        CREATE TABLE t(id INTEGER PRIMARY KEY, payload);
        CREATE INDEX ix ON t(payload, id);
        WITH s(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM s WHERE i<32)
        INSERT INTO t SELECT i, zeroblob(2800) FROM s;
        BEGIN;"), None).unwrap();
    let mut reader = file.open(6);
    let read = reader.prepare_v2(Some(b"SELECT id FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(reader.step(read).unwrap(), StepOutcome::Row);
    let calls = Arc::new(Mutex::new(Vec::new()));
    let busy_calls = Arc::clone(&calls);
    super::super::sqlite3_busy_handler(writer.connection_mut(), Some(Box::new(move |count| {
        busy_calls.lock().unwrap().push(count);
        false
    })));
    writer.exec(Some(b"DELETE FROM t WHERE id > 1"), None).unwrap();
    assert_eq!(calls.lock().unwrap().first(), Some(&0));
    reader.finalize(read).unwrap();
    writer.exec(Some(b"COMMIT"), None).unwrap();
    assert_eq!(writer.close(), ResultCode::OK);
    assert_eq!(reader.close(), ResultCode::OK);
}

#[test]
fn requested_schema_reset_waits_for_a_suspended_reader() {
    use compiler::CompileHost;

    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1),(2)"), None).unwrap();
    let statement = db.prepare_v2(Some(b"SELECT x FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(statement).unwrap(), StepOutcome::Row);
    let table = CompileHost::schema(&db, DbId::MAIN).unwrap().schema.tables.find(b"t").copied().unwrap();
    db.request_schema_reset(Some(DbId::MAIN), None).unwrap();
    assert!(db.table(table).is_ok());
    assert_eq!(db.step(statement).unwrap(), StepOutcome::Row);
    db.finalize(statement).unwrap();
    assert!(db.table(table).is_err());
    db.exec(Some(b"SELECT x FROM t"), None).unwrap();
}

#[test]
fn failed_attachment_resets_catalogs_before_the_new_schema_is_installed() {
    use compiler::CompileHost;
    use core::sqliteint::{DbFlags, SchemaFlags};
    use std::os::unix::ffi::OsStrExt;

    let file = RuntimeTestFile::new("attach-encoding");
    let mut peer = file.open(6 | 0x0002_0000);
    peer.exec(
        Some(b"PRAGMA encoding='UTF-16le'; CREATE TABLE source(x); SELECT * FROM source"),
        None,
    )
    .unwrap();
    // Seed the B-tree-owned header so ATTACH fails during configuration,
    // rather than detecting the encoding mismatch while reading the file.
    let header = CompileHost::schema(&peer, DbId::MAIN).unwrap().schema;
    mutation::with_schema(
        peer.tree(DbId::MAIN).unwrap(),
        &peer.db.locks.enter_all(),
        |schema| {
            schema.file_format = header.file_format;
            schema.encoding = header.encoding;
        },
    )
    .unwrap();

    let mut db = ConnectionRuntime::open_v2(Some(b":memory:"), 6 | 0x40, None)
        .connection
        .unwrap();
    db.exec(
        Some(b"CREATE TABLE held(x); INSERT INTO held VALUES(1),(2);
               CREATE TEMP TABLE tmp(x); INSERT INTO tmp VALUES(0)"),
        None,
    )
    .unwrap();
    let reader = db.prepare_v2(Some(b"SELECT held.x FROM held CROSS JOIN tmp"), -1)
        .unwrap().statement.unwrap();
    assert_eq!(db.step(reader).unwrap(), StepOutcome::Row);
    let attach = db.prepare_v2(Some(b"ATTACH ?1 AS aux"), -1).unwrap().statement.unwrap();
    let mut uri = b"file:".to_vec();
    uri.extend_from_slice(file.0.as_os_str().as_bytes());
    uri.extend_from_slice(b"?cache=shared");
    SqlHost::bind(&mut db, attach, 1, &Value::Text { bytes: uri, encoding: Encoding::Utf8 }).unwrap();
    assert!(db.db.db_flags.contains(DbFlags::SCHEMA_KNOWN_OK));

    let error = db.step(attach).unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(
        error.message_bytes(),
        b"attached databases must use the same text encoding as main database"
    );
    assert!(!db.db.db_flags.contains(DbFlags::SCHEMA_KNOWN_OK));
    let main = CompileHost::schema(&db, DbId::MAIN).unwrap().schema;
    assert!(main.flags.contains(SchemaFlags::RESET_WANTED));
    assert!(main.tables.find(b"held").is_some());
    let temp = CompileHost::schema(&db, DbId::TEMP).unwrap().schema;
    assert!(temp.flags.contains(SchemaFlags::RESET_WANTED));
    assert_eq!(db.db.databases.len(), 2);

    assert_eq!(db.finalize(attach).unwrap_err().code, ResultCode::ERROR);
    assert_eq!(db.step(reader).unwrap(), StepOutcome::Row);
    db.finalize(reader).unwrap();
    db.exec(Some(b"ATTACH ':memory:' AS aux; SELECT * FROM held, tmp"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
    assert_eq!(peer.close(), ResultCode::OK);
}

#[test]
fn drop_index_and_triggers_unlink_only_the_named_catalog_objects() {
    use compiler::CompileHost;

    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE held(x); INSERT INTO held VALUES(1),(2);
               CREATE TABLE target(x); CREATE TABLE audit(x);
               CREATE TEMP TABLE spared(x);
               CREATE INDEX idx ON target(x);
               CREATE TRIGGER kept AFTER INSERT ON target BEGIN INSERT INTO audit VALUES(new.x); END;
               CREATE TRIGGER removed AFTER INSERT ON target BEGIN INSERT INTO audit VALUES(99); END;
               CREATE TEMP TRIGGER removed AFTER INSERT ON main.target BEGIN INSERT INTO audit VALUES(98); END;"),
        None,
    )
    .unwrap();
    let main = CompileHost::schema(&db, DbId::MAIN).unwrap().schema;
    let target = *main.tables.find(b"target").unwrap();
    let index = *main.indexes.find(b"idx").unwrap();
    let kept = *main.triggers.find(b"kept").unwrap();
    let removed = *main.triggers.find(b"removed").unwrap();
    let temp = CompileHost::schema(&db, DbId::TEMP).unwrap().schema;
    let spared = *temp.tables.find(b"spared").unwrap();
    let temp_trigger = *temp.triggers.find(b"removed").unwrap();

    let reader = db.prepare_v2(Some(b"SELECT x FROM held"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(reader).unwrap(), StepOutcome::Row);
    db.exec(
        Some(b"DROP TRIGGER main.REMOVED; DROP TRIGGER temp.REMOVED; INSERT INTO target VALUES(7)"),
        None,
    )
    .unwrap();
    assert_eq!(db.table(target).unwrap().triggers, [kept]);
    assert!(db.trigger(removed).is_err());
    assert!(db.trigger(temp_trigger).is_err());
    assert_eq!(db.step(reader).unwrap(), StepOutcome::Row);
    db.finalize(reader).unwrap();
    let audit = db.prepare_v2(Some(b"SELECT x FROM audit"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(audit).unwrap(), StepOutcome::Row);
    assert_eq!(db.with_statement(audit, |stmt, host| stmt.column_int64(host, 0)).unwrap(), 7);
    assert_eq!(db.step(audit).unwrap(), StepOutcome::Done);
    db.finalize(audit).unwrap();

    db.exec(Some(b"DROP INDEX main.IDX"), None).unwrap();
    assert!(db.index(index).is_err());
    assert!(db.table(target).unwrap().indexes.is_empty());
    assert!(db.table(spared).is_ok());
    db.exec(Some(b"CREATE INDEX idx ON target(x)"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn native_vm_resets_the_init_generation_at_the_configured_threshold() {
    use crate::main::part_02::{sqlite3_test_control, TestControl};
    use core::global::SQLITE3_CONFIG;

    struct RestoreThreshold(i32);
    impl Drop for RestoreThreshold {
        fn drop(&mut self) {
            sqlite3_test_control(TestControl::OnceResetThreshold(self.0)).unwrap();
        }
    }

    let mut db = memory();
    let stmt = db.prepare_v2(Some(b"SELECT (SELECT 1),2,3,4,5,6,7,8,9,10"), -1)
        .unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    db.reset(stmt).unwrap();
    let restore = RestoreThreshold(SQLITE3_CONFIG.read().unwrap().once_reset_threshold);
    sqlite3_test_control(TestControl::OnceResetThreshold(1)).unwrap();
    let step = db.step(stmt);
    drop(restore);
    assert_eq!(step.unwrap(), StepOutcome::Row);
    db.reset(stmt).unwrap();

    db.with_statement(stmt, |stmt, host| stmt.explain(host, 1, false)).unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    db.with_statement(stmt, |stmt, host| {
        assert_eq!(stmt.column_text(host, 1, Encoding::Utf8)?, Some(b"Init".as_slice()));
        assert_eq!(stmt.column_int64(host, 2)?, 1);
        Ok(())
    })
    .unwrap();
    db.finalize(stmt).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn prepare_reports_the_name_of_the_locked_shared_schema() {
    let file = RuntimeTestFile::new("locked-schema");
    let mut writer = file.open(6 | 0x0002_0000);
    let mut reader = ConnectionRuntime::open_v2(Some(b":memory:"), 6 | 0x40, None).connection.unwrap();
    let attach = format!("ATTACH 'file:{}?cache=shared' AS locked_db", file.0.display());
    reader.exec(Some(attach.as_bytes()), None).unwrap();
    reader.connection_mut().set_extended_results(true);
    writer.exec(Some(b"BEGIN; CREATE TABLE pending(x)"), None).unwrap();
    let failure = reader.prepare_v2(Some(b"SELECT 1"), -1).err().unwrap().error;
    assert_eq!(failure.code, ResultCode(ResultCode::LOCKED.0 | (1 << 8)));
    assert_eq!(failure.message_bytes(), b"database schema is locked: locked_db");
    writer.exec(Some(b"ROLLBACK"), None).unwrap();
    assert_eq!(writer.close(), ResultCode::OK);
    assert_eq!(reader.close(), ResultCode::OK);
}

#[test]
fn vm_step_does_not_wait_for_an_unused_shared_attachment() {
    use std::{sync::mpsc, time::Duration};

    let file = RuntimeTestFile::new("unused-shared-tree");
    let mut db = ConnectionRuntime::open_v2(Some(b":memory:"), 6 | 0x40, None).connection.unwrap();
    let attach = format!("ATTACH 'file:{}?cache=shared' AS peer_db", file.0.display());
    db.exec(Some(attach.as_bytes()), None).unwrap();
    db.exec(Some(b"CREATE TABLE own(x); INSERT INTO own VALUES(1)"), None).unwrap();
    let stmt = db.prepare_v2(Some(b"SELECT x FROM own"), -1).unwrap().statement.unwrap();
    std::thread::scope(|scope| {
        let (ready, held) = mpsc::channel();
        let (done, stepped) = mpsc::channel();
        let file = &file;
        let peer = scope.spawn(move || {
            let mut peer = file.open(6 | 0x0002_0000);
            let guard = peer.tree(DbId::MAIN).unwrap().enter(&peer.db.locks).unwrap();
            ready.send(()).unwrap();
            let stepped_before_release = stepped.recv_timeout(Duration::from_secs(2)).is_ok();
            drop(guard);
            assert_eq!(peer.close(), ResultCode::OK);
            stepped_before_release
        });
        held.recv().unwrap();
        assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
        assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
        let _ = done.send(());
        assert!(peer.join().unwrap());
    });
    db.finalize(stmt).unwrap();
}

#[test]
fn scoped_scalar_keeps_shared_admission_and_allows_nested_sql() {
    use crate::main::part_01::{sqlite3_create_function, FunctionCallbacks};
    use core::sqliteint::SQLITE_FUNC_ADAPTER_SCOPED;
    use std::{sync::mpsc, time::Duration};

    let file = RuntimeTestFile::new("scoped-scalar-shared-tree");
    let mut db = file.open(6 | 0x0002_0000);
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(19)"), None).unwrap();
    assert_eq!(sqlite3_create_function(
        db.connection_mut(), b"scoped", 0, 1 | SQLITE_FUNC_ADAPTER_SCOPED,
        FunctionCallbacks::Scalar(Arc::new(|ctx, _| ctx.set_result(Value::Integer(7)))),
    ), ResultCode::OK);
    let stmt = db.prepare_v2(Some(b"SELECT scoped() FROM t"), -1).unwrap().statement.unwrap();
    std::thread::scope(|scope| {
        let (ready, peer_ready) = mpsc::channel();
        let (callback, running) = mpsc::channel();
        let (entered, peer_entered) = mpsc::channel();
        let file = &file;
        let peer = scope.spawn(move || {
            let mut peer = file.open(6 | 0x0002_0000);
            ready.send(()).unwrap();
            running.recv().unwrap();
            let guard = peer.tree(DbId::MAIN).unwrap().enter(&peer.db.locks).unwrap();
            entered.send(()).unwrap();
            drop(guard);
            assert_eq!(peer.close(), ResultCode::OK);
        });
        peer_ready.recv().unwrap();
        let peer_entered = Mutex::new(peer_entered);
        db.set_scoped_function_invoker(move |db, invoke| {
            callback.send(()).unwrap();
            assert_eq!(peer_entered.lock().unwrap().recv_timeout(Duration::from_millis(100)),
                Err(mpsc::RecvTimeoutError::Timeout));
            let nested = SqlHost::prepare(db, b"SELECT x FROM t", PrepareFlags::default())?.unwrap();
            assert_eq!(SqlHost::step(db, nested)?, StepOutcome::Row);
            assert_eq!(SqlHost::column(db, nested, 0)?, &Value::Integer(19));
            SqlHost::finalize(db, nested)?;
            invoke()
        });
        assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
        peer.join().unwrap();
    });
    db.finalize(stmt).unwrap();
}

fn damage_runtime_test_table(file: &RuntimeTestFile) {
    use std::os::unix::fs::FileExt;

    let mut db = file.open(6);
    db.exec(
        Some(b"PRAGMA page_size=1024; CREATE TABLE damaged(x); INSERT INTO damaged VALUES(1);
               CREATE TABLE healthy(x); INSERT INTO healthy VALUES(1);"),
        None,
    )
    .unwrap();
    let schema = db.prepare_v2(
        Some(b"SELECT rootpage FROM sqlite_schema WHERE name='damaged'"), -1,
    ).unwrap().statement.unwrap();
    assert_eq!(db.step(schema).unwrap(), StepOutcome::Row);
    let root = db.with_statement(schema, |stmt, host| stmt.column_int64(host, 0)).unwrap();
    assert!(root > 1);
    db.finalize(schema).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
    std::fs::OpenOptions::new()
        .write(true)
        .open(&file.0)
        .unwrap()
        .write_all_at(&[0], (root as u64 - 1) * 1024)
        .unwrap();
}

#[test]
fn live_corrupt_read_protects_the_open_transaction_until_rollback() {
    let file = RuntimeTestFile::new("corrupt-read");
    damage_runtime_test_table(&file);
    let mut db = file.open(6);
    db.exec(Some(b"BEGIN"), None).unwrap();
    for sql in [
        b"SELECT x FROM damaged".as_slice(),
        b"INSERT INTO healthy VALUES(2)",
    ] {
        assert_eq!(db.exec(Some(sql), None).unwrap_err().code, ResultCode::CORRUPT);
        assert!(!db.connection().auto_commit);
    }
    db.exec(Some(b"ROLLBACK; BEGIN"), None).unwrap();
    assert_eq!(
        db.exec(Some(b"SELECT x FROM damaged"), None).unwrap_err().code,
        ResultCode::CORRUPT
    );
    assert_eq!(db.exec(Some(b"COMMIT"), None).unwrap_err().code, ResultCode::CORRUPT);
    assert!(db.connection().auto_commit);
    db.exec(Some(b"SAVEPOINT s"), None).unwrap();
    for sql in [
        b"SELECT x FROM damaged".as_slice(),
        b"RELEASE s",
        b"INSERT INTO healthy VALUES(3)",
    ] {
        assert_eq!(db.exec(Some(sql), None).unwrap_err().code, ResultCode::CORRUPT);
        assert!(!db.connection().auto_commit);
    }
    db.exec(Some(b"ROLLBACK; INSERT INTO healthy VALUES(3)"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_corrupt_commit_retry_retains_the_xsync_diagnostic() {
    use crate::vtab::VtabCall;

    let file = RuntimeTestFile::new("corrupt-commit-retry");
    damage_runtime_test_table(&file);
    let mut writer = file.open(6);
    let probe = transaction_probe(&mut writer);
    let mut reader = file.open(6);
    let read = reader.prepare_v2(Some(b"SELECT x FROM healthy"), -1).unwrap().statement.unwrap();
    assert_eq!(reader.step(read).unwrap(), StepOutcome::Row);
    writer.exec(Some(b"BEGIN; INSERT INTO healthy VALUES(2); INSERT INTO probe VALUES(3)"), None)
        .unwrap();
    *probe.sync_message.lock().unwrap() = Some(b"sync detail \xfe");
    let commit = writer.prepare_v2(Some(b"COMMIT"), -1).unwrap().statement.unwrap();
    let error = writer.step(commit).unwrap_err();
    assert_eq!(error.code, ResultCode::BUSY);
    assert_eq!(error.message_bytes(), b"sync detail \xfe");
    reader.finalize(read).unwrap();

    assert_eq!(writer.exec(Some(b"SELECT x FROM damaged"), None).unwrap_err().code, ResultCode::CORRUPT);
    let error = writer.step(commit).unwrap_err();
    assert_eq!(error.code, ResultCode::CORRUPT);
    assert_eq!(error.message_bytes(), b"sync detail \xfe");
    assert_eq!(sqlite3_errmsg(Some(writer.connection())), b"sync detail \xfe");
    assert_eq!(writer.finalize(commit).unwrap_err().code, ResultCode::CORRUPT);
    assert_eq!(*probe.calls.lock().unwrap(), [VtabCall::Begin, VtabCall::Sync, VtabCall::Rollback]);
    assert_eq!(writer.close(), ResultCode::OK);
    assert_eq!(reader.close(), ResultCode::OK);
}

#[test]
fn live_expression_index_fallback_uses_current_schema_metadata() {
    use crate::main::part_01::{sqlite3_create_function, FunctionCallbacks};
    use core::sqliteint::{Value, SQLITE_FUNC_CONSTANT};

    fn register(db: &mut ConnectionRuntime, value: f64) {
        assert_eq!(
            sqlite3_create_function(
                db.connection_mut(),
                b"indexed_value",
                1,
                Encoding::Utf8 as u32 | SQLITE_FUNC_CONSTANT,
                FunctionCallbacks::Scalar(Arc::new(move |ctx, _| {
                    ctx.set_result(Value::Real(value));
                })),
            ),
            ResultCode::OK
        );
    }

    let mut db = memory();
    register(&mut db, 1.5);
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1),(2);
                   CREATE INDEX t_expr ON t(indexed_value(x));"), None).unwrap();
    register(&mut db, 1.5_f64.next_up());
    let mut messages = Vec::new();
    db.exec(Some(b"PRAGMA integrity_check"), Some(&mut |_, _, row| {
        messages.push(row.unwrap()[0].clone().unwrap());
        false
    })).unwrap();
    assert_eq!(
        messages,
        [
            b"index t_expr stores an imprecise floating-point value for row 1",
            b"index t_expr stores an imprecise floating-point value for row 2",
        ]
    );

    register(&mut db, 9.5);
    db.exec(Some(b"DELETE FROM t WHERE rowid=1"), None).unwrap();
    let stmt = db.prepare_v2(Some(b"SELECT rowid FROM t INDEXED BY t_expr"), -1)
        .unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(db.with_statement(stmt, |stmt, host| stmt.column_int64(host, 0)).unwrap(), 2);
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_commuted_vector_range_uses_cte_collation() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE seed(x TEXT COLLATE NOCASE, y NUMERIC);
              INSERT INTO seed VALUES ('A',2);
              CREATE TABLE t(a TEXT COLLATE BINARY, b NUMERIC);
              INSERT INTO t VALUES ('A',4),('A',1),('B',1),('a',2),('a',3);
              CREATE INDEX t_ab ON t(a COLLATE NOCASE,b);",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"WITH c AS MATERIALIZED (SELECT x,y FROM seed)
              SELECT t.b FROM c CROSS JOIN t INDEXED BY t_ab
              WHERE (c.x,c.y) < (t.a,t.b) ORDER BY t.b;",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"1", b"3", b"4"]);
}

#[test]
fn live_expression_index_in_uses_cte_collation() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE seed(x TEXT COLLATE NOCASE);
              INSERT INTO seed VALUES ('A');
              CREATE TABLE t(a TEXT, b TEXT);
              INSERT INTO t VALUES ('A','yes'),('B','no');
              CREATE INDEX t_lower ON t(lower(a) COLLATE NOCASE);",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"WITH c AS MATERIALIZED (SELECT x FROM seed)
              SELECT t.b FROM t INDEXED BY t_lower
              WHERE lower(t.a) IN (SELECT c.x FROM c);",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"yes"]);
}

#[test]
fn live_corrupt_filesystem_logs_before_statement_abort() {
    use core::global::SQLITE3_CONFIG;
    use core::sqliteint::{FileName, LogSink};
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::Duration;
    use vfs::os::{self, Access, FullPath, LockLevel, SyncFlags, Vfs, VfsFile};

    struct FaultVfs {
        base: Arc<dyn Vfs>,
        armed: Arc<AtomicBool>,
    }

    impl Vfs for FaultVfs {
        fn name(&self) -> &[u8] {
            b"runtime-corruptfs"
        }
        fn max_pathname(&self) -> usize {
            self.base.max_pathname()
        }
        fn open(&self, name: Option<&FileName>, flags: OpenFlags)
            -> DbResult<(Box<dyn VfsFile>, OpenFlags)>
        {
            let (file, actual) = self.base.open(name, flags)?;
            if flags.contains(OpenFlags::MAIN_DB) {
                Ok((Box::new(FaultFile { file, armed: self.armed.clone() }), actual))
            } else {
                Ok((file, actual))
            }
        }
        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            self.base.access(path, mode)
        }
        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            self.base.full_pathname(path, capacity)
        }
        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.base.randomness(output)
        }
        fn sleep(&self, duration: Duration) -> Duration {
            self.base.sleep(duration)
        }
        fn current_time(&self) -> DbResult<f64> {
            self.base.current_time()
        }
    }

    struct FaultFile {
        file: Box<dyn VfsFile>,
        armed: Arc<AtomicBool>,
    }

    impl VfsFile for FaultFile {
        fn close(self: Box<Self>) -> DbResult<()> {
            self.file.close()
        }
        fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
            if offset > 0 && self.armed.swap(false, Ordering::Relaxed) {
                let corruptfs = ResultCode(ResultCode::IOERR.0 | (33 << 8));
                return Err(DbError::new(corruptfs, "injected filesystem corruption"));
            }
            self.file.read(offset, output)
        }
        fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
            self.file.write(offset, input)
        }
        fn truncate(&mut self, size: u64) -> DbResult<()> {
            self.file.truncate(size)
        }
        fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
            self.file.sync(flags)
        }
        fn file_size(&mut self) -> DbResult<u64> {
            self.file.file_size()
        }
        fn lock(&mut self, level: LockLevel) -> DbResult<()> {
            self.file.lock(level)
        }
        fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
            self.file.unlock(level)
        }
        fn check_reserved_lock(&mut self) -> DbResult<bool> {
            self.file.check_reserved_lock()
        }
    }

    struct RestoreLog(Option<LogSink>);
    impl Drop for RestoreLog {
        fn drop(&mut self) {
            SQLITE3_CONFIG.write().unwrap().log = self.0.take();
        }
    }

    let file = RuntimeTestFile::new("corruptfs");
    let mut db = file.open(6);
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1)"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
    let armed = Arc::new(AtomicBool::new(false));
    let vfs: Arc<dyn Vfs> = Arc::new(FaultVfs {
        base: os::vfs_find(None).unwrap().unwrap(),
        armed: armed.clone(),
    });
    os::vfs_register(vfs.clone(), false).unwrap();
    let outcome = ConnectionRuntime::open_v2(Some(file.0.as_os_str().as_bytes()), 1, Some(vfs.name()));
    os::vfs_unregister(&vfs).unwrap();
    assert_eq!(outcome.code, ResultCode::OK);
    let mut db = outcome.connection.unwrap();
    let stmt = db.prepare_v2(Some(b"SELECT x FROM t"), -1).unwrap().statement.unwrap();

    let events = Arc::new(Mutex::new(Vec::new()));
    let recorded = events.clone();
    let thread = std::thread::current().id();
    let sink: LogSink = Arc::new(move |code, message| {
        if std::thread::current().id() == thread
            && (message.starts_with(b"database corruption at line ")
                || message.starts_with(b"statement aborts at "))
        {
            recorded.lock().unwrap().push((code, message.to_vec()));
        }
    });
    let restore = RestoreLog(SQLITE3_CONFIG.write().unwrap().log.replace(sink));
    armed.store(true, Ordering::Relaxed);
    assert_eq!(db.step(stmt).unwrap_err().code, ResultCode::CORRUPT);
    drop(restore);
    let events = events.lock().unwrap();
    let [(breakpoint, corruption), (abort, statement)] = events.as_slice() else {
        panic!("expected both corruption and statement diagnostics, got {events:?}");
    };
    assert_eq!((*breakpoint, *abort), (ResultCode::CORRUPT, ResultCode::CORRUPT));
    assert!(corruption.starts_with(b"database corruption at line "));
    assert!(statement.starts_with(b"statement aborts at "));
    assert!(statement.ends_with(b"[SELECT x FROM t]"));
    assert_eq!(db.finalize(stmt).unwrap_err().code, ResultCode::CORRUPT);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_ioerr_rolls_back_earlier_writes_and_outer_savepoints() {
    let mut db = memory();
    transaction_probe(&mut db);
    db.exec(Some(b"CREATE TABLE t(x); BEGIN; SAVEPOINT keep; INSERT INTO t VALUES(7)"), None)
        .unwrap();
    assert_eq!(db.exec(Some(b"INSERT INTO probe VALUES(-1)"), None).unwrap_err().code, ResultCode::IOERR);
    assert!(db.connection().auto_commit);
    assert!(db.connection().savepoints.is_empty());
    let stmt = db.prepare_v2(Some(b"SELECT * FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_statement_journal_error_forces_full_rollback() {
    let mut db = memory();
    let probe = transaction_probe(&mut db);
    db.exec(
        Some(b"CREATE TABLE t(x UNIQUE); BEGIN; SAVEPOINT keep; INSERT INTO probe VALUES(7);
               INSERT INTO t VALUES(7);"),
        None,
    )
    .unwrap();
    probe.fail_release.store(true, std::sync::atomic::Ordering::Relaxed);
    let error = db.exec(Some(b"INSERT INTO t VALUES(8),(7)"), None).unwrap_err();
    assert_eq!(error.code, ResultCode::IOERR);
    assert!(db.connection().auto_commit);
    assert!(db.connection().savepoints.is_empty());
    let stmt = db.prepare_v2(Some(b"SELECT * FROM t"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_attached_commit_deletes_one_super_journal_with_both_children_prepared() {
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use std::time::Duration;
    use vfs::os::{Access, FullPath, Vfs, VfsFile};

    struct CommitVfs {
        base: Arc<dyn Vfs>,
        children: [std::path::PathBuf; 2],
        delete_attempts: Mutex<Vec<bool>>,
    }

    impl Vfs for CommitVfs {
        fn name(&self) -> &[u8] {
            b"super-journal-observer"
        }
        fn max_pathname(&self) -> usize {
            self.base.max_pathname()
        }
        fn open(&self, name: Option<&core::sqliteint::FileName>, flags: OpenFlags)
            -> DbResult<(Box<dyn VfsFile>, OpenFlags)>
        {
            assert!(flags.contains(OpenFlags::SUPER_JOURNAL | OpenFlags::EXCLUSIVE | OpenFlags::CREATE));
            self.base.open(name, flags)
        }
        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            self.base.access(path, mode)
        }
        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            self.base.full_pathname(path, capacity)
        }
        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.base.randomness(output)
        }
        fn sleep(&self, duration: Duration) -> Duration {
            self.base.sleep(duration)
        }
        fn current_time(&self) -> DbResult<f64> {
            self.base.current_time()
        }
        fn delete(&self, path: &Path, sync_directory: bool) -> DbResult<()> {
            assert!(sync_directory, "deleting the super-journal is the commit point");
            let mut expected = Vec::new();
            for child in &self.children {
                expected.extend_from_slice(child.as_os_str().as_bytes());
                expected.push(0);
                let bytes = std::fs::read(child).unwrap();
                let parent = path.as_os_str().as_bytes();
                assert!(bytes.windows(parent.len()).any(|name| name == parent));
            }
            assert_eq!(std::fs::read(path).unwrap(), expected);
            let mut attempts = self.delete_attempts.lock().unwrap();
            let fail = attempts.is_empty();
            attempts.push(fail);
            if fail {
                return Err(DbError::new(ResultCode::IOERR, "failed before the common commit point"));
            }
            self.base.delete(path, sync_directory)
        }
    }

    let main = RuntimeTestFile::new("commit-main");
    let aux = RuntimeTestFile::new("commit-aux");
    let mut db = main.open(6);
    let setup = format!(
        "ATTACH '{}' AS aux; PRAGMA main.synchronous=FULL; PRAGMA aux.synchronous=FULL; \
         CREATE TABLE main.t(x); CREATE TABLE aux.t(x);",
        aux.0.to_string_lossy().replace('\'', "''"),
    );
    db.exec(Some(setup.as_bytes()), None).unwrap();
    let child = |id| {
        let name = storage::btree::mutation::journal_name(db.tree(id).unwrap()).unwrap();
        Path::new(std::ffi::OsStr::from_bytes(&name.path)).to_owned()
    };
    let vfs = Arc::new(CommitVfs {
        base: db.db.vfs.clone().unwrap(),
        children: [child(DbId::MAIN), child(DbId::new(2).unwrap())],
        delete_attempts: Mutex::new(Vec::new()),
    });
    db.db.vfs = Some(vfs.clone());
    let transaction = b"BEGIN; INSERT INTO main.t VALUES(7); INSERT INTO aux.t VALUES(8); COMMIT";
    assert_eq!(db.exec(Some(transaction), None).unwrap_err().code, ResultCode::IOERR);
    let query = b"SELECT * FROM main.t UNION ALL SELECT * FROM aux.t";
    let mut results = Vec::new();
    db.exec(Some(query), Some(&mut |_, _, row| {
        results.push(row.unwrap()[0].clone().unwrap());
        false
    })).unwrap();
    assert!(results.is_empty());
    db.exec(Some(transaction), None).unwrap();
    db.exec(Some(query), Some(&mut |_, _, row| {
        results.push(row.unwrap()[0].clone().unwrap());
        false
    })).unwrap();
    assert_eq!(results, [b"7", b"8"]);
    assert_eq!(*vfs.delete_attempts.lock().unwrap(), [true, false]);
    assert!(vfs.children.iter().all(|path| !path.exists()));
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn recursive_cte_star_preserves_anchor_diagnostic_unless_width_differs() {
    let mut db = memory();
    for (sql, expected) in [
        (
            b"WITH RECURSIVE c(i) AS (SELECT * UNION ALL SELECT i+1 FROM c WHERE i<10) SELECT i FROM c".as_slice(),
            b"no tables specified".as_slice(),
        ),
        (
            b"WITH RECURSIVE c(i) AS (SELECT 5,* UNION ALL SELECT i+1 FROM c WHERE i<10) SELECT i FROM c",
            b"no tables specified",
        ),
        (
            b"WITH RECURSIVE c(i,j) AS (SELECT 5,* UNION ALL SELECT i+1,11 FROM c WHERE i<10) SELECT i FROM c",
            b"table c has 1 values for 2 columns",
        ),
    ] {
        assert_eq!(db.exec(Some(sql), None).unwrap_err().message_bytes(), expected);
    }
}

struct SpillProbe {
    base: Arc<dyn vfs::os::Vfs>,
    observed_flags: OpenFlags,
    opens: std::sync::atomic::AtomicUsize,
}

impl vfs::os::Vfs for SpillProbe {
    fn name(&self) -> &[u8] {
        b"runtime-spill-probe"
    }
    fn max_pathname(&self) -> usize {
        self.base.max_pathname()
    }
    fn open(
        &self,
        name: Option<&core::sqliteint::FileName>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn vfs::os::VfsFile>, OpenFlags)> {
        if flags.contains(self.observed_flags) {
            self.opens.fetch_add(1, Relaxed);
        }
        self.base.open(name, flags)
    }
    fn delete(&self, path: &std::path::Path, sync_directory: bool) -> DbResult<()> {
        self.base.delete(path, sync_directory)
    }
    fn access(&self, path: &std::path::Path, mode: vfs::os::Access) -> DbResult<bool> {
        self.base.access(path, mode)
    }
    fn full_pathname(&self, path: &std::path::Path, capacity: usize) -> DbResult<vfs::os::FullPath> {
        self.base.full_pathname(path, capacity)
    }
    fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
        self.base.randomness(output)
    }
    fn sleep(&self, duration: std::time::Duration) -> std::time::Duration {
        self.base.sleep(duration)
    }
    fn current_time(&self) -> DbResult<f64> {
        self.base.current_time()
    }
}

#[test]
fn live_write_transaction_respects_temp_store_for_subjournals() {
    use std::os::unix::ffi::OsStrExt;
    use vfs::os;

    super::super::sqlite3_initialize().unwrap();
    let probe = Arc::new(SpillProbe {
        base: os::vfs_find(None).unwrap().unwrap(),
        observed_flags: OpenFlags::SUBJOURNAL,
        opens: Default::default(),
    });
    for (name, temp_store, spills) in [
        ("file-subjournal", b"PRAGMA temp_store=FILE".as_slice(), true),
        ("memory-subjournal", b"PRAGMA temp_store=MEMORY", false),
    ] {
        let file = RuntimeTestFile::new(name);
        let vfs: Arc<dyn os::Vfs> = probe.clone();
        os::vfs_register(vfs.clone(), false).unwrap();
        let opened = ConnectionRuntime::open_v2(Some(file.0.as_os_str().as_bytes()), 6, Some(vfs.name()));
        os::vfs_unregister(&vfs).unwrap();
        assert_eq!(opened.code, ResultCode::OK);
        let mut db = opened.connection.unwrap();
        db.exec(Some(temp_store), None).unwrap();
        db.exec(
            Some(b"PRAGMA page_size=4096; CREATE TABLE t(x);
                   WITH r(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM r WHERE i<32)
                   INSERT INTO t SELECT zeroblob(3500) FROM r;
                   BEGIN; UPDATE t SET x=zeroblob(3501); SAVEPOINT sp;
                   UPDATE t SET x=zeroblob(3502); ROLLBACK TO sp; RELEASE sp; COMMIT;"),
            None,
        )
        .unwrap();
        assert_eq!(live_pragma_rows(&mut db, b"SELECT count(*) FROM t WHERE length(x)=3501"), [[b"32"]]);
        assert_eq!(probe.opens.swap(0, Relaxed) > 0, spills);
        assert_eq!(db.close(), ResultCode::OK);
    }
}

#[test]
fn live_sorter_spills_using_the_main_cache_size_and_temp_store() {
    use core::status::SQLITE_DBSTATUS_TEMPBUF_SPILL;

    let mut db = memory();
    db.exec(
        Some(
            b"PRAGMA main.page_size=512; CREATE TABLE items(x, y);
               WITH r(x) AS (VALUES(1) UNION ALL SELECT x+1 FROM r WHERE x<1024)
               INSERT INTO items SELECT x, zeroblob(1000) FROM r;",
        ),
        None,
    )
    .unwrap();
    let probe = Arc::new(SpillProbe {
        base: db.db.vfs.clone().unwrap(),
        observed_flags: OpenFlags::TEMP_JOURNAL,
        opens: Default::default(),
    });
    db.db.vfs = Some(probe.clone());
    for (pragmas, spills) in [
        (
            b"PRAGMA temp_store=FILE; PRAGMA main.cache_size=16".as_slice(),
            true,
        ),
        (b"PRAGMA main.cache_size=-4096", false),
        (
            b"PRAGMA main.cache_size=16; PRAGMA temp_store=MEMORY",
            false,
        ),
    ] {
        db.exec(Some(pragmas), None).unwrap();
        let mut rows = Vec::new();
        db.exec(
            Some(b"SELECT count(*), sum(length(y)) FROM items GROUP BY (x % 4)"),
            Some(&mut |_, _, row| {
                let row = row.unwrap();
                rows.push((row[0].clone().unwrap(), row[1].clone().unwrap()));
                false
            }),
        )
        .unwrap();
        let group = (b"256".to_vec(), b"256000".to_vec());
        assert_eq!(rows, vec![group; 4]);
        assert_eq!(probe.opens.swap(0, Relaxed) != 0, spills);
        let (bytes, highwater) = db.db_status64(SQLITE_DBSTATUS_TEMPBUF_SPILL, true).unwrap();
        assert_eq!(highwater, 0);
        assert_eq!(bytes > 0, spills);
        assert_eq!(db.db_status64(SQLITE_DBSTATUS_TEMPBUF_SPILL, false).unwrap(), (0, 0));
    }
}

#[test]
fn invalid_alias_after_cte_wildcard_reports_the_syntax_error() {
    let mut db = memory();
    let sql = b"WITH i(x) AS (
        VALUES(1) UNION ALL SELECT x+1 FRO, a.b,O. * ,I\xc2\xaci O, a.b,O. * ORDER BY 1
      )
      SELECT x,O. * O FROM i \xc2\xacI,I? 10;";
    assert_eq!(
        db.exec(Some(sql), None).unwrap_err().message_bytes(),
        b"near \"O\": syntax error"
    );
    assert_eq!(
        db.exec(Some(b"SELECT nonexistent.* FROM nonexistent"), None)
            .unwrap_err()
            .message_bytes(),
        b"no such table: nonexistent"
    );
}

#[test]
fn flattening_nested_ctes_enforces_the_from_term_limit() {
    let mut db = memory();
    let sql = b"
        WITH RECURSIVE c AS NOT MATERIALIZED (
            WITH RECURSIVE c AS NOT MATERIALIZED (
                WITH RECURSIVE c AS NOT MATERIALIZED (
                    WITH RECURSIVE c AS NOT MATERIALIZED (
                        WITH c AS (VALUES(0))
                        SELECT 1 FROM c LEFT JOIN c ON ltrim(1)
                    )
                    SELECT 1 FROM c,c,c,c,c,c,c,c,c
                )
                SELECT 2 FROM c,c,c,c,c,c,c,c,c
            )
            SELECT 3 FROM c,c,c,c,c,c,c,c,c
        )
        SELECT 4 FROM c,c,c,c,c,c,c,c,c";
    assert_eq!(
        db.exec(Some(sql), None).unwrap_err().message_bytes(),
        b"too many FROM clause terms, max: 200"
    );
}

#[test]
fn legacy_trace_preserves_fts4_shadow_sql_and_order() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE VIRTUAL TABLE x1 USING fts4;
              INSERT INTO x1 VALUES('Cloudy, with a high near 16');
              INSERT INTO x1 VALUES('Wind chill values as low as -13');",
        ),
        None,
    )
    .unwrap();
    let traces = Arc::new(Mutex::new(Vec::new()));
    let recorded = Arc::clone(&traces);
    super::super::sqlite3_trace(
        &mut db.db,
        Some(Arc::new(move |sql| recorded.lock().unwrap().push(sql.to_vec()))),
    );
    for (sql, expected) in [
        (
            b"INSERT INTO x1 VALUES('North northwest wind between 8 and 14 mph');".as_slice(),
            [
                b"-- DELETE FROM 'main'.'x1_segdir' WHERE level = ?".as_slice(),
                b"-- INSERT INTO 'main'.'x1_content' VALUES(?,(?))",
                b"-- REPLACE INTO 'main'.'x1_docsize' VALUES(?,?)",
                b"-- SELECT value FROM 'main'.'x1_stat' WHERE id=?",
                b"-- REPLACE INTO 'main'.'x1_stat' VALUES(?,?)",
                b"-- SELECT (SELECT max(idx) FROM 'main'.'x1_segdir' WHERE level = ?) + 1",
                b"-- SELECT coalesce((SELECT max(blockid) FROM 'main'.'x1_segments') + 1, 1)",
                b"-- REPLACE INTO 'main'.'x1_segdir' VALUES(?,?,?,?,?,?)",
                b"-- SELECT level, idx, end_block FROM 'main'.'x1_segdir' WHERE level BETWEEN ? AND ? ORDER BY level DESC, idx ASC",
            ]
            .as_slice(),
        ),
        (
            b"INSERT INTO x1(x1) VALUES('optimize');",
            [
                b"-- SELECT ? UNION SELECT level / (1024 * ?) FROM 'main'.'x1_segdir'".as_slice(),
                b"-- SELECT idx, start_block, leaves_end_block, end_block, root FROM 'main'.'x1_segdir' WHERE level BETWEEN ? AND ?ORDER BY level DESC, idx ASC",
                b"-- SELECT max(level) FROM 'main'.'x1_segdir' WHERE level BETWEEN ? AND ?",
                b"-- SELECT coalesce((SELECT max(blockid) FROM 'main'.'x1_segments') + 1, 1)",
                b"-- DELETE FROM 'main'.'x1_segdir' WHERE level BETWEEN ? AND ?",
                b"-- REPLACE INTO 'main'.'x1_segdir' VALUES(?,?,?,?,?,?)",
            ]
            .as_slice(),
        ),
    ] {
        db.exec(Some(sql), None).unwrap();
        let actual = std::mem::take(&mut *traces.lock().unwrap());
        assert_eq!(
            actual.iter().map(|sql| String::from_utf8_lossy(sql)).collect::<Vec<_>>(),
            std::iter::once(sql).chain(expected.iter().copied()).map(String::from_utf8_lossy).collect::<Vec<_>>(),
        );
    }
}

#[test]
fn update_from_row_value_keeps_correlated_aggregate_at_the_outer_level() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE src(x,y); CREATE TABLE dst(a,b);
               INSERT INTO src VALUES (1000,2000); INSERT INTO dst VALUES (NULL,NULL);
               UPDATE dst SET (a,b) =
                 (SELECT max(src.x) OVER (PARTITION BY sum((SELECT src.y))), 2)
               FROM src;",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT a,b FROM dst"),
        Some(&mut |_, _, row| {
            let row = row.unwrap();
            rows.push((row[0].clone(), row[1].clone()));
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [(Some(b"1000".to_vec()), Some(b"2".to_vec()))]);
}

#[test]
fn update_from_row_value_survives_flattening_a_union_all_view() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE src(a); INSERT INTO src VALUES (5);
              CREATE VIEW v AS SELECT a FROM src UNION ALL SELECT a FROM src;
              CREATE TABLE dst(b,c); INSERT INTO dst VALUES (1,2);
              UPDATE dst SET (c,b) = (SELECT v.a, v.a-1) FROM src, v;",
        ),
        None,
    )
    .unwrap();
    let mut values = Vec::new();
    db.exec(
        Some(b"SELECT b,c FROM dst"),
        Some(&mut |_, _, row| {
            values.extend(row.unwrap().iter().map(|value| value.clone().unwrap()));
            false
        }),
    )
    .unwrap();
    assert_eq!(values, [b"4", b"5"]);
}

#[test]
fn instead_of_update_reads_each_matching_view_row() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(id INTEGER PRIMARY KEY, label, value);
              INSERT INTO t VALUES (1,'one',10), (2,'two',20), (3,'three',30);
              CREATE VIEW v AS SELECT id,label,value FROM t;
              CREATE TRIGGER tr INSTEAD OF UPDATE ON v BEGIN
                UPDATE t SET value = new.value || ':' || new.label WHERE id = old.id;
              END;
              UPDATE v SET value = value + 1 WHERE id IN (1,3);",
        ),
        None,
    )
    .unwrap();
    let mut values = Vec::new();
    db.exec(
        Some(b"SELECT value FROM t ORDER BY id"),
        Some(&mut |_, _, row| {
            values.push(row.unwrap()[0].clone());
            false
        }),
    )
    .unwrap();
    assert_eq!(
        values,
        [b"11:one".as_slice(), b"20", b"31:three"].map(|value| Some(value.to_vec()))
    );
}

#[test]
fn explain_insert_reports_the_streamed_values_scan() {
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(a,b)"), None).unwrap();
    let mut details = Vec::new();
    db.exec(
        Some(b"EXPLAIN QUERY PLAN INSERT INTO t VALUES (1,2), (3,4), (7,8)"),
        Some(&mut |_, _, row| {
            details.push(row.unwrap()[3].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(details, [b"SCAN 3-ROW VALUES CLAUSE"]);
}

#[test]
fn values_resolves_truth_keywords_against_the_outer_query_in_every_row() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(a, b, \"true\");
              INSERT INTO t VALUES (1, 1, 99);",
        ),
        None,
    )
    .unwrap();
    let mut values = Vec::new();
    db.exec(
        Some(
            b"SELECT (a,b) IN (VALUES (1,0.5 IS true), (0,2)),
                     (a,b) IN (VALUES (0,2), (1,0.5 IS true)),
                     (a,b) IN (VALUES (1,99 IS true), (0,2))
                FROM t;
              SELECT * FROM (VALUES (0.5 IS true, 0 IS NOT false), (1,0));",
        ),
        Some(&mut |_, _, row| {
            values.extend(row.unwrap().iter().cloned());
            false
        }),
    )
    .unwrap();
    let expected = ["0", "0", "1", "1", "0", "1", "0"];
    assert_eq!(values, expected.map(|value| Some(value.as_bytes().to_vec())));
}

#[test]
fn indexed_row_comparisons_use_the_affinity_of_each_subquery_result() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(a TEXT,b INTEGER,c); CREATE INDEX i ON t(a,b);
              INSERT INTO t VALUES ('abc',1,'lower'),('ABC',1,'upper'),('abc',2,'other');",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"SELECT c FROM t WHERE (b,a) = (SELECT '1','abc');
              SELECT c FROM t WHERE (a COLLATE NOCASE,b) = (SELECT 'Abc',1) ORDER BY c;",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"lower", b"lower", b"upper"]);
}

#[test]
fn raise_in_multirow_values_uses_the_trigger_parse_context() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE source(x);
              CREATE TABLE dest(y);
              CREATE TRIGGER tr AFTER INSERT ON source BEGIN
                INSERT INTO dest VALUES (1), (RAISE(ABORT,'blocked')), (3);
              END;",
        ),
        None,
    )
    .unwrap();
    let error = db
        .exec(Some(b"INSERT INTO source VALUES (42);"), None)
        .unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert_eq!(error.message_bytes(), b"blocked");
    db.exec(
        Some(b"SELECT * FROM source UNION ALL SELECT * FROM dest;"),
        Some(&mut |_, _, _| panic!("the aborted statement left a row")),
    )
    .unwrap();
}

#[test]
fn minmax_functions_resolve_collation_on_statement_local_values_columns() {
    let mut db = memory();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"VALUES (1,2), (3,4), (
                (SELECT column1 FROM (VALUES (5,6), (7,8))),
                (SELECT max(column2) FROM (VALUES (5,1), (7,6)))
              );
              SELECT max(column1,'B') FROM (VALUES ('a' COLLATE NOCASE));",
        ),
        Some(&mut |_, _, row| {
            rows.extend(row.unwrap().iter().map(|value| value.clone().unwrap()));
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"1", b"2", b"3", b"4", b"5", b"6", b"B"]);
}

#[test]
fn needcoll_numeric_functions_do_not_require_a_registered_binary_comparator() {
    use crate::main::part_01::sqlite3_create_collation;

    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(3), (4)"), None).unwrap();
    for encoding in [Encoding::Utf8, Encoding::Utf16Le, Encoding::Utf16Be] {
        assert_eq!(
            sqlite3_create_collation(db.connection_mut(), b"BINARY", encoding as i32, None),
            ResultCode::OK
        );
    }
    assert_eq!(
        live_pragma_rows(
            &mut db,
            b"SELECT max(1,2), nullif(1,2); SELECT max(x+0) FROM t",
        ),
        [vec![b"2".to_vec(), b"1".to_vec()], vec![b"4".to_vec()]]
    );
    assert_eq!(
        sqlite3_create_collation(
            db.connection_mut(),
            b"BINARY",
            Encoding::Utf16Be as i32,
            Some(Box::new(|left, right| right.cmp(left))),
        ),
        ResultCode::OK
    );
    assert_eq!(live_pragma_rows(&mut db, b"SELECT max('a','z')"), [[b"a"]]);
}

#[test]
fn having_group_by_expression_does_not_resolve_an_unregistered_default_collation() {
    use crate::main::{part_01::sqlite3_create_collation, part_02::sqlite3_collation_needed};
    use std::sync::atomic::{AtomicUsize, Ordering};

    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1), (2)"), None)
        .unwrap();
    for encoding in [Encoding::Utf8, Encoding::Utf16Le, Encoding::Utf16Be] {
        assert_eq!(
            sqlite3_create_collation(db.connection_mut(), b"BINARY", encoding as i32, None),
            ResultCode::OK
        );
    }

    let calls = Arc::new(AtomicUsize::new(0));
    let needed = Arc::clone(&calls);
    assert_eq!(
        sqlite3_collation_needed(
            &db.db.collations.needed,
            Some(Arc::new(move |_, _, _| {
                needed.fetch_add(1, Ordering::Relaxed);
            }))
        ),
        ResultCode::OK
    );
    let stmt = db
        .prepare_v2(Some(b"SELECT x+1 FROM t GROUP BY x+1 HAVING (x+1) = 2"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 0);
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(
        db.with_statement(stmt, |stmt, host| stmt.column_int64(host, 0))
            .unwrap(),
        2
    );
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
}

#[test]
fn indexed_predicates_resolve_transient_column_collations() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(a TEXT COLLATE NOCASE, b TEXT COLLATE NOCASE);
              CREATE INDEX t_ab ON t(a,b);
              CREATE INDEX t_expr ON t((a||'') COLLATE NOCASE);
              INSERT INTO t VALUES ('A','C'), ('A','a'), ('A','B'), ('a','b'), ('z','a');",
        ),
        None,
    )
    .unwrap();

    for (sql, expected) in [
        (
            b"WITH c(x,y) AS MATERIALIZED (SELECT 'a' COLLATE NOCASE, 'b' COLLATE NOCASE)
              SELECT t.rowid FROM c CROSS JOIN t INDEXED BY t_ab
              WHERE (c.x,c.y) < (t.a,t.b) ORDER BY t.rowid"
                .as_slice(),
            &[b"1", b"5"][..],
        ),
        (
            b"WITH c(x) AS MATERIALIZED (SELECT 'a' COLLATE NOCASE)
              SELECT t.rowid FROM t INDEXED BY t_expr
              WHERE (t.a||'') IN (SELECT c.x FROM c) ORDER BY t.rowid",
            &[b"1", b"2", b"3", b"4"][..],
        ),
    ] {
        let mut rows = Vec::new();
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap_or_else(|error| panic!("{error:?}: {}", String::from_utf8_lossy(sql)));
        assert_eq!(rows, expected);
    }
}

#[test]
fn direct_only_functions_are_allowed_in_temp_generated_columns_and_checks() {
    use crate::main::part_01::{sqlite3_create_function, FunctionCallbacks};
    use core::sqliteint::{Value, SQLITE_FUNC_CONSTANT, SQLITE_FUNC_DIRECT};

    let mut db = memory();
    assert_eq!(
        sqlite3_create_function(
            &mut db.db,
            b"direct_value",
            1,
            Encoding::Utf8 as u32 | SQLITE_FUNC_CONSTANT | SQLITE_FUNC_DIRECT,
            FunctionCallbacks::Scalar(Arc::new(|ctx, _| {
                ctx.set_result(Value::Integer(1));
            })),
        ),
        ResultCode::OK
    );
    db.exec(Some(b"PRAGMA trusted_schema=OFF"), None).unwrap();
    for sql in [
        b"CREATE TABLE permanent(a, b AS (direct_value(a)))".as_slice(),
        b"CREATE TABLE permanent(a CHECK(direct_value(a)))",
    ] {
        let error = db.exec(Some(sql), None).unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::ERROR, "unsafe use of direct_value()")
        );
    }

    db.exec(
        Some(
            b"CREATE TEMP TABLE local(a CHECK(direct_value(a)), b AS (direct_value(a)));
              INSERT INTO local(a) VALUES (9);",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT a,b FROM local"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [vec![Some(b"9".to_vec()), Some(b"1".to_vec())]]);
}

#[test]
fn compound_pushdown_counts_copied_cte_references_for_materialization() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE l(w,x,y,z); CREATE TABLE r(w,x,y,z);
               CREATE INDEX lx ON l(w,x,y); CREATE INDEX rx ON r(w,x,y);
               CREATE VIEW both AS SELECT * FROM l UNION ALL SELECT * FROM r;",
        ),
        None,
    )
    .unwrap();
    for (sql, expected) in [
        (
            b"EXPLAIN QUERY PLAN WITH k(n) AS (VALUES(77),(88),(99))
              SELECT max(z) FROM both WHERE w=123 AND x IN k AND y BETWEEN 44 AND 55"
                .as_slice(),
            b"MATERIALIZE k".as_slice(),
        ),
        (
            b"EXPLAIN QUERY PLAN WITH k(n) AS NOT MATERIALIZED (VALUES(77),(88),(99))
              SELECT max(z) FROM both WHERE w=123 AND x IN k AND y BETWEEN 44 AND 55",
            b"CO-ROUTINE k",
        ),
    ] {
        let mut details = Vec::new();
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                details.push(row.unwrap()[3].clone().unwrap());
                false
            }),
        )
        .unwrap();
        assert!(
            details.iter().any(|detail| detail == expected),
            "{details:?}"
        );
        assert_eq!(
            details
                .iter()
                .filter(|detail| detail.starts_with(b"REUSE LIST SUBQUERY"))
                .count(),
            2
        );
    }
}

#[test]
fn json_virtual_table_rowid_drives_window_order() {
    let mut db = memory();
    for (sql, expected) in [
        (
            b"SELECT j.rowid, sum(j.value) OVER (ORDER BY j.rowid)
              FROM json_each('[2,1,4]') AS j".as_slice(),
            [(b"0", b"2"), (b"1", b"3"), (b"2", b"7")],
        ),
        (
            b"SELECT rowid, sum(value) OVER (ORDER BY rowid DESC)
              FROM json_each('[2,1,4]')",
            [(b"2", b"4"), (b"1", b"5"), (b"0", b"7")],
        ),
    ] {
        let mut rows = Vec::new();
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                let row = row.unwrap();
                rows.push((row[0].clone().unwrap(), row[1].clone().unwrap()));
                false
            }),
        )
        .unwrap();
        assert_eq!(rows, expected.map(|(rowid, sum)| (rowid.to_vec(), sum.to_vec())));
    }
}

#[test]
fn json_virtual_tables_filter_correlated_arguments_and_preserve_outer_rows() {
    let mut db = memory();
    db.exec(
        Some(br#"CREATE TABLE documents(id, body);
                 INSERT INTO documents VALUES (1, '{"items":[4,5]}'), (2, '{}');"#),
        None,
    )
    .unwrap();
    for (sql, expected) in [
        (
            b"SELECT group_concat(id || ':' || coalesce(j.value,'missing'), ',') FROM (\
                SELECT d.id, e.value FROM documents AS d \
                LEFT JOIN json_each(d.body, '$.items') AS e ON e.key > 0 \
                ORDER BY d.id\
              ) AS j".as_slice(),
            b"1:5,2:missing".as_slice(),
        ),
        (
            br#"SELECT group_concat(coalesce(lhs.value,'-') || ':' || coalesce(rhs.value,'-'), ',')
                FROM json_each('["a","b",null]') AS lhs
                RIGHT JOIN json_each('["a","c",null]') AS rhs ON lhs.value=rhs.value"#,
            b"a:a,-:c,-:-",
        ),
        (
            br#"SELECT (SELECT group_concat(fullkey, ',') FROM json_tree('{"a":[1]}'))
                       || ':' || (SELECT typeof(value) FROM jsonb_each('[[1]]'))
                       || ':' || (SELECT typeof(value) FROM jsonb_tree('[1]') WHERE parent IS NULL)"#,
            b"$,$.a,$.a[0]:blob:blob",
        ),
    ] {
        let mut rows = Vec::new();
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
        assert_eq!(rows, [expected]);
    }

    let error = db
        .exec(Some(b"SELECT * FROM json_each('invalid')"), None)
        .unwrap_err();
    assert_eq!(error, DbError::new(ResultCode::ERROR, "malformed JSON"));
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn table_valued_pragmas_run_against_the_live_schema() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE p(a INTEGER PRIMARY KEY);\
              CREATE TABLE c(b REFERENCES p);\
              INSERT INTO c VALUES(42);",
        ),
        None,
    )
    .unwrap();

    for (sql, expected) in [
        (
            b"SELECT schema,name,type,ncol,arg FROM PrAgMa_table_list('p')".as_slice(),
            [b"main".as_slice(), b"p", b"table", b"1", b"p"].as_slice(),
        ),
        (
            b"SELECT \"table\",rowid,parent,fkid,schema FROM pragma_foreign_key_check('c','main')"
                .as_slice(),
            [b"c".as_slice(), b"1", b"p", b"0", b"main"].as_slice(),
        ),
        (
            b"SELECT checks.* FROM sqlite_schema, pragma_foreign_key_check(name) AS checks \
              WHERE type='table'"
                .as_slice(),
            [b"c".as_slice(), b"1", b"p", b"0"].as_slice(),
        ),
    ] {
        let mut rows = 0;
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                rows += 1;
                let row = row.unwrap();
                assert!(row
                    .iter()
                    .map(|cell| cell.as_deref().unwrap())
                    .eq(expected.iter().copied()));
                false
            }),
        )
        .unwrap();
        assert_eq!(rows, 1);
    }
    let error = db
        .exec(
            Some(b"SELECT * FROM pragma_foreign_key_check('no_such_child','main')"),
            None,
        )
        .unwrap_err();
    assert_eq!(error.message_bytes(), b"no such table: main.no_such_child");
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn table_valued_pragma_scan_runs_pragma_authorization() {
    let mut db = memory();
    db.set_authorizer(Some(Arc::new(|request: AuthorizerRequest<'_>| {
        Ok(if request.action == 23 {
            AuthorizerDecision::Deny
        } else {
            AuthorizerDecision::Allow
        })
    })))
    .unwrap();
    db.exec(
        Some(b"SELECT * FROM pragma_table_list WHERE name='xyzzy'"),
        Some(&mut |_, _, _| panic!("unexpected PRAGMA row")),
    )
    .unwrap();

    db.set_authorizer(Some(Arc::new(|request: AuthorizerRequest<'_>| {
        Ok(if request.action == 19 && request.detail1 == Some(b"table_list") {
            AuthorizerDecision::Deny
        } else {
            AuthorizerDecision::Allow
        })
    })))
    .unwrap();
    let stmt = db
        .prepare_v2(Some(b"SELECT name FROM pragma_table_list"), -1)
        .unwrap()
        .statement
        .unwrap();
    let error = db.step(stmt).unwrap_err();
    assert_eq!(error.code, ResultCode::AUTH);
    assert_eq!(error.message_bytes(), b"not authorized");
    assert_eq!(db.finalize(stmt).unwrap_err().code, ResultCode::AUTH);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn function_list_reads_the_live_builtin_and_application_registries() {
    use crate::main::part_01::{sqlite3_create_function, FunctionCallbacks};

    let mut db = memory();
    for (name, arity) in [
        (b"external".as_slice(), 0),
        (b"other_external", 0),
        (b"external", 2),
    ] {
        assert_eq!(
            sqlite3_create_function(
                &mut db.db,
                name,
                arity,
                Encoding::Utf8 as u32,
                FunctionCallbacks::Scalar(Arc::new(|_, _| {
                    panic!("function discovery must not invoke SQL functions");
                })),
            ),
            ResultCode::OK
        );
    }
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT name, builtin, type, narg FROM pragma_function_list \
               WHERE name IN ('upper', 'external', 'other_external')"),
        Some(&mut |_, _, row| {
            rows.push(
                row.unwrap()
                    .iter()
                    .map(|value| value.clone().unwrap())
                    .collect::<Vec<_>>(),
            );
            false
        }),
    )
    .unwrap();
    let expected = [
        [b"upper".as_slice(), b"1", b"s", b"1"],
        [b"other_external", b"0", b"s", b"0"],
        [b"external", b"0", b"s", b"2"],
        [b"external", b"0", b"s", b"0"],
    ];
    assert_eq!(rows, expected);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn synchronous_pragma_updates_each_live_database_independently() {
    let mut db = memory();
    db.exec(
        Some(b"ATTACH ':memory:' AS aux; PRAGMA main.synchronous=OFF; \
               PRAGMA aux.synchronous=EXTRA; PRAGMA temp.synchronous=FULL; BEGIN;"),
        None,
    )
    .unwrap();
    let error = db
        .exec(Some(b"PRAGMA main.synchronous=FULL"), None)
        .unwrap_err();
    assert_eq!(
        error,
        DbError::new(ResultCode::ERROR, "Safety level may not be changed inside a transaction"),
    );

    let mut rows = Vec::new();
    db.exec(
        Some(b"ROLLBACK; PRAGMA main.synchronous; PRAGMA aux.synchronous; PRAGMA temp.synchronous;"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"0", b"3", b"0"]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn rename_column_validates_ctes_discarded_by_empty_in_in_a_stored_index() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE s(a, b, c); CREATE INDEX k ON s((WITH s AS (SELECT *) VALUES(2)) IN ());"),
        None,
    )
    .unwrap();
    let error = db
        .exec(Some(b"ALTER TABLE s RENAME a TO a2"), None)
        .unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(error.message_bytes(), b"error in index k: no tables specified");
    db.exec(Some(b"SELECT a FROM s"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn vacuum_rebuilds_live_sql_rows_indexes_and_schema_objects() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(k INTEGER PRIMARY KEY, v TEXT CHECK(length(v)>0));\
              CREATE INDEX t_v ON t(v);\
              CREATE TABLE history(k);\
              CREATE VIEW v AS SELECT k FROM t INDEXED BY t_v WHERE v='kept';\
              CREATE TRIGGER t_insert AFTER INSERT ON t BEGIN INSERT INTO history VALUES(new.k); END;\
              INSERT INTO t VALUES(11,'kept'),(22,'removed');\
              DELETE FROM t WHERE k=22;\
              PRAGMA ignore_check_constraints=ON;\
              INSERT INTO t VALUES(44,'');\
              PRAGMA ignore_check_constraints=OFF;",
        ),
        None,
    )
    .unwrap();
    let counts = (db.db.changes.get(), db.db.total_changes);
    db.exec(Some(b"VACUUM"), None).unwrap();
    assert_eq!((db.db.changes.get(), db.db.total_changes), counts);
    assert_eq!(db.db.databases.len(), 2);

    let mut rows = Vec::new();
    db.exec(
        Some(
            b"SELECT k FROM v; SELECT k FROM t WHERE v='';\
              INSERT INTO t VALUES(33,'new'); SELECT k FROM history ORDER BY k;",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"11", b"44", b"11", b"22", b"33", b"44"].map(|v| v.to_vec()));
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn vacuum_into_writes_an_independent_attached_database_image() {
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;

    struct TestFile(PathBuf);
    impl Drop for TestFile {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }

    let path = std::env::temp_dir().join(format!("engine-vacuum-into-{}.db", std::process::id()));
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    let file = TestFile(path);
    let path = file.0.as_os_str().as_bytes();
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(k); INSERT INTO t VALUES(1);\
              ATTACH ':memory:' AS aux;\
              CREATE TABLE aux.t(k);\
              CREATE INDEX aux.t_k ON t(k);\
              CREATE VIEW aux.visible AS SELECT k FROM t INDEXED BY t_k WHERE k=42;\
              CREATE TABLE aux.history(k);\
              CREATE TRIGGER aux.record_insert AFTER INSERT ON t \
                BEGIN INSERT INTO history VALUES(new.k); END;\
              INSERT INTO aux.t VALUES(42);",
        ),
        None,
    )
    .unwrap();
    let prepare = |db: &mut ConnectionRuntime| {
        let stmt = db
            .prepare_v2(Some(b"VACUUM aux INTO ?1"), -1)
            .unwrap()
            .statement
            .unwrap();
        SqlHost::bind(
            db,
            stmt,
            1,
            &Value::Text {
                bytes: path.to_vec(),
                encoding: Encoding::Utf8,
            },
        )
        .unwrap();
        stmt
    };
    let stmt = prepare(&mut db);
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
    assert_eq!(db.db.databases.len(), 3);

    let stmt = prepare(&mut db);
    let error = db.step(stmt).unwrap_err();
    assert_eq!(error.message_bytes(), b"output file already exists");
    assert!(db.finalize(stmt).is_err());
    assert_eq!(db.db.databases.len(), 3);
    assert!(db.db.auto_commit);
    db.exec(Some(b"UPDATE aux.t SET k=99"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);

    let opened = ConnectionRuntime::open(Some(path));
    assert_eq!(opened.code, ResultCode::OK);
    let mut output = opened.connection.unwrap();
    let stmt = output
        .prepare_v2(Some(b"SELECT k FROM visible"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(output.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(output.with_statement(stmt, |s, h| s.column_int64(h, 0)).unwrap(), 42);
    assert_eq!(output.step(stmt).unwrap(), StepOutcome::Done);
    output.finalize(stmt).unwrap();
    let mut history = Vec::new();
    output
        .exec(
            Some(b"INSERT INTO t VALUES(71); SELECT k FROM history ORDER BY k;"),
            Some(&mut |_, _, row| {
                history.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(history, [b"42".to_vec(), b"71".to_vec()]);
    assert_eq!(output.close(), ResultCode::OK);
}

#[test]
fn live_view_columns_are_derived_again_after_a_schema_change() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(41); CREATE VIEW v AS SELECT * FROM t;"),
        None,
    )
    .unwrap();
    let query = |db: &mut ConnectionRuntime| {
        let mut rows = Vec::new();
        db.exec(
            Some(b"SELECT * FROM v"),
            Some(&mut |_, names, row| {
                rows.push((names[0].to_vec(), row.unwrap()[0].clone().unwrap()));
                false
            }),
        )
        .unwrap();
        rows
    };
    assert_eq!(query(&mut db), [(b"x".to_vec(), b"41".to_vec())]);
    db.exec(
        Some(b"DROP TABLE t; CREATE TABLE t(y); INSERT INTO t VALUES(42);"),
        None,
    )
    .unwrap();
    assert_eq!(query(&mut db), [(b"y".to_vec(), b"42".to_vec())]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn cast_with_an_empty_type_uses_numeric_affinity_and_survives_view_reparse() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(k);\
              CREATE VIEW v AS SELECT CAST('01' AS) WINDOW w AS (RANGE BETWEEN \
              UNBOUNDED PRECEDING AND count(*) OVER (PARTITION BY \
              (WITH a AS (VALUES(LEFT) UNION VALUES(LEFT)) VALUES(0))) FOLLOWING);",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT CAST('01' AS), typeof(CAST('01' AS))"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [vec![Some(b"1".to_vec()), Some(b"integer".to_vec())]]);
    let error = db.exec(Some(b"ALTER TABLE t RENAME TO renamed"), None).unwrap_err();
    assert_eq!(error.message_bytes(), b"error in view v: no such column: LEFT");
    db.exec(Some(b"INSERT INTO t VALUES(1)"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn authorizer_reprepare_counts_the_new_program_as_an_active_reader() {
    const SQLITE_SELECT: i32 = 21;
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(41);"), None)
        .unwrap();
    db.set_authorizer(Some(Arc::new(|request: AuthorizerRequest<'_>| {
        Ok(if request.action == SQLITE_SELECT {
            AuthorizerDecision::Ignore
        } else {
            AuthorizerDecision::Allow
        })
    })))
    .unwrap();
    let id = db
        .prepare_v2(Some(b"SELECT x FROM t"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert!(!db.statement(id).unwrap().code.vm.program().is_reader());
    db.set_authorizer(None).unwrap();
    assert_eq!(db.step(id).unwrap(), StepOutcome::Row);
    assert_eq!(
        db.with_statement(id, |stmt, host| stmt.column_int64(host, 0))
            .unwrap(),
        41
    );
    let active_readers = db.db.read_statements;
    db.finalize(id).unwrap();
    assert_eq!(active_readers, 1);
    assert_eq!(db.db.read_statements, 0);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn cache_spill_uses_each_pager_threshold_and_the_connection_toggle() {
    let mut db = memory();
    let spill_sizes = |db: &mut ConnectionRuntime| {
        let mut rows = Vec::new();
        db.exec(
            Some(b"PRAGMA main.cache_spill; PRAGMA aux.cache_spill;"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
        rows
    };
    db.exec(
        Some(
            b"ATTACH ':memory:' AS aux; PRAGMA main.cache_size=2048;\
               PRAGMA aux.cache_size=256; PRAGMA aux.cache_spill=512;",
        ),
        None,
    )
    .unwrap();
    assert_eq!(spill_sizes(&mut db), [b"2048".to_vec(), b"512".to_vec()]);
    db.exec(Some(b"PRAGMA aux.cache_spill=OFF"), None).unwrap();
    assert_eq!(spill_sizes(&mut db), [b"0".to_vec(), b"0".to_vec()]);
    db.exec(Some(b"PRAGMA cache_spill=ON"), None).unwrap();
    assert_eq!(spill_sizes(&mut db), [b"2048".to_vec(), b"512".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_window_functions_are_available_in_nested_selects() {
    let mut db = memory();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"CREATE TABLE t(p, x); INSERT INTO t VALUES (1, 8), (2, 7), (1, 6), (2, 9);\
              SELECT x FROM (SELECT x, row_number() OVER (PARTITION BY p ORDER BY x) AS n FROM t)\
              WHERE n=1 ORDER BY x;",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"6".to_vec(), b"7".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn copied_subquery_reports_window_misuse_in_an_ordinal_group_by() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t1(a,e,f,g UNIQUE,h UNIQUE);
              CREATE VIEW t2(k) AS SELECT e FROM t1 WHERE g='abc' OR h BETWEEN 10 AND f;",
        ),
        None,
    )
    .unwrap();
    let error = db
        .exec(
            Some(
                b"SELECT 234 FROM t2 WHERE k=1
                  OR (SELECT k FROM t2 WHERE (SELECT sum(a) OVER() FROM t1 GROUP BY 1));",
            ),
            None,
        )
        .unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(error.message_bytes(), b"misuse of window function sum()");
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn distinct_over_a_compound_subquery_resolves_expression_collations() {
    let mut db = memory();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT DISTINCT * FROM (SELECT 1, 2, 3 UNION SELECT 4, 5, 6)"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    rows.sort();
    assert_eq!(
        rows,
        [
            [b"1", b"2", b"3"].map(|v| Some(v.to_vec())).to_vec(),
            [b"4", b"5", b"6"].map(|v| Some(v.to_vec())).to_vec(),
        ]
    );
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn journal_mode_wal_changes_the_persisted_header_and_preserves_rows() {
    use std::fs;
    use std::os::unix::ffi::OsStrExt;

    let path = std::env::temp_dir().join(format!("engine-live-wal-{}.db", std::process::id()));
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    let open = || {
        let opened = ConnectionRuntime::open(Some(path.as_os_str().as_bytes()));
        assert_eq!(opened.code, ResultCode::OK);
        opened.connection.unwrap()
    };
    let query = |db: &mut ConnectionRuntime, sql: &[u8]| {
        let mut rows = Vec::new();
        db.exec(
            Some(sql),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
        rows
    };

    let mut db = open();
    assert_eq!(
        query(&mut db, b"PRAGMA journal_mode=WAL; CREATE TABLE t(x); INSERT INTO t VALUES (42);"),
        [b"wal".to_vec()]
    );
    assert_eq!(db.close(), ResultCode::OK);
    assert_eq!(&fs::read(&path).unwrap()[18..20], &[2, 2]);

    let mut db = open();
    assert_eq!(
        query(&mut db, b"PRAGMA journal_mode; PRAGMA journal_mode=DELETE; SELECT x FROM t;"),
        [b"wal".to_vec(), b"delete".to_vec(), b"42".to_vec()]
    );
    assert_eq!(db.close(), ResultCode::OK);
    assert_eq!(&fs::read(&path).unwrap()[18..20], &[1, 1]);
    fs::remove_file(path).unwrap();
}

#[test]
fn wal_pragmas_configure_the_live_journal() {
    use std::fs;
    use std::os::unix::ffi::OsStrExt;

    let path = std::env::temp_dir().join(format!("engine-wal-pragmas-{}.db", std::process::id()));
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    let opened = ConnectionRuntime::open(Some(path.as_os_str().as_bytes()));
    assert_eq!(opened.code, ResultCode::OK);
    let mut db = opened.connection.unwrap();
    db.exec(
        Some(
            b"PRAGMA page_size=1024;
              PRAGMA journal_size_limit=25000;
              PRAGMA journal_mode=wal;
              PRAGMA wal_autocheckpoint=50;
              CREATE TABLE t(x, y UNIQUE);
              INSERT INTO t VALUES(zeroblob(200000), 1);
              DELETE FROM t;",
        ),
        None,
    )
    .unwrap();
    assert_eq!(fs::metadata(path.with_extension("db-wal")).unwrap().len(), 25000);
    assert_eq!(db.close(), ResultCode::OK);
    fs::remove_file(path).unwrap();
}

#[test]
fn adapter_step_defers_a_wal_hook_installed_during_execution() {
    use crate::main::part_01::{
        sqlite3_wal_autocheckpoint, sqlite3_wal_checkpoint_v2, sqlite3_wal_hook,
    };

    let file = RuntimeTestFile::new("step-wal-hook");
    let mut db = file.open(6);
    db.exec(Some(b"PRAGMA journal_mode=WAL"), None).unwrap();
    sqlite3_wal_autocheckpoint(db.connection_mut(), 1);
    let create = db.prepare_v2(Some(b"CREATE TABLE t(x)"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step_before_wal(create).unwrap(), Some(StepOutcome::Done));
    db.finalize(create).unwrap();
    let (mut log, mut backfilled) = (-1, -1);
    assert_eq!(
        sqlite3_wal_checkpoint_v2(
            db.connection_mut(), Some(b"main"), -1, Some(&mut log), Some(&mut backfilled),
        ),
        ResultCode::OK,
    );
    assert!(log > 0);
    assert_eq!(backfilled, log);

    let calls = Arc::new(AtomicU64::new(0));
    let recorded = Arc::clone(&calls);
    let insert = db.prepare_v2(Some(b"INSERT INTO t VALUES(1)"), -1).unwrap().statement.unwrap();
    db.set_scoped_progress_handler(1, Some(move |db: &mut ConnectionRuntime| {
        db.set_scoped_progress_handler(0, None::<fn(&mut ConnectionRuntime) -> bool>);
        let recorded = Arc::clone(&recorded);
        sqlite3_wal_hook(db.connection_mut(), Some(Arc::new(move |_, schema, frames| {
            assert_eq!(schema, b"main");
            assert!(frames > 0);
            recorded.fetch_add(1, Relaxed);
            Ok(())
        })));
        false
    }));
    assert_eq!(db.step_before_wal(insert).unwrap(), None);
    assert_eq!(calls.load(Relaxed), 0);
    let mut index = 0;
    db.next_step_wal_callback(&mut index, true).unwrap().unwrap()().unwrap();
    assert!(db.next_step_wal_callback(&mut index, true).unwrap().is_none());
    assert_eq!(calls.load(Relaxed), 1);
    db.finish_step_wal(insert, None).unwrap();
    db.finalize(insert).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_pragma_busy_timeout_and_threads_share_connection_api_state() {
    use super::super::{sqlite3_busy_handler, sqlite3_busy_timeout, sqlite3_limit};
    use core::sqlitelimit::{HARD_LIMITS, SQLITE_LIMIT_WORKER_THREADS};

    let mut db = memory();
    sqlite3_busy_timeout(db.connection_mut(), 250);
    assert_eq!(
        live_pragma_rows(&mut db, b"PRAGMA busy_timeout; PRAGMA busy_timeout=1000"),
        [[b"250".as_slice()], [b"1000"]]
    );
    assert_eq!(db.connection().busy_timeout, 1000);
    sqlite3_busy_handler(db.connection_mut(), Some(Box::new(|_| true)));
    assert_eq!(live_pragma_rows(&mut db, b"PRAGMA busy_timeout"), [[b"0"]]);
    assert!(db.connection_mut().busy.invoke());
    assert_eq!(live_pragma_rows(&mut db, b"PRAGMA busy_timeout=-1"), [[b"0"]]);
    assert!(!db.connection_mut().busy.invoke());

    assert_eq!(
        live_pragma_rows(&mut db, b"PRAGMA threads=2; PRAGMA threads"),
        [[b"2"]; 2]
    );
    let limit = HARD_LIMITS[SQLITE_LIMIT_WORKER_THREADS];
    assert_eq!(
        live_pragma_rows(&mut db, b"PRAGMA threads=2147483647"),
        [[limit.to_string().into_bytes()]]
    );
    assert_eq!(
        sqlite3_limit(db.connection_mut(), SQLITE_LIMIT_WORKER_THREADS as i32, -1),
        limit
    );
}

fn live_pragma_rows(db: &mut ConnectionRuntime, sql: &[u8]) -> Vec<Vec<Vec<u8>>> {
    let mut rows = Vec::new();
    db.exec(Some(sql), Some(&mut |_, _, row| {
        rows.push(row.unwrap().iter().map(|value| value.clone().unwrap()).collect());
        false
    }))
    .unwrap();
    rows
}

#[test]
fn live_dropped_builtin_module_disappears_from_lookup_and_module_list() {
    let mut db = memory();
    let before = live_pragma_rows(&mut db, b"PRAGMA module_list");
    for name in [b"fts3".as_slice(), b"fts5", b"rtree", b"fts3tokenize"] {
        assert!(before.contains(&vec![name.to_vec()]));
        db.register_virtual_table_module(name, None).unwrap();
    }
    let after = live_pragma_rows(&mut db, b"PRAGMA module_list");
    assert!(after.contains(&vec![b"fts4".to_vec()]));
    assert_eq!(after.len(), before.len() - 4);
    let error = db.exec(Some(b"SELECT * FROM fts3tokenize"), None).unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(error.message_bytes(), b"no such table: fts3tokenize");
}

#[test]
fn live_pragma_mmap_size_updates_pagers_and_future_attachments() {
    let main = RuntimeTestFile::new("pragma-mmap-main");
    let aux = RuntimeTestFile::new("pragma-mmap-aux");
    let mut db = main.open(6);
    let default = core::global::SQLITE3_CONFIG.read().unwrap().mmap_size.to_string();
    assert_eq!(live_pragma_rows(&mut db, b"PRAGMA mmap_size"), [[default.as_bytes()]]);
    assert_eq!(
        live_pragma_rows(&mut db, b"PRAGMA mmap_size=65536; PRAGMA main.mmap_size=0"),
        [[b"65536".as_slice()], [b"0"]]
    );
    let attach = format!(
        "ATTACH '{}' AS aux",
        aux.0.to_string_lossy().replace('\'', "''")
    );
    db.exec(Some(attach.as_bytes()), None).unwrap();
    assert_eq!(live_pragma_rows(&mut db, b"PRAGMA aux.mmap_size"), [[b"65536"]]);
    assert_eq!(
        live_pragma_rows(&mut db, b"PRAGMA mmap_size=-1; PRAGMA aux.mmap_size"),
        [[default.as_bytes()]; 2]
    );
    assert!(live_pragma_rows(&mut memory(), b"PRAGMA mmap_size=0").is_empty());
}

#[cfg(target_os = "macos")]
#[test]
fn live_pragma_lock_proxy_file_controls_the_selected_file() {
    let main = RuntimeTestFile::new("pragma-proxy-main");
    let aux = RuntimeTestFile::new("pragma-proxy-aux");
    let mut db = main.open(6);
    let proxy = aux.0.with_extension("lock");
    let attach = format!(
        "ATTACH '{}' AS aux",
        aux.0.to_string_lossy().replace('\'', "''")
    );
    db.exec(Some(attach.as_bytes()), None).unwrap();
    assert!(live_pragma_rows(
        &mut db,
        b"PRAGMA aux.lock_proxy_file; PRAGMA aux.lock_proxy_file=''"
    )
    .is_empty());
    let set = format!(
        "PRAGMA aux.lock_proxy_file='{}'",
        proxy.to_string_lossy().replace('\'', "''")
    );
    assert!(live_pragma_rows(&mut db, set.as_bytes()).is_empty());
    assert_eq!(
        live_pragma_rows(&mut db, b"PRAGMA main.lock_proxy_file; PRAGMA aux.lock_proxy_file"),
        [[proxy.as_os_str().as_encoded_bytes()]]
    );
    let err = db.exec(Some(b"PRAGMA aux.lock_proxy_file=''"), None).unwrap_err();
    assert_eq!(err, DbError::new(ResultCode::ERROR, "failed to set lock proxy file"));
    assert_eq!(db.close(), ResultCode::OK);
    let absolute_aux = std::fs::canonicalize(&aux.0).unwrap();
    std::fs::remove_file(vfs::os::os_unix::proxy_conch_path(&absolute_aux).unwrap()).unwrap();
    if proxy.exists() {
        std::fs::remove_file(proxy).unwrap();
    }
}

#[test]
fn live_pragma_case_sensitive_like_replaces_both_overloads_during_prepare() {
    use super::super::{sqlite3_create_function, FunctionCallbacks};

    let mut db = memory();
    assert_eq!(
        sqlite3_create_function(
            db.connection_mut(),
            b"glob",
            2,
            Encoding::Utf8 as u32,
            FunctionCallbacks::Scalar(Arc::new(|context, _| {
                context.set_result(Value::Integer(99));
            })),
        ),
        ResultCode::OK
    );
    let query = b"SELECT 'A' LIKE 'a', 'A%' LIKE 'a!%' ESCAPE '!', 'A' GLOB 'a'";
    let prepared = db.prepare_v2(Some(query), -1).unwrap().statement.unwrap();
    let setting = db.prepare_v2(Some(b"PRAGMA case_sensitive_like=ON"), -1).unwrap();
    assert_eq!(db.step(prepared).unwrap(), StepOutcome::Row);
    db.with_statement(prepared, |stmt, host| {
        assert_eq!(stmt.column_int64(host, 0)?, 0);
        assert_eq!(stmt.column_int64(host, 1)?, 0);
        assert_eq!(stmt.column_int64(host, 2)?, 99);
        Ok(())
    })
    .unwrap();
    db.finalize(prepared).unwrap();
    db.finalize(setting.statement.unwrap()).unwrap();
    assert_eq!(
        live_pragma_rows(&mut db, &[b"PRAGMA case_sensitive_like=OFF; ".as_slice(), query].concat()),
        [[b"1".as_slice(), b"1", b"99"]]
    );
}

#[test]
fn live_pragma_case_sensitive_like_keeps_both_callbacks_while_statement_is_active() {
    use super::super::{builtins, sqlite3_create_function, FunctionCallbacks};
    use core::sqliteint::{SQLITE_FUNC_CASE, SQLITE_FUNC_LIKE};

    let mut db = memory();
    db.exec(Some(b"PRAGMA case_sensitive_like=OFF"), None).unwrap();
    let paused = db
        .prepare_v2(Some(b"SELECT 1 UNION ALL SELECT 2"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(db.step(paused).unwrap(), StepOutcome::Row);

    let setting = db
        .prepare_v2(Some(b"PRAGMA case_sensitive_like=ON"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(db.step(setting).unwrap(), StepOutcome::Done);
    db.finalize(setting).unwrap();
    db.exec(Some(b"PRAGMA case_sensitive_like=OFF"), None).unwrap();
    for arity in [2, 3] {
        let definition = db
            .connection()
            .functions
            .find_function(builtins(), b"like", arity, Encoding::Utf8, false)
            .callable()
            .unwrap();
        assert_eq!(
            definition.flags & (SQLITE_FUNC_LIKE | SQLITE_FUNC_CASE),
            SQLITE_FUNC_LIKE | SQLITE_FUNC_CASE
        );
    }
    assert_eq!(
        sqlite3_create_function(
            db.connection_mut(), b"like", 2, Encoding::Utf8 as u32, FunctionCallbacks::Remove,
        ),
        ResultCode::BUSY
    );
    assert_eq!(
        live_pragma_rows(&mut db, b"SELECT 'A' LIKE 'a', 'A%' LIKE 'a!%' ESCAPE '!'"),
        [[b"1".as_slice(); 2]]
    );
    assert_eq!(db.step(paused).unwrap(), StepOutcome::Row);
    db.finalize(paused).unwrap();
}

#[test]
fn live_pragma_case_sensitive_like_installs_other_arity_after_busy_refusal() {
    use super::super::{builtins, sqlite3_create_function, FunctionCallbacks};
    use core::sqliteint::{
        SQLITE_FUNC_CASE, SQLITE_FUNC_CONSTANT, SQLITE_FUNC_LIKE, SQLITE_FUNC_UNSAFE,
    };

    let mut db = memory();
    assert_eq!(
        sqlite3_create_function(
            db.connection_mut(), b"like", 2, Encoding::Utf8 as u32 | SQLITE_FUNC_CONSTANT,
            FunctionCallbacks::Scalar(Arc::new(|context, _| {
                context.set_result(Value::Integer(42));
            })),
        ),
        ResultCode::OK
    );
    assert_eq!(
        sqlite3_create_function(
            db.connection_mut(), b"like", 3, Encoding::Utf8 as u32, FunctionCallbacks::Remove,
        ),
        ResultCode::OK
    );
    let paused = db.prepare_v2(Some(b"SELECT 1"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(paused).unwrap(), StepOutcome::Row);
    assert_eq!(
        live_pragma_rows(
            &mut db,
            b"PRAGMA case_sensitive_like=ON; SELECT 'A' LIKE 'a', 'A%' LIKE 'a!%' ESCAPE '!'",
        ),
        [[b"42".as_slice(), b"0"]]
    );
    let definition = db
        .connection()
        .functions
        .find_function(builtins(), b"like", 2, Encoding::Utf8, false)
        .callable()
        .unwrap();
    let expected = SQLITE_FUNC_LIKE | SQLITE_FUNC_CASE | SQLITE_FUNC_CONSTANT;
    assert_eq!(definition.flags & (expected | SQLITE_FUNC_UNSAFE), expected);
    db.finalize(paused).unwrap();
}

#[test]
fn live_pragma_shrink_memory_releases_lru_pages_during_prepare() {
    let file = RuntimeTestFile::new("pragma-shrink");
    let mut db = file.open(6);
    db.exec(
        Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(zeroblob(120000)); SELECT length(x) FROM t"),
        None,
    )
    .unwrap();
    let cache_bytes = |db: &ConnectionRuntime| {
        let tree = db.tree(DbId::MAIN).unwrap();
        let guard = tree.enter(&db.db.locks).unwrap();
        storage::btree::mutation::pager_diagnostics(tree, &guard).unwrap().memory_used
    };
    let before = cache_bytes(&db);
    let prepared = db.prepare_v2(Some(b"PRAGMA shrink_memory"), -1).unwrap().statement.unwrap();
    assert!(cache_bytes(&db) < before);
    assert_eq!(db.step(prepared).unwrap(), StepOutcome::Done);
    db.finalize(prepared).unwrap();
}

#[test]
fn live_pragma_collation_list_enumerates_families_in_hash_order() {
    use super::super::sqlite3_create_collation;

    let mut db = memory();
    for (name, encoding) in [
        (b"Custom".as_slice(), 1),
        (b"custom", 2),
        (b"unresolved", 1),
        (b"gamma", 1),
    ] {
        let comparator: Option<Box<core::sqliteint::CollationComparator>> = if name == b"unresolved" {
            None
        } else {
            Some(Box::new(<[u8]>::cmp))
        };
        assert_eq!(
            sqlite3_create_collation(db.connection_mut(), name, encoding, comparator),
            ResultCode::OK
        );
    }
    let expected = [
        [b"0".as_slice(), b"unresolved"],
        [b"1", b"BINARY"],
        [b"2", b"gamma"],
        [b"3", b"NOCASE"],
        [b"4", b"RTRIM"],
        [b"5", b"Custom"],
    ];
    assert_eq!(live_pragma_rows(&mut db, b"PRAGMA collation_list"), expected);
    assert_eq!(live_pragma_rows(&mut db, b"SELECT seq, name FROM pragma_collation_list"), expected);
}

#[test]
fn pager_pragmas_use_live_database_paths_and_page_sizes() {
    use std::fs::{self, OpenOptions};
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;

    struct TestFile(PathBuf);
    impl Drop for TestFile {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }

    let path = std::env::temp_dir().join(format!("engine-pager-pragmas-{}.db", std::process::id()));
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    let file = TestFile(fs::canonicalize(path).unwrap());
    let path = file.0.as_os_str().as_bytes();
    let opened = ConnectionRuntime::open(Some(path));
    assert_eq!(opened.code, ResultCode::OK);
    let mut db = opened.connection.unwrap();
    db.exec(
        Some(b"PRAGMA page_size=1024; PRAGMA cache_size=100; CREATE TABLE t(x);\
            ATTACH ':memory:' AS aux;"),
        None,
    )
    .unwrap();
    assert_eq!(fs::metadata(&file.0).unwrap().len(), 2048);

    let mut databases = Vec::new();
    db.exec(
        Some(b"PRAGMA database_list"),
        Some(&mut |_, _, row| {
            databases.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(
        databases,
        [
            vec![
                Some(b"0".to_vec()),
                Some(b"main".to_vec()),
                Some(path.to_vec()),
            ],
            vec![Some(b"2".to_vec()), Some(b"aux".to_vec()), Some(Vec::new())],
        ]
    );
    db.exec(Some(b"PRAGMA page_size=4096"), None).unwrap();
    let mut page_size = None;
    db.exec(
        Some(b"PRAGMA page_size"),
        Some(&mut |_, _, row| {
            page_size = row.unwrap()[0].clone();
            false
        }),
    )
    .unwrap();
    assert_eq!(page_size.as_deref(), Some(b"1024".as_slice()));

    let insert = b"BEGIN; WITH s(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM s WHERE i<200)\
        INSERT INTO t SELECT zeroblob(900) FROM s;";
    db.exec(Some(insert), None).unwrap();
    assert!(fs::metadata(&file.0).unwrap().len() > 50_000);
    db.exec(Some(b"ROLLBACK; PRAGMA cache_spill=OFF;"), None).unwrap();
    db.exec(Some(insert), None).unwrap();
    assert_eq!(fs::metadata(&file.0).unwrap().len(), 2048);
    db.exec(Some(b"ROLLBACK"), None).unwrap();

    let extra = TestFile(file.0.with_extension("attached.db"));
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&extra.0)
        .unwrap();
    let mut modes = Vec::new();
    db.exec(
        Some(
            b"PRAGMA locking_mode=EXCLUSIVE; PRAGMA main.locking_mode=NORMAL;\
              PRAGMA locking_mode; PRAGMA main.locking_mode;",
        ),
        Some(&mut |_, _, row| {
            modes.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(
        modes,
        [b"exclusive".as_slice(), b"normal", b"exclusive", b"normal"].map(<[u8]>::to_vec)
    );
    let attach = db
        .prepare_v2(Some(b"ATTACH ?1 AS later"), -1)
        .unwrap()
        .statement
        .unwrap();
    SqlHost::bind(
        &mut db,
        attach,
        1,
        &Value::Text {
            bytes: extra.0.as_os_str().as_bytes().to_vec(),
            encoding: Encoding::Utf8,
        },
    )
    .unwrap();
    assert_eq!(db.step(attach).unwrap(), StepOutcome::Done);
    db.finalize(attach).unwrap();
    let query = db
        .prepare_v2(Some(b"PRAGMA later.locking_mode"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(db.step(query).unwrap(), StepOutcome::Row);
    db.with_statement(query, |stmt, host| {
        assert_eq!(stmt.column_text(host, 0, Encoding::Utf8)?.unwrap(), b"exclusive");
        Ok(())
    })
    .unwrap();
    db.finalize(query).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn writable_schema_reset_reloads_edited_schema_and_disables_writes() {
    let mut db = memory();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"CREATE TABLE t(a, b); INSERT INTO t VALUES (1, 42);\
              PRAGMA writable_schema=ON;\
              UPDATE sqlite_schema SET sql='CREATE TABLE t(a, renamed)' WHERE name='t';\
              PRAGMA writable_schema=RESET;\
              SELECT renamed FROM t; PRAGMA writable_schema;",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"42".to_vec(), b"0".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn reindex_authorizes_explicit_indexes_newest_first() {
    const SQLITE_REINDEX: i32 = 27;
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(a PRIMARY KEY, b); CREATE INDEX i1 ON t(b); CREATE INDEX i2 ON t(a);"),
        None,
    )
    .unwrap();
    let calls = Arc::new(Mutex::new(Vec::new()));
    let log = Arc::clone(&calls);
    db.set_authorizer(Some(Arc::new(move |request: AuthorizerRequest<'_>| {
        if request.action == SQLITE_REINDEX {
            log.lock().unwrap().push(request.detail1.unwrap().to_vec());
        }
        Ok(AuthorizerDecision::Allow)
    })))
    .unwrap();
    db.exec(Some(b"REINDEX t"), None).unwrap();
    assert_eq!(
        *calls.lock().unwrap(),
        [b"i2".to_vec(), b"i1".to_vec(), b"sqlite_autoindex_t_1".to_vec()]
    );
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn pinned_replace_trigger_reports_constraint_and_rolls_back() {
    let mut db = memory();
    db.db.set_extended_results(true);
    db.exec(
        Some(b"PRAGMA recursive_triggers=ON; CREATE TABLE t(a, b UNIQUE);\
            CREATE TRIGGER tr AFTER DELETE ON t BEGIN DELETE FROM t; END;\
            INSERT INTO t VALUES (1,NULL),(2,NULL);"),
        None,
    )
    .unwrap();
    let error = db
        .exec(Some(b"UPDATE OR REPLACE t SET b=1"), None)
        .unwrap_err();
    assert_eq!(error.code, ResultCode::CONSTRAINT_PINNED);
    assert_eq!(error.message_bytes(), b"constraint failed");
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT a,b FROM t ORDER BY a"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(
        rows,
        [vec![Some(b"1".to_vec()), None], vec![Some(b"2".to_vec()), None]]
    );
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn numeric_affinity_through_nested_outer_join_views() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(id INT PRIMARY KEY); CREATE TABLE rates(id INT PRIMARY KEY, x REAL);\
            CREATE VIEW v AS SELECT t.id, x FROM t LEFT JOIN rates ON rates.id=t.id;\
            CREATE VIEW w AS SELECT t.id, x FROM t LEFT JOIN v ON v.id=t.id;\
            INSERT INTO t VALUES (1),(2),(3); INSERT INTO rates VALUES (1,12),(2,12.01);"),
        None,
    )
    .unwrap();
    let rows = |db: &mut ConnectionRuntime| {
        let mut rows = Vec::new();
        db.exec(
            Some(b"SELECT x/100, typeof(x) FROM w ORDER BY id"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap().to_vec());
                false
            }),
        )
        .unwrap();
        rows
    };
    let expected = [
        vec![Some(b"0.12".to_vec()), Some(b"real".to_vec())],
        vec![Some(b"0.1201".to_vec()), Some(b"real".to_vec())],
        vec![None, Some(b"null".to_vec())],
    ];
    assert_eq!(rows(&mut db), expected);
    db.exec(Some(b"PRAGMA automatic_index=OFF"), None).unwrap();
    assert_eq!(rows(&mut db), expected);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn ordered_union_flattening_resolves_collations_of_joined_cte_columns() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE a(id INTEGER PRIMARY KEY,x); INSERT INTO a VALUES(4,'bob');\
              CREATE TABLE b(id INTEGER PRIMARY KEY,y); INSERT INTO b VALUES(3,'yellow'),(4,'green');\
              CREATE TABLE c1(id INTEGER PRIMARY KEY,z); INSERT INTO c1 VALUES(4,444);\
              CREATE TABLE c2(id INTEGER PRIMARY KEY,z); INSERT INTO c2 VALUES(3,333);\
              CREATE VIEW c AS SELECT * FROM c1 UNION ALL SELECT * FROM c2;"),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"WITH ab(id,x,y) AS (SELECT * FROM a FULL JOIN b USING(id) LIMIT 50) \
              SELECT id,x,y,z FROM ab JOIN c USING(id) ORDER BY 1;"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(
        rows,
        [
            vec![
                Some(b"3".to_vec()),
                None,
                Some(b"yellow".to_vec()),
                Some(b"333".to_vec()),
            ],
            vec![
                Some(b"4".to_vec()),
                Some(b"bob".to_vec()),
                Some(b"green".to_vec()),
                Some(b"444".to_vec()),
            ],
        ]
    );
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn automatic_index_bloom_filter_distinguishes_builtin_and_replaced_binary() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE l(k TEXT); CREATE TABLE r(k TEXT);\
            INSERT INTO l VALUES ('ALPHA'),('beta'); INSERT INTO r VALUES ('alpha'),('beta');"),
        None,
    )
    .unwrap();
    let plan_for = |db: &mut ConnectionRuntime| {
        let mut plan = Vec::new();
        db.exec(
            Some(b"EXPLAIN QUERY PLAN SELECT r.k FROM l CROSS JOIN r WHERE r.k=l.k"),
            Some(&mut |_, _, row| {
                plan.push(row.unwrap()[3].clone().unwrap());
                false
            }),
        )
        .unwrap();
        assert!(plan.iter().any(|detail| detail.starts_with(b"SEARCH r USING AUTOMATIC ")));
        plan
    };
    let query = |db: &mut ConnectionRuntime| {
        let mut rows = Vec::new();
        db.exec(
            Some(b"SELECT r.k FROM l CROSS JOIN r WHERE r.k=l.k ORDER BY r.k"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
        rows
    };
    let has_bloom = |plan: &[Vec<u8>]| plan.iter().any(|detail| detail.starts_with(b"BLOOM FILTER ON r"));
    assert!(has_bloom(&plan_for(&mut db)));
    assert_eq!(query(&mut db), [b"beta".to_vec()]);

    assert_eq!(
        crate::main::part_01::sqlite3_create_collation(
            &mut db.db,
            b"BINARY",
            Encoding::Utf8 as i32,
            Some(Box::new(|left, right| {
                left.iter().map(u8::to_ascii_lowercase).cmp(right.iter().map(u8::to_ascii_lowercase))
            })),
        ),
        ResultCode::OK,
    );
    assert!(!has_bloom(&plan_for(&mut db)));
    assert_eq!(query(&mut db), [b"alpha".to_vec(), b"beta".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn incremental_vacuum_uses_the_live_database_mode_and_freelist() {
    let mut db = memory();
    db.exec(
        Some(
            b"PRAGMA auto_vacuum=INCREMENTAL;\
              CREATE TABLE t(x);\
              INSERT INTO t VALUES(zeroblob(30000));\
              DELETE FROM t;",
        ),
        None,
    )
    .unwrap();
    let pragma_int = |db: &mut ConnectionRuntime, pragma: &[u8]| {
        let mut value = None;
        db.exec(
            Some(pragma),
            Some(&mut |_, _, row| {
                let bytes = row.unwrap()[0].as_deref().unwrap();
                value = Some(std::str::from_utf8(bytes).unwrap().parse::<i32>().unwrap());
                false
            }),
        )
        .unwrap();
        value.unwrap()
    };
    assert_eq!(pragma_int(&mut db, b"PRAGMA auto_vacuum"), 2);
    let before = pragma_int(&mut db, b"PRAGMA freelist_count");
    assert!(before > 1);
    db.exec(Some(b"PRAGMA incremental_vacuum(1)"), None).unwrap();
    assert_eq!(pragma_int(&mut db, b"PRAGMA freelist_count"), before - 1);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn drop_table_updates_relocated_autovacuum_roots_across_rollback() {
    let opened = ConnectionRuntime::open(Some(b""));
    assert_eq!(opened.code, ResultCode::OK);
    let mut db = opened.connection.unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(
            b"PRAGMA cache_size=1; PRAGMA auto_vacuum=INCREMENTAL;
              CREATE TABLE disposable(x); CREATE TABLE kept(x UNIQUE);
              INSERT INTO kept VALUES (1), (2), (3);
              BEGIN; DROP TABLE disposable;
              SELECT x FROM kept INDEXED BY sqlite_autoindex_kept_1 WHERE x=2;
              ROLLBACK;
              SELECT x FROM kept INDEXED BY sqlite_autoindex_kept_1 WHERE x=3;
              DROP TABLE disposable;
              SELECT x FROM kept INDEXED BY sqlite_autoindex_kept_1 WHERE x=1;
              PRAGMA integrity_check;",
        ),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"2".as_slice(), b"3", b"1", b"ok"]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn attach_and_detach_keep_live_catalogs_aligned() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(value); INSERT INTO t VALUES(1);\
              ATTACH ':memory:' AS first;\
              CREATE TABLE first.t(value); INSERT INTO first.t VALUES(2);\
              ATTACH ':memory:' AS second;\
              CREATE TABLE second.t(value); INSERT INTO second.t VALUES(3);",
        ),
        None,
    )
    .unwrap();
    assert_eq!(
        db.exec(Some(b"ATTACH ':memory:' AS SECOND"), None)
            .unwrap_err()
            .message_bytes(),
        b"database SECOND is already in use",
    );
    let saved = db
        .prepare_v2(Some(b"SELECT value FROM second.t"), -1)
        .unwrap()
        .statement
        .unwrap();
    db.exec(Some(b"BEGIN; INSERT INTO first.t VALUES(4)"), None)
        .unwrap();
    assert_eq!(
        db.exec(Some(b"DETACH first"), None)
            .unwrap_err()
            .message_bytes(),
        b"database first is locked",
    );
    db.exec(Some(b"ROLLBACK; DETACH first"), None).unwrap();
    assert_eq!(db.step(saved).unwrap(), StepOutcome::Row);
    assert_eq!(
        db.with_statement(saved, |stmt, host| stmt.column_int64(host, 0))
            .unwrap(),
        3,
    );
    db.finalize(saved).unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT value FROM main.t UNION ALL SELECT value FROM second.t"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"1".to_vec(), b"3".to_vec()]);
    assert_eq!(
        db.exec(Some(b"SELECT * FROM first.t"), None)
            .unwrap_err()
            .message_bytes(),
        b"no such table: first.t",
    );
    db.exec(Some(b"DETACH second"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn secure_delete_applies_to_the_selected_databases_and_is_inherited_on_attach() {
    let mut db = memory();
    let mut modes = Vec::new();
    db.exec(
        Some(
            b"PRAGMA secure_delete=OFF;
              ATTACH ':memory:' AS aux;
              PRAGMA main.secure_delete=ON;
              PRAGMA aux.secure_delete;
              PRAGMA secure_delete=FAST;
              PRAGMA aux.secure_delete;
              DETACH aux;
              ATTACH ':memory:' AS aux;
              PRAGMA aux.secure_delete;
              PRAGMA aux.secure_delete=OFF;
              PRAGMA main.secure_delete;",
        ),
        Some(&mut |_, _, row| {
            modes.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(modes, [b"0", b"1", b"0", b"2", b"2", b"2", b"0", b"2"]);
}

#[test]
fn replacing_an_attached_image_keeps_its_catalog_slot_live() {
    use storage::memdb::{DeserializeFlags, MemImage, SerializeMode, SerializedBytes};

    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(value); INSERT INTO t VALUES(42);\
              ATTACH ':memory:' AS aux;",
        ),
        None,
    )
    .unwrap();
    let mut size = -1;
    let Some(SerializedBytes::Owned(bytes)) =
        db.serialize(None, SerializeMode::Copy, &mut size).unwrap()
    else {
        panic!("expected serialized database image");
    };
    let image = MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap();
    db.deserialize(Some(b"aux"), image).unwrap();
    db.exec(Some(b"ATTACH ':memory:' AS other; DETACH other;"), None)
        .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT value FROM aux.t"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"42".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn deleting_from_a_read_only_database_reports_the_standard_diagnostic() {
    use storage::memdb::{DeserializeFlags, MemImage, SerializeMode, SerializedBytes};

    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(a); INSERT INTO t VALUES(123);"),
        None,
    )
    .unwrap();
    let mut size = -1;
    let Some(SerializedBytes::Owned(bytes)) =
        db.serialize(None, SerializeMode::Copy, &mut size).unwrap()
    else {
        panic!("expected serialized database image");
    };
    db.deserialize(
        None,
        MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap(),
    )
    .unwrap();
    for sql in [
        b"DELETE FROM t".as_slice(),
        b"DELETE FROM t WHERE 1",
        b"DELETE FROM t WHERE a<100",
    ] {
        let error = db.exec(Some(sql), None).unwrap_err();
        assert_eq!(error.code, ResultCode::READONLY);
        assert_eq!(error.message_bytes(), b"attempt to write a readonly database");
    }
    let mut values = Vec::new();
    db.exec(
        Some(b"SELECT a FROM t"),
        Some(&mut |_, _, row| {
            values.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(values, [b"123".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn writing_a_moved_database_reports_readonly_without_losing_the_extended_code() {
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;

    struct MovedFile(PathBuf);
    impl Drop for MovedFile {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
            let _ = fs::remove_file(self.0.with_extension("moved"));
        }
    }

    let path = std::env::temp_dir().join(format!("engine-moved-{}.db", std::process::id()));
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    let file = MovedFile(path);
    let opened = ConnectionRuntime::open(Some(file.0.as_os_str().as_bytes()));
    assert_eq!(opened.code, ResultCode::OK);
    let mut db = opened.connection.unwrap();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1)"), None)
        .unwrap();
    let moved = file.0.with_extension("moved");
    fs::rename(&file.0, &moved).unwrap();
    let error = db.exec(Some(b"UPDATE t SET x=2"), None).unwrap_err();
    assert_eq!(error.code, ResultCode::READONLY);
    assert_eq!(error.message_bytes(), b"attempt to write a readonly database");
    assert_eq!(
        sqlite3_extended_errcode(Some(db.connection())),
        ResultCode(ResultCode::READONLY.0 | (4 << 8))
    );
    fs::rename(moved, &file.0).unwrap();
    db.exec(Some(b"UPDATE t SET x=2"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn mixed_numeric_index_sorts_large_values_without_rounding_integers() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(a INTEGER PRIMARY KEY, b); CREATE INDEX t_b ON t(b);
              WITH RECURSIVE n(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM n WHERE i<4)
              INSERT INTO t SELECT i, 100000000000000005.0 FROM n
              WHERE i NOT IN (2,6,8) AND i NOT IN (4,10);
              INSERT INTO t VALUES (2, 100000000000000001), (4, 100000000000000005);",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT a FROM t ORDER BY b"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"1", b"3", b"2", b"4"]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn set_not_null_reports_corrupt_truncated_schema() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE TABLE t(a, b, c); PRAGMA writable_schema=ON;\
              UPDATE sqlite_schema SET sql='CREATE TABLE t(a, b' WHERE name='t';",
        ),
        None,
    )
    .unwrap();
    let error = db
        .exec(Some(b"ALTER TABLE t ALTER c SET NOT NULL"), None)
        .unwrap_err();
    assert_eq!(error.code, ResultCode::CORRUPT);
    assert_eq!(error.message_bytes(), b"database disk image is malformed");
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn drop_column_reports_corruption_when_stored_sql_is_not_a_table() {
    for sql in [
        b"CREATE INDEX wrong ON other(x)".as_slice(),
        b"CREATE VIEW t(a,b) AS SELECT x,y FROM other",
    ] {
        let mut db = memory();
        db.exec(
            Some(b"CREATE TABLE t(a,b); CREATE TABLE other(x,y); PRAGMA writable_schema=ON;"),
            None,
        )
        .unwrap();
        let stmt = db
            .prepare_v2(Some(b"UPDATE sqlite_schema SET sql=? WHERE name='t'"), -1)
            .unwrap()
            .statement
            .unwrap();
        SqlHost::bind(
            &mut db,
            stmt,
            1,
            &Value::Text {
                bytes: sql.to_vec(),
                encoding: Encoding::Utf8,
            },
        )
        .unwrap();
        assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
        db.finalize(stmt).unwrap();
        db.exec(Some(b"PRAGMA writable_schema=OFF"), None).unwrap();
        let error = db
            .exec(Some(b"ALTER TABLE t DROP COLUMN b"), None)
            .unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::CORRUPT, "database disk image is malformed")
        );
        assert_eq!(db.close(), ResultCode::OK);
    }
}

#[test]
fn nested_coroutine_can_resolve_a_rowid_from_an_outer_table() {
    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(a); INSERT INTO t VALUES(9);"), None)
        .unwrap();
    let mut values = Vec::new();
    db.exec(
        Some(
            b"SELECT (SELECT a FROM t GROUP BY (
                SELECT b FROM (SELECT c AS b FROM (SELECT 1 AS c) WHERE rowid IS NOT 1)
                WHERE b=1
            ));",
        ),
        Some(&mut |_, _, row| {
            values.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(values, [b"9".to_vec()]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn failed_open_preserves_the_allocated_sick_handle_and_diagnostic() {
    let result = ConnectionRuntime::open_v2(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits(),
        Some(b"missing-runtime-test-vfs"),
    );
    assert_eq!(result.code, ResultCode::ERROR);
    let mut runtime = result.connection.unwrap();
    assert_eq!(sqlite3_errcode(Some(runtime.connection())), result.code);
    assert!(sqlite3_errmsg(Some(runtime.connection())).ends_with(b"missing-runtime-test-vfs"));
    assert_eq!(
        runtime
            .prepare_v2(Some(b"SELECT 1"), -1)
            .err()
            .unwrap()
            .error
            .code,
        ResultCode::MISUSE
    );
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(runtime.is_closed());
}

#[test]
fn close_waits_for_the_last_statement_without_invalidating_a_yielded_row() {
    let mut runtime = memory();
    let sql = b"SELECT ?1 AS value; SELECT 99";
    let prepared = runtime.prepare_v2(Some(sql), -1).unwrap();
    assert_eq!(&sql[prepared.tail..], b" SELECT 99");
    let first = prepared.statement.unwrap();
    let second = runtime
        .prepare_v2(Some(b"SELECT 2"), -1)
        .unwrap()
        .statement
        .unwrap();
    runtime
        .with_statement(first, |stmt, host| stmt.bind_int(host, 1, 41))
        .unwrap();
    assert_eq!(runtime.step(first).unwrap(), StepOutcome::Row);
    assert_eq!(runtime.close(), ResultCode::BUSY);
    assert_eq!(runtime.connection().view().open_state, OpenState::Open);
    assert_eq!(runtime.close_v2(), ResultCode::OK);
    assert_eq!(runtime.connection().view().open_state, OpenState::Zombie);
    assert!(!runtime.is_closed());
    assert_eq!(
        runtime.exec(Some(b"SELECT 0"), None).unwrap_err().code,
        ResultCode::MISUSE
    );
    let value = runtime
        .with_statement(first, |stmt, host| stmt.column_int(host, 0))
        .unwrap();
    assert_eq!(value, 41);
    runtime.finalize(first).unwrap();
    assert!(!runtime.is_closed());
    assert_eq!(runtime.step(second).unwrap(), StepOutcome::Row);
    runtime.finalize(second).unwrap();
    assert!(runtime.is_closed());
}

#[test]
fn live_blob_write_reports_preupdate_and_the_blob_pins_a_zombie_connection() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(id INTEGER PRIMARY KEY, b BLOB);
                   INSERT INTO t VALUES(1, x'616263');"),
            None,
        )
        .unwrap();
    let events = Arc::new(Mutex::new(Vec::new()));
    let observed = events.clone();
    runtime
        .with_session_scope(|scope| {
            scope.replace_preupdate_hook(Some(Arc::new(move |event: PreUpdate<'_>| {
                assert_eq!(event.op, ChangeOp::Delete);
                assert_eq!(event.table, b"t");
                assert_eq!(vm::vdbeapi::preupdate_blobwrite(Some(&event)), 1);
                let old = vm::vdbeapi::preupdate_old(Some(&event), 1).unwrap();
                observed.lock().unwrap().push(old.clone());
            })));
            Ok(())
        })
        .unwrap();
    let blob = runtime
        .blob_open(b"main", b"t", b"b", 1, BlobMode::ReadWrite)
        .unwrap();
    runtime.blob_write(blob, 1, b"X").unwrap();
    assert_eq!(*events.lock().unwrap(), [Value::Blob(b"abc".to_vec())]);
    assert_eq!(runtime.close(), ResultCode::BUSY);
    assert_eq!(runtime.close_v2(), ResultCode::OK);
    assert!(!runtime.is_closed());
    let mut data = [0; 3];
    runtime.blob_read(blob, 0, &mut data).unwrap();
    assert_eq!(&data, b"aXc");
    runtime.blob_close(blob).unwrap();
    assert!(runtime.is_closed());
}

#[test]
fn exec_uses_native_sql_and_supports_nested_statements() {
    let mut runtime = memory();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"; SELECT 6*7 AS n, NULL AS missing; SELECT upper('abc'), 'x';"),
            Some(&mut |host, names, row| {
                let nested = host
                    .prepare_v2(Some(b"SELECT 2"), -1)
                    .unwrap()
                    .statement
                    .unwrap();
                assert_eq!(host.step(nested).unwrap(), StepOutcome::Row);
                host.finalize(nested).unwrap();
                rows.push((names.to_vec(), row.unwrap().to_vec()));
                false
            }),
        )
        .unwrap();
    assert_eq!(
        rows[0],
        (
            vec![b"n".to_vec(), b"missing".to_vec()],
            vec![Some(b"42".to_vec()), None]
        )
    );
    assert_eq!(rows[1].1, vec![Some(b"ABC".to_vec()), Some(b"x".to_vec())]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn exec_reads_and_writes_the_native_btree() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(x); INSERT INTO t VALUES ('z'), ('b'), ('A');"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT x FROM t ORDER BY x COLLATE NOCASE DESC;"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone());
                false
            }),
        )
        .unwrap();
    assert_eq!(
        rows,
        vec![
            Some(b"z".to_vec()),
            Some(b"b".to_vec()),
            Some(b"A".to_vec())
        ]
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn live_newrowid_uses_randomness_only_without_autoincrement_at_max_rowid() {
    let mut db = memory();
    db.exec(
        Some(b"CREATE TABLE t(id INTEGER PRIMARY KEY);
               CREATE TABLE a(id INTEGER PRIMARY KEY AUTOINCREMENT);
               INSERT INTO t VALUES(9223372036854775807);
               INSERT INTO a VALUES(9223372036854775807);
               INSERT INTO t DEFAULT VALUES;"),
        None,
    )
    .unwrap();
    let stmt = db.prepare_v2(Some(b"SELECT id FROM t ORDER BY id"), -1).unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    let candidate = db.with_statement(stmt, |stmt, host| stmt.column_int64(host, 0)).unwrap();
    assert!((1..=i64::MAX / 2 + 1).contains(&candidate));
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(
        db.with_statement(stmt, |stmt, host| stmt.column_int64(host, 0)).unwrap(),
        i64::MAX
    );
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Done);
    db.finalize(stmt).unwrap();
    assert_eq!(
        db.exec(Some(b"INSERT INTO a DEFAULT VALUES"), None).unwrap_err().code,
        ResultCode::FULL
    );
}

#[test]
fn live_strict_typecheck_rejects_immediate_but_not_advisory_expiry() {
    use crate::main::part_01::{sqlite3_create_function, sqlite3_db_config, DbConfig, FunctionCallbacks};
    use core::sqliteint::SQLITE_FUNC_ADAPTER_SCOPED;

    for immediate in [true, false] {
        let mut db = memory();
        db.exec(Some(b"CREATE TABLE strict_t(x INTEGER) STRICT"), None).unwrap();
        assert_eq!(
            sqlite3_create_function(
                db.connection_mut(),
                b"expire_on_call",
                0,
                1 | SQLITE_FUNC_ADAPTER_SCOPED,
                FunctionCallbacks::Scalar(Arc::new(|ctx, _| ctx.set_result(Value::Integer(7)))),
            ),
            ResultCode::OK
        );
        db.set_scoped_function_invoker(move |db, invoke| {
            if immediate {
                const DQS_DML: i32 = 1013;
                let on = !db.db.flags.contains(ConnectionFlags::DQS_DML);
                sqlite3_db_config(
                    db.connection_mut(),
                    DbConfig::Flag { op: DQS_DML, on: i32::from(on), result: None },
                )?;
            } else {
                StatementExpiration::expire_all(&mut db.db.statements, true);
            }

            invoke()
        });
        // Legacy prepare exposes the original execution error at finalize,
        // without the v2 API recompiling the statement after SQLITE_SCHEMA.
        let insert = db.prepare(Some(b"INSERT INTO strict_t VALUES(expire_on_call())"), -1)
            .unwrap().statement.unwrap();
        if immediate {
            assert_eq!(db.step(insert).unwrap_err().code, ResultCode::ERROR);
            assert_eq!(db.finalize(insert).unwrap_err().code, ResultCode::SCHEMA);
        } else {
            assert_eq!(db.step(insert).unwrap(), StepOutcome::Done);
            db.finalize(insert).unwrap();
        }
        let select = db.prepare_v2(Some(b"SELECT x FROM strict_t"), -1).unwrap().statement.unwrap();
        if !immediate {
            assert_eq!(db.step(select).unwrap(), StepOutcome::Row);
            assert_eq!(
                db.with_statement(select, |stmt, host| stmt.column_int64(host, 0)).unwrap(),
                7
            );
        }
        assert_eq!(db.step(select).unwrap(), StepOutcome::Done);
        db.finalize(select).unwrap();
    }
}

#[test]
fn live_expired_active_statement_cannot_open_another_cursor() {
    use crate::main::part_01::{sqlite3_db_config, DbConfig};

    let mut db = memory();
    db.db.extended_results = true;
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1)"), None).unwrap();
    let stmt = db.prepare_v2(Some(b"SELECT x FROM t UNION ALL SELECT x FROM t"), -1)
        .unwrap().statement.unwrap();
    assert_eq!(db.step(stmt).unwrap(), StepOutcome::Row);
    let enabled = db.db.flags.contains(ConnectionFlags::DQS_DML);
    sqlite3_db_config(db.connection_mut(), DbConfig::Flag {
        op: 1013, on: i32::from(!enabled), result: None,
    }).unwrap();
    let abort_rollback = ResultCode(ResultCode::ABORT.0 | (2 << 8));
    assert_eq!(db.step(stmt).unwrap_err().code, abort_rollback);
    assert_eq!(db.finalize(stmt).unwrap_err().code, abort_rollback);
}

#[test]
fn live_schema_cookie_mismatch_preserves_previous_dml_changes() {
    use crate::main::part_01::sqlite3_changes64;

    let file = RuntimeTestFile::new("legacy-cookie-changes");
    let mut db = file.open(6);
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1), (2)"), None).unwrap();
    let stmt = db.prepare(Some(b"INSERT INTO t VALUES(3)"), -1).unwrap().statement.unwrap();
    let mut peer = file.open(6);
    peer.exec(Some(b"CREATE TABLE another(y)"), None).unwrap();
    assert_eq!(db.step(stmt).unwrap_err().code, ResultCode::ERROR);
    assert_eq!(sqlite3_changes64(db.connection()), 2);
    assert_eq!(db.finalize(stmt).unwrap_err().code, ResultCode::SCHEMA);
    assert_eq!(sqlite3_changes64(db.connection()), 2);
    assert_eq!(peer.close(), ResultCode::OK);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn live_abort_without_statement_journal_does_not_publish_changes() {
    use crate::main::part_01::{sqlite3_changes64, sqlite3_total_changes64};
    use core::sqliteint::ConflictAction;
    use vm::vdbe::{HaltContext, HaltOutcome, VmHost};

    let mut db = memory();
    db.exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES(1); BEGIN"), None).unwrap();
    let stmt = db.prepare_v2(Some(b"INSERT INTO t VALUES(2)"), -1)
        .unwrap().statement.unwrap();
    assert!(!db.statement(stmt).unwrap().code.uses_statement_journal);
    db.operate(stmt, true, |statement, host| {
        let error = DbError::new(ResultCode::ERROR, "abort after a counted write");
        let outcome = host.finish_statement(HaltContext {
            program: statement.code.vm.program(),
            error: Some(&error),
            action: ConflictAction::Abort,
            statement_journal: None,
            changes: 1,
        });
        assert!(matches!(outcome, HaltOutcome::Complete));
        (Some(statement), Ok(()))
    }).unwrap();
    assert_eq!(sqlite3_changes64(db.connection()), 0);
    assert_eq!(sqlite3_total_changes64(db.connection()), 1);
    db.finalize(stmt).unwrap();
    db.exec(Some(b"ROLLBACK"), None).unwrap();
}

#[test]
fn analyze_reports_missing_targets_from_the_live_catalog() {
    let mut runtime = memory();
    for (sql, message) in [
        (
            b"ANALYZE no_such_table".as_slice(),
            "no such table: no_such_table",
        ),
        (b"ANALYZE no_such_db.t", "unknown database no_such_db"),
    ] {
        let error = runtime.exec(Some(sql), None).unwrap_err();
        assert_eq!(error, DbError::new(ResultCode::ERROR, message));
    }
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn indexed_recursive_cte_joins_against_the_current_queue_row() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE edge(src,dst);
                  CREATE INDEX edge_by_src ON edge(src);
                  INSERT INTO edge VALUES(1,2),(2,3),(3,1),(4,5);",
            ),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(
                b"WITH RECURSIVE reachable(node) AS (
                      VALUES(1)
                      UNION
                      SELECT edge.dst FROM edge JOIN reachable ON edge.src=reachable.node
                  ) SELECT node FROM reachable ORDER BY node;",
            ),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"1", b"2", b"3"]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn indexed_aggregate_query_marks_its_live_table_for_reanalysis() {
    use compiler::CompileHost;
    use core::sqliteint::TableFlags;

    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(a TEXT,b INT,c INT);
                  INSERT INTO t VALUES ('second',1,2), ('first',1,1), ('skip',2,0);
                  CREATE INDEX by_b ON t(b);",
            ),
            None,
        )
        .unwrap();
    let table = *runtime
        .schema(DbId::MAIN)
        .unwrap()
        .schema
        .tables
        .find(b"t")
        .unwrap();
    assert!(!runtime
        .catalog
        .table(table)
        .unwrap()
        .flags
        .contains(TableFlags::MAYBE_REANALYZE));

    let stmt = runtime
        .prepare_v2(
            Some(b"SELECT group_concat(a ORDER BY c) FROM t WHERE b=1"),
            -1,
        )
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(stmt).unwrap(), StepOutcome::Row);
    assert_eq!(
        runtime.column_text(stmt, 0).unwrap(),
        Some(b"first,second".as_slice())
    );
    assert_eq!(runtime.step(stmt).unwrap(), StepOutcome::Done);
    runtime.finalize(stmt).unwrap();
    assert!(runtime
        .catalog
        .table(table)
        .unwrap()
        .flags
        .contains(TableFlags::MAYBE_REANALYZE));
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn analyze_reports_corruption_at_execution_for_virtual_stat1() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x);
                  INSERT INTO t VALUES (123);
                  PRAGMA writable_schema=ON;
                  CREATE VIRTUAL TABLE sqlite_stat1 USING fts5(a);
                  PRAGMA writable_schema=OFF;
                  INSERT INTO sqlite_stat1 VALUES ('keep me');",
            ),
            None,
        )
        .unwrap();

    let filtered = runtime
        .prepare_v2(Some(b"ANALYZE main.t"), -1)
        .err()
        .expect("filtered ANALYZE must resolve the generated DELETE");
    assert_eq!(filtered.error.message_bytes(), b"no such column: tbl");

    let stmt = runtime
        .prepare_v2(Some(b"ANALYZE"), -1)
        .unwrap()
        .statement
        .unwrap();
    let error = DbError::new(ResultCode::CORRUPT, "database disk image is malformed");
    assert_eq!(runtime.step(stmt).unwrap_err(), error);
    assert_eq!(runtime.finalize(stmt).unwrap_err(), error);

    let mut values = Vec::new();
    runtime
        .exec(
            Some(b"SELECT x FROM t; SELECT a FROM sqlite_stat1;"),
            Some(&mut |_, _, row| {
                values.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(values, [b"123".as_slice(), b"keep me"]);
}

#[test]
fn filtered_analyze_rolls_back_generated_delete_if_stat1_has_no_root() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x);
                  PRAGMA writable_schema=ON;
                  CREATE VIRTUAL TABLE sqlite_stat1 USING fts5(tbl);
                  PRAGMA writable_schema=OFF;
                  INSERT INTO sqlite_stat1 VALUES ('t');",
            ),
            None,
        )
        .unwrap();
    let error = runtime.exec(Some(b"ANALYZE main.t"), None).unwrap_err();
    assert_eq!(
        error,
        DbError::new(ResultCode::CORRUPT, "database disk image is malformed")
    );
    let mut values = Vec::new();
    runtime
        .exec(
            Some(b"SELECT tbl FROM sqlite_stat1"),
            Some(&mut |_, _, row| {
                values.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(values, [b"t"]);
}

#[test]
fn analyze_populates_stat1_and_reloads_planner_estimates() {
    use compiler::CompileHost;
    use storage::memdb::{DeserializeFlags, MemImage, SerializeMode, SerializedBytes};

    let assert_estimates = |runtime: &ConnectionRuntime, rows| {
        let schema = runtime.schema(DbId::MAIN).unwrap().schema;
        let index = runtime
            .index(*schema.indexes.find(b"by_x").unwrap())
            .unwrap();
        assert!(index.has_stat1);
        assert_eq!(
            &index.row_estimates[..2],
            &[util::log_est(rows), util::log_est(2)]
        );
    };
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x);
                   INSERT INTO t VALUES (2), (1), (1);
                   CREATE INDEX by_x ON t(x);
                   ANALYZE main.t;",
            ),
            None,
        )
        .unwrap();
    let stat = runtime
        .prepare_v2(Some(b"SELECT tbl, idx, stat FROM sqlite_stat1"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(stat).unwrap(), StepOutcome::Row);
    for (col, value) in [b"t".as_slice(), b"by_x", b"3 2"].into_iter().enumerate() {
        assert_eq!(runtime.column_text(stat, col).unwrap(), Some(value));
    }
    assert_eq!(runtime.step(stat).unwrap(), StepOutcome::Done);
    runtime.finalize(stat).unwrap();
    assert_estimates(&runtime, 3);

    runtime
        .exec(
            Some(b"INSERT INTO t VALUES (2), (3); ANALYZE main.t;"),
            None,
        )
        .unwrap();
    assert_estimates(&runtime, 5);

    let mut size = 0;
    let Some(SerializedBytes::Owned(bytes)) = runtime
        .serialize(None, SerializeMode::Copy, &mut size)
        .unwrap()
    else {
        panic!("serialization should return the database image");
    };
    assert_eq!(runtime.close(), ResultCode::OK);
    let mut reopened = memory();
    reopened
        .deserialize(
            None,
            MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap(),
        )
        .unwrap();
    reopened.exec(Some(b"SELECT * FROM t"), None).unwrap();
    assert_estimates(&reopened, 5);
    assert_eq!(reopened.close(), ResultCode::OK);
}

#[test]
fn progress_handler_can_cancel_prepare_during_column_name_resolution() {
    let mut runtime = memory();
    let sql = b"SELECT * FROM (SELECT 1 AS x, 2 AS x)";
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let callback_calls = Arc::clone(&calls);
    crate::main::part_01::sqlite3_progress_handler(
        runtime.connection_mut(),
        1,
        Some(Arc::new(move || {
            callback_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            true
        })),
    );

    let error = runtime.prepare_v2(Some(sql), -1).err().unwrap().error;
    assert_eq!(error, DbError::new(ResultCode::INTERRUPT, "interrupted"));
    assert_eq!(calls.load(std::sync::atomic::Ordering::Relaxed), 1);

    crate::main::part_01::sqlite3_progress_handler(runtime.connection_mut(), 0, None);
    runtime.exec(Some(sql), None).unwrap();
}

#[test]
fn interrupting_a_write_rolls_back_the_transaction_but_interrupting_a_read_does_not() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x); INSERT INTO t VALUES (10);
                  BEGIN; SAVEPOINT keep; INSERT INTO t VALUES (11);",
            ),
            None,
        )
        .unwrap();
    for (sql, autocommit) in [
        (b"SELECT x FROM t".as_slice(), false),
        (b"INSERT INTO t VALUES (12)", true),
    ] {
        let stmt = runtime.prepare_v2(Some(sql), -1).unwrap().statement.unwrap();
        crate::main::part_01::sqlite3_progress_handler(
            runtime.connection_mut(),
            1,
            Some(Arc::new(|| true)),
        );
        assert_eq!(runtime.step(stmt).unwrap_err().code, ResultCode::INTERRUPT);
        assert_eq!(runtime.finalize(stmt).unwrap_err().code, ResultCode::INTERRUPT);
        crate::main::part_01::sqlite3_progress_handler(runtime.connection_mut(), 0, None);
        assert_eq!(runtime.connection().auto_commit, autocommit);
    }

    let mut values = Vec::new();
    runtime
        .exec(
            Some(b"SELECT x FROM t"),
            Some(&mut |_, _, row| {
                values.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(values, [b"10"]);
    assert!(runtime.connection().savepoints.is_empty());
}

#[test]
fn optimize_restores_the_connections_analysis_limit_after_nested_analysis() {
    let mut runtime = memory();
    let mut results = Vec::new();
    runtime
        .exec(
            Some(
                b"CREATE TABLE t(x);
                   CREATE INDEX by_x ON t(x);
                   INSERT INTO t VALUES (1), (2);
                   CREATE TABLE u(y);
                   CREATE INDEX by_y ON u(y);
                   INSERT INTO u VALUES (3), (3), (3);
                   PRAGMA analysis_limit = 100000;
                   PRAGMA optimize;
                   SELECT stat FROM sqlite_stat1 ORDER BY idx;
                   PRAGMA analysis_limit;",
            ),
            Some(&mut |_, _, row| {
                results.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(
        results,
        [
            b"100000".to_vec(),
            b"2 1".to_vec(),
            b"3 3".to_vec(),
            b"100000".to_vec(),
        ]
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn check_in_reads_the_current_row_on_both_sides() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(a CHECK (a IN (111,222,333)), b, c,
                                 CHECK ((a IN (b,c)) = 1));
                   INSERT INTO t VALUES (111,0,111), (222,222,0), (NULL,1,2);
                   UPDATE t SET c = 222 WHERE a = 222;"),
            None,
        )
        .unwrap();
    for (sql, message) in [
        (
            b"INSERT INTO t VALUES (444,444,0)".as_slice(),
            b"CHECK constraint failed: a IN (111,222,333)".as_slice(),
        ),
        (
            b"UPDATE t SET b = 0, c = 0 WHERE a = 222".as_slice(),
            b"CHECK constraint failed: (a IN (b,c)) = 1".as_slice(),
        ),
    ] {
        let error = runtime.exec(Some(sql), None).unwrap_err();
        assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
        assert_eq!(error.message_bytes(), message);
    }
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn stored_generated_columns_survive_schema_loading_for_multi_row_insert() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE rects(w CHECK (w > 0), h, area AS (w * h) STORED);
                   INSERT INTO rects(w, h) VALUES (3, 4), (5, 6);"),
            None,
        )
        .unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO rects(w, h) VALUES (0, 7)"), None)
        .unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert_eq!(error.message_bytes(), b"CHECK constraint failed: w > 0");
    let result = crate::table::sqlite3_get_table(
        &mut runtime,
        Some(b"SELECT area FROM rects ORDER BY area"),
    )
    .unwrap();
    let crate::table::GetTableOutcome::Table(table) = result else {
        panic!("expected generated column result rows");
    };
    assert_eq!((table.rows, table.columns), (2, 1));
    assert_eq!(
        table.cells,
        [Some(b"area".to_vec()), Some(b"12".to_vec()), Some(b"30".to_vec())],
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn stored_triggers_fire_in_creation_order_from_newest_to_oldest() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t(x); CREATE TABLE audit(msg);
                   CREATE TRIGGER first AFTER INSERT ON t BEGIN
                     INSERT INTO audit VALUES ('first:' || new.x);
                   END;
                   CREATE TRIGGER second AFTER INSERT ON t BEGIN
                     INSERT INTO audit VALUES ('second:' || new.x);
                   END;
                   INSERT INTO t VALUES ('z');
                   DROP TRIGGER second;
                   INSERT INTO t VALUES ('y');"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT msg FROM audit ORDER BY rowid"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"second:z".as_slice(), b"first:z", b"first:y"]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn alter_table_renames_update_from_sources_in_stored_triggers() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE t1(x); CREATE TABLE t2(y); CREATE TABLE t3(z);
                   CREATE TEMP TABLE tmp(x);
                   CREATE TRIGGER r1 INSERT ON t1 BEGIN UPDATE t1 SET d='xyz' FROM t2, t3; END;"),
            None,
        )
        .unwrap();
    let independent = runtime
        .prepare(Some(b"SELECT 1 UNION ALL SELECT 2"), -1)
        .unwrap()
        .statement
        .unwrap();
    let dependent = runtime
        .prepare(Some(b"SELECT z FROM t3"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(independent).unwrap(), StepOutcome::Row);
    runtime.exec(Some(b"ALTER TABLE t3 RENAME TO t5"), None).unwrap();
    assert_eq!(runtime.step(independent).unwrap(), StepOutcome::Row);
    runtime.finalize(independent).unwrap();
    assert_eq!(runtime.step(dependent).unwrap_err().code, ResultCode::ERROR);
    assert_eq!(runtime.finalize(dependent).unwrap_err().code, ResultCode::SCHEMA);
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT sql FROM sqlite_schema WHERE name='r1'"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    let expected = b"CREATE TRIGGER r1 INSERT ON t1 BEGIN UPDATE t1 SET d='xyz' FROM t2, \"t5\"; END";
    assert_eq!(rows, [expected.as_slice()]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn foreign_keys_enforce_and_cascade_through_the_live_catalog() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"PRAGMA foreign_keys = ON;
                   CREATE TABLE parent(id INTEGER PRIMARY KEY);
                   CREATE TABLE child(id INTEGER PRIMARY KEY, pid REFERENCES parent(id) ON DELETE CASCADE);
                   CREATE TABLE other(pid REFERENCES parent(id));
                   INSERT INTO parent VALUES (1), (2);
                   INSERT INTO child VALUES (10, 1), (11, 1), (20, 2);
                   INSERT INTO other VALUES (1);"),
            None,
        )
        .unwrap();
    for sql in [
        b"INSERT INTO child VALUES (30, 3)".as_slice(),
        b"DELETE FROM parent WHERE id=1",
    ] {
        let error = runtime.exec(Some(sql), None).unwrap_err();
        assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
        assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
    }
    runtime
        .exec(
            Some(b"DROP TABLE other;
                   DELETE FROM parent WHERE id=1"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT id FROM child ORDER BY id"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"20"]);
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn deferred_foreign_keys_survive_steps_and_restore_on_savepoint_rollback() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"PRAGMA foreign_keys = ON;
                   CREATE TABLE p(id INTEGER PRIMARY KEY);
                   CREATE TABLE c(pid UNIQUE REFERENCES p DEFERRABLE INITIALLY DEFERRED);
                   CREATE TABLE immediate(pid REFERENCES p);"),
            None,
        )
        .unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO c VALUES (7)"), None)
        .unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);

    let error = runtime
        .exec(Some(b"BEGIN; INSERT INTO c VALUES (7), (7)"), None)
        .unwrap_err();
    assert_eq!(error.message_bytes(), b"UNIQUE constraint failed: c.pid");
    runtime.exec(Some(b"COMMIT"), None).unwrap();

    runtime
        .exec(
            Some(b"BEGIN; INSERT INTO c VALUES (1);
                   SAVEPOINT s; INSERT INTO p VALUES (1); ROLLBACK TO s; RELEASE s;"),
            None,
        )
        .unwrap();
    let error = runtime.exec(Some(b"COMMIT"), None).unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert!(!runtime.connection().view().in_autocommit);
    runtime
        .exec(Some(b"INSERT INTO p VALUES (1); COMMIT"), None)
        .unwrap();
    assert!(runtime.connection().view().in_autocommit);

    runtime
        .exec(
            Some(b"PRAGMA defer_foreign_keys = ON; BEGIN; INSERT INTO immediate VALUES (8)"),
            None,
        )
        .unwrap();
    let error = runtime.exec(Some(b"COMMIT"), None).unwrap_err();
    assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
    runtime.exec(Some(b"ROLLBACK"), None).unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO immediate VALUES (8)"), None)
        .unwrap_err();
    assert_eq!(error.message_bytes(), b"FOREIGN KEY constraint failed");
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn rollback_to_after_ddl_reports_the_rollback_code_to_a_paused_reader() {
    for extended in [false, true] {
        let mut db = memory();
        db.db.set_extended_results(extended);
        db.exec(
            Some(b"CREATE TABLE t(x); INSERT INTO t VALUES (1), (2); SAVEPOINT outer"),
            None,
        )
        .unwrap();
        let reader = db
            .prepare_v2(Some(b"SELECT x FROM t"), -1)
            .unwrap()
            .statement
            .unwrap();
        assert_eq!(db.step(reader).unwrap(), StepOutcome::Row);
        db.exec(
            Some(b"SAVEPOINT inner; CREATE TABLE discarded(y); ROLLBACK TO inner"),
            None,
        )
        .unwrap();

        let error = db.step(reader).unwrap_err();
        assert_eq!(
            error.code,
            if extended {
                ResultCode(516)
            } else {
                ResultCode::ABORT
            }
        );
        assert_eq!(error.message_bytes(), b"abort due to ROLLBACK");
        assert_eq!(db.finalize(reader).unwrap_err(), error);
        db.exec(Some(b"RELEASE outer"), None).unwrap();
    }
}

#[test]
fn rollback_to_restores_rows_across_nested_savepoints() {
    let opened = ConnectionRuntime::open(Some(b""));
    assert_eq!(opened.code, ResultCode::OK);
    let mut db = opened.connection.unwrap();
    let mut counts = Vec::new();
    db.exec(
        Some(
            b"PRAGMA page_size=1024;
              PRAGMA temp_store=MEMORY;
              BEGIN;
              CREATE TABLE t(x INTEGER PRIMARY KEY, y TEXT);
              WITH RECURSIVE c(x) AS (VALUES(1) UNION SELECT x+1 FROM c WHERE x<250)
              INSERT INTO t SELECT x*10, printf('%04d%.800c',x,'*') FROM c;
              SAVEPOINT outer;
              SELECT count(*) FROM t;
              WITH RECURSIVE c(x) AS (VALUES(1) UNION SELECT x+1 FROM c WHERE x<250)
              INSERT INTO t SELECT x*10+1, printf('%04d%.800c',x,'*') FROM c;
              ROLLBACK TO outer;
              SELECT count(*) FROM t;
              SAVEPOINT inner;
              WITH RECURSIVE c(x) AS (VALUES(1) UNION SELECT x+1 FROM c WHERE x<10)
              INSERT INTO t SELECT x*10+2, printf('%04d%.800c',x,'*') FROM c;
              ROLLBACK TO inner;
              RELEASE outer;
              COMMIT;
              SELECT count(*) FROM t;",
        ),
        Some(&mut |_, _, row| {
            counts.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(counts, [b"250", b"250", b"250"]);
}

#[test]
fn temp_store_changes_reset_temp_objects_only_outside_a_transaction() {
    let mut db = memory();
    db.exec(
        Some(b"PRAGMA temp_store=MEMORY; CREATE TABLE persistent(x);
               INSERT INTO persistent VALUES (7); CREATE TEMP TABLE old_temp(x); BEGIN"),
        None,
    )
    .unwrap();
    let error = db.exec(Some(b"PRAGMA temp_store=FILE"), None).unwrap_err();
    assert_eq!(
        error,
        DbError::new(
            ResultCode::ERROR,
            "temporary storage cannot be changed from within a transaction"
        ),
    );
    db.exec(Some(b"SELECT * FROM old_temp; COMMIT"), None)
        .unwrap();
    let saved = db
        .prepare_v2(Some(b"SELECT * FROM old_temp"), -1)
        .unwrap()
        .statement
        .unwrap();
    db.exec(Some(b"PRAGMA temp_store=FILE"), None).unwrap();
    assert_eq!(
        db.step(saved).unwrap_err().message_bytes(),
        b"no such table: old_temp"
    );
    assert_eq!(db.finalize(saved).unwrap_err().code, ResultCode::ERROR);

    let mut values = Vec::new();
    db.exec(
        Some(b"PRAGMA temp_store; CREATE TEMP TABLE new_temp AS SELECT x FROM persistent;
               SELECT x FROM new_temp"),
        Some(&mut |_, _, row| {
            values.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(values, [b"1", b"7"]);
}

#[test]
fn schema_change_reprepares_the_registered_statement_with_its_binding() {
    let mut runtime = memory();
    runtime
        .exec(Some(b"CREATE TABLE t(x); INSERT INTO t VALUES (3);"), None)
        .unwrap();
    let id = runtime
        .prepare_v2(Some(b"SELECT x + ?1 FROM t"), -1)
        .unwrap()
        .statement
        .unwrap();
    runtime
        .with_statement(id, |stmt, host| stmt.bind_int(host, 1, 10))
        .unwrap();
    runtime
        .exec(Some(b"CREATE TABLE unrelated(y)"), None)
        .unwrap();
    assert_eq!(runtime.step(id).unwrap(), StepOutcome::Row);
    assert_eq!(runtime.statement(id).unwrap().code.reprepare_count(), 1);
    assert_eq!(
        runtime
            .with_statement(id, |stmt, host| stmt.column_int(host, 0))
            .unwrap(),
        13
    );
    assert_eq!(runtime.step(id).unwrap(), StepOutcome::Done);
    runtime.finalize(id).unwrap();
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn adapter_open_can_run_sql_before_completion_and_retains_auto_extension_errors() {
    let mut opening = ConnectionRuntime::begin_open_v2(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits(),
        None,
        None,
    );
    opening
        .connection_mut()
        .unwrap()
        .exec(
            Some(b"CREATE TABLE initialized(x); INSERT INTO initialized VALUES (19)"),
            None,
        )
        .unwrap();
    let opened = opening.complete(Ok(()));
    assert_eq!(opened.code, ResultCode::OK);
    let mut runtime = opened.connection.unwrap();
    runtime
        .exec(
            Some(b"SELECT x FROM initialized"),
            Some(&mut |_, _, row| {
                assert_eq!(row.unwrap()[0].as_deref(), Some(b"19".as_slice()));
                false
            }),
        )
        .unwrap();

    let filename: Vec<_> = ":memory:"
        .encode_utf16()
        .flat_map(u16::to_ne_bytes)
        .collect();
    let mut opening = ConnectionRuntime::begin_open16(Some(&filename), None);
    assert!(opening.connection_mut().is_some());
    let failed = opening.complete(Err(DbError::new(
        ResultCode::ERROR,
        "adapter rejected open",
    )));
    assert_eq!(failed.code, ResultCode::ERROR);
    let mut sick = failed.connection.unwrap();
    assert_eq!(sick.connection().view().open_state, OpenState::Sick);
    assert_eq!(
        sqlite3_errmsg(Some(sick.connection())),
        b"automatic extension loading failed: adapter rejected open"
    );
    assert_eq!(sick.close(), ResultCode::OK);
}

#[test]
fn adapter_open_skips_initialization_after_runtime_setup_fails() {
    let mut lifecycle = Lifecycle::default();
    let (opened, defaults) = begin_open_database(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits(),
        None,
        &mut lifecycle,
        sqlite3_builtin_extensions,
    );
    assert!(defaults.is_some());
    let mut outcome = ConnectionRuntime::from_open(opened, lifecycle);
    let runtime = outcome.connection.as_mut().unwrap();
    // Simulate a runtime module registration failure after the base open succeeded.
    auto_extension_error(&mut runtime.db, &DbError::new(ResultCode::FULL, "module registration failed"));
    outcome.code = finish_open(&mut runtime.db, &mut runtime.lifecycle);

    let mut opening = RuntimeOpening::new(outcome, defaults);
    assert!(opening.connection_mut().is_none());
    let failed = opening.complete(Ok(()));
    assert_eq!(failed.code, ResultCode::FULL);
    let mut sick = failed.connection.unwrap();
    assert_eq!(sick.connection().view().open_state, OpenState::Sick);
    assert_eq!(
        sqlite3_errmsg(Some(sick.connection())),
        b"automatic extension loading failed: module registration failed",
    );
    assert_eq!(sick.close(), ResultCode::OK);
}

#[test]
fn adapter_tokenizer_uses_the_registered_fts3_module() {
    struct TokenizerAdapter;
    impl TokenizerSqlHost for TokenizerAdapter {
        fn tokenizer_enabled(&self) -> bool {
            true
        }
        fn pointer_blob_size(&self) -> usize {
            3
        }
        fn decode_pointer_blob(&self, _: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
            Err(DbError::new(
                ResultCode::ERROR,
                "unknown test tokenizer token",
            ))
        }
        fn encode_pointer_blob(&self, module: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
            assert!(module.is_some());
            Ok(b"fts".to_vec())
        }
    }

    let opening = ConnectionRuntime::begin_open_v2(
        Some(b":memory:"),
        OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits(),
        None,
        Some(Arc::new(TokenizerAdapter)),
    );
    let mut runtime = opening.complete(Ok(())).connection.unwrap();
    let registry = runtime.fts3_tokenizers().unwrap();
    registry
        .replace(b"adapter", Some(registry.query(b"simple").unwrap()))
        .unwrap();
    let id = runtime
        .prepare_v2(Some(b"SELECT fts3_tokenizer('adapter')"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(id).unwrap(), StepOutcome::Row);
    runtime
        .with_statement(id, |statement, host| {
            assert_eq!(statement.column_blob(host, 0)?, Some(b"fts".as_slice()));
            Ok(())
        })
        .unwrap();
    runtime.finalize(id).unwrap();
}

#[test]
fn fts5_registration_installs_the_sql_overload_with_a_stable_auxiliary_identity() {
    struct Auxiliary;
    impl<'cursor> fts5::Fts5Auxiliary<Fts5Context<'cursor>> for Auxiliary {
        fn call(
            &self,
            _: &mut Fts5Context<'cursor>,
            context: &mut dyn FunctionContext,
            _: &[FunctionValue<'_>],
        ) {
            context.set_result(Value::Integer(7));
        }
    }

    let mut runtime = memory();
    let install = |runtime: &mut ConnectionRuntime| {
        runtime
            .with_fts5_registration(|api| {
                api.create_function(
                    b"adapter_aux",
                    Fts5Registration {
                        implementation: Box::new(Auxiliary),
                        user_data: None,
                    },
                )
            })
            .unwrap()
            .unwrap()
    };
    assert!(runtime.fts5_auxiliary(b"adapter_aux").unwrap().is_none());
    install(&mut runtime);
    let first = runtime.fts5_auxiliary(b"adapter_aux").unwrap().unwrap();
    install(&mut runtime);
    assert_ne!(
        runtime.fts5_auxiliary(b"adapter_aux").unwrap().unwrap(),
        first
    );
    runtime.exec(Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
        INSERT INTO docs VALUES ('hello world')"), None).unwrap();
    let stmt = SqlHost::prepare(
        &mut runtime,
        b"SELECT adapter_aux(docs), bm25(docs), highlight(docs, 0, '[', ']')
          FROM docs WHERE docs MATCH 'hello'",
        PrepareFlags::default(),
    ).unwrap().unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(7));
    assert!(matches!(SqlHost::column(&runtime, stmt, 1).unwrap(), Value::Real(score) if *score < 0.0));
    assert_eq!(SqlHost::column_text(&mut runtime, stmt, 2).unwrap(), Some(b"[hello] world".as_slice()));
    runtime.finalize(stmt).unwrap();
    let error = runtime
        .exec(Some(b"SELECT adapter_aux()"), None)
        .unwrap_err();
    assert_eq!(
        error.message_bytes(),
        b"unable to use function adapter_aux in the requested context"
    );
}

#[test]
fn rtree_query_registration_returns_a_typed_match_argument() {
    let mut runtime = memory();
    let destroyed = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let marker = Arc::clone(&destroyed);
    runtime
        .register_rtree_query(
            b"adapter_query",
            Arc::new(|_, _, _| panic!("the SQL function only builds MATCH arguments")),
            Some(core::sqliteint::FuncDestructor::new(move || {
                marker.store(true, std::sync::atomic::Ordering::Relaxed);
            })),
        )
        .unwrap();
    let statement = runtime
        .prepare_v2(Some(b"SELECT adapter_query(2.5, 'x')"), -1)
        .unwrap()
        .statement
        .unwrap();
    assert_eq!(runtime.step(statement).unwrap(), StepOutcome::Row);
    runtime
        .with_statement(statement, |stmt, host| {
            assert_eq!(
                stmt.column_value(host, 0)?
                    .with_pointer::<rtree::RtreeMatchArg, _>(rtree::RTREE_MATCH_ARG_TAG, |_| true),
                Some(true),
            );
            Ok(())
        })
        .unwrap();
    runtime.finalize(statement).unwrap();
    assert!(!destroyed.load(std::sync::atomic::Ordering::Relaxed));
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(destroyed.load(std::sync::atomic::Ordering::Relaxed));
}

#[test]
fn live_rtreecheck_uses_the_connection_and_preserves_overrides() {
    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE boxes USING rtree_i32(id, lo, hi);
        INSERT INTO boxes VALUES(1,2,4)"), None).unwrap();
    let stmt = SqlHost::prepare(&mut runtime, b"SELECT rtreecheck('boxes')", PrepareFlags::default()).unwrap().unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column_text(&mut runtime, stmt, 0).unwrap(), Some(b"ok".as_slice()));
    runtime.finalize(stmt).unwrap();
    let error = runtime.exec(Some(b"SELECT rtreecheck('missing')"), None).unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(error.message_bytes(), b"SQL logic error");
    super::super::sqlite3_create_func(
        runtime.connection_mut(), b"rtreecheck", -1, 1,
        core::sqliteint::FunctionImplementation::Scalar(Arc::new(|ctx, _| ctx.set_result(Value::Integer(91)))),
        None,
    ).unwrap();
    let stmt = SqlHost::prepare(&mut runtime, b"SELECT rtreecheck('missing')", PrepareFlags::default()).unwrap().unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(91));
    runtime.finalize(stmt).unwrap();
}

#[test]
fn rtree_query_callback_filters_native_sql_and_preserves_its_error() {
    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE boxes USING rtree_i32(id, lo, hi)"), None).unwrap();
    runtime.exec(Some(b"INSERT INTO boxes VALUES(1, 0, 3), (2, 5, 7)"), None).unwrap();
    runtime.register_rtree_query(
        b"after_coord",
        Arc::new(|input, _, output| {
            let threshold = input.geometry.parameters[0];
            if threshold < 0.0 {
                return Err(DbError::new(ResultCode::ABORT, "adapter rejected threshold"));
            }
            assert_eq!(input.geometry.sql_parameters[0].value, Value::Integer(threshold as i64));
            output.within = if input.geometry.coords[1] >= threshold {
                rtree::Within::Partly
            } else {
                rtree::Within::Not
            };
            Ok(())
        }),
        None,
    ).unwrap();
    let query = b"SELECT id FROM boxes WHERE id MATCH after_coord(?1)";
    let id = SqlHost::prepare(&mut runtime, query, PrepareFlags::default()).unwrap().unwrap();
    SqlHost::bind(&mut runtime, id, 1, &Value::Integer(-1)).unwrap();
    let error = SqlHost::step(&mut runtime, id).unwrap_err();
    assert_eq!(error.code, ResultCode::ABORT);
    assert_eq!(error.message_bytes(), b"adapter rejected threshold");
    assert_eq!(SqlHost::reset(&mut runtime, id).unwrap_err().code, ResultCode::ABORT);
    SqlHost::bind(&mut runtime, id, 1, &Value::Integer(4)).unwrap();
    assert_eq!(SqlHost::step(&mut runtime, id).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, id, 0).unwrap(), &Value::Integer(2));
    assert_eq!(runtime.close(), ResultCode::BUSY);
    assert_eq!(runtime.close_v2(), ResultCode::OK);
    assert_eq!(SqlHost::step(&mut runtime, id).unwrap(), StepOutcome::Done);
    runtime.finalize(id).unwrap();
    assert!(runtime.is_closed());
}

#[test]
fn fts3_and_fts4_run_match_across_savepoint_and_schema_reload() {
    use crate::prepare::PrepareHost;

    for module in ["fts3", "fts4"] {
        let mut runtime = memory();
        let sql = format!("CREATE VIRTUAL TABLE docs USING {module}(title, body)");
        runtime.exec(Some(sql.as_bytes()), None).unwrap();
        runtime
            .exec(
                Some(b"BEGIN;
                       INSERT INTO docs VALUES ('first', 'inverted index');
                       SAVEPOINT edit;
                       INSERT INTO docs VALUES ('removed', 'inverted index');
                       ROLLBACK TO edit;
                       RELEASE edit;
                       INSERT INTO docs VALUES ('last', 'index lookup');
                       COMMIT;"),
                None,
            )
            .unwrap();
        runtime.reset_schema(None).unwrap();
        let mut titles = Vec::new();
        runtime
            .exec(
                Some(b"SELECT title FROM docs WHERE docs MATCH 'index' ORDER BY docid DESC"),
                Some(&mut |_, _, values| {
                    titles.push(values.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
        assert_eq!(titles, [b"last".to_vec(), b"first".to_vec()]);
        let mut hit = None;
        runtime
            .exec(
                Some(b"SELECT offsets(docs), SnIpPeT(docs, '[', ']', '...', 1), length(matchinfo(docs, 'p')) \
                       FROM docs WHERE docs MATCH 'index' AND docid=2"),
                Some(&mut |_, _, values| {
                    hit = values.map(<[_]>::to_vec);
                    false
                }),
            )
            .unwrap();
        assert_eq!(
            hit.unwrap(),
            [Some(b"1 0 0 5".to_vec()), Some(b"[index] lookup".to_vec()), Some(b"4".to_vec())]
        );
        runtime.exec(Some(b"DROP TABLE docs"), None).unwrap();
        let error = SqlHost::prepare(&mut runtime, b"SELECT * FROM docs_segdir", PrepareFlags::default())
            .unwrap_err();
        assert_eq!(error.message_bytes(), b"no such table: docs_segdir");
        assert_eq!(runtime.close(), ResultCode::OK);
    }
}

#[test]
fn fts3_and_fts4_rename_after_writing_in_a_transaction() {
    // Cover the transaction sequence and shadow-table checks in fts3ao.test.
    for (module, shadows) in [
        ("fts3", "content segdir segments"),
        ("fts4", "content docsize segdir segments stat"),
    ] {
        let mut runtime = memory();
        let sql = format!("CREATE VIRTUAL TABLE docs USING {module}(body)");
        runtime.exec(Some(sql.as_bytes()), None).unwrap();
        for sql in [
            "BEGIN",
            "INSERT INTO docs VALUES ('retained term')",
            "ALTER TABLE docs RENAME TO docs2",
            "INSERT INTO docs2 VALUES ('later term')",
            "COMMIT",
        ] {
            runtime
                .exec(Some(sql.as_bytes()), None)
                .unwrap_or_else(|error| panic!("{module}: {sql}: {error}"));
        }

        let query = b"SELECT name FROM sqlite_schema WHERE type='table' ORDER BY name;
                      SELECT body FROM docs2 WHERE docs2 MATCH 'term' ORDER BY rowid;";
        let mut rows = Vec::new();
        runtime
            .exec(
                Some(query),
                Some(&mut |_, _, values| {
                    rows.push(values.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
        let mut expected = vec![b"docs2".to_vec()];
        expected.extend(
            shadows
                .split_whitespace()
                .map(|suffix| format!("docs2_{suffix}").into_bytes()),
        );
        expected.extend([b"retained term".to_vec(), b"later term".to_vec()]);
        assert_eq!(rows, expected, "{module}");
    }
}

#[test]
fn rolled_back_fts3_drop_restores_only_committed_rows_and_terms() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts3;
                   INSERT INTO docs VALUES ('original');"),
            None,
        )
        .unwrap();
    for (before_drop, after_drop) in [
        ("retained", ["ROLLBACK TO dropping", "COMMIT"]),
        ("discarded", ["RELEASE dropping", "ROLLBACK"]),
    ] {
        let insert = format!("INSERT INTO docs VALUES ('{before_drop}')");
        for sql in [
            "BEGIN",
            &insert,
            "SAVEPOINT dropping",
            "INSERT INTO docs VALUES ('discarded inside savepoint')",
            "DROP TABLE docs",
            after_drop[0],
            after_drop[1],
        ] {
            runtime
                .exec(Some(sql.as_bytes()), None)
                .unwrap_or_else(|error| panic!("{sql}: {error}"));
        }
        for (sql, expected) in [
            (
                b"SELECT * FROM docs".as_slice(),
                &[b"original".to_vec(), b"retained".to_vec()][..],
            ),
            (b"SELECT * FROM docs WHERE docs MATCH 'retained'", &[b"retained".to_vec()][..]),
            (b"SELECT * FROM docs WHERE docs MATCH 'discarded'", &[][..]),
        ] {
            let mut rows = Vec::new();
            runtime
                .exec(Some(sql), Some(&mut |_, _, values| {
                    rows.push(values.unwrap()[0].clone().unwrap());
                    false
                }))
                .unwrap();
            assert_eq!(rows, expected, "{}", String::from_utf8_lossy(sql));
        }
    }
}

#[test]
fn fts3_optimize_merges_segments_with_a_live_match_cursor() {
    let mut db = memory();
    db.exec(
        Some(
            b"CREATE VIRTUAL TABLE ft USING fts3(x);\
              INSERT INTO ft VALUES ('one a'), ('one b'), ('one c');\
              BEGIN; INSERT INTO ft VALUES ('one d'), ('one e'), ('one f');",
        ),
        None,
    )
    .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT docid, optimize(ft) FROM ft WHERE ft MATCH 'one'"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap().to_vec());
            false
        }),
    )
    .unwrap();
    assert_eq!(
        rows,
        (1..=6)
            .map(|docid| {
                vec![
                    Some(docid.to_string().into_bytes()),
                    Some(if docid == 1 {
                        b"Index optimized".to_vec()
                    } else {
                        b"Index already optimal".to_vec()
                    }),
                ]
            })
            .collect::<Vec<_>>(),
    );
    db.exec(Some(b"ROLLBACK"), None).unwrap();
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn fts4_shadow_errors_use_result_code_messages_but_match_errors_keep_detail() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE content(body);
                   CREATE VIRTUAL TABLE external_docs USING fts4(body, content=content);
                   CREATE VIRTUAL TABLE docs USING fts4(body);
                   INSERT INTO docs VALUES ('hello');
                   DROP TABLE content;"),
            None,
        )
        .unwrap();
    let missing = runtime
        .exec(Some(b"SELECT * FROM external_docs"), None)
        .unwrap_err();
    assert_eq!(missing, DbError::new(ResultCode::ERROR, "SQL logic error"));
    let malformed = runtime
        .exec(Some(b"SELECT * FROM docs WHERE docs MATCH '\"unterminated'"), None)
        .unwrap_err();
    assert!(malformed.message_bytes().starts_with(b"malformed MATCH expression"));
    runtime
        .exec(Some(b"UPDATE docs_segdir SET root = x'000568656c6c6f7f'"), None)
        .unwrap();
    let corrupt = runtime
        .exec(Some(b"SELECT * FROM docs WHERE docs MATCH 'hello'"), None)
        .unwrap_err();
    assert_eq!(corrupt.code.primary(), ResultCode::CORRUPT);
    assert_eq!(corrupt.message_bytes(), b"database disk image is malformed");
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn fts4_update_reports_a_code_only_error_for_unsafe_compression() {
    use crate::main::part_01::{sqlite3_create_function, FunctionCallbacks};
    use core::sqliteint::SQLITE_FUNC_DIRECT;

    let mut runtime = memory();
    assert_eq!(
        sqlite3_create_function(
            &mut runtime.db,
            b"compress_value",
            1,
            Encoding::Utf8 as u32 | SQLITE_FUNC_DIRECT,
            FunctionCallbacks::Scalar(Arc::new(|_, _| {
                panic!("direct-only compression function was called from FTS4 DDL");
            })),
        ),
        ResultCode::OK
    );
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts4(x, compress=compress_value, uncompress=compress_value)"),
            None,
        )
        .unwrap();
    let error = runtime
        .exec(Some(b"INSERT INTO docs VALUES ('hello')"), None)
        .unwrap_err();
    assert_eq!(error, DbError::new(ResultCode::ERROR, "SQL logic error"));
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn fts5_update_from_preserves_unassigned_columns_and_their_tokens() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(title, summary, body);
                   INSERT INTO docs VALUES ('first', NULL, 'apple'), ('second', 'apple', 'banana');
                   UPDATE docs SET summary = src.body FROM docs AS src WHERE docs.rowid = src.rowid + 1;
                   CREATE TABLE updates(id, body);
                   INSERT INTO updates VALUES (1, 'apricot'), (2, 'blueberry');
                   UPDATE docs SET body = updates.body FROM updates WHERE docs.rowid = updates.id;"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT title, summary, body FROM docs WHERE docs MATCH 'first OR apple' ORDER BY rowid"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap().to_vec());
                false
            }),
        )
        .unwrap();
    assert_eq!(
        rows,
        [
            [Some(b"first".to_vec()), None, Some(b"apricot".to_vec())],
            [
                Some(b"second".to_vec()),
                Some(b"apple".to_vec()),
                Some(b"blueberry".to_vec())
            ],
        ]
    );
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn legacy_fts_modules_read_index_statistics_and_tokenize_input() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts4(body, order=DESC);
                   INSERT INTO docs VALUES ('alpha beta'), ('alpha alpha');
                   CREATE VIRTUAL TABLE vocab USING fts4aux(docs);
                   CREATE VIRTUAL TABLE tokens USING fts3tokenize(porter);"),
            None,
        )
        .unwrap();
    for (sql, expected) in [
        (
            b"SELECT term || ':' || documents || ':' || occurrences \
              FROM vocab WHERE term='alpha' AND col='*'".as_slice(),
            [b"alpha:2:3".as_slice()].as_slice(),
        ),
        (
            b"SELECT token || ':' || start || ':' || end FROM tokens \
              WHERE input='Running HOME' ORDER BY position",
            [b"run:0:7".as_slice(), b"home:8:12"].as_slice(),
        ),
    ] {
        let mut rows = Vec::new();
        runtime
            .exec(
                Some(sql),
                Some(&mut |_, _, values| {
                    rows.push(values.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
        assert_eq!(rows, expected);
    }
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn virtual_table_update_uses_columns_declared_on_reconnect() {
    use std::fs::{self, OpenOptions};
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;

    struct TestFile(PathBuf);
    impl Drop for TestFile {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }

    let path = std::env::temp_dir().join(format!("engine-fts-update-{}.db", std::process::id()));
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    let file = TestFile(fs::canonicalize(path).unwrap());
    let path = file.0.as_os_str().as_bytes();
    let mut db = ConnectionRuntime::open(Some(path)).connection.unwrap();
    db.exec(
        Some(b"CREATE VIRTUAL TABLE docs USING fts3(body TEXT); INSERT INTO docs VALUES ('old');"),
        None,
    )
    .unwrap();
    assert_eq!(db.close(), ResultCode::OK);

    let mut db = ConnectionRuntime::open(Some(path)).connection.unwrap();
    db.exec(Some(b"UPDATE docs SET body='new' WHERE rowid=1;"), None)
        .unwrap();
    let mut rows = Vec::new();
    db.exec(
        Some(b"SELECT body FROM docs WHERE docs MATCH 'new' \
              UNION ALL SELECT 'stale term' FROM docs WHERE docs MATCH 'old'"),
        Some(&mut |_, _, row| {
            rows.push(row.unwrap()[0].clone().unwrap());
            false
        }),
    )
    .unwrap();
    assert_eq!(rows, [b"new"]);
    assert_eq!(db.close(), ResultCode::OK);
}

#[test]
fn fts5_indexes_and_reconnects_native_sql_documents() {
    use crate::prepare::PrepareHost;

    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE docs USING fts5(title, body)"), None).unwrap();
    runtime.exec(Some(b"INSERT INTO docs VALUES ('rust', 'safe systems programming language'), \
                         ('sqlite', 'embedded sql database engine')"), None).unwrap();
    runtime.reset_schema(None).unwrap();
    let query = b"SELECT title FROM docs WHERE docs MATCH 'embedded AND engine'";
    let seen = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let captured = Arc::clone(&seen);
    super::super::sqlite3_trace_v2(
        &mut runtime.db,
        1, // SQLITE_TRACE_STMT
        Some(Arc::new(move |event| {
            if matches!(event, TraceEvent::Statement { text, .. } if text == query) {
                captured.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        })),
    );
    let mut titles = Vec::new();
    runtime
        .exec(Some(query), Some(&mut |_, _, values| {
            titles.push(values.unwrap()[0].clone().unwrap());
            false
        }))
        .unwrap();
    assert_eq!(titles, [b"sqlite".to_vec()]);
    assert!(seen.load(std::sync::atomic::Ordering::Relaxed));
    runtime.exec(Some(b"DROP TABLE docs"), None).unwrap();
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(runtime.is_closed());
}

#[test]
fn fts5vocab_reads_pending_index_writes_and_releases_the_source_cursor() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
                   CREATE VIRTUAL TABLE vocab USING fts5vocab(docs, 'row');
                   BEGIN;
                   INSERT INTO docs VALUES ('apple apple banana'), ('apple cherry');"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT term, doc, cnt FROM vocab WHERE term < 'cherry' ORDER BY term"),
            Some(&mut |_, _, row| {
                let [term, doc, count] = row.unwrap() else {
                    panic!("expected term, document count and occurrence count")
                };
                rows.push([term, doc, count].map(|value| value.clone().unwrap()));
                false
            }),
        )
        .unwrap();
    assert_eq!(
        rows,
        [
            [b"apple".as_slice(), b"2", b"3"],
            [b"banana".as_slice(), b"1", b"1"],
        ],
    );
    runtime
        .exec(Some(b"COMMIT; DROP TABLE docs;"), None)
        .unwrap();
    let error = runtime
        .exec(Some(b"SELECT * FROM vocab"), None)
        .unwrap_err();
    assert_eq!(error.code, ResultCode::ERROR);
    assert_eq!(error.message_bytes(), b"no such fts5 table: main.docs");
    runtime.exec(Some(b"DROP TABLE vocab"), None).unwrap();
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(runtime.is_closed());
}

#[test]
fn renaming_a_populated_fts5_table_does_not_leave_shadow_statements_open() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(
                b"CREATE VIRTUAL TABLE docs USING fts5(body);
                  INSERT INTO docs VALUES ('hello');
                  ALTER TABLE docs RENAME TO renamed;
                  INSERT INTO renamed VALUES ('world');",
            ),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT body FROM renamed ORDER BY rowid"),
            Some(&mut |_, _, values| {
                rows.push(values.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"hello".to_vec(), b"world".to_vec()]);
    assert_eq!(runtime.close(), ResultCode::OK);
    assert!(runtime.is_closed());
}

#[test]
fn fts5_shadow_ddl_inside_a_write_transaction_can_be_rolled_back() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
                   INSERT INTO docs VALUES ('original');
                   BEGIN;
                   INSERT INTO docs VALUES ('pending');
                   ALTER TABLE docs RENAME TO renamed;"),
            None,
        )
        .unwrap();
    let mut rows = Vec::new();
    runtime
        .exec(
            Some(b"SELECT body FROM renamed WHERE renamed MATCH 'pending'"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"pending"]);

    runtime
        .exec(Some(b"DROP TABLE renamed; ROLLBACK;"), None)
        .unwrap();
    rows.clear();
    runtime
        .exec(
            Some(b"SELECT body FROM docs WHERE docs MATCH 'original OR pending'"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rows, [b"original"]);
}

#[test]
fn fts5_shadow_trigger_closes_its_journal_inside_update() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
                   CREATE TABLE writes(body);
                   CREATE TRIGGER docs_guard BEFORE INSERT ON docs_content BEGIN
                     INSERT INTO writes VALUES(new.c0);
                     SELECT CASE WHEN new.c0='reject' THEN raise(ABORT,'shadow trigger rejected') END;
                   END;
                   BEGIN;
                   INSERT INTO docs VALUES('alpha');
                   INSERT OR IGNORE INTO docs VALUES('reject');
                   INSERT INTO docs VALUES('beta');
                   COMMIT;"),
            None,
        )
        .unwrap();
    for sql in [
        b"SELECT body FROM docs WHERE docs MATCH 'alpha OR beta OR reject' ORDER BY rowid".as_slice(),
        b"SELECT body FROM writes ORDER BY rowid",
    ] {
        let mut rows = Vec::new();
        runtime
            .exec(
                Some(sql),
                Some(&mut |_, _, row| {
                    rows.push(row.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
        assert_eq!(rows, [b"alpha".as_slice(), b"beta"]);
    }
}

#[test]
fn fts5_duplicate_rowid_has_no_shadow_table_diagnostic() {
    let mut runtime = memory();
    let error = runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
                   INSERT INTO docs(rowid, body) VALUES (1, 'original');
                   INSERT INTO docs(rowid, body) VALUES (1, 'duplicate');"),
            None,
        )
        .unwrap_err();
    assert_eq!(error.code.primary(), ResultCode::CONSTRAINT);
    assert_eq!(error.message_bytes(), b"constraint failed");
}

#[test]
fn fts5_rolls_back_indexed_terms_and_orders_ranked_matches() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE VIRTUAL TABLE docs USING fts5(body);
                   INSERT INTO docs VALUES ('target target'), ('target other');
                   BEGIN;
                   SAVEPOINT edit;
                   UPDATE docs SET body='different' WHERE rowid=1;
                   ROLLBACK TO edit;
                   RELEASE edit;
                   COMMIT;"),
            None,
        )
        .unwrap();
    let mut rowids = Vec::new();
    runtime
        .exec(
            Some(b"SELECT rowid FROM docs WHERE docs MATCH 'target' ORDER BY rank"),
            Some(&mut |_, _, values| {
                rowids.push(values.unwrap()[0].clone().unwrap());
                false
            }),
        )
        .unwrap();
    assert_eq!(rowids, [b"1".to_vec(), b"2".to_vec()]);
    let nested_function = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let observed = Arc::clone(&nested_function);
    runtime.set_authorizer(Some(Arc::new(move |request: AuthorizerRequest<'_>| {
        if request.detail2 == Some(b"length") {
            observed.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        Ok(AuthorizerDecision::Allow)
    }))).unwrap();
    rowids.clear();
    runtime.exec(
        Some(b"SELECT rowid FROM docs WHERE docs MATCH 'target' AND rank MATCH 'length()' ORDER BY rank"),
        Some(&mut |_, _, values| {
            rowids.push(values.unwrap()[0].clone().unwrap());
            false
        }),
    ).unwrap();
    assert_eq!(rowids.len(), 2);
    assert!(nested_function.load(std::sync::atomic::Ordering::Relaxed));
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn rtree_reconnects_from_the_catalog_and_drops_its_shadows() {
    use crate::prepare::PrepareHost;
    let mut runtime = memory();
    runtime.exec(Some(b"CREATE VIRTUAL TABLE boxes USING rtree(id,lo,hi); \
                         INSERT INTO boxes VALUES(7,3.5,4)"), None).unwrap();
    runtime.reset_schema(None).unwrap();
    let stmt = SqlHost::prepare(&mut runtime, b"SELECT rowid, lo FROM boxes WHERE id=7", PrepareFlags::default()).unwrap().unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(7));
    assert_eq!(SqlHost::column(&runtime, stmt, 1).unwrap(), &Value::Real(3.5));
    runtime.finalize(stmt).unwrap();
    runtime.exec(Some(b"DROP TABLE boxes"), None).unwrap();
    for sql in [b"SELECT * FROM boxes_node".as_slice(), b"SELECT * FROM boxes_parent", b"SELECT * FROM boxes_rowid"] {
        let error = SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).unwrap_err();
        assert!(error.message_bytes().starts_with(b"no such table:"));
    }
    assert_eq!(runtime.close(), ResultCode::OK);
}

#[test]
fn adapter_module_resolves_a_hidden_argument_and_runs_reentrant_sql() {
    use crate::virtual_tables::{
        RuntimeVtabCursor, RuntimeVtabFilterHost, RuntimeVtabModule, RuntimeVtabTable,
    };
    use crate::vtab::{Constructor, VtabCall, VtabMethods, VtabRegistration};
    use compiler::whereint::VtabPlanAttempt;
    use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
    use core::sqliteint::VirtualTableId;
    use std::num::NonZeroU32;

    struct Adapter(Arc<Mutex<Vec<&'static str>>>);
    struct Cursor {
        events: Arc<Mutex<Vec<&'static str>>>,
        row: Option<i64>,
    }

    fn double_input(host: &mut ConnectionRuntime, input: &Mem<'static>) -> DbResult<i64> {
        let value = input.as_integer().expect("expected scalar integer");
        let stmt = SqlHost::prepare(host, b"SELECT ?1 * 2", PrepareFlags::default())?.unwrap();
        SqlHost::bind(host, stmt, 1, &Value::Integer(value))?;
        assert_eq!(SqlHost::step(host, stmt)?, StepOutcome::Row);
        let Value::Integer(row) = *SqlHost::column(host, stmt, 0)? else {
            panic!("expected integer")
        };
        SqlHost::finalize(host, stmt)?;
        Ok(row)
    }

    impl RuntimeVtabModule for Adapter {
        fn construct(
            &self,
            host: &mut ConnectionRuntime,
            _: VirtualTableId,
            create: bool,
            args: &[&[u8]],
        ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
            assert!(!create);
            assert_eq!(args, [b"adapter".as_slice(), b"main", b"adapter"]);
            let limit = crate::prepare::LIMIT_SQL_LENGTH as i32;
            let previous = super::super::sqlite3_limit(host.connection_mut(), limit, 25);
            assert_eq!(host.declare_virtual_table(b"CREATE TABLE x(column_name_over_limit)").unwrap_err().code, ResultCode::ERROR);
            super::super::sqlite3_limit(host.connection_mut(), limit, previous);
            let flags = host.db.flags;
            host.db.flags.remove(ConnectionFlags::COMMENTS);
            assert_eq!(host.declare_virtual_table(b"CREATE TABLE x(/*comment*/ value)").unwrap_err().code, ResultCode::ERROR);
            host.db.flags = flags;
            host.declare_virtual_table(b"CREATE TABLE x(result, input HIDDEN, items HIDDEN)")?;
            host.configure_virtual_table(crate::vtab::VtabConfig::UsesAllSchemas)?;
            self.0.lock().unwrap().push("connect");
            Ok(Arc::new(Adapter(Arc::clone(&self.0))))
        }
    }

    impl RuntimeVtabTable for Adapter {
        fn best_index(
            &self,
            _: &mut ConnectionRuntime,
            request: &VtabPlanRequest<'_>,
        ) -> DbResult<VtabPlan> {
            let mut usage = vec![VtabConstraintUse::default(); request.constraints.len()];
            let input = request.constraints.iter().position(|term| {
                term.column == 1 && term.usable && term.op == 2
            }).ok_or_else(|| DbError::new(ResultCode::CONSTRAINT, "missing input"))?;
            usage[input].argument = NonZeroU32::new(1);
            usage[input].omit = true;
            Ok(VtabPlan {
                usage,
                index_number: 1,
                index_string: None,
                order_consumed: false,
                estimated_cost: 1.0,
                estimated_rows: 1,
                unique: true,
                explain_index_hex: false,
            })
        }

        fn best_index_scoped(
            &self,
            host: &mut ConnectionRuntime,
            attempt: &VtabPlanAttempt<'_>,
        ) -> DbResult<VtabPlan> {
            assert_ne!(host.vtabs.schema_lock, 0);
            host.request_schema_reset(Some(DbId::TEMP), None)?;
            let temp = compiler::CompileHost::schema(host, DbId::TEMP)?.schema;
            assert!(temp.tables.find(b"held_schema").is_some());
            assert!(temp.flags.contains(core::sqliteint::SchemaFlags::RESET_WANTED));
            let request = attempt.request();
            let mut plan = self.best_index(host, request)?;
            let items = request.constraints.iter().enumerate().position(|(i, term)| {
                term.column == 2 && term.usable && attempt.in_constraint(i, Some(true))
            });
            if let Some(items) = items {
                for usage in plan.usage.iter_mut().filter(|usage| usage.argument.is_some()) {
                    usage.argument = NonZeroU32::new(2);
                }
                plan.usage[items] = VtabConstraintUse {
                    argument: NonZeroU32::new(1),
                    omit: true,
                    all_in: true,
                };
                plan.index_number = 2;
                plan.index_string = Some(Box::from(b"items first".as_slice()));
            }
            Ok(plan)
        }

        fn open(&self, _: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
            self.0.lock().unwrap().push("open");
            Ok(Box::new(Cursor { events: Arc::clone(&self.0), row: None }))
        }

        fn lifecycle(&self, _: &mut ConnectionRuntime, event: VtabCall) -> DbResult<()> {
            assert_eq!(event, VtabCall::Disconnect);
            self.0.lock().unwrap().push("disconnect");
            Ok(())
        }
    }

    impl RuntimeVtabCursor for Cursor {
        fn filter(
            &mut self,
            host: &mut ConnectionRuntime,
            index: i32,
            _: Option<&[u8]>,
            args: &mut [Mem<'static>],
        ) -> DbResult<()> {
            assert_eq!(index, 1);
            let [input] = args else { panic!("expected one argument") };
            self.row = Some(double_input(host, input)?);
            Ok(())
        }

        fn filter_with_in(
            &mut self,
            host: &mut dyn RuntimeVtabFilterHost,
            index: i32,
            plan: Option<&[u8]>,
            args: &mut [Mem<'static>],
        ) -> DbResult<()> {
            assert_eq!((index, plan), (2, Some(b"items first".as_slice())));
            let [items, input] = args else {
                panic!("expected IN list followed by scalar")
            };
            let mut value = Mem::default();
            let mut present = host.in_value(items, true, &mut value)?;
            let mut row = double_input(host.runtime(), input)?;
            while present {
                // Include NULL in the result to distinguish it from list exhaustion.
                row += value.as_integer().unwrap_or(100);
                present = host.in_value(items, false, &mut value)?;
            }
            self.events.lock().unwrap().push("list filter");
            self.row = Some(row);
            Ok(())
        }

        fn next(&mut self, _: &mut ConnectionRuntime) -> DbResult<()> {
            self.row = None;
            Ok(())
        }
        fn eof(&self) -> bool {
            self.row.is_none()
        }
        fn column(&mut self, _: &mut ConnectionRuntime, column: i32, _: bool, out: &mut Mem<'static>) -> DbResult<()> {
            assert_eq!(column, 0);
            out.set_value(Value::Integer(self.row.unwrap()));
            Ok(())
        }
        fn rowid(&mut self, _: &mut ConnectionRuntime) -> DbResult<i64> {
            Ok(self.row.unwrap())
        }
        fn close(self: Box<Self>, _: &mut ConnectionRuntime) -> DbResult<()> {
            self.events.lock().unwrap().push("close");
            Ok(())
        }
    }

    let mut runtime = memory();
    runtime.exec(Some(b"ATTACH ':memory:' AS aux; CREATE TEMP TABLE held_schema(x)"), None).unwrap();
    let events = Arc::new(Mutex::new(Vec::new()));
    runtime.register_virtual_table_module(
        b"adapter",
        Some(VtabRegistration {
            callbacks: Arc::new(Adapter(Arc::clone(&events))),
            methods: VtabMethods {
                version: 1, constructor: Constructor::ConnectOnly,
                update: false, destroy: false, begin: false, sync: false,
                commit: false, rollback: false, savepoint: false, release: false, rollback_to: false,
            },
            destructor: None,
        }),
    ).unwrap();
    let sql = b"SELECT result FROM adapter(?1)";
    let denied = SqlHost::prepare(&mut runtime, sql, PrepareFlags::NO_VTAB).unwrap_err();
    assert_eq!(denied.code, ResultCode::ERROR);
    let stmt = SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).unwrap().unwrap();
    assert!(runtime.statement(stmt).unwrap().code.vm.program().metadata().databases
        .test(DbId::new(2).unwrap()));
    SqlHost::bind(&mut runtime, stmt, 1, &Value::Integer(6)).unwrap();
    assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
    assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(12));
    runtime.finalize(stmt).unwrap();
    for (sql, expected) in [
        (
            b"SELECT result FROM adapter WHERE input IN (8, NULL, 3, 8) ORDER BY result".as_slice(),
            &[6, 16][..],
        ),
        (
            b"SELECT result FROM adapter WHERE input = 6 AND items IN (9, NULL, 4, 9)",
            &[125],
        ),
    ] {
        let stmt = SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).unwrap().unwrap();
        for &value in expected {
            assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Row);
            assert_eq!(SqlHost::column(&runtime, stmt, 0).unwrap(), &Value::Integer(value));
        }
        assert_eq!(SqlHost::step(&mut runtime, stmt).unwrap(), StepOutcome::Done);
        runtime.finalize(stmt).unwrap();
    }
    runtime.register_virtual_table_module(b"ADAPTER", None).unwrap();
    assert!(SqlHost::prepare(&mut runtime, sql, PrepareFlags::default()).is_err());
    assert_eq!(
        *events.lock().unwrap(),
        ["connect", "open", "close", "open", "close", "open", "list filter", "close", "disconnect"],
    );
}

#[test]
fn session_scope_observes_insert_update_and_delete_with_their_row_values() {
    let mut runtime = memory();
    runtime
        .exec(
            Some(b"CREATE TABLE capture(id INTEGER PRIMARY KEY, v REAL)"),
            None,
        )
        .unwrap();
    let changes = Arc::new(Mutex::new(Vec::new()));
    let events = Arc::clone(&changes);
    runtime
        .with_session_scope(|scope| {
            assert!(scope.table_exists(b"main", b"capture")?);
            assert!(!scope.table_exists(b"main", b"missing")?);
            assert!(scope
                .replace_preupdate_hook(Some(Arc::new(move |event: PreUpdate<'_>| {
                    assert_eq!(event.table, b"capture");
                    let old = (event.op != ChangeOp::Insert)
                        .then(|| vm::vdbeapi::preupdate_old(Some(&event), 1).unwrap().clone());
                    let new = (event.op != ChangeOp::Delete).then(|| {
                        let mut cell = vm::vdbeapi::preupdate_new(Some(&event), 1).unwrap();
                        assert_eq!(
                            vm::vdbeapi::value_type(&cell).unwrap(),
                            vm::vdbeapi::ValueType::Float
                        );
                        Value::Real(vm::vdbeapi::value_double(&mut cell).unwrap())
                    });
                    events.lock().unwrap().push((
                        event.op,
                        event.old_rowid,
                        event.new_rowid,
                        old,
                        new,
                    ));
                })))
                .is_none());
            Ok(())
        })
        .unwrap();
    runtime.exec(
        Some(b"INSERT INTO capture VALUES(4, 17); UPDATE capture SET id=5, v=20 WHERE id=4; DELETE FROM capture WHERE id=5"),
        None,
    ).unwrap();
    assert_eq!(
        *changes.lock().unwrap(),
        [
            (
                ChangeOp::Insert,
                Some(4),
                Some(4),
                None,
                Some(Value::Real(17.0))
            ),
            (
                ChangeOp::Update,
                Some(4),
                Some(5),
                Some(Value::Real(17.0)),
                Some(Value::Real(20.0))
            ),
            (
                ChangeOp::Delete,
                Some(5),
                Some(5),
                Some(Value::Real(20.0)),
                None
            ),
        ]
    );
}
