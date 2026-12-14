#![forbid(unsafe_code)]

use core::sqliteint::{ConnectionFlags, DbError, DbFlags, DbId, DbResult, Encoding, ResultCode};
use core::vdbemem::Mem;
use storage::backup::copy_file;
use storage::btmutex::BtreeGuard;
use storage::btree::mutation::{get_meta, update_meta};
use storage::btree::transaction::{
    auto_vacuum, journal_mode, page_size, requested_reserve, set_auto_vacuum, set_cache_size,
    set_page_size, set_pager_flags, set_spill_size,
};
use storage::btree::{
    Btree, TransactionRequest, BTREE_APPLICATION_ID, BTREE_DEFAULT_CACHE_SIZE,
    BTREE_SCHEMA_VERSION, BTREE_TEXT_ENCODING, BTREE_USER_VERSION,
};
use storage::pager::{JournalMode, PAGER_CACHESPILL, PAGER_FLAGS_MASK, PAGER_SYNCHRONOUS_OFF};
use vfs::os::OpenFlags;
use vm::vdbeapi::{value_type, ValueType};

use super::legacy::{c_string, copy_bytes, join_sql, out_of_memory, quote_sql, ExecHost};
use super::main::part_01::report;
use super::main::part_02::{sqlite3_uri_int64, Filename};
use core::sqliteint::StepOutcome;

#[derive(Clone, Copy)]
pub struct VacuumState {
    pub flags: ConnectionFlags,
    pub db_flags: DbFlags,
    pub open_flags: u32,
    pub changes: i64,
    pub total_changes: i64,
    pub trace_mask: u8,
}

pub struct VacuumSource {
    pub schema_name: Box<[u8]>,
    pub memory: bool,
    pub cache_size: i32,
    pub safety_level: u8,
}

pub trait VacuumHost: ExecHost {
    fn autocommit(&self) -> bool;
    fn active_statements(&self) -> u32;
    fn vacuum_state(&self) -> VacuumState;
    fn set_vacuum_state(&mut self, state: VacuumState);
    fn set_autocommit(&mut self, enabled: bool);
    fn vacuum_source(&self, db: DbId) -> DbResult<VacuumSource>;
    fn vacuum_randomness(&mut self) -> DbResult<u64>;
    fn vacuum_attachment(&self, schema: &[u8]) -> DbResult<DbId>;
    fn close_vacuum(&mut self, db: DbId) -> DbResult<()>;
    fn force_create_schema(&mut self, db: Option<DbId>);
    fn reset_vacuum_schemas(&mut self) -> DbResult<()>;
    fn next_page_size(&self) -> u32;
    fn clear_next_page_size(&mut self);
    fn next_auto_vacuum(&self) -> Option<u8>;
    fn begin_vacuum_transaction(&mut self, db: DbId, request: TransactionRequest) -> DbResult<()>;
    fn commit_vacuum_transaction(&mut self, db: DbId) -> DbResult<()>;
    fn with_vacuum_tree<T>(
        &mut self,
        db: DbId,
        run: impl FnOnce(&mut Btree, &BtreeGuard<'_>) -> DbResult<T>,
    ) -> DbResult<T>;
    fn with_vacuum_trees<T>(
        &mut self,
        main: DbId,
        temporary: DbId,
        run: impl FnOnce(&mut Btree, &mut Btree, &BtreeGuard<'_>) -> DbResult<T>,
    ) -> DbResult<T>;
}

// VACUUM's SQL is generated internally; only SELECT statements may emit
// secondary SQL. Do not recurse on rows returned by the secondary statements.
fn exec_sql(host: &mut impl ExecHost, sql: &[u8]) -> DbResult<()> {
    let (statement, _) = host.prepare_exec(sql)?;
    let statement = statement.ok_or_else(|| {
        DbError::new(ResultCode::MISUSE, "VACUUM SQL did not prepare a statement")
    })?;
    let select = sql
        .get(..6)
        .is_some_and(|word| word.eq_ignore_ascii_case(b"SELECT"));
    let result = (|| {
        while host.step_exec(statement)? == StepOutcome::Row {
            if select {
                let nested = host
                    .exec_column_text(statement, 0)?
                    .map(c_string)
                    .filter(|text| text.starts_with(b"CRE") || text.starts_with(b"INS"))
                    .map(copy_bytes)
                    .transpose()?;
                if let Some(nested) = nested {
                    exec_sql(host, &nested)?;
                }
            }
        }
        Ok(())
    })();
    // sqlite3RunVacuum reports the step (or nested statement) result.
    let _finalized = host.finish_exec(statement);
    result
}

fn exec_sql_f(host: &mut impl ExecHost, parts: &[&[u8]]) -> DbResult<()> {
    let sql = join_sql(parts)?;
    exec_sql(host, &sql)
}

const META: [(usize, u32); 5] = [
    (BTREE_SCHEMA_VERSION, 1),
    (BTREE_DEFAULT_CACHE_SIZE, 0),
    (BTREE_TEXT_ENCODING, 0),
    (BTREE_USER_VERSION, 0),
    (BTREE_APPLICATION_ID, 0),
];

fn check_vacuum_output(tree: &Btree, guard: &BtreeGuard<'_>, reserve: u8) -> DbResult<u8> {
    if !matches!(tree.database_file_size(guard), Ok(None | Some(0))) {
        return Err(DbError::new(
            ResultCode::ERROR,
            "output file already exists",
        ));
    }
    let filename = match tree.pager_filenames() {
        Ok(filename) => Some(filename),
        Err(error) if error.code == ResultCode::NOTFOUND => None,
        Err(error) => return Err(error),
    };
    let requested = sqlite3_uri_int64(
        filename.as_deref().map(Filename::Pager),
        Some(b"reserve"),
        i64::from(reserve),
    );
    Ok(u8::try_from(requested).unwrap_or(reserve))
}

fn set_auto_vacuum_if_allowed(tree: &Btree, guard: &BtreeGuard<'_>, mode: u8) -> DbResult<()> {
    match set_auto_vacuum(tree, guard, mode) {
        // Fixed geometry prevents toggling auto-vacuum. Keep the existing mode.
        Err(error) if error.code == ResultCode::READONLY => Ok(()),
        result => result,
    }
}

fn rebuild(
    host: &mut impl VacuumHost,
    db: DbId,
    temp: DbId,
    alias: &[u8],
    source: VacuumSource,
    into: bool,
) -> DbResult<()> {
    let (mut reserve, spill) = host.with_vacuum_tree(db, |tree, guard| {
        Ok((
            requested_reserve(tree, guard)?,
            set_spill_size(tree, guard, 0)?,
        ))
    })?;
    let mut pager_flags = PAGER_SYNCHRONOUS_OFF;
    if into {
        reserve = host.with_vacuum_tree(temp, |tree, guard| {
            check_vacuum_output(tree, guard, reserve)
        })?;
        let mut state = host.vacuum_state();
        state.db_flags = state.db_flags.union(DbFlags::VACUUM_INTO);
        host.set_vacuum_state(state);
        pager_flags = source.safety_level | (state.flags.0 as u8 & PAGER_FLAGS_MASK);
    }
    host.with_vacuum_tree(temp, |tree, guard| {
        set_cache_size(tree, guard, source.cache_size)?;
        let spill = i32::try_from(spill).map_err(|_| {
            DbError::new(
                ResultCode::INTERNAL,
                "vacuum spill size exceeds SQLite page limit",
            )
        })?;
        set_spill_size(tree, guard, spill)?;
        set_pager_flags(tree, guard, pager_flags | PAGER_CACHESPILL)
    })?;

    exec_sql(host, b"BEGIN")?;
    host.begin_vacuum_transaction(
        db,
        if into {
            TransactionRequest::Read
        } else {
            TransactionRequest::Exclusive
        },
    )?;
    let (page, journal, autovac) = host.with_vacuum_tree(db, |tree, guard| {
        Ok((
            page_size(tree),
            journal_mode(tree, guard)?,
            auto_vacuum(tree, guard)?,
        ))
    })?;
    if !into && journal == JournalMode::Wal {
        host.clear_next_page_size();
    }
    let next_page_size = host.next_page_size();
    let next_autovac = host.next_auto_vacuum().unwrap_or(autovac);
    host.with_vacuum_tree(temp, |tree, guard| {
        set_page_size(tree, guard, page, Some(reserve), false).map_err(|_| out_of_memory())?;
        if !source.memory {
            set_page_size(tree, guard, next_page_size, Some(reserve), false)
                .map_err(|_| out_of_memory())?;
        }
        set_auto_vacuum_if_allowed(tree, guard, next_autovac)
    })?;

    let main = quote_sql(&source.schema_name, b'"')?;
    host.force_create_schema(Some(temp));
    exec_sql_f(
        host,
        &[
            b"SELECT sql FROM ",
            &main,
            b".sqlite_schema WHERE type='table' AND ",
            b"name<>'sqlite_sequence' AND coalesce(rootpage,1)>0",
        ],
    )?;
    exec_sql_f(
        host,
        &[
            b"SELECT sql FROM ",
            &main,
            b".sqlite_schema WHERE type='index'",
        ],
    )?;
    host.force_create_schema(None);
    let copied_rows = exec_sql_f(
        host,
        &[
            b"SELECT 'INSERT INTO ",
            alias,
            b".'||quote(name)||' SELECT*FROM",
            &main,
            b".'||quote(name) FROM ",
            alias,
            b".sqlite_schema WHERE type='table' AND coalesce(rootpage,1)>0",
        ],
    );
    let mut state = host.vacuum_state();
    state.db_flags.remove(DbFlags::VACUUM);
    host.set_vacuum_state(state);
    copied_rows?;
    exec_sql_f(
        host,
        &[
            b"INSERT INTO ",
            alias,
            b".sqlite_schema SELECT*FROM ",
            &main,
            b".sqlite_schema WHERE type IN('view','trigger') OR(type='table' AND rootpage=0)",
        ],
    )?;

    host.with_vacuum_trees(db, temp, |main, temporary, guard| {
        for (slot, increment) in META {
            let value = get_meta(main, guard, slot)?.wrapping_add(increment);
            update_meta(temporary, guard, slot, value)?;
        }
        if !into {
            copy_file(main, guard, temporary, guard)?;
        }
        Ok(())
    })?;
    host.commit_vacuum_transaction(temp)?;
    if !into {
        host.with_vacuum_trees(db, temp, |main, temporary, guard| {
            set_auto_vacuum_if_allowed(main, guard, auto_vacuum(temporary, guard)?)?;
            set_page_size(
                main,
                guard,
                page_size(temporary),
                Some(requested_reserve(temporary, guard)?),
                true,
            )
        })?;
    }
    Ok(())
}

/// Runtime half of the compiler-owned `OP_Vacuum` lowering.
pub fn sqlite3_run_vacuum(
    host: &mut impl VacuumHost,
    db: DbId,
    destination: Option<&Mem<'_>>,
) -> DbResult<()> {
    if !host.autocommit() {
        return Err(DbError::new(
            ResultCode::ERROR,
            "cannot VACUUM from within a transaction",
        ));
    }
    if host.active_statements() > 1 {
        return Err(DbError::new(
            ResultCode::ERROR,
            "cannot VACUUM - SQL statements in progress",
        ));
    }
    let mut filename_value;
    let filename = if let Some(value) = destination {
        if value_type(value)? != ValueType::Text {
            return Err(DbError::new(ResultCode::ERROR, "non-text filename"));
        }
        filename_value = value.callback_value().copy_cell()?;
        let filename = filename_value
            .value_text(Encoding::Utf8)?
            .ok_or_else(out_of_memory)?;
        c_string(filename)
    } else {
        b"".as_slice()
    };
    let source = host.vacuum_source(db)?;
    let saved = host.vacuum_state();
    let mut state = saved;
    state.flags.insert(
        ConnectionFlags::WRITE_SCHEMA
            .union(ConnectionFlags::IGNORE_CHECKS)
            .union(ConnectionFlags::COMMENTS)
            .union(ConnectionFlags::ATTACH_CREATE)
            .union(ConnectionFlags::ATTACH_WRITE),
    );
    state.flags.remove(
        ConnectionFlags::FOREIGN_KEYS
            .union(ConnectionFlags::REVERSE_ORDER)
            .union(ConnectionFlags::DEFENSIVE)
            .union(ConnectionFlags::COUNT_ROWS),
    );
    state
        .db_flags
        .insert(DbFlags::PREFER_BUILTIN.union(DbFlags::VACUUM));
    state.trace_mask = 0;
    if destination.is_some() {
        state.open_flags = (state.open_flags & !OpenFlags::READ_ONLY.bits())
            | OpenFlags::CREATE.bits()
            | OpenFlags::READ_WRITE.bits();
    }
    host.set_vacuum_state(state);
    let mut attached = None;
    let result = (|| {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let random = host.vacuum_randomness()?.to_be_bytes();
        let mut alias = *b"vacuum_0000000000000000";
        for (pair, byte) in alias[7..].as_chunks_mut::<2>().0.iter_mut().zip(random) {
            *pair = [HEX[usize::from(byte >> 4)], HEX[usize::from(byte & 15)]];
        }
        let filename = quote_sql(filename, b'\'')?;
        let attach = exec_sql_f(host, &[b"ATTACH ", &filename, b" AS ", &alias]);
        let mut state = host.vacuum_state();
        state.open_flags = saved.open_flags;
        host.set_vacuum_state(state);
        attach?;
        let temp = host.vacuum_attachment(&alias)?;
        attached = Some(temp);
        rebuild(host, db, temp, &alias, source, destination.is_some())
    })();
    host.force_create_schema(None);
    host.set_vacuum_state(saved);
    // SQLite attempts this even after a failure, and ignores a fixed-page-size
    // refusal. Closing the transient database rolls back its incomplete work.
    let _fixed = host.with_vacuum_tree(db, |tree, guard| {
        // The source uses -1 here, which leaves geometry alone but does
        // not take the page_size==0 early return before setting FIXED.
        set_page_size(tree, guard, u32::MAX, Some(0), true)
    });
    host.set_autocommit(true);
    let closed = attached.map_or(Ok(()), |temp| host.close_vacuum(temp));
    let reset = host.reset_vacuum_schemas();
    // Neither teardown operation changes the result of the rebuild.
    if let Err(error) = closed {
        report(&error);
    }
    if let Err(error) = reset {
        report(&error);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::legacy::tests::{ExecFixture, Script};
    use core::sqliteint::{FileName, InterruptFlag, StatementId, Value};
    use core::vdbemem::ValueSettings;
    use std::fs::{self, OpenOptions};
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;
    use std::sync::Arc;
    use storage::btmutex::BtreeLocks;
    use storage::btree::mutation::create_table;
    use storage::btree::transaction::{
        begin_transaction, close, commit, open, rollback, BeginOptions, CommitOptions,
    };
    use storage::btree::{BTREE_AUTOVACUUM_FULL, BTREE_AUTOVACUUM_NONE, BTREE_INTKEY};
    use storage::pager::ClosePolicy;
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    const ATTACHMENT: DbId = DbId::new(2).unwrap();
    const ALIAS: &[u8] = b"vacuum_0123456789abcdef";
    const WRITE: OpenFlags = OpenFlags::from_bits(
        OpenFlags::READ_WRITE.bits() | OpenFlags::CREATE.bits() | OpenFlags::MAIN_DB.bits(),
    );
    const SHARED_WRITE: OpenFlags = OpenFlags::from_bits(WRITE.bits() | 0x0002_0000);
    const ORIGINAL_META: [u32; 5] = [41, 64, 1, 0x1234, 0x5154];
    const REBUILT_META: [u32; 5] = [42, 64, 1, 0x1234, 0x5154];

    struct TestFile(PathBuf);

    impl TestFile {
        fn new(tag: &str) -> Self {
            let path =
                std::env::temp_dir().join(format!("engine-vacuum-{tag}-{}.db", std::process::id()));
            OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
                .unwrap();
            Self(path)
        }

        fn name(&self) -> FileName {
            FileName {
                path: self.0.as_os_str().as_bytes().into(),
                parameters: Vec::new(),
            }
        }
    }

    impl Drop for TestFile {
        fn drop(&mut self) {
            let _removed = fs::remove_file(&self.0);
        }
    }

    #[test]
    fn vacuum_into_reads_the_live_output_file_size_and_uri_reserve() {
        let target = TestFile::new("probe");
        let file = OpenOptions::new().write(true).open(&target.0).unwrap();
        let mut name = target.name();
        name.parameters
            .push((b"reserve".as_slice().into(), b"32".as_slice().into()));
        let mut locks = BtreeLocks::default();
        let tree = open(
            &mut locks,
            Arc::new(UnixVfs::new(b"engine-vacuum-test", LockingStyle::None)),
            Some(&name),
            0,
            OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        assert_eq!(check_vacuum_output(&tree, &guard, 8).unwrap(), 32);
        file.set_len(37).unwrap();
        let error = check_vacuum_output(&tree, &guard, 8).unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::ERROR, "output file already exists")
        );
        assert_eq!(file.metadata().unwrap().len(), 37);
        drop(guard);
        close(
            &mut locks,
            tree,
            ClosePolicy::default(),
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    #[derive(Clone, Copy)]
    enum SqlEffect {
        Attach,
        Begin,
        CreateTable,
    }

    struct VacuumFixture {
        exec: ExecFixture,
        vfs: Arc<UnixVfs>,
        locks: BtreeLocks,
        main: Btree,
        temp: Option<Btree>,
        destination: Option<FileName>,
        destination_flags: OpenFlags,
        effect: Option<(StatementId, SqlEffect)>,
        state: VacuumState,
        autocommit: bool,
        active_statements: u32,
        forced: Option<DbId>,
        next_auto_vacuum: Option<u8>,
        cleanup_faults: bool,
        closes: usize,
        resets: usize,
    }

    impl VacuumFixture {
        fn new(source: &TestFile, destination: Option<&TestFile>, fail_rebuild: bool) -> Self {
            let vfs = Self::vfs();
            let mut locks = BtreeLocks::default();
            let mut main = open(&mut locks, vfs.clone(), Some(&source.name()), 0, WRITE).unwrap();
            let guard = main.enter(&locks).unwrap();
            begin_transaction(
                &mut main,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
            for _ in 0..4 {
                create_table(&main, &guard, BTREE_INTKEY).unwrap();
            }
            for ((slot, _), value) in META.into_iter().zip(ORIGINAL_META) {
                update_meta(&main, &guard, slot, value).unwrap();
            }
            commit(&mut main, &guard, CommitOptions::default()).unwrap();
            drop(guard);

            let mut scripts = vec![
                Script::new(b"ATTACH ", &[], []),
                Script::new(b"BEGIN", &[], []),
                Script::new(
                    b"SELECT sql FROM \"main\".sqlite_schema WHERE type='table'",
                    &[b"sql"],
                    [vec![Some(b"CREATE TABLE t(x)")]],
                ),
                Script::new(b"CREATE TABLE t(x)", &[], []),
            ];
            let mut indexes = Script::new(
                b"SELECT sql FROM \"main\".sqlite_schema WHERE type='index'",
                &[],
                [],
            );
            if fail_rebuild {
                indexes
                    .rows
                    .push_back(Err(DbError::new(ResultCode::IOERR, "rebuild failed")));
            }
            scripts.push(indexes);
            if !fail_rebuild {
                scripts.extend([
                    Script::new(b"SELECT 'INSERT INTO vacuum_0123456789abcdef.", &[], []),
                    Script::new(
                        b"INSERT INTO vacuum_0123456789abcdef.sqlite_schema",
                        &[],
                        [],
                    ),
                ]);
            }
            Self {
                exec: ExecFixture::new(scripts),
                vfs,
                locks,
                main,
                temp: None,
                destination: destination.map(TestFile::name),
                destination_flags: WRITE,
                effect: None,
                state: VacuumState {
                    flags: ConnectionFlags::FOREIGN_KEYS.union(ConnectionFlags::DEFENSIVE),
                    db_flags: DbFlags::ENCODING_FIXED,
                    open_flags: OpenFlags::READ_ONLY.bits(),
                    changes: 8,
                    total_changes: 19,
                    trace_mask: 3,
                },
                autocommit: true,
                active_statements: 1,
                forced: None,
                next_auto_vacuum: None,
                cleanup_faults: false,
                closes: 0,
                resets: 0,
            }
        }

        fn vfs() -> Arc<UnixVfs> {
            Arc::new(UnixVfs::new(b"engine-vacuum-run", LockingStyle::None))
        }

        fn run_and_check_cleanup(mut self) -> DbResult<()> {
            let saved = self.state;
            let destination = self.destination.as_ref().map(|name| {
                Mem::from_value(
                    Value::Text {
                        bytes: name.path.to_vec(),
                        encoding: Encoding::Utf8,
                    },
                    ValueSettings::default(),
                )
            });
            let result = sqlite3_run_vacuum(&mut self, DbId::MAIN, destination.as_ref());
            assert!(self.temp.is_none() && self.autocommit && self.forced.is_none());
            assert_eq!((self.closes, self.resets), (1, 1));
            assert_eq!(self.state.flags, saved.flags);
            assert_eq!(self.state.db_flags, saved.db_flags);
            assert_eq!(self.state.open_flags, saved.open_flags);
            assert_eq!(
                (
                    self.state.changes,
                    self.state.total_changes,
                    self.state.trace_mask
                ),
                (saved.changes, saved.total_changes, saved.trace_mask)
            );
            self.exec.assert_finished();
            self.close_main();
            result
        }

        fn close_main(mut self) {
            // End a remaining read transaction or the failed VM's write transaction.
            close(
                &mut self.locks,
                self.main,
                ClosePolicy::default(),
                &InterruptFlag::default(),
            )
            .unwrap();
        }
    }

    impl ExecHost for VacuumFixture {
        fn with_exec<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            run(self)
        }
        fn check_exec_connection(&self) -> DbResult<()> {
            self.exec.check_exec_connection()
        }
        fn clear_exec_error(&mut self) {
            self.exec.clear_exec_error();
        }
        fn exec_api_exit(&mut self, error: Option<DbError>) -> DbResult<()> {
            self.exec.exec_api_exit(error)
        }
        fn set_exec_code(&mut self, code: ResultCode) {
            self.exec.set_exec_code(code);
        }
        fn prepare_exec(&mut self, sql: &[u8]) -> DbResult<(Option<StatementId>, usize)> {
            let (statement, _) = self.exec.prepare_exec(sql)?;
            let effect = if sql.starts_with(b"ATTACH ") {
                let filename = self
                    .destination
                    .as_ref()
                    .map_or(b"".as_slice(), |name| name.path.as_ref());
                assert_eq!(
                    sql,
                    join_sql(&[b"ATTACH ", &quote_sql(filename, b'\'')?, b" AS ", ALIAS])?
                );
                Some(SqlEffect::Attach)
            } else if sql == b"BEGIN" {
                Some(SqlEffect::Begin)
            } else if sql == b"CREATE TABLE t(x)" {
                Some(SqlEffect::CreateTable)
            } else {
                None
            };
            if let Some(effect) = effect {
                assert!(self.effect.replace((statement.unwrap(), effect)).is_none());
            }
            Ok((statement, sql.len()))
        }
        fn step_exec(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
            let step = self.exec.step_exec(statement)?;
            if self.effect.is_some_and(|(id, _)| id == statement) {
                assert_eq!(step, StepOutcome::Done);
                match self.effect.take().unwrap().1 {
                    SqlEffect::Attach => {
                        assert!(self.state.flags.contains(ConnectionFlags::WRITE_SCHEMA));
                        assert!(!self.state.flags.contains(ConnectionFlags::DEFENSIVE));
                        assert_eq!(self.state.trace_mask, 0);
                        if self.destination.is_some() {
                            assert_eq!(
                                self.state.open_flags,
                                (OpenFlags::READ_WRITE | OpenFlags::CREATE).bits()
                            );
                        }
                        self.temp = Some(open(
                            &mut self.locks,
                            self.vfs.clone(),
                            self.destination.as_ref(),
                            0,
                            self.destination_flags,
                        )?);
                    }
                    SqlEffect::Begin => {
                        assert_eq!(self.state.open_flags, OpenFlags::READ_ONLY.bits());
                        self.autocommit = false;
                    }
                    SqlEffect::CreateTable => {
                        assert_eq!(self.forced, Some(ATTACHMENT));
                        self.begin_vacuum_transaction(ATTACHMENT, TransactionRequest::Write)?;
                        self.with_vacuum_tree(ATTACHMENT, |tree, guard| {
                            create_table(tree, guard, BTREE_INTKEY)
                        })?;
                        self.state.changes += 1;
                        self.state.total_changes += 1;
                    }
                }
            }
            Ok(step)
        }
        fn finish_exec(&mut self, statement: StatementId) -> DbResult<()> {
            self.exec.finish_exec(statement)
        }
        fn exec_column_count(&self, statement: StatementId) -> usize {
            self.exec.exec_column_count(statement)
        }
        fn exec_column_name(&mut self, statement: StatementId, column: usize) -> DbResult<&[u8]> {
            self.exec.exec_column_name(statement, column)
        }
        fn exec_column_text(
            &mut self,
            statement: StatementId,
            column: usize,
        ) -> DbResult<Option<&[u8]>> {
            self.exec.exec_column_text(statement, column)
        }
        fn empty_result_callbacks(&self) -> bool {
            self.exec.empty_result_callbacks()
        }
    }

    impl VacuumHost for VacuumFixture {
        fn autocommit(&self) -> bool {
            self.autocommit
        }
        fn active_statements(&self) -> u32 {
            self.active_statements
        }
        fn vacuum_state(&self) -> VacuumState {
            self.state
        }
        fn set_vacuum_state(&mut self, state: VacuumState) {
            self.state = state;
        }
        fn set_autocommit(&mut self, enabled: bool) {
            self.autocommit = enabled;
        }
        fn vacuum_source(&self, db: DbId) -> DbResult<VacuumSource> {
            assert_eq!(db, DbId::MAIN);
            Ok(VacuumSource {
                schema_name: b"main".as_slice().into(),
                memory: false,
                cache_size: 64,
                safety_level: 2,
            })
        }
        fn vacuum_randomness(&mut self) -> DbResult<u64> {
            Ok(0x0123_4567_89ab_cdef)
        }
        fn vacuum_attachment(&self, schema: &[u8]) -> DbResult<DbId> {
            assert_eq!(schema, ALIAS);
            assert!(self.temp.is_some());
            Ok(ATTACHMENT)
        }
        fn close_vacuum(&mut self, db: DbId) -> DbResult<()> {
            assert_eq!(db, ATTACHMENT);
            assert!(self.autocommit && self.forced.is_none());
            self.closes += 1;
            close(
                &mut self.locks,
                self.temp.take().unwrap(),
                ClosePolicy::default(),
                &InterruptFlag::default(),
            )?;
            if self.cleanup_faults {
                return Err(DbError::new(ResultCode::IOERR, "vacuum close failed"));
            }
            Ok(())
        }
        fn force_create_schema(&mut self, db: Option<DbId>) {
            self.forced = db;
        }
        fn reset_vacuum_schemas(&mut self) -> DbResult<()> {
            assert!(self.temp.is_none());
            self.resets += 1;
            if self.cleanup_faults {
                return Err(DbError::new(
                    ResultCode::NOMEM,
                    "vacuum schema reset failed",
                ));
            }
            Ok(())
        }
        fn next_page_size(&self) -> u32 {
            0
        }
        fn clear_next_page_size(&mut self) {
            panic!("source does not use WAL");
        }
        fn next_auto_vacuum(&self) -> Option<u8> {
            self.next_auto_vacuum
        }
        fn begin_vacuum_transaction(
            &mut self,
            db: DbId,
            request: TransactionRequest,
        ) -> DbResult<()> {
            self.with_vacuum_tree(db, |tree, guard| {
                begin_transaction(tree, guard, request, None, BeginOptions::default())
            })
        }
        fn commit_vacuum_transaction(&mut self, db: DbId) -> DbResult<()> {
            self.with_vacuum_tree(db, |tree, guard| {
                commit(tree, guard, CommitOptions::default())
            })
        }
        fn with_vacuum_tree<T>(
            &mut self,
            db: DbId,
            run: impl FnOnce(&mut Btree, &BtreeGuard<'_>) -> DbResult<T>,
        ) -> DbResult<T> {
            let tree = if db == DbId::MAIN {
                &mut self.main
            } else {
                assert_eq!(db, ATTACHMENT);
                self.temp.as_mut().unwrap()
            };
            let guard = tree.enter(&self.locks)?;
            run(tree, &guard)
        }
        fn with_vacuum_trees<T>(
            &mut self,
            main: DbId,
            temp: DbId,
            run: impl FnOnce(&mut Btree, &mut Btree, &BtreeGuard<'_>) -> DbResult<T>,
        ) -> DbResult<T> {
            assert_eq!((main, temp), (DbId::MAIN, ATTACHMENT));
            let guard = self.locks.enter_all();
            run(&mut self.main, self.temp.as_mut().unwrap(), &guard)
        }
    }

    fn assert_database(path: &TestFile, pages: usize, metadata: [u32; 5]) {
        let image = fs::read(&path.0).unwrap();
        assert_eq!(&image[..16], b"SQLite format 3\0");
        let word = |offset| u32::from_be_bytes(image[offset..offset + 4].try_into().unwrap());
        let page_size = usize::from(u16::from_be_bytes(image[16..18].try_into().unwrap()));
        assert_eq!(image.len(), pages * page_size);
        assert_eq!(word(28) as usize, pages);
        assert_eq!([word(40), word(48), word(56), word(60), word(68)], metadata);
    }

    #[test]
    fn run_vacuum_rebuilds_main_or_into_without_changing_the_source() {
        let main = TestFile::new("copy");
        VacuumFixture::new(&main, None, false)
            .run_and_check_cleanup()
            .unwrap();
        assert_database(&main, 2, REBUILT_META);

        let main = TestFile::new("into-source");
        let output = TestFile::new("into-target");
        let fixture = VacuumFixture::new(&main, Some(&output), false);
        let source_before = fs::read(&main.0).unwrap();
        fixture.run_and_check_cleanup().unwrap();
        assert_eq!(fs::read(&main.0).unwrap(), source_before);
        assert_database(&main, 5, ORIGINAL_META);
        assert_database(&output, 2, REBUILT_META);
    }

    #[test]
    fn vacuum_into_keeps_fixed_auto_vacuum_mode_on_an_empty_shared_destination() {
        let main = TestFile::new("shared-source");
        let output = TestFile::new("shared-output");
        let mut fixture = VacuumFixture::new(&main, Some(&output), false);
        fixture.destination_flags = SHARED_WRITE;
        fixture.next_auto_vacuum = Some(BTREE_AUTOVACUUM_FULL);
        let mut locks = BtreeLocks::default();
        let mut destination = open(
            &mut locks,
            fixture.vfs.clone(),
            Some(&output.name()),
            0,
            SHARED_WRITE,
        )
        .unwrap();
        {
            let guard = destination.enter(&locks).unwrap();
            set_auto_vacuum(&destination, &guard, BTREE_AUTOVACUUM_NONE).unwrap();
            begin_transaction(
                &mut destination,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
            rollback(&mut destination, &guard, ResultCode::OK, false, false).unwrap();
            assert_eq!(
                set_auto_vacuum(&destination, &guard, BTREE_AUTOVACUUM_FULL)
                    .unwrap_err()
                    .code,
                ResultCode::READONLY
            );
        }
        assert_eq!(page_size(&destination), page_size(&fixture.main));
        assert_eq!(
            requested_reserve(&destination, &destination.enter(&locks).unwrap()).unwrap(),
            requested_reserve(&fixture.main, &fixture.main.enter(&fixture.locks).unwrap()).unwrap()
        );
        assert_eq!(
            set_auto_vacuum_if_allowed(
                &destination,
                &fixture.locks.enter_all(),
                BTREE_AUTOVACUUM_FULL,
            )
            .unwrap_err()
            .code,
            ResultCode::MISUSE
        );
        assert_eq!(fs::metadata(&output.0).unwrap().len(), 0);
        fixture.run_and_check_cleanup().unwrap();
        assert_eq!(
            auto_vacuum(&destination, &destination.enter(&locks).unwrap()).unwrap(),
            BTREE_AUTOVACUUM_NONE
        );
        close(
            &mut locks,
            destination,
            ClosePolicy::default(),
            &InterruptFlag::default(),
        )
        .unwrap();
        assert_database(&main, 5, ORIGINAL_META);
        assert_database(&output, 2, REBUILT_META);
    }

    #[test]
    fn cleanup_faults_do_not_replace_a_committed_or_failed_vacuum_result() {
        let main = TestFile::new("cleanup-source");
        let output = TestFile::new("cleanup-output");
        let mut fixture = VacuumFixture::new(&main, Some(&output), true);
        fixture.cleanup_faults = true;
        assert_eq!(
            fixture.run_and_check_cleanup(),
            Err(DbError::new(ResultCode::IOERR, "rebuild failed"))
        );
        assert_eq!(fs::metadata(&output.0).unwrap().len(), 0);

        let main = TestFile::new("committed-cleanup-source");
        let mut fixture = VacuumFixture::new(&main, Some(&output), false);
        fixture.cleanup_faults = true;
        fixture.run_and_check_cleanup().unwrap();
        assert_database(&output, 2, REBUILT_META);
    }

    #[test]
    fn vacuum_rejects_invalid_requests_before_attaching() {
        let main = TestFile::new("rejected");
        let mut fixture = VacuumFixture::new(&main, None, false);
        fixture.exec = ExecFixture::new([]);
        let non_text = Mem::from_value(Value::Integer(3), ValueSettings::default());

        fixture.autocommit = false;
        assert_eq!(
            sqlite3_run_vacuum(&mut fixture, DbId::MAIN, None),
            Err(DbError::new(
                ResultCode::ERROR,
                "cannot VACUUM from within a transaction"
            ))
        );
        assert!(!fixture.autocommit);
        fixture.autocommit = true;
        fixture.active_statements = 2;
        assert_eq!(
            sqlite3_run_vacuum(&mut fixture, DbId::MAIN, None),
            Err(DbError::new(
                ResultCode::ERROR,
                "cannot VACUUM - SQL statements in progress"
            ))
        );
        fixture.active_statements = 1;
        assert_eq!(
            sqlite3_run_vacuum(&mut fixture, DbId::MAIN, Some(&non_text)),
            Err(DbError::new(ResultCode::ERROR, "non-text filename"))
        );
        assert!(fixture.temp.is_none() && fixture.forced.is_none());
        assert_eq!((fixture.closes, fixture.resets), (0, 0));
        fixture.exec.assert_finished();
        fixture.close_main();
        assert_database(&main, 5, ORIGINAL_META);
    }

    #[test]
    fn run_vacuum_closes_and_rolls_back_the_attachment_after_rebuild_failure() {
        let main = TestFile::new("failed-source");
        let output = TestFile::new("failed-target");
        let error = VacuumFixture::new(&main, Some(&output), true)
            .run_and_check_cleanup()
            .unwrap_err();
        assert_eq!(error, DbError::new(ResultCode::IOERR, "rebuild failed"));
        assert_database(&main, 5, ORIGINAL_META);
        assert_eq!(fs::metadata(&output.0).unwrap().len(), 0);
    }

    #[test]
    fn vacuums_only_execute_generated_create_and_insert_rows() {
        let mut host = ExecFixture::new([
            Script::new(
                b"sElEcT sql;",
                &[b"sql"],
                [
                    vec![Some(b"CREATE TABLE t(x)")],
                    vec![Some(b"ATTACH 'elsewhere' AS other")],
                    vec![None],
                    vec![Some(b"INSERT INTO t VALUES (1) RETURNING x")],
                ],
            ),
            Script::new(b"CREATE TABLE t(x)", &[], []),
            Script::new(
                b"INSERT INTO t VALUES (1) RETURNING x",
                &[b"x"],
                [vec![Some(b"INSERT INTO another VALUES (2)")]],
            ),
        ]);
        exec_sql(&mut host, b"sElEcT sql;").unwrap();
        assert_eq!(host.finalized, [1, 2, 0]);
        host.assert_finished();
    }

    #[test]
    fn nested_vacuum_sql_failure_finalizes_both_statements() {
        let mut inner = Script::new(b"CREATE TABLE t(x)", &[], []);
        let error = DbError::new(ResultCode::READONLY, "cannot recreate table");
        inner.rows.push_back(Err(error.clone()));
        let mut host = ExecFixture::new([
            Script::new(
                b"SELECT sql;",
                &[b"sql"],
                [vec![Some(b"CREATE TABLE t(x)")]],
            ),
            inner,
        ]);
        assert_eq!(exec_sql(&mut host, b"SELECT sql;"), Err(error));
        assert_eq!(host.finalized, [1, 0]);
        host.assert_finished();
    }
}
