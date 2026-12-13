use core::sqliteint::{
    BlobId, BlobMode, DbError, DbResult, PrepareFlags, ResultCode, SqlHost, StatementId,
    StepOutcome, Value, VariableNumber,
};
use fts5::{
    Fts5Config, Fts5CursorState, Fts5Plan, Fts5Settings, Fts5StorageHooks, Fts5Table, Fts5Token,
    Fts5TokenCallback, Fts5TokenizeInput, Fts5TokenizeMode, Fts5Tokenizer, Fts5TokenizerFactory,
    Fts5TransactionOp::*,
};
use std::{cell::Cell, ops::ControlFlow, rc::Rc};

struct Host(i64);

impl SqlHost for Host {
    fn prepare(&mut self, _: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
        unreachable!()
    }
    fn bind(&mut self, _: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
        unreachable!()
    }
    fn step(&mut self, _: StatementId) -> DbResult<StepOutcome> {
        unreachable!()
    }
    fn column(&self, _: StatementId, _: usize) -> DbResult<&Value> {
        unreachable!()
    }
    fn column_blob(&mut self, _: StatementId, _: usize) -> DbResult<Option<&[u8]>> {
        Err(DbError::new(
            ResultCode::MISUSE,
            "transaction test host has no SQL result rows",
        ))
    }
    fn reset(&mut self, _: StatementId) -> DbResult<()> {
        unreachable!()
    }
    fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
        unreachable!()
    }
    fn finalize(&mut self, _: StatementId) -> DbResult<()> {
        unreachable!()
    }
    fn changes(&self) -> i64 {
        unreachable!()
    }
    fn last_insert_rowid(&self) -> i64 {
        self.0
    }
    fn set_last_insert_rowid(&mut self, rowid: i64) {
        self.0 = rowid;
    }
    fn blob_open(&mut self, _: &[u8], _: &[u8], _: &[u8], _: i64, _: BlobMode) -> DbResult<BlobId> {
        unreachable!()
    }
    fn blob_reopen(&mut self, _: BlobId, _: i64) -> DbResult<()> {
        unreachable!()
    }
    fn blob_size(&self, _: BlobId) -> DbResult<usize> {
        unreachable!()
    }
    fn blob_read(&mut self, _: BlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
        unreachable!()
    }
    fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
        unreachable!()
    }
    fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
        unreachable!()
    }
}

#[derive(Debug, PartialEq, Eq)]
enum StorageCall {
    Reset,
    Sync,
    Rollback { config_invalidated: bool },
}

#[derive(Default)]
struct Storage {
    failure: Option<DbError>,
    rollback_started: Rc<Cell<bool>>,
}

impl Fts5StorageHooks<Vec<StorageCall>> for Storage {
    fn reset(
        &mut self,
        index: &mut Vec<StorageCall>,
        _: &mut Fts5Config,
        _: &mut dyn SqlHost,
    ) -> DbResult<()> {
        index.push(StorageCall::Reset);
        self.failure.take().map_or(Ok(()), Err)
    }
    fn sync(
        &mut self,
        index: &mut Vec<StorageCall>,
        _: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        index.push(StorageCall::Sync);
        host.set_last_insert_rowid(50);
        self.failure.take().map_or(Ok(()), Err)
    }
    fn rollback(
        &mut self,
        index: &mut Vec<StorageCall>,
        config: &mut Fts5Config,
        _: &mut dyn SqlHost,
    ) -> DbResult<()> {
        self.rollback_started.set(true);
        index.push(StorageCall::Rollback {
            config_invalidated: config.settings.page_size.is_none(),
        });
        self.failure.take().map_or(Ok(()), Err)
    }
}

fn table() -> Fts5Table<Vec<StorageCall>, Storage> {
    let mut config = Fts5Config::new(b"main".to_vec(), b"docs".to_vec());
    config.settings.page_size = Some(Fts5Settings::DEFAULT_PAGE_SIZE);
    Fts5Table::new(config, Vec::new(), Storage::default())
}

fn cursor(plan: Fts5Plan) -> Fts5CursorState {
    Fts5CursorState {
        plan: Some(plan),
        ..Fts5CursorState::default()
    }
}

fn write_error() -> DbError {
    DbError::new(ResultCode(778), "shadow-table write failed")
}

#[test]
fn retained_tokenizer_can_move_between_threads_without_sync() {
    struct Factory;
    struct Tokenizer(Cell<u8>);

    impl Fts5TokenizerFactory for Factory {
        fn create(&self, _: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
            Ok(Box::new(Tokenizer(Cell::new(0))))
        }
    }

    impl Fts5Tokenizer for Tokenizer {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            let calls = self.0.get() + 1;
            self.0.set(calls);
            emit(Fts5Token {
                text: &[calls],
                start: 0,
                end: input.text.len(),
                flags: 0,
            })
        }
    }

    let tokenize = |tokenizer: &dyn Fts5Tokenizer, calls| {
        let input = Fts5TokenizeInput {
            mode: Fts5TokenizeMode::Document,
            text: b"x",
            locale: None,
        };
        assert_eq!(
            tokenizer.tokenize(input, &mut |token| {
                assert_eq!(token.text, &[calls]);
                Ok(ControlFlow::Break(()))
            }),
            Ok(ControlFlow::Break(()))
        );
    };
    let instance = Factory.create(&[]).unwrap();
    tokenize(instance.as_ref(), 1);
    std::thread::spawn(move || tokenize(instance.as_ref(), 2))
        .join()
        .unwrap();
}

#[test]
fn begin_propagates_reset_error_without_open_cursors() {
    let mut table = table();
    let mut host = Host(0);
    let error = DbError::new(ResultCode(266), "shadow-table read failed");
    table.storage.failure = Some(error.clone());

    assert_eq!(table.transaction(Begin, &mut host, []), Err(error));
    assert_eq!(table.index, [StorageCall::Reset]);
}

#[test]
fn begin_skips_reset_with_open_cursors_and_sync_trips_only_match() {
    let mut table = table();
    let mut host = Host(i64::MIN);
    let mut cursors = [
        cursor(Fts5Plan::Match),
        cursor(Fts5Plan::Source),
        cursor(Fts5Plan::SortedMatch),
        cursor(Fts5Plan::Scan),
    ];
    table.transaction(Begin, &mut host, []).unwrap();
    table.transaction(Begin, &mut host, &mut cursors).unwrap();
    assert_eq!(table.index, [StorageCall::Reset]);

    let error = write_error();
    table.storage.failure = Some(error.clone());
    assert_eq!(table.transaction(Sync, &mut host, &mut cursors), Err(error));
    assert!(cursors[0].needs_reseek);
    assert!(cursors[1..].iter().all(|cursor| !cursor.needs_reseek));
    assert_eq!(host.0, i64::MIN);

    table.transaction(Sync, &mut host, &mut cursors).unwrap();
    table.transaction(Commit, &mut host, &mut cursors).unwrap();
    assert_eq!(host.0, i64::MIN);
    assert_eq!(
        table.index,
        [StorageCall::Reset, StorageCall::Sync, StorageCall::Sync]
    );
}

#[test]
fn savepoint_barrier_changes_only_after_a_successful_flush() {
    let mut table = table();
    let mut host = Host(7);
    let depth = i32::MAX;
    table.transaction(Begin, &mut host, []).unwrap();
    table
        .transaction(
            Savepoint {
                index: depth,
                error_scope_active: true,
            },
            &mut host,
            [],
        )
        .unwrap();
    table.transaction(RollbackTo(depth), &mut host, []).unwrap();
    assert_eq!(table.index, [StorageCall::Reset]);

    let save = Savepoint {
        index: depth,
        error_scope_active: false,
    };
    table.storage.failure = Some(write_error());
    assert_eq!(table.transaction(save, &mut host, []), Err(write_error()));
    table.transaction(RollbackTo(depth), &mut host, []).unwrap();
    assert_eq!(table.index, [StorageCall::Reset, StorageCall::Sync]);

    table.transaction(save, &mut host, []).unwrap();
    table.transaction(Release(depth), &mut host, []).unwrap();
    table.storage.failure = Some(write_error());
    assert_eq!(
        table.transaction(Release(depth - 1), &mut host, []),
        Err(write_error())
    );
    table
        .transaction(Release(depth - 1), &mut host, [])
        .unwrap();
    let mut active = cursor(Fts5Plan::Match);
    table
        .transaction(RollbackTo(depth - 1), &mut host, [&mut active])
        .unwrap();
    assert!(active.needs_reseek);
    assert!(table.config.settings.page_size.is_some());
    table
        .transaction(RollbackTo(depth - 2), &mut host, [])
        .unwrap();
    assert_eq!(
        &table.index[1..],
        [
            StorageCall::Sync,
            StorageCall::Sync,
            StorageCall::Sync,
            StorageCall::Sync,
            StorageCall::Rollback {
                config_invalidated: true
            }
        ]
    );
}

#[test]
fn rollback_to_propagates_error_after_tripping_cursors_and_invalidating_config() {
    let mut table = table();
    let mut host = Host(0);
    table
        .transaction(
            Savepoint {
                index: 1,
                error_scope_active: false,
            },
            &mut host,
            [],
        )
        .unwrap();
    let error = write_error();
    table.storage.failure = Some(error.clone());
    let mut active = cursor(Fts5Plan::Match);
    let mut scan = cursor(Fts5Plan::Scan);
    let rollback_started = Rc::clone(&table.storage.rollback_started);
    let cursors = [&mut active, &mut scan].into_iter().inspect(|_| {
        assert!(
            !rollback_started.get(),
            "rollback hook ran before cursor trip"
        );
    });

    assert_eq!(
        table.transaction(RollbackTo(1), &mut host, cursors),
        Err(error)
    );
    assert!(active.needs_reseek);
    assert!(!scan.needs_reseek);
    assert_eq!(
        table.index,
        [
            StorageCall::Sync,
            StorageCall::Rollback {
                config_invalidated: true
            }
        ]
    );
    assert_eq!(table.config.settings.page_size, None);
}

#[test]
fn tokenizer_failure_latches_until_full_rollback_even_on_rollback_error() {
    let mut table = table();
    let mut host = Host(0);
    let mut active = cursor(Fts5Plan::Match);

    table
        .finish_update(true, Ok(()))
        .expect("successful update does not poison table");
    assert_eq!(
        table.finish_update::<()>(false, Err(write_error())),
        Err(write_error())
    );
    table.check_tokenizer_error().unwrap();

    let failure = DbError::from_bytes(ResultCode(778), vec![0xff, b'!']);
    assert_eq!(
        table.finish_update::<()>(true, Err(failure.clone())),
        Err(failure)
    );
    let blocked = DbError::new(ResultCode::ERROR, "fts5 tokenizer error");
    assert_eq!(
        table.transaction(Sync, &mut host, [&mut active]),
        Err(blocked.clone())
    );
    assert!(!active.needs_reseek);
    assert!(table.index.is_empty());

    table
        .transaction(RollbackTo(-1), &mut host, [&mut active])
        .unwrap();
    assert_eq!(table.check_tokenizer_error(), Err(blocked));
    assert!(active.needs_reseek);

    table.config.settings.page_size = Some(Fts5Settings::DEFAULT_PAGE_SIZE);
    table.storage.failure = Some(write_error());
    assert_eq!(
        table.transaction(Rollback, &mut host, [&mut active]),
        Err(write_error())
    );
    assert_eq!(
        table.index,
        [
            StorageCall::Rollback {
                config_invalidated: true
            },
            StorageCall::Rollback {
                config_invalidated: false
            }
        ]
    );
    assert!(table.config.settings.page_size.is_none());
    table.check_tokenizer_error().unwrap();
}
