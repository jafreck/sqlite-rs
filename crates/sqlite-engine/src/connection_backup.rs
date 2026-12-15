use super::{
    c_bytes, clear_schema, clear_tree_schema, copy_bytes, misuse, report,
    sqlite3_leave_mutex_and_close_zombie, sqlite3_temp_in_memory, Connection, ConnectionLifecycle,
};
use core::mutex::MutexHandle;
use core::sqliteint::{
    BusyHandler, ConnectionFlags, ConnectionId, DbError, DbFlags, DbId, DbResult, OpenState,
    ResultCode,
};
use storage::backup::{Backup, BackupEndpoint, BackupOptions, BackupStep};
use storage::btmutex::{BtreeGuard, BtreeId};
use storage::btree::{mutation, transaction, Btree, TransactionState};
use vm::vdbeaux::part_02::StatementExpiration;

/// The caller supplies the same connection owners to each operation. Logical
/// pins keep both owners' databases open after close_v2 until finish.
/// Do not use the destination for other database operations during the copy.
#[must_use = "finish the backup on its original connections"]
pub struct ConnectionBackup {
    backup: Backup,
    source: ConnectionId,
    destination: ConnectionId,
    source_tree: BtreeId,
    destination_name: Vec<u8>,
    destination_tree: Option<BtreeId>,
}

fn with_pair<T>(
    destination: &mut Connection,
    source: &mut Connection,
    run: impl FnOnce(&mut Connection, &mut Connection) -> T,
) -> T {
    let (first, second) = if destination.id.0 < source.id.0 {
        (&destination.admission, &source.admission)
    } else {
        (&source.admission, &destination.admission)
    };
    let (first, second) = (first.clone(), second.clone());
    let _first = first.as_ref().map(MutexHandle::lock);
    let _second = second.as_ref().map(MutexHandle::lock);
    run(destination, source)
}

fn unknown_database(name: &[u8]) -> DbError {
    match crate::legacy::join_sql(&[b"unknown database ", c_bytes(name)]) {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message),
        Err(error) => error,
    }
}

fn find_open_database(db: &Connection, name: &[u8]) -> DbResult<usize> {
    db.find_db_name(name)
        .map(DbId::index)
        .filter(|&index| db.trees[index].is_some())
        .ok_or_else(|| unknown_database(name))
}

fn open_backup_database(db: &mut Connection, name: &[u8]) -> DbResult<usize> {
    if db.find_db_name(name) == Some(DbId::TEMP) {
        db.open_temp_database()?;
    }
    find_open_database(db, name)
}

fn tree_index(db: &Connection, id: BtreeId) -> Option<usize> {
    db.trees
        .iter()
        .position(|tree| tree.as_ref().is_some_and(|tree| tree.id() == id))
}

fn next_pin_count(db: &Connection) -> DbResult<usize> {
    db.extra_backup_pins
        .checked_add(1)
        .ok_or_else(|| DbError::new(ResultCode::FULL, "too many active backups"))
}

impl ConnectionBackup {
    pub fn init(
        destination: &mut Connection,
        destination_name: &[u8],
        source: &mut Connection,
        source_name: &[u8],
    ) -> DbResult<Self> {
        with_pair(destination, source, |destination, source| {
            let result = (|| {
                if destination.state != OpenState::Open || source.state != OpenState::Open {
                    return Err(misuse("backup requires two open connections"));
                }
                let source_pins = next_pin_count(source)?;
                let destination_pins = next_pin_count(destination)?;
                let destination_name = copy_bytes(c_bytes(destination_name))?;
                let dest_index = open_backup_database(destination, &destination_name);
                // SQLite looks up both endpoints, with the source diagnostic taking precedence.
                let src_index = open_backup_database(source, source_name)?;
                let dest_index = dest_index?;
                let src = source.trees[src_index]
                    .as_mut()
                    .expect("open backup source");
                let dst = destination.trees[dest_index]
                    .as_mut()
                    .expect("open backup destination");
                let source_tree = src.id();
                let backup = Backup::init(
                    BackupEndpoint {
                        tree: src,
                        locks: &source.locks,
                    },
                    BackupEndpoint {
                        tree: dst,
                        locks: &destination.locks,
                    },
                )?;
                source.extra_backup_pins = source_pins;
                destination.extra_backup_pins = destination_pins;
                Ok(Self {
                    backup,
                    source: source.id,
                    destination: destination.id,
                    source_tree,
                    destination_name,
                    destination_tree: None,
                })
            })();
            result
                .inspect_err(|error| destination.set_error(error.code, Some(error.message_bytes())))
        })
    }

    fn check_pair(&self, destination: &Connection, source: &Connection) -> DbResult<usize> {
        if self.destination != destination.id || self.source != source.id {
            return Err(misuse("backup used with the wrong connections"));
        }
        tree_index(source, self.source_tree)
            .ok_or_else(|| misuse("pinned backup source is missing"))
    }

    pub fn remaining(&self) -> u32 {
        self.backup.remaining()
    }

    pub fn pagecount(&self) -> u32 {
        self.backup.pagecount()
    }

    pub fn step(
        &mut self,
        destination: &mut Connection,
        source: &mut Connection,
        pages: i32,
        host: &mut impl ConnectionLifecycle,
    ) -> DbResult<BackupStep> {
        self.step_with_schema_reset(destination, source, pages, host, &mut false)
    }

    pub(crate) fn step_with_schema_reset(
        &mut self,
        destination: &mut Connection,
        source: &mut Connection,
        pages: i32,
        host: &mut impl ConnectionLifecycle,
        reset: &mut bool,
    ) -> DbResult<BackupStep> {
        with_pair(destination, source, |destination, source| {
            let src_index = self.check_pair(destination, source)?;
            let dest_index = match self.destination_tree {
                Some(id) => tree_index(destination, id)
                    .ok_or_else(|| misuse("locked backup destination is missing")),
                None => find_open_database(destination, &self.destination_name),
            };
            let destination_savepoints = destination
                .savepoints
                .len()
                .checked_sub(usize::from(destination.transaction_savepoint))
                .ok_or_else(|| misuse("backup destination has an invalid savepoint stack"))?;
            if mutation::transaction_state(source.trees[src_index].as_ref())
                == TransactionState::None
            {
                source.busy.reset();
            }
            if self.destination_tree.is_none() && dest_index.is_ok() {
                destination.busy.reset();
            }
            let deferred = host.schema_reset_deferred();
            let mut reset_schema = |tree: &Btree, guard: &BtreeGuard<'_>| {
                *reset = true;
                if let Err(error) = clear_tree_schema(tree, guard, deferred, host) {
                    report(&error);
                }
                if let Err(error) = clear_schema(&mut destination.temp_schema, deferred, host) {
                    report(&error);
                }
                StatementExpiration::expire_all(&mut destination.statements, false);
                destination
                    .db_flags
                    .remove(DbFlags::SCHEMA_CHANGE.union(DbFlags::SCHEMA_KNOWN_OK));
            };
            let endpoint = match &dest_index {
                Ok(index) => Ok(BackupEndpoint {
                    tree: destination.trees[*index]
                        .as_mut()
                        .expect("open backup destination"),
                    locks: &destination.locks,
                }),
                Err(error) => Err(error.clone()),
            };
            let result = self.backup.step(
                BackupEndpoint {
                    tree: source.trees[src_index]
                        .as_mut()
                        .expect("pinned backup source"),
                    locks: &source.locks,
                },
                endpoint,
                pages,
                BackupOptions {
                    source: begin_options(source.flags, source.temp_store, 0, &mut source.busy),
                    destination: begin_options(
                        destination.flags,
                        destination.temp_store,
                        destination_savepoints,
                        &mut destination.busy,
                    ),
                    keep_source_read: source.read_statements > 1,
                    keep_destination_read: destination.read_statements > 1,
                    reset_destination_schema: Some(&mut reset_schema),
                },
            );
            if let Ok(index) = dest_index {
                let dst = destination.trees[index].as_ref();
                // A failed copy can leave the destination write transaction open.
                if result.is_ok()
                    || *reset
                    || mutation::transaction_state(dst) == TransactionState::Write
                {
                    self.destination_tree = dst.map(Btree::id);
                }
                if *reset {
                    {
                        // The storage copy no longer holds the source's B-tree admission.
                        let guard = destination.locks.enter_all();
                        for (other, tree) in destination.trees.iter().enumerate() {
                            if let Some(tree) = tree.as_ref().filter(|_| other != index) {
                                if let Err(error) = clear_tree_schema(tree, &guard, deferred, host)
                                {
                                    report(&error);
                                }
                            }
                        }
                    }
                    host.unlock_pending_vtabs();
                    if !deferred {
                        destination.collapse_detached_slots();
                    }
                }
            } else if let Err(error) = dest_index {
                if result.as_ref().is_err_and(|failure| *failure == error) {
                    destination.set_error(error.code, Some(error.message_bytes()));
                }
            }
            result
        })
    }

    /// Cleanup consumes the handle even if the last step failed. A wrong pair
    /// is rejected before taking the handle so its owners can still finish it.
    pub fn finish(
        handle: &mut Option<Self>,
        destination: &mut Connection,
        source: &mut Connection,
        destination_host: &mut impl ConnectionLifecycle,
        source_host: &mut impl ConnectionLifecycle,
    ) -> DbResult<()> {
        let live = handle.is_some();
        let result = Self::release(handle, destination, source);
        if live && handle.is_none() {
            sqlite3_leave_mutex_and_close_zombie(destination, destination_host);
            sqlite3_leave_mutex_and_close_zombie(source, source_host);
        }
        result
    }

    pub(crate) fn release(
        handle: &mut Option<Self>,
        destination: &mut Connection,
        source: &mut Connection,
    ) -> DbResult<()> {
        if handle.is_none() {
            return Ok(());
        }
        with_pair(destination, source, |destination, source| {
            let backup = handle.as_ref().expect("backup is still live");
            let src_index = backup.check_pair(destination, source)?;
            let src = source.trees[src_index]
                .as_mut()
                .expect("pinned backup source");
            drop(src.enter(&source.locks)?);
            let dst = backup
                .destination_tree
                .map(|id| {
                    tree_index(destination, id)
                        .ok_or_else(|| misuse("locked backup destination is missing"))
                })
                .transpose()?;
            let dst = dst
                .map(|index| {
                    let tree = destination.trees[index]
                        .as_mut()
                        .expect("locked backup destination");
                    drop(tree.enter(&destination.locks)?);
                    Ok::<_, DbError>(BackupEndpoint {
                        tree,
                        locks: &destination.locks,
                    })
                })
                .transpose()?;
            let backup = handle.take().expect("backup is still live");
            let result = backup.backup.finish_with_read_retention(
                BackupEndpoint {
                    tree: src,
                    locks: &source.locks,
                },
                dst,
                destination.read_statements > 1,
            );
            source.extra_backup_pins -= 1;
            destination.extra_backup_pins -= 1;
            destination.set_error(
                result
                    .as_ref()
                    .err()
                    .map_or(ResultCode::OK, |error| error.code),
                None,
            );
            result
        })
    }
}

fn begin_options(
    flags: ConnectionFlags,
    temp_store: u8,
    savepoints: usize,
    busy: &mut BusyHandler,
) -> transaction::BeginOptions<'_> {
    transaction::BeginOptions {
        savepoints,
        journal_in_memory: sqlite3_temp_in_memory(temp_store),
        reset_database: flags.contains(ConnectionFlags::RESET_DATABASE),
        writable_schema: flags.contains(ConnectionFlags::WRITE_SCHEMA),
        busy: Some(busy),
        ..Default::default()
    }
}
