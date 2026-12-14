use super::{ConnectionRuntime, OpenState};
use compiler::CompileHost;
use core::sqliteint::*;
use core::vdbemem::{value_from_expr, ValueEnvironment, ValueSettings};
use std::cell::RefCell;
use storage::btmutex::BtreeGuard;
use vm::exec::transaction_cursor::{ChangeSite, PreUpdateInput, PreUpdateInsert, PreUpdateRecord};
use vm::vdbeapi::{PreUpdateColumn, PreUpdateRow, PreUpdateRows, PreUpdateSide};
use vm::vdbeaux::part_02::{preupdate_hook, PreUpdateChange, PreUpdateKey};

/// Session capture and apply use these ports without an engine dependency on
/// the session implementation or any foreign callback types.
pub struct RuntimeSessionScope<'a> {
    runtime: &'a mut ConnectionRuntime,
}

impl ConnectionRuntime {
    pub fn with_session_scope<T>(
        &mut self,
        run: impl FnOnce(&mut RuntimeSessionScope<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.admit(|runtime| {
            if runtime.db.state != OpenState::Open {
                let error = DbError::new(ResultCode::MISUSE, "session requires an open connection");
                super::super::report(&error);
                return Err(error);
            }
            run(&mut RuntimeSessionScope { runtime })
        })
    }
}

impl RuntimeSessionScope<'_> {
    pub fn sql(&mut self) -> &mut dyn SqlHost {
        self.runtime
    }

    /// Session capture shares SQLite's single preupdate registration.
    pub fn replace_preupdate_hook(&mut self, hook: Option<PreUpdateHook>) -> Option<PreUpdateHook> {
        super::super::sqlite3_preupdate_hook(&mut self.runtime.db, hook)
    }

    /// Look up a table without preparing SQL or invoking the SQL authorizer.
    pub fn table_exists(&mut self, database: &[u8], table: &[u8]) -> DbResult<bool> {
        let Some(db) = self.runtime.db.find_db_name(database) else {
            return Ok(false);
        };
        crate::prepare::sqlite3_init(self.runtime)?;
        let schema = CompileHost::schema(self.runtime, db)?.schema;
        match schema.tables.find(table) {
            Some(id) => Ok(!self.runtime.table(*id)?.is_view()),
            None => Ok(false),
        }
    }
}

impl ValueEnvironment for ConnectionRuntime {
    fn value_settings(&self) -> ValueSettings {
        ConnectionRuntime::value_settings(self)
    }

    fn connection_encoding(&self) -> Encoding {
        self.db.collations.encoding()
    }

    fn value_memory(&self) -> Option<core::malloc::ConnectionMemory> {
        Some(self.db.memory().memory())
    }
}

fn invalid_preupdate(message: &'static str) -> DbError {
    DbError::new(ResultCode::CORRUPT, message)
}

fn expand_record(bytes: &[u8], zero_tail: usize) -> DbResult<Vec<u8>> {
    let len = bytes
        .len()
        .checked_add(zero_tail)
        .ok_or_else(super::out_of_memory)?;
    let mut record = Vec::new();
    record.try_reserve_exact(len)?;
    record.extend_from_slice(bytes);
    record.resize(len, 0);
    Ok(record)
}

impl ConnectionRuntime {
    pub(super) fn emit_preupdate(
        &self,
        site: &ChangeSite,
        guard: &BtreeGuard<'_>,
        old: Option<PreUpdateRecord<'_>>,
        new: Option<PreUpdateInput<'_>>,
    ) -> DbResult<()> {
        let Some(hook) = self.db.hooks.pre_update.clone() else {
            return Ok(());
        };
        let table = self.table(site.table)?;
        let database = &self.db.databases[site.database.index()].schema_name;
        let count = u16::try_from(table.columns.len())
            .map_err(|_| invalid_preupdate("invalid preupdate table column count"))?;
        let key = if table.has_rowid() {
            None
        } else {
            let mut primary = None;
            for id in &table.indexes {
                let index = self.index(*id)?;
                if index.is_primary_key() {
                    primary = Some(index);
                    break;
                }
            }
            Some(primary.ok_or_else(|| invalid_preupdate("missing preupdate primary index"))?)
        };
        let field_count = match key {
            Some(index) => u16::try_from(index.columns.len())
                .map_err(|_| invalid_preupdate("invalid preupdate primary index column count"))?,
            None => table.non_virtual_columns,
        };
        let encoding = self.connection_encoding();
        let info = KeyInfo::PreUpdate {
            encoding,
            key_fields: field_count,
        };
        let mut defaults = Vec::new();
        let mut columns = Vec::new();
        defaults.try_reserve_exact(usize::from(count))?;
        columns.try_reserve_exact(usize::from(count))?;
        for column in &table.columns {
            defaults.push(column.default_index.map(|index| {
                move || {
                    let TableKind::Ordinary { defaults, .. } = &table.kind else {
                        return Err(invalid_preupdate(
                            "preupdate default is not on an ordinary table",
                        ));
                    };
                    let expr = defaults
                        .0
                        .get(usize::from(index.get() - 1))
                        .ok_or_else(|| {
                            invalid_preupdate("preupdate default index is out of range")
                        })?;
                    value_from_expr(self, Some(&expr.expr), encoding, column.affinity)?
                        .ok_or_else(|| invalid_preupdate("invalid preupdate default value"))
                }
            }));
        }
        let mut storage_slot = 0u16;
        for (index, column) in (0..count).zip(&table.columns) {
            let slot = if column.flags.contains(ColumnFlags::VIRTUAL) {
                None
            } else {
                let slot = storage_slot;
                storage_slot += 1;
                Some(slot)
            };
            let packed_slot = if let Some(key) = key {
                key.columns
                    .iter()
                    .position(|column| *column == IndexedColumn::Column(index))
                    .and_then(|position| u16::try_from(position).ok())
            } else {
                slot
            };
            columns.push(PreUpdateColumn {
                old_slot: packed_slot,
                new_slot: if site.operation == ChangeOp::Update {
                    slot
                } else {
                    packed_slot
                },
                real_affinity: column.affinity == Affinity::Real,
                old_default: defaults[usize::from(index)]
                    .as_ref()
                    .map(|evaluate| evaluate as &dyn Fn() -> DbResult<Value>),
            });
        }
        let old = old.map(RefCell::new);
        let read_old = || {
            old.as_ref()
                .ok_or_else(|| invalid_preupdate("missing preupdate old row"))?
                .try_borrow_mut()
                .map_err(|_| DbError::new(ResultCode::MISUSE, "recursive preupdate old row read"))?
                .read((self.tree(site.database)?, guard))
        };
        let (new_row, packed) = match new {
            Some(PreUpdateInput::Record(bytes, zeros)) => (None, Some((bytes, zeros))),
            Some(PreUpdateInput::Columns(registers)) => (Some(registers), None),
            None => (None, None),
        };
        let read_new = || {
            let (bytes, zeros) =
                packed.ok_or_else(|| invalid_preupdate("missing preupdate new row"))?;
            expand_record(bytes, zeros)
        };
        let new = new_row
            .map(PreUpdateRow::UpdatedColumns)
            .or_else(|| packed.map(|_| PreUpdateRow::Packed(&read_new)));
        let rows = PreUpdateRows {
            columns: &columns,
            rowid_alias: table.integer_primary_key_column,
            old: old.as_ref().map(|_| {
                PreUpdateSide::new(
                    PreUpdateRow::Packed(&read_old),
                    &info,
                    field_count,
                    site.old_rowid,
                    count,
                )
            }),
            new: new.map(|row| PreUpdateSide::new(row, &info, field_count, site.new_rowid, count)),
        };
        let rowid = |id: Option<i64>| match (table.has_rowid(), id) {
            (_, Some(id)) => Ok(id),
            (false, None) => Ok(0), // The VM helper hides both keys for WITHOUT ROWID.
            (true, None) => Err(invalid_preupdate("missing preupdate rowid")),
        };
        let key = match site.operation {
            ChangeOp::Insert => PreUpdateKey::Insert(rowid(site.new_rowid)?),
            ChangeOp::Delete => PreUpdateKey::Delete(rowid(site.old_rowid)?),
            ChangeOp::Update => PreUpdateKey::Update {
                old: rowid(site.old_rowid)?,
                new: rowid(site.new_rowid)?,
            },
        };
        preupdate_hook(
            &hook,
            database,
            table,
            PreUpdateChange {
                key,
                trigger_depth: u32::try_from(site.trigger_depth)
                    .map_err(|_| invalid_preupdate("invalid preupdate trigger depth"))?,
                blob_write_column: None,
                values: &rows,
            },
        )
    }

    pub(super) fn emit_preupdate_insert(&self, insert: &PreUpdateInsert<'_>) -> DbResult<()> {
        let Some(hook) = self.db.hooks.pre_update.clone() else {
            return Ok(());
        };
        let mut columns = Vec::new();
        columns.try_reserve_exact(usize::from(insert.columns))?;
        columns.extend((0..insert.columns).map(|slot| PreUpdateColumn {
            old_slot: None,
            new_slot: Some(slot),
            real_affinity: false,
            old_default: None,
        }));
        let info = KeyInfo::PreUpdate {
            encoding: self.connection_encoding(),
            key_fields: insert.columns,
        };
        let read = || expand_record(insert.record, insert.zero_tail);
        let rows = PreUpdateRows {
            columns: &columns,
            rowid_alias: None,
            old: None,
            new: Some(PreUpdateSide::new(
                PreUpdateRow::Packed(&read),
                &info,
                insert.columns,
                Some(insert.rowid),
                insert.columns,
            )),
        };
        hook(PreUpdate {
            op: ChangeOp::Insert,
            database: &self.db.databases[insert.database.index()].schema_name,
            table: insert.table,
            old_rowid: Some(insert.rowid),
            new_rowid: Some(insert.rowid),
            column_count: insert.columns,
            trigger_depth: u32::try_from(insert.trigger_depth)
                .map_err(|_| invalid_preupdate("invalid preupdate trigger depth"))?,
            blob_write_column: None,
            values: &rows,
        });
        Ok(())
    }
}
