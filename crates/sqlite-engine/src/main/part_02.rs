//! Connection metadata, filename utilities, and test controls from `main.c`.

#![forbid(unsafe_code)]

use std::any::Any;
use std::borrow::Cow;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use compiler::pragma::descriptors::sqlite3_get_boolean;
use core::ctime::compile_options;
use core::fault::{benign_malloc_hooks, BenignMallocHook};
use core::global::{
    SQLITE3_CONFIG, SQLITE3_CTYPE_MAP, SQLITE3_PENDING_BYTE, SQLITE3_STR_BINARY,
    SQLITE3_TREE_TRACE, SQLITE3_WHERE_TRACE,
};
use core::malloc::{sqlite3_free, sqlite3_malloc64, Allocation, DbMemory};
use core::mutex::MutexHandle;
use core::printf::{sqlite3_log, PrintfArg};
use core::random::{prng_restore_state, prng_save_state, sqlite3_randomness};
use core::sqliteint::{
    BtreeId, BusyHandler, CollSeq, ColumnFlags, ConflictAction, ConnectionFlags, ConnectionView, Db,
    DbError, DbFlags, DbId, DbMask, DbResult, Encoding, FaultHook, FuncDestructor, FunctionContext,
    ImposterMode, IntegerParse, LocaltimeHook, ResultCode, SchemaInitInfo, SchemaLoadState,
    StatementId, Table, TableFlags,
    SQLITE_UTF16NATIVE,
};
use core::util::{
    atof, column_type, dec_or_hex_to_i64, error_with_msg, fault_sim, log_est, log_est_from_double,
    log_est_to_int, strlen30, ConnectionError,
};
use core::vdbemem::{ByteLength, ByteSource, Mem, ValueFloatDigits, ValueSettings};
use functions::func::SQLITE_SOURCE_ID;
use storage::bitvec::bitvec_builtin_test_mut;
use storage::btmutex::{BtreeGuard, BtreeLocks};
use storage::btree::{mutation, transaction, Btree};
use storage::pager::{JournalFileIdentity, PagerFileIdentity, PagerFilenames};
use vfs::os::{os_sleep, vfs_find, FileControl, Vfs};
use vm::vdbeaux::part_02::StatementExpiration;

fn c_bytes(text: &[u8]) -> &[u8] {
    &text[..text.iter().position(|&b| b == 0).unwrap_or(text.len())]
}

pub(crate) fn copy_bytes(text: &[u8]) -> DbResult<Vec<u8>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(text.len())?;
    buffer.extend_from_slice(text);
    Ok(buffer)
}

fn no_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn allocate(bytes: usize) -> DbResult<Allocation> {
    sqlite3_malloc64(bytes as u64)?.ok_or_else(no_memory)
}

pub trait CollationRegistration {
    fn register(&mut self, sequence: CollSeq) -> DbResult<()>;
}

pub type CollationFactory =
    Arc<dyn Fn(&mut dyn CollationRegistration, Encoding, &[u8]) + Send + Sync>;

#[derive(Clone)]
enum Factory {
    Utf8(CollationFactory),
    Utf16(CollationFactory),
}

/// One factory per connection. The snapshot permits registration from a callback.
#[derive(Default)]
pub struct CollationNeeded(Mutex<Option<Factory>>);

impl CollationNeeded {
    fn replace(&self, factory: Option<Factory>) -> ResultCode {
        let previous = std::mem::replace(&mut *self.0.lock().expect("collation factory"), factory);
        drop(previous);
        ResultCode::OK
    }

    /// Only preparation of the callback name can fail; registration errors
    /// are returned to the callback through the connection port.
    /// UTF-16 callbacks receive a name in native byte order but are asked to
    /// register for the connection encoding, not the requested encoding.
    pub fn call(
        &self,
        registration: &mut dyn CollationRegistration,
        requested: Encoding,
        connection: Encoding,
        name: &[u8],
        memory: &DbMemory,
    ) -> DbResult<()> {
        let factory = self.0.lock().expect("collation factory").clone();
        let name = c_bytes(name);
        match factory {
            Some(Factory::Utf8(callback)) => {
                let mut external = memory
                    .memory()
                    .allocate(name.len().checked_add(1).ok_or_else(no_memory)?)?;
                external.as_mut()[..name.len()].copy_from_slice(name);
                external.as_mut()[name.len()] = 0;
                callback(registration, requested, &external.as_ref()[..name.len()]);
                Ok(())
            }
            Some(Factory::Utf16(callback)) => {
                let mut external =
                    Mem::with_connection_encoding(ValueSettings::default(), Encoding::Utf8)
                        .with_memory(memory.memory());
                external.set_text(
                    Some(ByteSource::Transient(name)),
                    ByteLength::Exact(name.len()),
                )?;
                if let Some(text) = external.value_text(SQLITE_UTF16NATIVE)? {
                    callback(registration, connection, text);
                }
                Ok(())
            }
            None => Ok(()),
        }
    }
}

pub fn sqlite3_collation_needed(
    slot: &CollationNeeded,
    callback: Option<CollationFactory>,
) -> ResultCode {
    slot.replace(callback.map(Factory::Utf8))
}

pub fn sqlite3_collation_needed16(
    slot: &CollationNeeded,
    callback: Option<CollationFactory>,
) -> ResultCode {
    slot.replace(callback.map(Factory::Utf16))
}

pub type ClientValue = Arc<dyn Any + Send + Sync>;

struct ClientEntry {
    name: Allocation,
    value: ClientValue,
    destructor: Option<FuncDestructor>,
}

impl ClientEntry {
    fn name(&self) -> &[u8] {
        c_bytes(&self.name.as_ref()[CLIENT_DATA_HEADER_BYTES..])
    }
}

impl Drop for ClientEntry {
    fn drop(&mut self) {
        drop(self.destructor.take());
    }
}

// Three pointer-sized fields precede the inline string in SQLite's DbClientData.
const CLIENT_DATA_HEADER_BYTES: usize = 3 * size_of::<usize>();

/// The caller holds logical connection admission; no data guard crosses a callback.
#[derive(Default)]
pub struct ClientData(Mutex<Vec<ClientEntry>>);

impl Drop for ClientData {
    fn drop(&mut self) {
        self.clear();
    }
}

impl ClientData {
    fn set_with(
        &self,
        name: &[u8],
        value: Option<(ClientValue, Option<FuncDestructor>)>,
        allocate_name: impl FnOnce(usize) -> DbResult<Allocation>,
    ) -> DbResult<()> {
        let name = c_bytes(name);
        let mut incoming = value.map(|(value, destructor)| (destructor, value));
        let mut allocate_name = Some(allocate_name);
        let mut stored_name = None;
        loop {
            let mut entries = self.0.lock().expect("connection client data");
            if let Some(index) = entries.iter().position(|entry| entry.name() == name) {
                if let Some(destructor) = entries[index].destructor.take() {
                    // Replacement destructors can still look up the old value.
                    drop(entries);
                    drop(destructor);
                    continue;
                }
                if let Some((destructor, value)) = incoming.take() {
                    entries[index].destructor = destructor;
                    let old_value = std::mem::replace(&mut entries[index].value, value);
                    drop(entries);
                    drop(old_value);
                } else {
                    let entry = entries.remove(index);
                    drop(entries);
                    drop(entry);
                }
            } else if incoming.is_some() {
                let Some(allocation) = stored_name.take() else {
                    drop(entries);
                    let bytes = name
                        .len()
                        .checked_add(CLIENT_DATA_HEADER_BYTES + 1)
                        .ok_or_else(no_memory)?;
                    let mut allocation =
                        allocate_name.take().expect("name allocated at most once")(bytes)?;
                    let tail = &mut allocation.as_mut()[CLIENT_DATA_HEADER_BYTES..];
                    tail[..name.len()].copy_from_slice(name);
                    tail[name.len()] = 0;
                    stored_name = Some(allocation);
                    continue;
                };
                if let Err(error) = entries.try_reserve(1) {
                    drop(entries);
                    return Err(error.into());
                }
                let (destructor, value) = incoming.take().expect("new client data");
                entries.push(ClientEntry {
                    name: allocation,
                    value,
                    destructor,
                });
            }
            return Ok(());
        }
    }

    /// Drain newest-first when close is accepted, before marking the handle a zombie.
    pub fn clear(&self) {
        loop {
            let entry = self.0.lock().expect("connection client data").pop();
            let Some(entry) = entry else { break };
            drop(entry);
        }
    }
}

pub fn sqlite3_get_clientdata(data: &ClientData, name: &[u8]) -> Option<ClientValue> {
    let name = c_bytes(name);
    data.0
        .lock()
        .expect("connection client data")
        .iter()
        .find(|entry| entry.name() == name)
        .map(|entry| Arc::clone(&entry.value))
}

/// A destructor belongs to the non-null value. On insertion failure it runs immediately.
pub fn sqlite3_set_clientdata(
    data: &ClientData,
    name: &[u8],
    value: Option<(ClientValue, Option<FuncDestructor>)>,
) -> DbResult<()> {
    data.set_with(name, value, allocate)
}

pub const fn sqlite3_global_recover() -> ResultCode {
    ResultCode::OK
}

pub fn sqlite3_thread_cleanup() {}

pub const fn sqlite3_get_autocommit(connection: &ConnectionView<'_>) -> bool {
    connection.in_autocommit
}

pub fn report_error(code: ResultCode, line: i32, kind: &[u8]) -> ResultCode {
    sqlite3_log(
        code,
        b"%s at line %d of [%.10s]",
        &[
            PrintfArg::Text(Some(kind)),
            PrintfArg::Integer(i64::from(line)),
            PrintfArg::Text(Some(&SQLITE_SOURCE_ID.as_bytes()[20..])),
        ],
        &mut Default::default(),
    )
    .expect("fixed SQLite diagnostic format");
    code
}

pub fn corrupt_error(line: i32) -> ResultCode {
    report_error(ResultCode::CORRUPT, line, b"database corruption")
}

pub fn misuse_error(line: i32) -> ResultCode {
    report_error(ResultCode::MISUSE, line, b"misuse")
}

pub fn cantopen_error(line: i32) -> ResultCode {
    report_error(ResultCode::CANTOPEN, line, b"cannot open file")
}

pub fn sqlite3_compileoption_used(option: &[u8]) -> bool {
    let option = match option.split_at_checked(7) {
        Some((prefix, rest)) if prefix.eq_ignore_ascii_case(b"SQLITE_") => rest,
        _ => option,
    };
    let option = &option[..strlen30(Some(option))];
    compile_options().iter().any(|entry| {
        entry
            .as_bytes()
            .split_at_checked(option.len())
            .is_some_and(|(prefix, rest)| {
                // Same identifier-byte class used by the SQLite tokenizer.
                prefix.eq_ignore_ascii_case(option)
                    && rest
                        .first()
                        .is_none_or(|&b| SQLITE3_CTYPE_MAP[usize::from(b)] & 0x46 == 0)
            })
    })
}

pub fn sqlite3_compileoption_get(index: i32) -> Option<&'static str> {
    compile_options().get(usize::try_from(index).ok()?).copied()
}

pub fn sqlite3_extended_result_codes(memory: &mut DbMemory, on: bool) -> ResultCode {
    memory.set_extended_results(on);
    ResultCode::OK
}

fn sleep_with_vfs(ms: i32, lookup: DbResult<Option<Arc<dyn Vfs>>>) -> DbResult<i32> {
    // sqlite3_vfs_find reports initialization failure as an absent VFS.
    let Ok(Some(vfs)) = lookup else {
        return Ok(0);
    };
    let ms = ms.clamp(0, i32::MAX / 1000);
    let elapsed = os_sleep(vfs.as_ref(), Duration::from_millis(ms as u64));
    i32::try_from(elapsed.as_millis())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "VFS sleep result is out of range"))
}

pub fn sqlite3_sleep(ms: i32) -> DbResult<i32> {
    sleep_with_vfs(ms, vfs_find(None))
}

/// Packed bytes for an application-synthesized filename, including the leading
/// four zero bytes and the final two zero bytes. Offsets replace raw addresses.
#[derive(Debug)]
pub struct CreatedFilename {
    bytes: Allocation,
    length: usize,
    parameters: std::ops::Range<usize>,
    journal: usize,
    wal: usize,
}

impl CreatedFilename {
    pub const DATABASE_OFFSET: usize = 4;

    pub fn packed_bytes(&self) -> &[u8] {
        &self.bytes.as_ref()[..self.length]
    }

    pub fn name_offsets(&self) -> [usize; 3] {
        [Self::DATABASE_OFFSET, self.journal, self.wal]
    }
}

fn append_text(output: &mut [u8], offset: usize, text: &[u8]) -> usize {
    let text = c_bytes(text);
    let end = offset + text.len();
    output[offset..end].copy_from_slice(text);
    output[end] = 0;
    end + 1
}

pub fn sqlite3_create_filename(
    database: &[u8],
    journal: &[u8],
    wal: &[u8],
    parameters: &[(&[u8], &[u8])],
) -> DbResult<CreatedFilename> {
    if parameters.iter().any(|(key, _)| c_bytes(key).is_empty()) {
        return Err(DbError::new(
            misuse_error(line!() as i32),
            "URI parameter name is empty",
        ));
    }
    let texts = || {
        [database, journal, wal]
            .into_iter()
            .chain(parameters.iter().flat_map(|&(key, value)| [key, value]))
    };
    let length = texts()
        .try_fold(7usize, |length, text| {
            length.checked_add(c_bytes(text).len())?.checked_add(1)
        })
        .ok_or_else(no_memory)?;
    let mut bytes = allocate(length)?;
    let packed = &mut bytes.as_mut()[..length];
    packed[..CreatedFilename::DATABASE_OFFSET].fill(0);
    let start = append_text(packed, CreatedFilename::DATABASE_OFFSET, database);
    let end = parameters.iter().fold(start, |offset, &(key, value)| {
        let offset = append_text(packed, offset, key);
        append_text(packed, offset, value)
    });
    packed[end] = 0;
    let journal_offset = end + 1;
    let wal_offset = append_text(packed, journal_offset, journal);
    let tail = append_text(packed, wal_offset, wal);
    packed[tail..].fill(0);
    Ok(CreatedFilename {
        bytes,
        length,
        parameters: start..end,
        journal: journal_offset,
        wal: wal_offset,
    })
}

pub fn sqlite3_free_filename(filename: Option<CreatedFilename>) {
    sqlite3_free(filename.map(|filename| filename.bytes));
}

/// The safe equivalent of any of the three interior filename pointers.
#[derive(Clone, Copy)]
pub enum Filename<'a> {
    Created(&'a CreatedFilename),
    Pager(&'a PagerFilenames),
}

fn database_name(filename: Filename<'_>) -> &[u8] {
    match filename {
        Filename::Created(file) => {
            c_bytes(&file.packed_bytes()[CreatedFilename::DATABASE_OFFSET..])
        }
        Filename::Pager(file) => file.database().map_or(b"", |name| &name.path),
    }
}

impl<'a> Filename<'a> {
    fn parameters(self) -> impl Iterator<Item = (&'a [u8], &'a [u8])> {
        let (packed, params) = match self {
            Self::Created(file) => (&file.packed_bytes()[file.parameters.clone()], &[][..]),
            Self::Pager(file) => (
                &[][..],
                file.database().map_or(&[][..], |name| &name.parameters),
            ),
        };
        let mut fields = packed.split(|&b| b == 0);
        std::iter::from_fn(move || {
            let key = fields.next().filter(|key| !key.is_empty())?;
            Some((key, fields.next().expect("packed URI value")))
        })
        .chain(
            params
                .iter()
                .map(|(key, value)| (key.as_ref(), value.as_ref())),
        )
    }
}

pub fn sqlite3_filename_database(filename: Option<Filename<'_>>) -> Option<&[u8]> {
    filename.map(database_name)
}

pub fn sqlite3_filename_journal(filename: Option<Filename<'_>>) -> Option<&[u8]> {
    filename.map(|file| match file {
        Filename::Created(file) => c_bytes(&file.packed_bytes()[file.journal..]),
        Filename::Pager(file) => file
            .database()
            .and_then(|_| file.journal())
            .map_or(b"".as_slice(), |name| name.path.as_ref()),
    })
}

pub fn sqlite3_filename_wal(filename: Option<Filename<'_>>) -> Option<&[u8]> {
    filename.map(|file| match file {
        Filename::Created(file) => c_bytes(&file.packed_bytes()[file.wal..]),
        Filename::Pager(file) => file
            .database()
            .and_then(|_| file.wal())
            .map_or(b"".as_slice(), |name| name.path.as_ref()),
    })
}

pub fn sqlite3_uri_parameter<'a>(
    filename: Option<Filename<'a>>,
    key: Option<&[u8]>,
) -> Option<&'a [u8]> {
    let key = c_bytes(key?);
    filename?
        .parameters()
        .find_map(|(name, value)| (name == key).then_some(value))
}

pub fn sqlite3_uri_key(filename: Option<Filename<'_>>, index: i32) -> Option<&[u8]> {
    filename?
        .parameters()
        .nth(usize::try_from(index).ok()?)
        .map(|(key, _)| key)
}

pub fn sqlite3_uri_boolean(
    filename: Option<Filename<'_>>,
    key: Option<&[u8]>,
    default: i32,
) -> bool {
    let default = default != 0;
    sqlite3_uri_parameter(filename, key)
        .map_or(default, |value| sqlite3_get_boolean(value, default))
}

pub fn sqlite3_uri_int64(filename: Option<Filename<'_>>, key: Option<&[u8]>, default: i64) -> i64 {
    match sqlite3_uri_parameter(filename, key).map(dec_or_hex_to_i64) {
        Some(IntegerParse::Exact(value)) => value,
        _ => default,
    }
}

/// The engine supplies admitted access to its slots and B-tree arena.
pub trait DatabaseLookup {
    fn databases(&self) -> &[Db];
    fn btree(&self, id: BtreeId) -> Option<&Btree>;
}

fn find_db_name(databases: &[Db], name: &[u8]) -> Option<usize> {
    let name = c_bytes(name);
    databases
        .iter()
        .enumerate()
        .rfind(|(index, slot)| {
            slot.schema_name.eq_ignore_ascii_case(name)
                || (*index == 0 && name.eq_ignore_ascii_case(b"main"))
        })
        .map(|(index, _)| index)
}

fn btree_id_for_name(databases: &[Db], name: Option<&[u8]>) -> Option<BtreeId> {
    let index = match name {
        None => 0,
        Some(name) => find_db_name(databases, name)?,
    };
    databases.get(index)?.btree
}

pub fn db_name_to_btree<'a>(db: &'a impl DatabaseLookup, name: Option<&[u8]>) -> Option<&'a Btree> {
    db.btree(btree_id_for_name(db.databases(), name)?)
}

pub fn sqlite3_db_name(db: &impl DatabaseLookup, index: i32) -> Option<&[u8]> {
    db.databases()
        .get(usize::try_from(index).ok()?)
        .map(|slot| slot.schema_name.as_ref())
}

/// A present handle with an empty public name represents memory or temp storage.
pub fn sqlite3_db_filename(
    db: &impl DatabaseLookup,
    name: Option<&[u8]>,
) -> DbResult<Option<Arc<PagerFilenames>>> {
    db_name_to_btree(db, name)
        .map(Btree::pager_filenames)
        .transpose()
}

pub fn sqlite3_db_readonly(db: &impl DatabaseLookup, name: Option<&[u8]>) -> i32 {
    db_name_to_btree(db, name).map_or(-1, |tree| i32::from(mutation::is_readonly(tree)))
}

pub trait FileControlHost: DatabaseLookup {
    fn file_control_admission(&self) -> Option<&MutexHandle>;
    fn btree_locks(&self) -> &BtreeLocks;
    fn busy_count(&self) -> i32;
    fn set_busy_count(&mut self, count: i32);

    /// Borrow the VFS target and the active connection's handler together.
    fn file_control_context(
        &mut self,
        id: BtreeId,
    ) -> Option<(&Btree, &BtreeLocks, Option<&mut BusyHandler>)> {
        Some((self.btree(id)?, self.btree_locks(), None))
    }
}

pub enum FileControlRequest<'a> {
    FilePointer(&'a mut Option<PagerFileIdentity>),
    VfsPointer(&'a mut Option<Arc<dyn Vfs>>),
    JournalPointer(&'a mut Option<JournalFileIdentity>),
    DataVersion(&'a mut u32),
    ReserveBytes(&'a mut i32),
    ResetCache,
    Vfs(FileControl<'a>),
}

pub fn sqlite3_file_control(
    db: &mut impl FileControlHost,
    name: Option<&[u8]>,
    request: FileControlRequest<'_>,
) -> DbResult<()> {
    let admission = db.file_control_admission().cloned();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let busy_count = matches!(&request, FileControlRequest::Vfs(_)).then(|| db.busy_count());
    let result = file_control_admitted(db, name, request);
    if let Some(count) = busy_count {
        db.set_busy_count(count);
    }
    result
}

fn file_control_admitted(
    db: &mut impl FileControlHost,
    name: Option<&[u8]>,
    request: FileControlRequest<'_>,
) -> DbResult<()> {
    let (tree, locks, busy) = btree_id_for_name(db.databases(), name)
        .and_then(|id| db.file_control_context(id))
        .ok_or_else(|| DbError::new(ResultCode::ERROR, "file control database is not open"))?;
    let guard = tree.enter(locks)?;
    match request {
        FileControlRequest::FilePointer(output) => {
            *output = Some(tree.database_file_identity(&guard)?)
        }
        FileControlRequest::VfsPointer(output) => *output = Some(tree.pager_vfs(&guard)?),
        FileControlRequest::JournalPointer(output) => {
            *output = Some(tree.journal_file_identity(&guard)?)
        }
        FileControlRequest::DataVersion(output) => {
            *output = mutation::pager_diagnostics(tree, &guard)?.data_version
        }
        FileControlRequest::ReserveBytes(value) => {
            let requested = u8::try_from(*value);
            *value = i32::from(transaction::requested_reserve(tree, &guard)?);
            if let Ok(requested) = requested {
                // SQLite records the requested reserve but does not return the
                // page-size change's status (e.g. on a fixed-size B-tree).
                let _ = transaction::set_page_size(tree, &guard, 0, Some(requested), false);
            }
        }
        FileControlRequest::ResetCache => mutation::clear_cache(tree, &guard)?,
        FileControlRequest::Vfs(control) => match busy {
            Some(busy) => tree.file_control_with_busy(&guard, control, busy)?,
            None => tree.file_control(&guard, control)?,
        },
    }
    Ok(())
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct TableColumnMetadata {
    pub declared_type: Option<Vec<u8>>,
    pub collation: Option<Vec<u8>>,
    pub not_null: bool,
    pub primary_key: bool,
    pub autoincrement: bool,
}

pub trait ColumnMetadataHost {
    fn init_schemas(&mut self, guard: &BtreeGuard<'_>) -> DbResult<()>;
    /// Unqualified names must use the normal TEMP, MAIN, attached search order.
    fn find_table(
        &self,
        guard: &BtreeGuard<'_>,
        table: &[u8],
        database: Option<&[u8]>,
    ) -> DbResult<Option<&Table>>;
    fn metadata_error_state(&mut self) -> (&mut DbMemory, &mut ConnectionError);
    fn last_system_error(&self) -> i32;
}

fn missing_column(table: &[u8], column: Option<&[u8]>) -> DbError {
    let column = column.unwrap_or_default();
    let mut message = Vec::new();
    let prefix = b"no such table column: ";
    let length = prefix
        .len()
        .checked_add(table.len())
        .and_then(|n| n.checked_add(1))
        .and_then(|n| n.checked_add(column.len()));
    let Some(length) = length else {
        return no_memory();
    };
    if let Err(error) = message.try_reserve_exact(length) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(table);
    message.push(b'.');
    message.extend_from_slice(column);
    DbError::from_bytes(ResultCode::ERROR, message)
}

fn column_metadata(
    table: &Table,
    spelling: &[u8],
    name: Option<&[u8]>,
) -> DbResult<TableColumnMetadata> {
    let index = match name {
        None => None,
        Some(name) => {
            if let Some(index) = table
                .columns
                .iter()
                .position(|column| column.name.eq_ignore_ascii_case(name))
            {
                Some(index)
            } else if table.has_rowid()
                && [b"rowid".as_slice(), b"_rowid_", b"oid"]
                    .iter()
                    .any(|alias| alias.eq_ignore_ascii_case(name))
            {
                table.integer_primary_key_column.map(usize::from)
            } else {
                return Err(missing_column(spelling, Some(name)));
            }
        }
    };
    let Some(index) = index else {
        return Ok(TableColumnMetadata {
            declared_type: Some(copy_bytes(b"INTEGER")?),
            collation: Some(copy_bytes(SQLITE3_STR_BINARY)?),
            primary_key: true,
            ..Default::default()
        });
    };
    let column = &table.columns[index];
    Ok(TableColumnMetadata {
        declared_type: {
            let name = column_type(column, b"");
            (column.flags.contains(ColumnFlags::HAS_TYPE)
                || column.standard_type.standard_name().is_some())
            .then(|| copy_bytes(name))
            .transpose()?
        },
        collation: Some(copy_bytes(
            column.collation.as_deref().unwrap_or(SQLITE3_STR_BINARY),
        )?),
        not_null: column.not_null != ConflictAction::None,
        primary_key: column.flags.contains(ColumnFlags::PRIMARY_KEY),
        autoincrement: table.integer_primary_key_column.map(usize::from) == Some(index)
            && table.flags.contains(TableFlags::AUTOINCREMENT),
    })
}

/// The caller supplies its connection's ordered B-tree locks separately from
/// the schema host so initialization can use a mutable connection-side view.
pub fn sqlite3_table_column_metadata(
    locks: &BtreeLocks,
    host: &mut impl ColumnMetadataHost,
    database: Option<&[u8]>,
    table: &[u8],
    column: Option<&[u8]>,
    output: &mut TableColumnMetadata,
) -> ResultCode {
    table_column_metadata_with_guard(Ok(locks.enter_all()), host, database, table, column, output)
}

pub(crate) fn table_column_metadata_with_guard(
    guard: DbResult<BtreeGuard<'_>>,
    host: &mut impl ColumnMetadataHost,
    database: Option<&[u8]>,
    table: &[u8],
    column: Option<&[u8]>,
    output: &mut TableColumnMetadata,
) -> ResultCode {
    let table = c_bytes(table);
    let column = column.map(c_bytes);
    let result = guard.and_then(|guard| {
        host.init_schemas(&guard).and_then(|()| {
            let Some(found) = host
                .find_table(&guard, table, database.map(c_bytes))?
                .filter(|table| !table.is_view())
            else {
                return Err(missing_column(table, column));
            };
            column_metadata(found, table, column)
        })
    });
    let error = match result {
        Ok(metadata) => {
            *output = metadata;
            None
        }
        Err(error) => {
            *output = TableColumnMetadata::default();
            Some(error)
        }
    };
    let code = error.as_ref().map_or(ResultCode::OK, |error| error.code);
    let errno = if code != ResultCode::IOERR_NOMEM
        && matches!(code.primary(), ResultCode::IOERR | ResultCode::CANTOPEN)
    {
        host.last_system_error()
    } else {
        0
    };
    let (memory, state) = host.metadata_error_state();
    let message = error_with_msg(
        state,
        code,
        || errno,
        |_| {
            error
                .as_ref()
                .filter(|error| !error.message_bytes().is_empty())
                .map(|error| copy_bytes(error.message_bytes()).map(Cow::Owned))
                .transpose()
        },
    );
    if code == ResultCode::NOMEM || message.is_err() {
        memory.memory().oom_fault();
    }
    let result = memory.allocator().api_exit(code);
    if result == ResultCode::NOMEM {
        core::util::error(state, ResultCode::NOMEM, || 0);
    }
    result
}

/// Imposter mode changes the same schema-initialization state used by prepare.
pub trait ImposterHost {
    fn databases(&self) -> &[Db];
    fn schema_init(&mut self) -> &mut SchemaInitInfo;
    fn reset_all_schemas(&mut self) -> DbResult<()>;
}

pub type ExpirableStatement<'a> = (StatementId, DbMask, &'a mut StatementExpiration);

/// Typed arguments to `sqlite3_test_control`. The C adapter owns the numeric
/// opcode dispatch and does not read variadic arguments for disabled controls.
pub enum TestControl<'a, 'operand> {
    PrngSave,
    PrngRestore,
    PrngSeed {
        seed: i32,
        main_schema_cookie: Option<i32>,
    },
    ForeignKeyNoAction(&'a mut ConnectionFlags, bool),
    BitvecTest(i32, &'a mut [i32]),
    FaultInstall(Option<FaultHook>),
    BenignMallocHooks(Option<BenignMallocHook>, Option<BenignMallocHook>),
    PendingByte(u32),
    Assert,
    Always(i32),
    ByteOrder,
    Optimizations(&'a mut u64, u64),
    GetOptimizations(u64, &'a mut u64),
    LocaltimeFault(i32, Option<LocaltimeHook>),
    InternalFunctions(&'a mut DbFlags),
    NeverCorrupt(bool),
    ExtraSchemaChecks(bool),
    OnceResetThreshold(i32),
    VdbeCoverage,
    SorterMmap(&'a mut i32, i32),
    IsInitialized,
    Imposter {
        host: &'a mut dyn ImposterHost,
        schema: Option<&'a [u8]>,
        settings: &'a mut dyn FnMut() -> DbResult<(ImposterMode, u32)>,
    },
    ParserCoverage,
    ResultIntReal(&'a mut dyn FunctionContext),
    SeekCount(&'a mut u64),
    TraceFlags(i32, &'a mut u32),
    LogEst(f64, &'a mut i32, &'a mut u64, &'a mut i32),
    Atof(&'a [u8], &'a mut f64),
    ExpireStatements {
        statements: &'a mut dyn Iterator<Item = ExpirableStatement<'operand>>,
        database_count: usize,
        index: i32,
    },
    Tune,
    JsonSelfcheck,
    FloatDigits(Option<&'a ValueFloatDigits>, i32, Option<&'a mut i32>),
    Unknown,
}

pub fn sqlite3_test_control(control: TestControl<'_, '_>) -> DbResult<i32> {
    match control {
        TestControl::PrngSave => prng_save_state(),
        TestControl::PrngRestore => prng_restore_state(),
        TestControl::PrngSeed {
            seed,
            main_schema_cookie,
        } => {
            SQLITE3_CONFIG
                .write()
                .expect("SQLite configuration")
                .prng_seed = main_schema_cookie
                .filter(|&cookie| cookie != 0)
                .unwrap_or(seed) as u32;
            // SQLite's void reset leaves the seed installed even if initialization fails.
            if let Err(error) = super::part_01::sqlite3_initialize()
                .and_then(|()| sqlite3_randomness(None, None))
            {
                super::part_01::report(&error);
            }
        }
        TestControl::ForeignKeyNoAction(flags, true) => flags.insert(ConnectionFlags::FK_NO_ACTION),
        TestControl::ForeignKeyNoAction(flags, false) => {
            flags.remove(ConnectionFlags::FK_NO_ACTION)
        }
        TestControl::BitvecTest(size, program) => return bitvec_builtin_test_mut(size, program),
        TestControl::FaultInstall(hook) => {
            let previous = std::mem::replace(
                &mut SQLITE3_CONFIG
                    .write()
                    .expect("SQLite configuration")
                    .fault_hook,
                hook,
            );
            drop(previous);
            return Ok(fault_sim(0).0);
        }
        TestControl::BenignMallocHooks(begin, end) => benign_malloc_hooks(begin, end),
        TestControl::PendingByte(offset) => {
            let previous = if offset == 0 {
                SQLITE3_PENDING_BYTE.load(Relaxed)
            } else {
                SQLITE3_PENDING_BYTE.swap(offset, Relaxed)
            };
            return Ok(previous as i32);
        }
        TestControl::Always(value) => return Ok(value),
        TestControl::ByteOrder => {
            return Ok(if cfg!(target_endian = "little") {
                123410
            } else {
                432101
            })
        }
        TestControl::Optimizations(flags, new) => *flags = new,
        TestControl::GetOptimizations(flags, output) => *output = flags,
        TestControl::LocaltimeFault(mode, hook) => {
            let previous = {
                let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration");
                config.fail_localtime = mode != 0;
                std::mem::replace(
                    &mut config.alternate_localtime,
                    if mode == 2 { hook } else { None },
                )
            };
            drop(previous);
        }
        TestControl::InternalFunctions(flags) => flags.0 ^= DbFlags::INTERNAL_FUNC.0,
        TestControl::NeverCorrupt(on) => {
            SQLITE3_CONFIG
                .write()
                .expect("SQLite configuration")
                .never_corrupt = on
        }
        TestControl::ExtraSchemaChecks(on) => {
            SQLITE3_CONFIG
                .write()
                .expect("SQLite configuration")
                .extra_schema_checks = on
        }
        TestControl::OnceResetThreshold(threshold) => {
            SQLITE3_CONFIG
                .write()
                .expect("SQLite configuration")
                .once_reset_threshold = threshold
        }
        TestControl::SorterMmap(limit, new) => *limit = new,
        TestControl::IsInitialized => {
            return Ok(i32::from(
                !SQLITE3_CONFIG
                    .read()
                    .expect("SQLite configuration")
                    .initialized,
            ));
        }
        TestControl::Imposter {
            host,
            schema,
            settings,
        } => {
            if let Some(db) = schema
                .and_then(|schema| find_db_name(host.databases(), schema))
                .and_then(|index| u8::try_from(index).ok())
                .and_then(DbId::new)
            {
                let (mode, root) = settings()?;
                let init = host.schema_init();
                init.db = Some(db);
                init.imposter_table = mode;
                init.busy = match mode {
                    ImposterMode::Off => SchemaLoadState::Idle,
                    ImposterMode::Writable => SchemaLoadState::Loading,
                    ImposterMode::ReadOnly => SchemaLoadState::StrictAlterReload,
                };
                init.new_root_page = root;
                if mode == ImposterMode::Off && root > 0 {
                    host.reset_all_schemas()?;
                }
            }
        }
        TestControl::ResultIntReal(result) => {
            result.result_int_real()?;
        }
        TestControl::SeekCount(output) => *output = 0, // Available only with SQLITE_DEBUG.
        TestControl::TraceFlags(op, value) => match op {
            0 => *value = SQLITE3_TREE_TRACE.load(Relaxed),
            1 => SQLITE3_TREE_TRACE.store(*value, Relaxed),
            2 => *value = SQLITE3_WHERE_TRACE.load(Relaxed),
            3 => SQLITE3_WHERE_TRACE.store(*value, Relaxed),
            _ => {}
        },
        TestControl::LogEst(value, estimate, integer, round_trip) => {
            let log = log_est_from_double(value);
            *estimate = i32::from(log);
            *integer = log_est_to_int(log);
            *round_trip = i32::from(log_est(*integer));
        }
        TestControl::Atof(text, output) => {
            let (value, code) = atof(text);
            *output = value;
            return Ok(code);
        }
        TestControl::ExpireStatements {
            statements,
            database_count,
            index,
        } => {
            if index == -1 {
                StatementExpiration::expire_all(
                    statements.map(|(_, _, expiration)| expiration),
                    false,
                );
            } else if let Some(db) = u8::try_from(index)
                .ok()
                .and_then(DbId::new)
                .filter(|db| db.index() < database_count)
            {
                StatementExpiration::expire_using_schema(statements, db, None);
            }
        }
        TestControl::FloatDigits(digits, new, output) => {
            if let Some(digits) = digits.filter(|_| (4..=23).contains(&new)) {
                digits.set(new);
            }
            if let Some(output) = output {
                *output = digits.map_or(0, ValueFloatDigits::get);
            }
        }
        // The default Unix build does not enable these debugging/coverage controls.
        TestControl::Assert
        | TestControl::VdbeCoverage
        | TestControl::ParserCoverage
        | TestControl::Tune
        | TestControl::JsonSelfcheck
        | TestControl::Unknown => {}
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::malloc::Heap;
    use core::sqliteint::{
        Affinity, CollSeq, Column, ColumnType, FileName, SchemaId, SchemaRoot, TableKind,
    };
    use std::path::Path;
    use std::sync::atomic::AtomicI32;
    use storage::memdb::{DeserializeFlags, MemFile, MemImage};
    use storage::pager::{ClosePolicy, VfsBusyHandler};
    use vfs::os::{Access, FullPath, LockLevel, OpenFlags, SyncFlags, VfsFile, IOERR_FSYNC};

    #[test]
    fn filename_layout_and_query_boundaries() {
        let filename = sqlite3_create_filename(
            b"db",
            b"db-journal",
            b"db-wal",
            &[
                (b"num", b"0x8000000000000000"),
                (b"num", b"9"),
                (b"bool", b"oFf"),
                (b"junk", b"42x"),
                (b"empty", b""),
            ],
        )
        .unwrap();
        let contents = b"\0\0\0\0db\0num\x000x8000000000000000\0num\x009\0bool\0oFf\0junk\x0042x\0empty\0\0\0db-journal\0db-wal\0\0\0";
        assert_eq!(filename.packed_bytes(), contents);
        assert_eq!(
            filename
                .name_offsets()
                .map(|offset| c_bytes(&contents[offset..])),
            [b"db".as_slice(), b"db-journal", b"db-wal"],
        );
        let file = Some(Filename::Created(&filename));
        assert_eq!(sqlite3_filename_database(file), Some(b"db".as_slice()));
        assert_eq!(
            sqlite3_filename_journal(file),
            Some(b"db-journal".as_slice())
        );
        assert_eq!(sqlite3_filename_wal(file), Some(b"db-wal".as_slice()));
        assert_eq!(sqlite3_uri_int64(file, Some(b"num"), 0), i64::MIN);
        assert_eq!(sqlite3_uri_int64(file, Some(b"junk"), 12), 12);
        assert_eq!(
            sqlite3_uri_parameter(file, Some(b"empty")),
            Some(b"".as_slice())
        );
        assert_eq!(sqlite3_uri_parameter(file, Some(b"NUM")), None);
        assert_eq!(sqlite3_uri_key(file, -1), None);
        assert_eq!(sqlite3_uri_key(file, 1), Some(b"num".as_slice()));
        assert_eq!(sqlite3_uri_key(file, 5), None);
        assert!(!sqlite3_uri_boolean(file, Some(b"bool"), 1));
        assert!(sqlite3_uri_boolean(file, None, -4));
        assert_eq!(sqlite3_filename_wal(None), None);
        sqlite3_free_filename(Some(filename));
        sqlite3_free_filename(None);

        let empty = sqlite3_create_filename(b"", b"", b"", &[]).unwrap();
        assert_eq!(empty.packed_bytes(), &[0; 10]);
        assert_eq!(sqlite3_uri_key(Some(Filename::Created(&empty)), 0), None);
    }

    #[test]
    fn option_queries_match_only_identifier_boundaries_and_accept_values() {
        assert!(sqlite3_compileoption_used(b"sqlite_threadsafe"));
        assert!(sqlite3_compileoption_used(b"THREADSAFE=1"));
        assert!(!sqlite3_compileoption_used(b"THREADSAFE=0"));
        assert!(!sqlite3_compileoption_used(b"ENABLE_FTS"));
        assert_eq!(sqlite3_compileoption_get(-1), None);
        assert_eq!(sqlite3_compileoption_get(0), Some("ATOMIC_INTRINSICS=1"));
        assert_eq!(
            sqlite3_compileoption_get(compile_options().len() as i32),
            None
        );
    }

    #[test]
    fn client_data_replacement_failure_and_close_run_destructors_in_order() {
        let data = Arc::new(ClientData::default());
        let events = Arc::new(Mutex::new(Vec::new()));
        let entry = |value, event| {
            let events = Arc::clone(&events);
            (
                Arc::new(value) as ClientValue,
                Some(FuncDestructor::new(move || {
                    events.lock().unwrap().push(event)
                })),
            )
        };
        let check_old = {
            let data = Arc::downgrade(&data);
            let events = Arc::clone(&events);
            FuncDestructor::new(move || {
                let old = sqlite3_get_clientdata(&data.upgrade().unwrap(), b"key").unwrap();
                assert_eq!(old.downcast_ref::<i32>(), Some(&1));
                events.lock().unwrap().push("replace");
            })
        };
        sqlite3_set_clientdata(&data, b"key", Some((Arc::new(1), Some(check_old)))).unwrap();
        sqlite3_set_clientdata(&data, b"Key", Some(entry(2, "close"))).unwrap();
        sqlite3_set_clientdata(&data, b"key", Some(entry(3, "remove"))).unwrap();
        assert_eq!(
            sqlite3_get_clientdata(&data, b"Key")
                .unwrap()
                .downcast_ref::<i32>(),
            Some(&2)
        );
        assert_eq!(
            sqlite3_get_clientdata(&data, b"key")
                .unwrap()
                .downcast_ref::<i32>(),
            Some(&3)
        );
        let error = data
            .set_with(b"missing", Some(entry(4, "failed")), |_| Err(no_memory()))
            .unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(sqlite3_get_clientdata(&data, b"missing").is_none());
        sqlite3_set_clientdata(&data, b"key", None).unwrap();
        assert!(sqlite3_get_clientdata(&data, b"key").is_none());
        sqlite3_set_clientdata(&data, b"other", Some(entry(5, "newest"))).unwrap();
        data.clear();
        assert_eq!(
            *events.lock().unwrap(),
            ["replace", "failed", "remove", "newest", "close"]
        );
    }

    #[test]
    fn collation_factories_replace_each_other_and_use_the_correct_encoding() {
        use crate::callback::{CollationContext, ConnectionCollations};
        use core::sqliteint::Parse;
        use core::sqlitelimit::SQLITE_MAX_LENGTH;

        let mut collations = ConnectionCollations::default();
        let slot = Arc::clone(&collations.needed);
        let memory = DbMemory::new(Heap::new(false), Arc::default());
        let mut error = ConnectionError::default();
        let mut context = CollationContext {
            memory: &memory,
            error: &mut error,
            suppress_errors: false,
            max_length: SQLITE_MAX_LENGTH as u32,
            active_statements: false,
            statements: &mut [],
        };
        let mut parse = Parse::default();
        sqlite3_collation_needed(
            &slot,
            Some(Arc::new(|_, _, _| panic!("overridden UTF-8 factory"))),
        );
        sqlite3_collation_needed16(
            &slot,
            Some(Arc::new({
                let slot = Arc::downgrade(&slot);
                move |registration, encoding, name| {
                    assert_eq!(encoding, Encoding::Utf8);
                    assert_eq!(
                        name,
                        [u16::from(b'x').to_ne_bytes(), 0x00e9u16.to_ne_bytes()].concat()
                    );
                    sqlite3_collation_needed16(&slot.upgrade().unwrap(), None);
                    registration
                        .register(CollSeq {
                            name: b"x\xc3\xa9".as_slice().into(),
                            encoding,
                            compare: Some(Box::new(<[u8]>::cmp)),
                            aligned: false,
                            destructor: None,
                        })
                        .unwrap();
                }
            })),
        );
        let found = collations
            .sqlite3_get_coll_seq(&mut parse, &mut context, Encoding::Utf16Be, b"x\xc3\xa9")
            .unwrap();
        assert_eq!(found.encoding, Encoding::Utf8);
        assert_eq!((found.compare)(b"1", b"2"), std::cmp::Ordering::Less);
        let error =
            collations.sqlite3_get_coll_seq(&mut parse, &mut context, Encoding::Utf8, b"missing");
        assert!(matches!(error, Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ));
    }

    struct MetadataDb {
        table: Table,
        init_failure: Option<ResultCode>,
        memory: DbMemory,
        error: ConnectionError,
    }

    impl ColumnMetadataHost for MetadataDb {
        fn init_schemas(&mut self, _: &BtreeGuard<'_>) -> DbResult<()> {
            self.init_failure
                .map_or(Ok(()), |code| Err(DbError::new(code, "schema load failed")))
        }

        fn find_table(
            &self,
            _: &BtreeGuard<'_>,
            name: &[u8],
            database: Option<&[u8]>,
        ) -> DbResult<Option<&Table>> {
            assert!(self.init_failure.is_none());
            Ok((self.table.name.eq_ignore_ascii_case(name)
                && database.is_none_or(|name| name == b"main"))
            .then_some(&self.table))
        }

        fn metadata_error_state(&mut self) -> (&mut DbMemory, &mut ConnectionError) {
            (&mut self.memory, &mut self.error)
        }

        fn last_system_error(&self) -> i32 {
            0
        }
    }

    #[test]
    fn metadata_distinguishes_rowid_aliases_declared_columns_and_load_errors() {
        let mut db = MetadataDb {
            table: Table {
                name: b"tab".as_slice().into(),
                columns: vec![Column {
                    name: b"id".as_slice().into(),
                    declared_type: None,
                    standard_type: ColumnType::Integer,
                    collation: Some(b"NOCASE".as_slice().into()),
                    affinity: Affinity::Integer,
                    not_null: ConflictAction::Abort,
                    size_estimate: 1,
                    name_hash: 0,
                    default_index: None,
                    flags: ColumnFlags::PRIMARY_KEY,
                }],
                indexes: Vec::new(),
                affinities: Vec::new(),
                checks_or_view_column_names: Default::default(),
                root: SchemaRoot::Page(2),
                flags: TableFlags::AUTOINCREMENT,
                integer_primary_key_column: Some(0),
                non_virtual_columns: 1,
                row_estimate: 0,
                row_size_estimate: 0,
                key_conflict: ConflictAction::None,
                kind: TableKind::Ordinary {
                    add_column_offset: 0,
                    foreign_keys: Vec::new(),
                    defaults: Default::default(),
                },
                triggers: Vec::new(),
                schema: SchemaId(0),
                column_hashes: [0; 16],
            },
            init_failure: None,
            memory: DbMemory::new(Heap::new(false), Arc::default()),
            error: ConnectionError::default(),
        };
        let mut output = TableColumnMetadata::default();
        let locks = BtreeLocks::default();
        let query = |db: &mut MetadataDb, column, output: &mut TableColumnMetadata| {
            sqlite3_table_column_metadata(&locks, db, Some(b"main"), b"TaB", column, output)
        };
        assert_eq!(query(&mut db, Some(b"OID"), &mut output), ResultCode::OK);
        assert_eq!(output.collation.as_deref(), Some(b"NOCASE".as_slice()));
        assert!(output.primary_key && output.not_null && output.autoincrement);
        assert_eq!(query(&mut db, None, &mut output), ResultCode::OK);
        assert_eq!(output.collation.as_deref(), Some(b"BINARY".as_slice()));
        assert!(output.primary_key && !output.autoincrement);
        db.table.flags.insert(TableFlags::WITHOUT_ROWID);
        assert_eq!(
            query(&mut db, Some(b"rowid"), &mut output),
            ResultCode::ERROR
        );
        assert_eq!(
            db.error.message(),
            Some(b"no such table column: TaB.rowid".as_slice())
        );
        assert_eq!(output, TableColumnMetadata::default());
        db.init_failure = None;
        db.memory.memory().oom_fault();
        assert_eq!(query(&mut db, Some(b"id"), &mut output), ResultCode::NOMEM);
        assert!(output.primary_key);
        assert_eq!(db.error.code, ResultCode::NOMEM);
        assert!(!db.memory.malloc_failed());

        let extended = ResultCode(ResultCode::CORRUPT.0 | 256);
        db.init_failure = Some(extended);
        assert_eq!(
            query(&mut db, Some(b"id"), &mut output),
            ResultCode::CORRUPT
        );
        assert_eq!(db.error.code, extended);
        sqlite3_extended_result_codes(&mut db.memory, true);
        assert_eq!(query(&mut db, Some(b"id"), &mut output), extended);
        assert_eq!(db.error.message(), Some(b"schema load failed".as_slice()));
        assert_eq!(output, TableColumnMetadata::default());

        db.init_failure = Some(ResultCode::NOMEM);
        assert_eq!(query(&mut db, Some(b"id"), &mut output), ResultCode::NOMEM);
        assert_eq!(db.error.code, ResultCode::NOMEM);
        assert_eq!(db.error.message(), None);
        assert!(!db.memory.malloc_failed());
        assert_eq!(output, TableColumnMetadata::default());
    }

    struct FileDb {
        slots: Vec<Db>,
        tree: Option<Btree>,
        locks: BtreeLocks,
        busy: Arc<AtomicI32>,
    }

    impl DatabaseLookup for FileDb {
        fn databases(&self) -> &[Db] {
            &self.slots
        }
        fn btree(&self, id: BtreeId) -> Option<&Btree> {
            if id == BtreeId(0) {
                self.tree.as_ref()
            } else {
                None
            }
        }
    }

    impl FileControlHost for FileDb {
        fn file_control_admission(&self) -> Option<&MutexHandle> {
            None
        }
        fn btree_locks(&self) -> &BtreeLocks {
            &self.locks
        }
        fn busy_count(&self) -> i32 {
            self.busy.load(Relaxed)
        }
        fn set_busy_count(&mut self, count: i32) {
            self.busy.store(count, Relaxed);
        }
    }

    struct TestVfs(fn(Duration) -> Duration);

    impl Vfs for TestVfs {
        fn name(&self) -> &[u8] {
            b"engine-main-test"
        }
        fn max_pathname(&self) -> usize {
            1024
        }
        fn open(
            &self,
            _: Option<&FileName>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            let image = MemImage::new(Vec::new(), 0, DeserializeFlags::RESIZABLE)?;
            Ok((
                Box::new(TestFile {
                    file: MemFile::from_image(image),
                    busy: None,
                }),
                flags,
            ))
        }
        fn access(&self, _: &Path, _: Access) -> DbResult<bool> {
            Ok(false)
        }
        fn full_pathname(&self, path: &Path, _: usize) -> DbResult<FullPath> {
            Ok(FullPath {
                path: path.to_owned(),
                resolved_symlink: false,
            })
        }
        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            output.fill(0);
            Ok(output.len())
        }
        fn sleep(&self, duration: Duration) -> Duration {
            (self.0)(duration)
        }
        fn current_time(&self) -> DbResult<f64> {
            Ok(2_440_587.5)
        }
    }

    struct FileControlProbe {
        busy: Arc<AtomicI32>,
        observed: Option<(i32, i32)>,
    }

    const SQLITE_FCNTL_PRAGMA: i32 = 14;
    const SQLITE_FCNTL_BUSYHANDLER: i32 = 15;
    const TEST_FCNTL_RETRY: i32 = 1000;

    struct TestFile {
        file: MemFile,
        busy: Option<VfsBusyHandler>,
    }

    impl TestFile {
        fn retry(&self) -> DbResult<()> {
            let busy = self
                .busy
                .as_ref()
                .expect("VFS received SQLITE_FCNTL_BUSYHANDLER");
            if busy.invoke() && busy.invoke() {
                Ok(())
            } else {
                Err(DbError::new(ResultCode::BUSY, "VFS retry declined"))
            }
        }
    }

    impl VfsFile for TestFile {
        fn close(self: Box<Self>) -> DbResult<()> {
            Box::new(self.file).close()
        }
        fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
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
        fn file_control(&mut self, mut control: FileControl<'_>) -> DbResult<()> {
            if let FileControl::Custom { opcode, argument } = &mut control {
                match *opcode {
                    SQLITE_FCNTL_BUSYHANDLER => {
                        self.busy = Some(
                            argument
                                .downcast_ref::<VfsBusyHandler>()
                                .expect("busy handler file-control argument")
                                .clone(),
                        );
                        return Ok(());
                    }
                    TEST_FCNTL_RETRY => return self.retry(),
                    SQLITE_FCNTL_PRAGMA => {
                        if let Some(pragma) = argument
                            .downcast_mut::<crate::PragmaFileControl>()
                            .filter(|pragma| pragma.name.as_ref() == b"busy_probe")
                        {
                            self.retry()?;
                            pragma.result = Some(b"retried".as_slice().into());
                            return Ok(());
                        }
                    }
                    _ => {}
                }
                if let Some(probe) = argument.downcast_mut::<FileControlProbe>() {
                    probe.observed = Some((*opcode, probe.busy.swap(42, Relaxed)));
                    return Err(DbError::new(IOERR_FSYNC, "test file control failed"));
                }
            }
            self.file.file_control(control)
        }
    }

    #[test]
    fn live_file_control_and_pragma_use_retained_vfs_busy_handler() {
        use super::super::part_01::{sqlite3_busy_handler, Connection};
        use vfs::os::{vfs_register, vfs_unregister};

        let vfs: Arc<dyn Vfs> =
            Arc::new(TestVfs(|duration| panic!("unexpected sleep: {duration:?}")));
        vfs_register(vfs.clone(), false).unwrap();
        let outcome =
            crate::ConnectionRuntime::open_v2(Some(b"/busy-control.db"), 6, Some(vfs.name()));
        vfs_unregister(&vfs).unwrap();
        assert_eq!(outcome.code, ResultCode::OK);
        let mut db = outcome.connection.unwrap();
        let attempts = Arc::new(Mutex::new(Vec::new()));
        let calls = attempts.clone();
        sqlite3_busy_handler(
            db.connection_mut(),
            Some(Box::new(move |count| {
                calls.lock().unwrap().push(count);
                count != 9
            })),
        );

        let control = |connection: &mut Connection| {
            sqlite3_file_control(
                connection,
                Some(b"MAIN"),
                FileControlRequest::Vfs(FileControl::Custom {
                    opcode: TEST_FCNTL_RETRY,
                    argument: &mut (),
                }),
            )
        };
        db.connection_mut().busy.count = 7;
        let success = control(db.connection_mut());
        assert_eq!(db.connection().busy.count, 7);
        db.connection_mut().busy.count = 8;
        let failure = control(db.connection_mut()).unwrap_err();
        assert_eq!(failure.code, ResultCode::BUSY);
        assert_eq!(db.connection().busy.count, 8);

        db.connection_mut().busy.count = 9;
        let mut rows = Vec::new();
        let pragma = db.exec(
            Some(b"PRAGMA main.busy_probe"),
            Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }),
        );
        assert_eq!(db.connection().busy.count, 0);
        assert_eq!(*attempts.lock().unwrap(), [7, 8, 8, 9, 0, 1]);
        success.unwrap();
        pragma.unwrap();
        assert_eq!(rows, [b"retried"]);
        assert_eq!(db.close(), ResultCode::OK);
    }

    fn db_slot(name: &[u8], btree: Option<BtreeId>) -> Db {
        Db {
            schema_name: name.into(),
            btree,
            schema: SchemaId(0),
            safety_level: 1,
            explicit_synchronous: false,
        }
    }

    #[test]
    fn file_control_uses_pager_handles_and_restores_busy_state_on_vfs_error() {
        let vfs: Arc<dyn Vfs> =
            Arc::new(TestVfs(|duration| panic!("unexpected sleep: {duration:?}")));
        let mut locks = BtreeLocks::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let filename = FileName {
            path: b"/file-control.db".as_slice().into(),
            parameters: Vec::new(),
        };
        let tree = transaction::open(&mut locks, vfs.clone(), Some(&filename), 0, flags).unwrap();
        let mut db = FileDb {
            slots: vec![
                db_slot(b"renamed", Some(BtreeId(0))),
                db_slot(b"temp", None),
            ],
            tree: Some(tree),
            locks,
            busy: Arc::new(AtomicI32::new(9)),
        };
        assert_eq!(sqlite3_db_name(&db, 1), Some(b"temp".as_slice()));
        assert_eq!(sqlite3_db_readonly(&db, Some(b"MAIN")), 0);
        assert_eq!(sqlite3_db_readonly(&db, Some(b"TEMP")), -1);
        assert!(sqlite3_db_filename(&db, Some(b"temp")).unwrap().is_none());
        let filenames = sqlite3_db_filename(&db, None).unwrap().unwrap();
        assert!(Arc::ptr_eq(
            &filenames,
            &sqlite3_db_filename(&db, Some(b"Renamed")).unwrap().unwrap()
        ));
        assert_eq!(
            sqlite3_filename_database(Some(Filename::Pager(&filenames))),
            Some(filename.path.as_ref())
        );

        let mut file = None;
        let mut journal = None;
        let mut active_vfs = None;
        sqlite3_file_control(&mut db, None, FileControlRequest::FilePointer(&mut file)).unwrap();
        sqlite3_file_control(
            &mut db,
            None,
            FileControlRequest::JournalPointer(&mut journal),
        )
        .unwrap();
        sqlite3_file_control(&mut db, None, FileControlRequest::VfsPointer(&mut active_vfs))
            .unwrap();
        assert!(
            matches!(journal, Some(JournalFileIdentity::Rollback { id, open: false }) if Some(id) != file)
        );
        assert!(Arc::ptr_eq(&vfs, &active_vfs.unwrap()));
        let mut version = u32::MAX;
        sqlite3_file_control(&mut db, None, FileControlRequest::DataVersion(&mut version)).unwrap();
        assert_ne!(version, u32::MAX);
        let mut reserve = 25;
        sqlite3_file_control(&mut db, None, FileControlRequest::ReserveBytes(&mut reserve)).unwrap();
        assert_eq!(reserve, 0);
        reserve = 256;
        sqlite3_file_control(&mut db, None, FileControlRequest::ReserveBytes(&mut reserve)).unwrap();
        assert_eq!(reserve, 25);
        let mut probe = FileControlProbe {
            busy: Arc::clone(&db.busy),
            observed: None,
        };
        let error = sqlite3_file_control(
            &mut db,
            None,
            FileControlRequest::Vfs(FileControl::Custom {
                opcode: 999,
                argument: &mut probe,
            }),
        )
        .unwrap_err();
        assert_eq!(probe.observed, Some((999, 9)));
        assert_eq!(error.code, IOERR_FSYNC);
        assert_eq!(error.message_bytes(), b"test file control failed");
        assert_eq!(db.busy_count(), 9);
        let error = sqlite3_file_control(&mut db, Some(b"temp"), FileControlRequest::ResetCache)
            .unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        transaction::close(
            &mut db.locks,
            db.tree.take().unwrap(),
            ClosePolicy::default(),
            &Default::default(),
        )
        .unwrap();
    }

    #[test]
    fn sleep_clamps_before_the_vfs_and_truncates_its_reported_microseconds() {
        let vfs = Arc::new(TestVfs(|requested| {
            assert_eq!(requested, Duration::ZERO);
            Duration::from_micros(1_999)
        }));
        assert_eq!(sleep_with_vfs(i32::MIN, Ok(Some(vfs))).unwrap(), 1);
        let vfs = Arc::new(TestVfs(|requested| {
            assert_eq!(requested.as_micros(), 2_147_483_000);
            requested
        }));
        assert_eq!(sleep_with_vfs(i32::MAX, Ok(Some(vfs))).unwrap(), 2_147_483);
    }

    #[test]
    fn sleep_reports_zero_when_no_default_vfs_is_available() {
        assert_eq!(sleep_with_vfs(1, Ok(None)).unwrap(), 0);
        assert_eq!(sleep_with_vfs(1, Err(no_memory())).unwrap(), 0);
    }

    #[test]
    fn imposter_mode_drives_schema_loading_state_and_reset() {
        struct Host {
            databases: [Db; 1],
            init: SchemaInitInfo,
            resets: usize,
        }

        impl ImposterHost for Host {
            fn databases(&self) -> &[Db] {
                &self.databases
            }
            fn schema_init(&mut self) -> &mut SchemaInitInfo {
                &mut self.init
            }
            fn reset_all_schemas(&mut self) -> DbResult<()> {
                self.resets += 1;
                Ok(())
            }
        }

        let mut host = Host {
            databases: [db_slot(b"main", Some(BtreeId(0)))],
            init: SchemaInitInfo::default(),
            resets: 0,
        };
        for (mode, root, busy, resets) in [
            (ImposterMode::Writable, 5, SchemaLoadState::Loading, 0),
            (
                ImposterMode::ReadOnly,
                7,
                SchemaLoadState::StrictAlterReload,
                0,
            ),
            (ImposterMode::Off, 0, SchemaLoadState::Idle, 0),
            (ImposterMode::Off, 7, SchemaLoadState::Idle, 1),
        ] {
            assert_eq!(
                sqlite3_test_control(TestControl::Imposter {
                    host: &mut host,
                    schema: Some(b"MAIN"),
                    settings: &mut || Ok((mode, root)),
                })
                .unwrap(),
                0
            );
            assert_eq!(host.init.db, Some(DbId::MAIN));
            assert_eq!(host.init.imposter_table, mode);
            assert_eq!(host.init.new_root_page, root);
            assert_eq!(host.init.busy, busy);
            assert_eq!(host.resets, resets);
        }
    }

    #[test]
    fn test_control_preserves_signed_and_full_width_arguments_and_outputs() {
        let mut flags = 0;
        let mut out = 0;
        let mask = 1u64 << 63;
        sqlite3_test_control(TestControl::Optimizations(&mut flags, mask)).unwrap();
        sqlite3_test_control(TestControl::GetOptimizations(flags, &mut out)).unwrap();
        assert_eq!(out, mask);
        let digits = ValueFloatDigits::new(17);
        let mut out = -1;
        sqlite3_test_control(TestControl::FloatDigits(Some(&digits), 23, Some(&mut out))).unwrap();
        sqlite3_test_control(TestControl::FloatDigits(Some(&digits), 24, Some(&mut out))).unwrap();
        assert_eq!(out, 23);
        assert_eq!(sqlite3_test_control(TestControl::Always(-2)).unwrap(), -2);
        let mut number = 1.0;
        let rc = sqlite3_test_control(TestControl::Atof(b"-2.5 trailing", &mut number)).unwrap();
        assert!(rc < 0);
        assert_eq!(number, -2.5);
    }

    #[test]
    fn bitvec_test_control_updates_caller_operands_in_place() {
        let mut program = [1, 2, 1, 2, 5, 1, 8, 1, 0];
        assert_eq!(
            sqlite3_test_control(TestControl::BitvecTest(16, &mut program)).unwrap(),
            8
        );
        assert_eq!(program, [1, 0, 5, 2, 5, 0, 9, 1, 0]);

        assert_eq!(
            sqlite3_test_control(TestControl::BitvecTest(16, &mut program)).unwrap(),
            9
        );
        assert_eq!(program, [1, -1, 7, 2, 5, -1, 10, 1, 0]);
    }

    #[test]
    fn bitvec_test_control_keeps_completed_updates_on_malformed_input() {
        let mut program = [1, 1, 16, -1, 2, 1];
        let error = sqlite3_test_control(TestControl::BitvecTest(16, &mut program)).unwrap_err();
        assert_eq!(error.code, ResultCode::MISUSE);
        assert_eq!(program, [1, 0, 15, -1, 2, 1]);
    }

    #[test]
    fn test_control_expires_only_statements_using_the_requested_schema() {
        use vm::{Instruction, Opcode, ProgramBuilder};

        let program = |database| {
            let mut builder = ProgramBuilder::new(Default::default());
            builder.metadata.databases.set(database);
            builder
                .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
                .unwrap();
            builder.finish().unwrap()
        };
        let main = program(DbId::MAIN);
        let temp = program(DbId::TEMP);
        let mut main_state = StatementExpiration::Current;
        let mut temp_state = StatementExpiration::Current;
        let expire =
            |index, main_state: &mut StatementExpiration, temp_state: &mut StatementExpiration| {
                sqlite3_test_control(TestControl::ExpireStatements {
                    statements: &mut [
                        (StatementId(1), main.metadata().databases, main_state),
                        (StatementId(2), temp.metadata().databases, temp_state),
                    ]
                    .into_iter(),
                    database_count: 2,
                    index,
                })
                .unwrap()
            };
        expire(2, &mut main_state, &mut temp_state);
        assert_eq!(main_state, StatementExpiration::Current);
        expire(1, &mut main_state, &mut temp_state);
        assert_eq!(main_state, StatementExpiration::Current);
        assert_eq!(temp_state, StatementExpiration::Immediate);
        expire(-1, &mut main_state, &mut temp_state);
        assert_eq!(main_state, StatementExpiration::Immediate);
    }
}
