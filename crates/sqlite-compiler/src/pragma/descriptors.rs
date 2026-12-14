use core::sqliteint::{
    ConflictAction, ConnectionFlags, CursorId, DbError, DbId, DbResult, FuncDef,
    FunctionImplementation, Pc, Register, ResultCode, TableFlags, TableId, SQLITE_FUNC_CONSTANT,
    SQLITE_FUNC_DIRECT, SQLITE_FUNC_ENCMASK, SQLITE_FUNC_INTERNAL, SQLITE_FUNC_UNSAFE,
    SQLITE_SUBTYPE,
};
use core::util::{atoi, str_i_cmp, strlen30};
use storage::btree::{
    TransactionState, BTREE_APPLICATION_ID, BTREE_AUTOVACUUM_FULL, BTREE_AUTOVACUUM_INCR,
    BTREE_AUTOVACUUM_NONE, BTREE_DATA_VERSION, BTREE_FREE_PAGE_COUNT, BTREE_SCHEMA_VERSION,
    BTREE_USER_VERSION,
};
use storage::pager::{JournalMode, LockingMode, PAGER_FLAGS_MASK, PAGER_SYNCHRONOUS_MASK};
use vm::vdbeaux::part_01::{ColumnNameSlot, LoadLiteral, VdbeBuilder};
use vm::{Instruction, Opcode, Operand, ProgramBuilder};

use crate::host::CompileHost;

pub const SQLITE_DEFAULT_OPTIMIZE_LIMIT: u32 = 2000;
pub const SQLITE_ENABLE_LOCKING_STYLE: bool = cfg!(target_vendor = "apple");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PragmaKind {
    AnalysisLimit,
    AutoVacuum,
    BusyTimeout,
    CacheSize,
    CacheSpill,
    CaseSensitiveLike,
    CollationList,
    CompileOptions,
    DatabaseList,
    DefaultCacheSize,
    Encoding,
    Flag(ConnectionFlags),
    ForeignKeyCheck,
    ForeignKeyList,
    FunctionList,
    HardHeapLimit,
    HeaderValue(usize),
    IncrementalVacuum,
    IndexInfo { extended: bool },
    IndexList,
    IntegrityCheck { quick: bool },
    JournalMode,
    JournalSizeLimit,
    LockProxyFile,
    LockingMode,
    MmapSize,
    ModuleList,
    Optimize,
    PageCount { maximum: bool },
    PageSize,
    PragmaList,
    SecureDelete,
    ShrinkMemory,
    SoftHeapLimit,
    Synchronous,
    TableInfo { extended: bool },
    TableList,
    TempStore,
    TempStoreDirectory,
    Threads,
    WalAutocheckpoint,
    WalCheckpoint,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PragmaFlags(u8);

impl PragmaFlags {
    pub const NEED_SCHEMA: Self = Self(0x01);
    pub const NO_COLUMNS: Self = Self(0x02);
    pub const NO_COLUMNS1: Self = Self(0x04);
    pub const READ_ONLY: Self = Self(0x08);
    pub const RESULT0: Self = Self(0x10);
    pub const RESULT1: Self = Self(0x20);
    pub const SCHEMA_OPT: Self = Self(0x40);
    pub const SCHEMA_REQ: Self = Self(0x80);

    pub const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }
}

#[derive(Clone, Copy, Debug)]
pub struct PragmaDescriptor {
    pub name: &'static [u8],
    pub kind: PragmaKind,
    pub flags: PragmaFlags,
    /// An empty list means the sole column takes the PRAGMA's canonical name.
    pub columns: &'static [&'static [u8]],
}

macro_rules! pragma {
    ($name:literal, $kind:expr, [$($flag:ident),*] $(, $column:literal)* $(,)?) => {
        PragmaDescriptor {
            name: $name.as_bytes(),
            kind: $kind,
            flags: PragmaFlags(0 $(| PragmaFlags::$flag.0)*),
            columns: &[$($column.as_bytes()),*],
        }
    };
}

const fn flag(name: &'static str, flags: ConnectionFlags) -> PragmaDescriptor {
    PragmaDescriptor {
        name: name.as_bytes(),
        kind: PragmaKind::Flag(flags),
        flags: PragmaFlags(PragmaFlags::RESULT0.0 | PragmaFlags::NO_COLUMNS1.0),
        columns: &[],
    }
}

use PragmaKind::*;

// tool/mkpragmatab.tcl, in binary-search order for the Unix/macOS default profile.
pub static PRAGMA_DESCRIPTORS: &[PragmaDescriptor] = &[
    pragma!("analysis_limit", AnalysisLimit, [RESULT0]),
    pragma!(
        "application_id",
        HeaderValue(BTREE_APPLICATION_ID),
        [NO_COLUMNS1, RESULT0]
    ),
    pragma!(
        "auto_vacuum",
        AutoVacuum,
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ, NO_COLUMNS1]
    ),
    flag("automatic_index", ConnectionFlags::AUTO_INDEX),
    pragma!("busy_timeout", BusyTimeout, [RESULT0], "timeout"),
    pragma!(
        "cache_size",
        CacheSize,
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ, NO_COLUMNS1]
    ),
    pragma!(
        "cache_spill",
        CacheSpill,
        [RESULT0, SCHEMA_REQ, NO_COLUMNS1]
    ),
    pragma!("case_sensitive_like", CaseSensitiveLike, [NO_COLUMNS]),
    flag("cell_size_check", ConnectionFlags::CELL_SIZE_CHECK),
    flag(
        "checkpoint_fullfsync",
        ConnectionFlags::CHECKPOINT_FULL_FSYNC,
    ),
    pragma!("collation_list", CollationList, [RESULT0], "seq", "name"),
    pragma!("compile_options", CompileOptions, [RESULT0]),
    flag("count_changes", ConnectionFlags::COUNT_ROWS),
    pragma!(
        "data_version",
        HeaderValue(BTREE_DATA_VERSION),
        [READ_ONLY, RESULT0]
    ),
    pragma!(
        "database_list",
        DatabaseList,
        [RESULT0],
        "seq",
        "name",
        "file"
    ),
    pragma!(
        "default_cache_size",
        DefaultCacheSize,
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ, NO_COLUMNS1],
        "cache_size",
    ),
    flag("defer_foreign_keys", ConnectionFlags::DEFER_FOREIGN_KEYS),
    flag("empty_result_callbacks", ConnectionFlags::NULL_CALLBACK),
    pragma!("encoding", Encoding, [RESULT0, NO_COLUMNS1]),
    pragma!(
        "foreign_key_check",
        ForeignKeyCheck,
        [NEED_SCHEMA, RESULT0, RESULT1, SCHEMA_OPT],
        "table",
        "rowid",
        "parent",
        "fkid",
    ),
    pragma!(
        "foreign_key_list",
        ForeignKeyList,
        [NEED_SCHEMA, RESULT1, SCHEMA_OPT],
        "id",
        "seq",
        "table",
        "from",
        "to",
        "on_update",
        "on_delete",
        "match",
    ),
    flag("foreign_keys", ConnectionFlags::FOREIGN_KEYS),
    pragma!(
        "freelist_count",
        HeaderValue(BTREE_FREE_PAGE_COUNT),
        [READ_ONLY, RESULT0]
    ),
    flag("full_column_names", ConnectionFlags::FULL_COLUMN_NAMES),
    flag("fullfsync", ConnectionFlags::FULL_FSYNC),
    pragma!(
        "function_list",
        FunctionList,
        [RESULT0],
        "name",
        "builtin",
        "type",
        "enc",
        "narg",
        "flags",
    ),
    pragma!("hard_heap_limit", HardHeapLimit, [RESULT0]),
    flag("ignore_check_constraints", ConnectionFlags::IGNORE_CHECKS),
    pragma!(
        "incremental_vacuum",
        IncrementalVacuum,
        [NEED_SCHEMA, NO_COLUMNS]
    ),
    pragma!(
        "index_info",
        IndexInfo { extended: false },
        [NEED_SCHEMA, RESULT1, SCHEMA_OPT],
        "seqno",
        "cid",
        "name",
    ),
    pragma!(
        "index_list",
        IndexList,
        [NEED_SCHEMA, RESULT1, SCHEMA_OPT],
        "seq",
        "name",
        "unique",
        "origin",
        "partial",
    ),
    pragma!(
        "index_xinfo",
        IndexInfo { extended: true },
        [NEED_SCHEMA, RESULT1, SCHEMA_OPT],
        "seqno",
        "cid",
        "name",
        "desc",
        "coll",
        "key",
    ),
    pragma!(
        "integrity_check",
        IntegrityCheck { quick: false },
        [NEED_SCHEMA, RESULT0, RESULT1, SCHEMA_OPT],
    ),
    pragma!(
        "journal_mode",
        JournalMode,
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ]
    ),
    pragma!(
        "journal_size_limit",
        JournalSizeLimit,
        [RESULT0, SCHEMA_REQ]
    ),
    flag("legacy_alter_table", ConnectionFlags::LEGACY_ALTER),
    #[cfg(target_vendor = "apple")]
    pragma!("lock_proxy_file", LockProxyFile, [NO_COLUMNS1]),
    pragma!("locking_mode", LockingMode, [RESULT0, SCHEMA_REQ]),
    pragma!(
        "max_page_count",
        PageCount { maximum: true },
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ]
    ),
    pragma!("mmap_size", MmapSize, []),
    pragma!("module_list", ModuleList, [RESULT0], "name"),
    pragma!("optimize", Optimize, [RESULT1, NEED_SCHEMA]),
    pragma!(
        "page_count",
        PageCount { maximum: false },
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ]
    ),
    pragma!("page_size", PageSize, [RESULT0, SCHEMA_REQ, NO_COLUMNS1]),
    pragma!("pragma_list", PragmaList, [RESULT0], "name"),
    flag("query_only", ConnectionFlags::QUERY_ONLY),
    pragma!(
        "quick_check",
        IntegrityCheck { quick: true },
        [NEED_SCHEMA, RESULT0, RESULT1, SCHEMA_OPT],
    ),
    flag("read_uncommitted", ConnectionFlags::READ_UNCOMMITTED),
    flag("recursive_triggers", ConnectionFlags::RECURSIVE_TRIGGERS),
    flag("reverse_unordered_selects", ConnectionFlags::REVERSE_ORDER),
    pragma!(
        "schema_version",
        HeaderValue(BTREE_SCHEMA_VERSION),
        [NO_COLUMNS1, RESULT0]
    ),
    pragma!("secure_delete", SecureDelete, [RESULT0]),
    flag("short_column_names", ConnectionFlags::SHORT_COLUMN_NAMES),
    pragma!("shrink_memory", ShrinkMemory, [NO_COLUMNS]),
    pragma!("soft_heap_limit", SoftHeapLimit, [RESULT0]),
    pragma!(
        "synchronous",
        Synchronous,
        [NEED_SCHEMA, RESULT0, SCHEMA_REQ, NO_COLUMNS1]
    ),
    pragma!(
        "table_info",
        TableInfo { extended: false },
        [NEED_SCHEMA, RESULT1, SCHEMA_OPT],
        "cid",
        "name",
        "type",
        "notnull",
        "dflt_value",
        "pk",
    ),
    pragma!(
        "table_list",
        TableList,
        [NEED_SCHEMA, RESULT1],
        "schema",
        "name",
        "type",
        "ncol",
        "wr",
        "strict"
    ),
    pragma!(
        "table_xinfo",
        TableInfo { extended: true },
        [NEED_SCHEMA, RESULT1, SCHEMA_OPT],
        "cid",
        "name",
        "type",
        "notnull",
        "dflt_value",
        "pk",
        "hidden",
    ),
    pragma!("temp_store", TempStore, [RESULT0, NO_COLUMNS1]),
    pragma!("temp_store_directory", TempStoreDirectory, [NO_COLUMNS1]),
    pragma!("threads", Threads, [RESULT0]),
    flag("trusted_schema", ConnectionFlags::TRUSTED_SCHEMA),
    pragma!(
        "user_version",
        HeaderValue(BTREE_USER_VERSION),
        [NO_COLUMNS1, RESULT0]
    ),
    pragma!("wal_autocheckpoint", WalAutocheckpoint, []),
    pragma!(
        "wal_checkpoint",
        WalCheckpoint,
        [NEED_SCHEMA],
        "busy",
        "log",
        "checkpointed"
    ),
    flag(
        "writable_schema",
        ConnectionFlags::WRITE_SCHEMA.union(ConnectionFlags::NO_SCHEMA_ERROR),
    ),
];

pub fn pragma_locate(name: &[u8]) -> Option<&'static PragmaDescriptor> {
    PRAGMA_DESCRIPTORS
        .binary_search_by(|pragma| str_i_cmp(pragma.name, name).cmp(&0))
        .ok()
        .map(|index| &PRAGMA_DESCRIPTORS[index])
}

/// Return the legacy synchronous setting (one less than the pager setting).
pub fn get_safety_level(value: &[u8], omit_full: bool, default: u8) -> u8 {
    const LEVELS: &[(&[u8], u8)] = &[
        (b"on", 1),
        (b"no", 0),
        (b"off", 0),
        (b"false", 0),
        (b"yes", 1),
        (b"true", 1),
        (b"extra", 3),
        (b"full", 2),
    ];
    if value.first().is_some_and(u8::is_ascii_digit) {
        return u8::from(atoi(value) != 0);
    }
    let value = &value[..strlen30(Some(value))];
    LEVELS
        .iter()
        .find_map(|&(word, level)| {
            ((!omit_full || level <= 1) && value.eq_ignore_ascii_case(word)).then_some(level)
        })
        .unwrap_or(default)
}

pub fn sqlite3_get_boolean(value: &[u8], default: bool) -> bool {
    get_safety_level(value, true, u8::from(default)) != 0
}

/// `None` requests the current pager locking mode.
pub fn get_locking_mode(value: Option<&[u8]>) -> Option<LockingMode> {
    let value = value?;
    if str_i_cmp(value, b"exclusive") == 0 {
        Some(LockingMode::Exclusive)
    } else if str_i_cmp(value, b"normal") == 0 {
        Some(LockingMode::Normal)
    } else {
        None
    }
}

pub fn get_auto_vacuum(value: &[u8]) -> u8 {
    if str_i_cmp(value, b"full") == 0 {
        return BTREE_AUTOVACUUM_FULL;
    }
    if str_i_cmp(value, b"incremental") == 0 {
        return BTREE_AUTOVACUUM_INCR;
    }
    match atoi(value) {
        i if i == i32::from(BTREE_AUTOVACUUM_FULL) => BTREE_AUTOVACUUM_FULL,
        i if i == i32::from(BTREE_AUTOVACUUM_INCR) => BTREE_AUTOVACUUM_INCR,
        _ => BTREE_AUTOVACUUM_NONE,
    }
}

pub fn get_temp_store(value: &[u8]) -> u8 {
    match value.first() {
        Some(digit @ b'0'..=b'2') => digit - b'0',
        _ if str_i_cmp(value, b"file") == 0 => 1,
        _ if str_i_cmp(value, b"memory") == 0 => 2,
        _ => 0,
    }
}

pub fn invalidate_temp_storage(host: &mut dyn CompileHost) -> DbResult<()> {
    let connection = host.connection();
    if !connection
        .databases
        .get(DbId::TEMP.index())
        .is_some_and(|db| db.btree.is_some())
    {
        return Ok(());
    }
    if !connection.in_autocommit || host.temp_transaction()? != TransactionState::None {
        return Err(DbError::new(
            ResultCode::ERROR,
            "temporary storage cannot be changed from within a transaction",
        ));
    }
    if host.temp_in_backup()? {
        return Err(DbError::new(
            ResultCode::ERROR,
            "temporary storage cannot be changed while a backup is running",
        ));
    }
    host.close_temp_database()?;
    host.reset_all_schemas()
}

pub fn change_temp_storage(host: &mut dyn CompileHost, value: &[u8]) -> DbResult<()> {
    let store = get_temp_store(value);
    if host.temp_store() == store {
        return Ok(());
    }
    invalidate_temp_storage(host)?;
    host.set_temp_store(store)
}

pub fn set_pragma_result_column_names(
    vdbe: &mut VdbeBuilder<'_, '_>,
    pragma: &PragmaDescriptor,
) -> DbResult<()> {
    let columns = if pragma.columns.is_empty() {
        std::slice::from_ref(&pragma.name)
    } else {
        pragma.columns
    };
    let count = u16::try_from(columns.len())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many PRAGMA result columns"))?;
    vdbe.set_num_columns(count)?;
    for (index, &column) in columns.iter().enumerate() {
        vdbe.result_columns()
            .set_name(index, ColumnNameSlot::Name, Some(column))?;
    }
    Ok(())
}

pub fn return_single_int(code: &mut ProgramBuilder, value: i64) -> DbResult<()> {
    code.emit_int64(value, Register(1))?;
    code.emit_op2(Opcode::ResultRow, 1, 1)?;
    Ok(())
}

pub fn return_single_text(code: &mut ProgramBuilder, value: Option<&[u8]>) -> DbResult<()> {
    if let Some(value) = value {
        code.emit_load_string(Register(1), value)?;
        code.emit_op2(Opcode::ResultRow, 1, 1)?;
    }
    Ok(())
}

pub fn set_all_pager_flags(host: &mut dyn CompileHost) -> DbResult<()> {
    let connection = host.connection();
    if !connection.in_autocommit {
        return Ok(());
    }
    let flags = (connection.flags.0 & u64::from(PAGER_FLAGS_MASK)) as u8;
    let count = connection.databases.len();
    for index in 0..count {
        let db = &host.connection().databases[index];
        if db.btree.is_some() {
            debug_assert_eq!(db.safety_level & PAGER_SYNCHRONOUS_MASK, db.safety_level);
            let pager_flags = db.safety_level | flags;
            let id = u8::try_from(index)
                .ok()
                .and_then(DbId::new)
                .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "invalid database slot"))?;
            host.set_pager_flags(id, pager_flags)?;
        }
    }
    Ok(())
}

pub fn action_name(action: ConflictAction) -> &'static [u8] {
    match action {
        ConflictAction::SetNull => b"SET NULL",
        ConflictAction::SetDefault => b"SET DEFAULT",
        ConflictAction::Cascade => b"CASCADE",
        ConflictAction::Restrict => b"RESTRICT",
        _ => {
            debug_assert_eq!(action, ConflictAction::None);
            b"NO ACTION"
        }
    }
}

/// The first index past the last journal mode is the lookup terminator.
pub fn sqlite3_journal_modename(mode: i32) -> Option<&'static [u8]> {
    const NAMES: [&[u8]; JournalMode::Wal as usize + 1] = [
        b"delete",
        b"persist",
        b"off",
        b"truncate",
        b"memory",
        b"wal",
    ];
    debug_assert!((0..=NAMES.len() as i32).contains(&mode));
    NAMES.get(mode as usize).copied()
}

pub fn pragma_funclist_line<'a>(
    code: &mut ProgramBuilder,
    definitions: impl IntoIterator<Item = &'a FuncDef>,
    builtin: bool,
    show_internal: bool,
) -> DbResult<()> {
    const PUBLIC_MASK: u32 = SQLITE_FUNC_CONSTANT
        | SQLITE_FUNC_DIRECT
        | SQLITE_SUBTYPE
        | SQLITE_FUNC_UNSAFE
        | SQLITE_FUNC_INTERNAL;
    let mask = if show_internal { u32::MAX } else { PUBLIC_MASK };
    for definition in definitions {
        if !definition.is_callable()
            || (!show_internal && definition.flags & SQLITE_FUNC_INTERNAL != 0)
        {
            continue;
        }
        let kind: &[u8] = match &definition.implementation {
            FunctionImplementation::Aggregate {
                window: Some(_), ..
            } => b"w",
            FunctionImplementation::Aggregate { .. } => b"a",
            _ => b"s",
        };
        let encodings: [Option<&[u8]>; 4] =
            [None, Some(b"utf8"), Some(b"utf16le"), Some(b"utf16be")];
        let encoding = encodings[(definition.flags & SQLITE_FUNC_ENCMASK) as usize];
        let flags = (definition.flags & mask) ^ SQLITE_FUNC_UNSAFE;
        code.emit_multi_load(
            Register(1),
            &[
                LoadLiteral::String(Some(&definition.name)),
                LoadLiteral::Integer(i32::from(builtin)),
                LoadLiteral::String(Some(kind)),
                LoadLiteral::String(encoding),
                LoadLiteral::Integer(i32::from(definition.arity)),
                LoadLiteral::Integer(flags as i32),
            ],
            true,
        )?;
    }
    Ok(())
}

pub fn integrity_check_result_row(
    code: &mut ProgramBuilder,
    cursor: CursorId,
    column: i32,
) -> DbResult<Pc> {
    code.emit_op2(Opcode::ResultRow, 3, 1)?;
    let branch = code.emit_op3(Opcode::IfPos, 1, 0, 1)?;
    code.emit_op0(Opcode::Halt)?;
    code.jump_here(branch)?;
    if column >= 0 {
        let mut load = Instruction::new(Opcode::Column, 0, column, 3);
        load.p1 = Operand::Cursor(cursor);
        code.emit(load)?;
        code.typeof_column(Register(3))?;
    }
    Ok(branch)
}

pub fn table_skip_integrity_check(
    table: TableId,
    flags: TableFlags,
    only: Option<TableId>,
) -> bool {
    match only {
        Some(target) => table != target,
        None => flags.contains(TableFlags::IMPOSTER),
    }
}

#[cfg(test)]
mod tests {
    use std::{cell::RefCell, num::NonZeroU32, sync::Arc};

    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, BtreeId, CollationHost, ConnectionId,
        ConnectionView, Db, DbFlags, DiagnosticHost, Encoding, FunctionResolution, Index, IndexId,
        IndexSample, InlineFunction, OpenState, Parse, SchemaId, SchemaInitInfo, SqlHost,
        StatementId, Table, Trigger, TriggerId, VirtualTableId, WindowCallbacks, OPFLAG_TYPEOFARG,
        SQLITE_N_LIMIT, SQLITE_RESULT_SUBTYPE,
    };
    use core::vdbemem::Mem;
    use storage::pager::{PAGER_CACHESPILL, PAGER_FULLFSYNC};
    use vm::{ProgramLayout, P4};

    use super::*;
    use crate::host::{CatalogSchema, SchemaObject, VtabPlan, VtabPlanRequest};

    #[test]
    fn pragma_lookup_preserves_profile_aliases_flags_and_column_names() {
        assert!(PRAGMA_DESCRIPTORS
            .windows(2)
            .all(|pair| pair[0].name < pair[1].name));
        assert_eq!(
            pragma_locate(b"lock_proxy_file").is_some(),
            SQLITE_ENABLE_LOCKING_STYLE
        );
        for absent in [
            b"table".as_slice(),
            b"future_setting",
            b"vdbe_trace",
            b"data_store_directory",
        ] {
            assert!(pragma_locate(absent).is_none());
        }

        let pragma = pragma_locate(b"TaBlE_XiNfO\0ignored").unwrap();
        assert_eq!(pragma.kind, PragmaKind::TableInfo { extended: true });
        assert!(pragma.flags.contains(PragmaFlags::RESULT1));
        assert!(pragma.flags.contains(PragmaFlags::SCHEMA_OPT));
        assert!(!pragma.flags.contains(PragmaFlags::NO_COLUMNS1));
        let mut parse = Parse::default();
        let mut vdbe = VdbeBuilder::new(&mut parse, 100).unwrap();
        set_pragma_result_column_names(&mut vdbe, pragma).unwrap();
        assert_eq!(vdbe.code().layout.result_columns, 7);
        assert_eq!(
            vdbe.result_columns().name(6, ColumnNameSlot::Name),
            Some(b"hidden".as_slice())
        );
        let pragma = pragma_locate(b"CACHE_SIZE").unwrap();
        assert!(pragma.flags.contains(PragmaFlags::NO_COLUMNS1));
        set_pragma_result_column_names(&mut vdbe, pragma).unwrap();
        assert_eq!(vdbe.code().layout.result_columns, 1);
        assert_eq!(
            vdbe.result_columns().name(0, ColumnNameSlot::Name),
            Some(b"cache_size".as_slice())
        );
    }

    #[test]
    fn pragma_values_follow_legacy_numeric_and_keyword_rules() {
        assert_eq!(get_safety_level(b"2suffix", false, 3), 1);
        assert_eq!(get_safety_level(b"0x80000000", false, 3), 0);
        assert_eq!(get_safety_level(b"2147483648", false, 3), 0);
        assert_eq!(get_safety_level(b"-1", false, 3), 3);
        assert_eq!(get_safety_level(b"NORMAL", false, 3), 3);
        assert_eq!(get_safety_level(b"FuLl", false, 0), 2);
        assert_eq!(get_safety_level(b"Extra", false, 0), 3);
        assert!(sqlite3_get_boolean(b"Extra", true));
        assert!(!sqlite3_get_boolean(b"Full", false));
        assert!(!sqlite3_get_boolean(b"FaLsE\0suffix", true));
        assert!(sqlite3_get_boolean(b"Yes", false));

        assert_eq!(get_auto_vacuum(b"+2suffix"), BTREE_AUTOVACUUM_INCR);
        assert_eq!(get_auto_vacuum(b"0x1"), BTREE_AUTOVACUUM_FULL);
        assert_eq!(get_auto_vacuum(b"3"), BTREE_AUTOVACUUM_NONE);
        assert_eq!(get_auto_vacuum(b"INCREMENTAL"), BTREE_AUTOVACUUM_INCR);
        assert_eq!(get_temp_store(b"20"), 2);
        assert_eq!(get_temp_store(b"+2"), 0);
        assert_eq!(get_temp_store(b"FiLE"), 1);
        assert_eq!(get_temp_store(b""), 0);
        assert_eq!(
            get_locking_mode(Some(b"ExcLusiVe")),
            Some(LockingMode::Exclusive)
        );
        assert_eq!(get_locking_mode(Some(b"norm")), None);
        assert_eq!(get_locking_mode(None), None);
    }

    #[test]
    fn single_results_preserve_64_bit_values_and_distinguish_absent_from_empty_text() {
        let mut code = ProgramBuilder::new(ProgramLayout::default());
        return_single_text(&mut code, None).unwrap();
        assert_eq!(code.next_pc(), Pc(0));
        return_single_int(&mut code, i64::MIN + 17).unwrap();
        let load = code.instruction_mut(Pc(0)).unwrap();
        assert_eq!(load.opcode, Opcode::Int64);
        assert_eq!(load.packed_bits().unwrap() as i64, i64::MIN + 17);
        assert_eq!(load.p2, Operand::Register(Register(1)));
        return_single_text(&mut code, Some(b"")).unwrap();
        let load = code.instruction_mut(Pc(2)).unwrap();
        assert_eq!(load.opcode, Opcode::String8);
        assert!(matches!(&load.p4, P4::Bytes(bytes) if bytes.is_empty()));
        for pc in [Pc(1), Pc(3)] {
            let row = code.instruction_mut(pc).unwrap();
            assert_eq!(row.opcode, Opcode::ResultRow);
            assert_eq!((row.p1, row.p2), (Operand::Int(1), Operand::Int(1)));
        }

        let mut limited = ProgramBuilder::with_opcode_limit(ProgramLayout::default(), 1);
        assert_eq!(
            return_single_int(&mut limited, 1).unwrap_err().code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn function_list_preserves_order_filters_and_inverts_the_unsafe_bit() {
        let finalize: core::sqliteint::FunctionFinal = Arc::new(|_| {});
        let step: core::sqliteint::FunctionStep = Arc::new(|_, _| {});
        let window = FuncDef {
            name: Arc::from(b"win".as_slice()),
            arity: -1,
            encoding: Encoding::Utf16Le,
            flags: Encoding::Utf16Le as u32 | SQLITE_FUNC_CONSTANT | SQLITE_RESULT_SUBTYPE,
            implementation: FunctionImplementation::Aggregate {
                step: step.clone(),
                finalize: finalize.clone(),
                window: Some(WindowCallbacks {
                    value: finalize.clone(),
                    inverse: step.clone(),
                }),
            },
            destructor: None,
        };
        let aggregate = FuncDef {
            name: Arc::from(b"agg".as_slice()),
            arity: 1,
            encoding: Encoding::Utf16Be,
            flags: Encoding::Utf16Be as u32 | SQLITE_FUNC_INTERNAL | SQLITE_FUNC_UNSAFE,
            implementation: FunctionImplementation::Aggregate {
                step,
                finalize,
                window: None,
            },
            destructor: None,
        };
        let inline = FuncDef {
            name: Arc::from(b"inline".as_slice()),
            arity: 2,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32,
            implementation: FunctionImplementation::Inline(InlineFunction::Coalesce),
            destructor: None,
        };
        let disabled = FuncDef::disabled(Arc::from(b"gone".as_slice()), 1, Encoding::Utf8);

        let mut code = ProgramBuilder::new(ProgramLayout::default());
        let defs = [&window, &disabled, &aggregate, &inline];
        pragma_funclist_line(&mut code, defs, true, false).unwrap();
        assert_eq!(code.next_pc(), Pc(14));
        let public_flags = code.instruction_mut(Pc(5)).unwrap().p1.as_i32().unwrap();
        assert_eq!(
            public_flags as u32,
            SQLITE_FUNC_CONSTANT | SQLITE_FUNC_UNSAFE
        );
        let arity = code.instruction_mut(Pc(4)).unwrap().p1;
        assert_eq!(arity, Operand::Int(-1));
        for (pc, value) in [
            (0, b"win".as_slice()),
            (2, b"w"),
            (3, b"utf16le"),
            (7, b"inline"),
            (9, b"s"),
        ] {
            assert!(
                matches!(&code.instruction_mut(Pc(pc)).unwrap().p4, P4::Bytes(bytes) if bytes.as_ref() == value)
            );
        }
        pragma_funclist_line(&mut code, defs, false, true).unwrap();
        assert_eq!(code.next_pc(), Pc(35));
        for (pc, value) in [(21, b"agg".as_slice()), (23, b"a"), (24, b"utf16be")] {
            assert!(
                matches!(&code.instruction_mut(Pc(pc)).unwrap().p4, P4::Bytes(bytes) if bytes.as_ref() == value)
            );
        }
        assert_eq!(code.instruction_mut(Pc(22)).unwrap().p1, Operand::Int(0));
        let aggregate_flags = code.instruction_mut(Pc(26)).unwrap().p1.as_i32().unwrap();
        assert_eq!(
            aggregate_flags as u32,
            Encoding::Utf16Be as u32 | SQLITE_FUNC_INTERNAL
        );
    }

    #[test]
    fn integrity_check_branches_past_halt_and_reloads_only_the_requested_column() {
        let mut code = ProgramBuilder::new(ProgramLayout::default());
        let first = integrity_check_result_row(&mut code, CursorId(2), -1).unwrap();
        let second = integrity_check_result_row(&mut code, CursorId(2), 5).unwrap();
        for (branch, target) in [(first, Pc(3)), (second, Pc(6))] {
            let row = code.instruction_mut(Pc(branch.0 - 1)).unwrap();
            assert_eq!(row.opcode, Opcode::ResultRow);
            assert_eq!((row.p1, row.p2), (Operand::Int(3), Operand::Int(1)));
            let jump = code.instruction_mut(branch).unwrap();
            assert_eq!(jump.opcode, Opcode::IfPos);
            assert_eq!(jump.p2, Operand::Address(target));
            assert_eq!((jump.p1, jump.p3), (Operand::Int(1), Operand::Int(1)));
            assert_eq!(
                code.instruction_mut(Pc(branch.0 + 1)).unwrap().opcode,
                Opcode::Halt
            );
        }
        assert_eq!(code.next_pc(), Pc(7));
        let load = code.instruction_mut(Pc(6)).unwrap();
        assert_eq!(load.opcode, Opcode::Column);
        assert_eq!(load.p1, Operand::Cursor(CursorId(2)));
        assert_eq!((load.p2, load.p3), (Operand::Int(5), Operand::Int(3)));
        assert_eq!(load.p5, u16::from(OPFLAG_TYPEOFARG));

        assert!(table_skip_integrity_check(
            TableId(1),
            TableFlags::IMPOSTER,
            None
        ));
        assert!(!table_skip_integrity_check(
            TableId(1),
            TableFlags::IMPOSTER,
            Some(TableId(1))
        ));
        assert!(table_skip_integrity_check(
            TableId(1),
            TableFlags::default(),
            Some(TableId(2))
        ));
    }

    #[test]
    fn names_for_foreign_key_actions_and_journal_mode_scan() {
        for (action, name) in [
            (ConflictAction::None, b"NO ACTION".as_slice()),
            (ConflictAction::SetNull, b"SET NULL"),
            (ConflictAction::SetDefault, b"SET DEFAULT"),
            (ConflictAction::Cascade, b"CASCADE"),
            (ConflictAction::Restrict, b"RESTRICT"),
        ] {
            assert_eq!(action_name(action), name);
        }
        assert_eq!(
            (0..)
                .map_while(sqlite3_journal_modename)
                .collect::<Vec<_>>(),
            [
                b"delete".as_slice(),
                b"persist",
                b"off",
                b"truncate",
                b"memory",
                b"wal"
            ]
        );
    }

    struct Host {
        databases: [Db; 3],
        schema_load: SchemaInitInfo,
        autocommit: bool,
        transaction: TransactionState,
        backup: bool,
        store: u8,
        close_error: Option<DbError>,
        events: RefCell<Vec<&'static str>>,
        pager_flags: Vec<(DbId, u8)>,
    }

    impl Host {
        fn new() -> Self {
            let db = |id, btree: bool, safety_level| Db {
                schema_name: Box::default(),
                btree: btree.then_some(BtreeId(id)),
                safety_level,
                explicit_synchronous: false,
                schema: SchemaId(id),
            };
            Self {
                databases: [db(0, true, 3), db(1, true, 1), db(2, false, 2)],
                schema_load: SchemaInitInfo::default(),
                autocommit: true,
                transaction: TransactionState::None,
                backup: false,
                store: 1,
                close_error: None,
                events: RefCell::default(),
                pager_flags: Vec::new(),
            }
        }
    }

    macro_rules! unexpected_calls {
        ($(fn $name:ident($($arg:tt)*) -> $result:ty;)*) => {
            $(fn $name($($arg)*) -> $result {
                panic!(concat!("unexpected compile host call: ", stringify!($name)))
            })*
        };
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &self.databases,
                encoding: Encoding::Utf8,
                flags: ConnectionFlags::FULL_FSYNC
                    .union(ConnectionFlags::CACHE_SPILL)
                    .union(ConnectionFlags::WRITE_SCHEMA),
                db_flags: DbFlags::default(),
                disabled_optimizations: 0,
                limits: &[0; SQLITE_N_LIMIT],
                schema_load: &self.schema_load,
                in_autocommit: self.autocommit,
                open_state: OpenState::Open,
            }
        }

        fn temp_store(&self) -> u8 {
            self.store
        }

        fn temp_transaction(&self) -> DbResult<TransactionState> {
            self.events.borrow_mut().push("transaction");
            Ok(self.transaction)
        }

        fn temp_in_backup(&self) -> DbResult<bool> {
            self.events.borrow_mut().push("backup");
            Ok(self.backup)
        }

        fn close_temp_database(&mut self) -> DbResult<()> {
            self.events.get_mut().push("close");
            if let Some(error) = &self.close_error {
                return Err(error.clone());
            }
            self.databases[DbId::TEMP.index()].btree = None;
            Ok(())
        }

        fn reset_all_schemas(&mut self) -> DbResult<()> {
            assert!(self.databases[DbId::TEMP.index()].btree.is_none());
            self.events.get_mut().push("reset");
            Ok(())
        }

        fn set_temp_store(&mut self, store: u8) -> DbResult<()> {
            self.events.get_mut().push("set");
            self.store = store;
            Ok(())
        }

        fn set_pager_flags(&mut self, db: DbId, flags: u8) -> DbResult<()> {
            self.pager_flags.push((db, flags));
            Ok(())
        }

        unexpected_calls! {
            fn schema(&self, _: DbId) -> DbResult<CatalogSchema<'_>>;
            fn table(&self, _: TableId) -> DbResult<&Table>;
            fn index(&self, _: IndexId) -> DbResult<&Index>;
            fn trigger(&self, _: TriggerId) -> DbResult<&Trigger>;
            fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]>;
            fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()>;
            fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_>;
            fn collations(&mut self) -> &mut dyn CollationHost;
            fn diagnostics(&mut self) -> &mut dyn DiagnosticHost;
            fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
            fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId>;
            fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()>;
            fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    #[test]
    fn temp_store_invalidates_open_temp_before_publishing_the_change() {
        let mut host = Host::new();
        host.autocommit = false;
        change_temp_storage(&mut host, b"FILE").unwrap();
        assert!(host.events.get_mut().is_empty());
        let err = change_temp_storage(&mut host, b"memory").unwrap_err();
        assert_eq!(err.code, ResultCode::ERROR);
        assert_eq!(
            err.message_bytes(),
            b"temporary storage cannot be changed from within a transaction"
        );
        assert!(host.events.get_mut().is_empty());

        host.autocommit = true;
        host.transaction = TransactionState::Read;
        assert_eq!(
            change_temp_storage(&mut host, b"memory").unwrap_err().code,
            ResultCode::ERROR
        );
        assert_eq!(host.events.get_mut().as_slice(), ["transaction"]);
        host.events.get_mut().clear();
        host.transaction = TransactionState::None;
        host.backup = true;
        let err = change_temp_storage(&mut host, b"memory").unwrap_err();
        assert_eq!(
            err.message_bytes(),
            b"temporary storage cannot be changed while a backup is running"
        );
        assert_eq!(host.events.get_mut().as_slice(), ["transaction", "backup"]);
        assert_eq!(host.store, 1);

        host.backup = false;
        host.close_error = Some(DbError::new(ResultCode::IOERR, "TEMP close failed"));
        host.events.get_mut().clear();
        assert_eq!(
            change_temp_storage(&mut host, b"memory").unwrap_err().code,
            ResultCode::IOERR
        );
        assert_eq!(
            host.events.get_mut().as_slice(),
            ["transaction", "backup", "close"]
        );
        assert_eq!(host.store, 1);

        host.close_error = None;
        host.events.get_mut().clear();
        change_temp_storage(&mut host, b"memory").unwrap();
        assert_eq!(
            host.events.get_mut().as_slice(),
            ["transaction", "backup", "close", "reset", "set"]
        );
        assert_eq!(host.store, 2);
        host.events.get_mut().clear();
        host.autocommit = false;
        change_temp_storage(&mut host, b"0").unwrap();
        assert_eq!(host.events.get_mut().as_slice(), ["set"]);
        assert_eq!(host.store, 0);
    }

    #[test]
    fn pager_flags_apply_only_in_autocommit_and_only_to_open_databases() {
        let mut host = Host::new();
        host.autocommit = false;
        set_all_pager_flags(&mut host).unwrap();
        assert!(host.pager_flags.is_empty());
        host.autocommit = true;
        set_all_pager_flags(&mut host).unwrap();
        let flags = PAGER_FULLFSYNC | PAGER_CACHESPILL;
        assert_eq!(
            host.pager_flags,
            [(DbId::MAIN, flags | 3), (DbId::TEMP, flags | 1)]
        );
    }
}
