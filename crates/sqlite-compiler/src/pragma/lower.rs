//! Prepare-time PRAGMA effects and their VM programs.

use std::{num::NonZeroU32, ops::ControlFlow, sync::Arc};

use core::ctime::compile_options;
use core::malloc::{sqlite3_hard_heap_limit64, sqlite3_soft_heap_limit64};
use core::sqliteint::{
    Affinity, AuthorizerDecision, CheckpointMode, Column, ColumnFlags, ColumnType, ConflictAction,
    ConnectionFlags, CursorId, DbError, DbFlags, DbId, DbResult, Encoding, ExprLiteral, FKey,
    ForeignKeyColumn, Index, IndexId, IndexedColumn, IntegerParse, KeyCollation, LocateFlags, Pc,
    PrepareFlags, Register, ResultCode, SchemaRoot, SortFlags, TableFlags, TableId, TableKind,
    Token, Value, SQLITE_MAX_DB, SQLITE_UTF16NATIVE,
};
use core::sqlitelimit::SQLITE_DEFAULT_CACHE_SIZE;
use core::util::{atoi, dec_or_hex_to_i64, get_int32};
use core::vdbemem::{value_from_expr, ValueSettings};
use storage::btree::{
    BTREE_DEFAULT_CACHE_SIZE, BTREE_INCR_VACUUM, BTREE_LARGEST_ROOT_PAGE, BTREE_SCHEMA_VERSION,
};
use storage::pager::{PAGER_JOURNALMODE_QUERY, PAGER_SYNCHRONOUS_MASK};
use syntax::parse::part_01::ParseError;
use syntax::tokenize::SQLITE_PREPARE_DONT_LOG;
use vm::vdbeaux::part_01::{ColumnNameSlot, LoadLiteral};
use vm::Operand::{Address, Cursor, Database, Int, Label as Lab, Register as Reg};
use vm::{Opcode, Operand, ProgramBuilder, P4};

use super::descriptors::{
    action_name, change_temp_storage, get_auto_vacuum, get_locking_mode, get_safety_level,
    integrity_check_result_row, pragma_funclist_line, pragma_locate, return_single_int,
    return_single_text, set_all_pager_flags, set_pragma_result_column_names, sqlite3_get_boolean,
    sqlite3_journal_modename, table_skip_integrity_check, PragmaFlags, PragmaKind,
    PRAGMA_DESCRIPTORS, SQLITE_DEFAULT_OPTIMIZE_LIMIT,
};
use crate::auth::auth_check;
use crate::build::catalog::{
    authorize_column_default, column_expr, find_index, find_table, find_table_in_schema,
    locate_table, name_from_token, preferred_table_name, table_column_to_index,
    table_column_to_storage, two_part_name,
};
use crate::build::sources_txn::{
    begin_write_operation, code_verify_named_schema, code_verify_schema, open_temp_database,
};
use crate::build::tables::{view_get_column_names, ViewColumns};
use crate::delete::{
    copy_bytes, emit, error_parts, generate_index_key, internal, label, op, open_index,
    parse_status, register_at, table_lock, IndexKey, IndexKeyInput,
};
use crate::expr::emit::{ExprEmitServices, ExprEmitter, SelfTable};
use crate::expr::matching_aggregates::{get_temp_range, release_temp_range};
use crate::fkey::fk_locate_index;
use crate::insert::{sqlite3_open_table, sqlite3_open_table_and_indices};
use crate::select::output::SelectOutputTypes;
use crate::spine::CompileContext;
use crate::trigger::{TriggerCodeServices, TriggerTable};
use crate::update::sqlite3_column_default;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const SQLITE_PRAGMA: i32 = 19;
const SQLITE_INTEGRITY_CHECK_ERROR_MAX: i32 = 100;
const SQLITE_LIMIT_WORKER_THREADS: usize = 11;
const ZERO: Operand = Int(0);

struct EncName {
    name: &'static [u8],
    encoding: Encoding,
}

const ENCODING_NAMES: &[EncName] = &[
    EncName {
        name: b"UTF8",
        encoding: Encoding::Utf8,
    },
    EncName {
        name: b"UTF-8",
        encoding: Encoding::Utf8,
    },
    EncName {
        name: b"UTF-16le",
        encoding: Encoding::Utf16Le,
    },
    EncName {
        name: b"UTF-16be",
        encoding: Encoding::Utf16Be,
    },
    EncName {
        name: b"UTF16le",
        encoding: Encoding::Utf16Le,
    },
    EncName {
        name: b"UTF16be",
        encoding: Encoding::Utf16Be,
    },
    EncName {
        name: b"UTF-16",
        encoding: SQLITE_UTF16NATIVE,
    },
    EncName {
        name: b"UTF16",
        encoding: SQLITE_UTF16NATIVE,
    },
];

pub(crate) fn sqlite3_pragma<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    services: &mut (impl TriggerCodeServices + SelectOutputTypes + ExprEmitServices),
    first: Token<'sql>,
    second: Option<Token<'sql>>,
    value: Option<Token<'sql>>,
    minus: bool,
    mut random_suffix: impl FnMut() -> DbResult<u32>,
) -> Result<(), ParseError> {
    let marker = context.with_vdbe(|vdbe| {
        vdbe.parser().registers = vdbe.parser().registers.max(2);
        vdbe.code().run_only_once()
    })?;
    let (db, name) = two_part_name(context, first, second)?;
    if db == DbId::TEMP {
        open_temp_database(context)?;
    }
    let name = name_from_token(Some(name))?.ok_or_else(|| internal("missing PRAGMA name"))?;
    let argument =
        if minus {
            let value = value.ok_or_else(|| internal("missing signed PRAGMA argument"))?;
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(
                    value.bytes.len().checked_add(1).ok_or_else(|| {
                        DbError::new(ResultCode::TOOBIG, "PRAGMA argument too large")
                    })?,
                )
                .map_err(DbError::from)?;
            bytes.push(b'-');
            bytes.extend_from_slice(value.bytes);
            Some(bytes.into_boxed_slice())
        } else {
            name_from_token(value)?
        };
    let argument = argument.as_deref();
    let schema = second
        .filter(|token| !token.bytes.is_empty())
        .map(|_| database_name(context, db))
        .transpose()?;
    let schema = schema.as_deref();
    match auth_check(context, SQLITE_PRAGMA, Some(&name), argument, schema)? {
        AuthorizerDecision::Allow => {}
        AuthorizerDecision::Ignore => return Ok(()),
        AuthorizerDecision::Deny => {
            return Err(context
                .with_parse(|parse| {
                    Ok(parse
                        .error
                        .clone()
                        .unwrap_or_else(|| DbError::new(ResultCode::AUTH, "not authorized")))
                })?
                .into());
        }
    }
    if let ControlFlow::Break(text) =
        context.edit_parse(|_, host| host.pragma_file_control(db, &name, argument))?
    {
        context.with_vdbe(|vdbe| {
            vdbe.set_num_columns(1)?;
            vdbe.result_columns()
                .set_name(0, ColumnNameSlot::Name, text.as_deref())?;
            return_single_text(vdbe.code(), text.as_deref())
        })?;
        return Ok(());
    }
    let Some(pragma) = pragma_locate(&name) else {
        return Ok(());
    };
    if pragma.flags.contains(PragmaFlags::NEED_SCHEMA) {
        context.read_schema()?;
    }
    if !pragma.flags.contains(PragmaFlags::NO_COLUMNS)
        && (!pragma.flags.contains(PragmaFlags::NO_COLUMNS1) || argument.is_none())
    {
        context.with_vdbe(|vdbe| set_pragma_result_column_names(vdbe, pragma))?;
    }
    use PragmaKind::*;
    match pragma.kind {
        DefaultCacheSize => default_cache_size(context, db, argument.map(atoi))?,
        PageSize => {
            if let Some(size) = argument.map(atoi) {
                let result =
                    context.edit_parse(|_, host| Ok(host.set_database_page_size(db, size)))?;
                if let Err(error) = result {
                    if error.code.primary() == ResultCode::NOMEM {
                        if let Some(memory) = context.connection_memory() {
                            memory.oom_fault();
                        }
                        return Err(error.into());
                    }
                    // The CompileHost default reports an unavailable service, not a resize result.
                    if error.code == ResultCode::INTERNAL
                        && error.message_bytes()
                            == b"compile host does not support setting the database page size"
                    {
                        return Err(error.into());
                    }
                    // The requested size remains pending for VACUUM.
                }
            } else {
                let size = context.edit_parse(|_, host| host.database_page_size(db))?;
                single_int(context, size.into())?;
            }
        }
        SecureDelete => {
            let mode = argument.map(|value| {
                if value.eq_ignore_ascii_case(b"fast") {
                    2
                } else {
                    u8::from(sqlite3_get_boolean(value, false))
                }
            });
            if schema.is_none() && mode.is_some() {
                for target in databases(context, None, true)? {
                    context.edit_parse(|_, host| host.database_secure_delete(target, mode))?;
                }
            }
            let mode = context.edit_parse(|_, host| host.database_secure_delete(db, mode))?;
            single_int(context, mode.into())?;
        }
        PageCount { maximum } => {
            code_verify_schema(context, db)?;
            let dest = context.alloc_registers(NonZeroU32::MIN)?;
            if maximum {
                let pages = argument
                    .and_then(exact_i64)
                    .unwrap_or(0)
                    .clamp(0, 0xffff_fffe);
                op(
                    context,
                    Opcode::MaxPgcnt,
                    [Database(db), Reg(dest), Int(pages as i32)],
                )?;
            } else {
                op(context, Opcode::Pagecount, [Database(db), Reg(dest), ZERO])?;
            }
            result_row(context, dest, 1)?;
        }
        LockingMode => {
            let request = get_locking_mode(argument);
            let effective = if schema.is_none() {
                if request.is_none() {
                    context.edit_parse(|_, host| host.default_locking_mode(None))?
                } else {
                    for target in databases(context, None, true)?
                        .into_iter()
                        .filter(|id| *id != DbId::MAIN && *id != DbId::TEMP)
                    {
                        context
                            .edit_parse(|_, host| host.database_locking_mode(target, request))?;
                    }
                    context.edit_parse(|_, host| host.default_locking_mode(request))?;
                    context.edit_parse(|_, host| host.database_locking_mode(db, request))?
                }
            } else {
                context.edit_parse(|_, host| host.database_locking_mode(db, request))?
            };
            single_text(
                context,
                Some(match effective {
                    storage::pager::LockingMode::Normal => b"normal",
                    storage::pager::LockingMode::Exclusive => b"exclusive",
                }),
            )?;
        }
        JournalMode => {
            let mode = journal_mode(argument, context.connection().flags);
            let only = (schema.is_some() || mode < 0).then_some(db);
            for target in databases(context, only, true)?.into_iter().rev() {
                uses_btree(context, target)?;
                op(
                    context,
                    Opcode::JournalMode,
                    [Database(target), Reg(Register(1)), Int(mode)],
                )?;
            }
            result_row(context, Register(1), 1)?;
        }
        JournalSizeLimit => {
            let limit = argument.map(|value| parsed_i64(value).max(-1));
            let effective =
                context.edit_parse(|_, host| host.database_journal_size_limit(db, limit))?;
            single_int(context, effective)?;
        }
        AutoVacuum => auto_vacuum(context, db, argument)?,
        IncrementalVacuum => incremental_vacuum(context, db, argument)?,
        CacheSize => {
            if let Some(size) = argument.map(atoi) {
                context.edit_parse(|_, host| host.set_database_cache_size(db, size))?;
            } else {
                let size = context.catalog_schema(db)?.schema.cache_size;
                single_int(context, size.into())?;
            }
        }
        CacheSpill => {
            if let Some(value) = argument {
                let size = get_int32(value);
                if size.is_some() {
                    context.edit_parse(|_, host| host.database_spill_size(db, size))?;
                }
                set_flag(
                    context,
                    ConnectionFlags::CACHE_SPILL,
                    sqlite3_get_boolean(value, size != Some(0)),
                )?;
                context.edit_parse(|_, host| set_all_pager_flags(host))?;
            } else {
                let size = if context
                    .connection()
                    .flags
                    .contains(ConnectionFlags::CACHE_SPILL)
                {
                    context.edit_parse(|_, host| host.database_spill_size(db, None))?
                } else {
                    0
                };
                single_int(
                    context,
                    i64::try_from(size).map_err(|_| internal("invalid cache spill size"))?,
                )?;
            }
        }
        MmapSize => {
            if core::sqliteint::SQLITE_MAX_MMAP_SIZE == 0 {
                single_int(context, 0)?;
            } else {
                if let Some(value) = argument {
                    context.edit_parse(|_, host| {
                        host.set_mmap_limit(schema.map(|_| db), parsed_i64(value))
                    })?;
                }
                match context.edit_parse(|_, host| host.database_mmap_limit(db)) {
                    Ok(size) => single_int(context, size)?,
                    Err(error) if error.code == ResultCode::NOTFOUND => {}
                    Err(error) => return Err(error.into()),
                }
            }
        }
        TempStore => {
            if let Some(value) = argument {
                context.edit_parse(|_, host| change_temp_storage(host, value))?;
            } else {
                let store = context.edit_parse(|_, host| Ok(host.temp_store()))?;
                single_int(context, store.into())?;
            }
        }
        TempStoreDirectory => {
            if let Some(value) = argument {
                context.edit_parse(|_, host| {
                    host.set_temp_store_directory((!value.is_empty()).then_some(value))
                })?;
            } else {
                let path = context.edit_parse(|_, host| host.temp_store_directory())?;
                single_text(context, path.as_deref())?;
            }
        }
        LockProxyFile => {
            if let Some(value) = argument {
                let status = context.edit_parse(|_, host| {
                    host.set_lock_proxy_file(db, (!value.is_empty()).then_some(value))
                })?;
                if status != ResultCode::OK {
                    return Err(
                        DbError::new(ResultCode::ERROR, "failed to set lock proxy file").into(),
                    );
                }
            } else {
                let (_, path) = context.edit_parse(|_, host| host.lock_proxy_file(db))?;
                single_text(context, path.as_deref())?;
            }
        }
        Synchronous => {
            if let Some(value) = argument {
                if !context.connection().in_autocommit {
                    return Err(DbError::new(
                        ResultCode::ERROR,
                        "Safety level may not be changed inside a transaction",
                    )
                    .into());
                }
                if db != DbId::TEMP {
                    let level = synchronous_level(value);
                    context.edit_parse(|_, host| {
                        host.set_database_synchronous(db, level)?;
                        set_all_pager_flags(host)
                    })?;
                }
            } else {
                let level = context
                    .connection()
                    .databases
                    .get(db.index())
                    .ok_or_else(|| internal("missing database for synchronous PRAGMA"))?
                    .safety_level;
                single_int(context, i64::from(level) - 1)?;
            }
        }
        Flag(mask) => flag_pragma(context, mask, argument)?,
        TableInfo { extended } => {
            if let Some(table) = argument {
                table_info(
                    context,
                    services,
                    schema,
                    table,
                    extended,
                    &mut random_suffix,
                )?;
            }
        }
        TableList => table_list(context, schema.map(|_| db), schema, argument)?,
        IndexInfo { extended } => {
            if let Some(index) = argument {
                index_info(context, schema, index, extended)?;
            }
        }
        IndexList => {
            if let Some(table) = argument {
                index_list(context, schema, table)?;
            }
        }
        DatabaseList => database_list(context)?,
        CollationList => registry_list(context, true)?,
        ModuleList => registry_list(context, false)?,
        FunctionList => {
            let show_internal = context
                .connection()
                .db_flags
                .contains(DbFlags::INTERNAL_FUNC);
            ensure_registers(context, 6)?;
            context.edit_vdbe(|vdbe, host| {
                host.visit_pragma_functions(&mut |definition, builtin| {
                    pragma_funclist_line(vdbe.code(), [definition], builtin, show_internal)
                })
            })?;
        }
        PragmaList => context.with_vdbe(|vdbe| {
            for descriptor in PRAGMA_DESCRIPTORS {
                return_single_text(vdbe.code(), Some(descriptor.name))?;
            }
            Ok(())
        })?,
        ForeignKeyList => {
            if let Some(table) = argument {
                foreign_key_list(context, schema, table)?;
            }
        }
        ForeignKeyCheck => foreign_key_check(context, services, db, schema, argument)?,
        CaseSensitiveLike => {
            if let Some(value) = argument {
                context.edit_parse(|_, host| {
                    host.register_like_functions(sqlite3_get_boolean(value, false))
                })?;
            }
        }
        IntegrityCheck { quick } => {
            let limit = value.and_then(|token| get_int32(token.bytes));
            integrity_check(
                context,
                services,
                schema.map(|_| db),
                schema,
                argument,
                limit,
                quick,
            )?;
        }
        PragmaKind::Encoding => encoding(context, argument)?,
        HeaderValue(cookie) => {
            header_value(context, db, cookie as i32, pragma.flags, argument, marker)?
        }
        CompileOptions => {
            context.with_vdbe(|vdbe| {
                for option in compile_options() {
                    return_single_text(vdbe.code(), Some(option.as_bytes()))?;
                }
                vdbe.code().make_reusable(marker)
            })?;
        }
        WalCheckpoint => {
            ensure_registers(context, 3)?;
            let target = schema.map_or(Int(SQLITE_MAX_DB as i32), |_| Database(db));
            op(
                context,
                Opcode::Checkpoint,
                [target, Int(checkpoint_mode(argument)), Reg(Register(1))],
            )?;
            result_row(context, Register(1), 3)?;
        }
        WalAutocheckpoint => {
            let frames =
                context.edit_parse(|_, host| host.wal_autocheckpoint(argument.map(atoi)))?;
            single_int(context, frames.into())?;
        }
        ShrinkMemory => context.edit_parse(|_, host| host.release_connection_memory())?,
        Optimize => optimize(
            context,
            schema.map(|_| db),
            argument.map_or(0xfffe, |value| atoi(value) as u32),
        )?,
        BusyTimeout => {
            let timeout =
                context.edit_parse(|_, host| host.busy_timeout(argument.and_then(get_int32)))?;
            single_int(context, timeout.into())?;
        }
        SoftHeapLimit => {
            if let Some(limit) = argument.and_then(exact_i64) {
                sqlite3_soft_heap_limit64(limit);
            }
            single_int(context, sqlite3_soft_heap_limit64(-1))?;
        }
        HardHeapLimit => {
            if let Some(limit) = argument.and_then(exact_i64).filter(|&limit| limit > 0) {
                let old = sqlite3_hard_heap_limit64(-1);
                if old == 0 || old > limit {
                    sqlite3_hard_heap_limit64(limit);
                }
            }
            single_int(context, sqlite3_hard_heap_limit64(-1))?;
        }
        Threads => {
            if let Some(limit) = unsigned_limit(argument) {
                context.edit_parse(|_, host| host.set_worker_thread_limit(limit as i32))?;
            }
            single_int(
                context,
                i64::from(context.connection().limits[SQLITE_LIMIT_WORKER_THREADS]),
            )?;
        }
        AnalysisLimit => {
            let limit =
                context.edit_parse(|_, host| host.analysis_limit(unsigned_limit(argument)))?;
            single_int(context, limit.into())?;
        }
    }
    Ok(())
}

fn database_name(context: &Context<'_, '_, '_>, db: DbId) -> DbResult<Box<[u8]>> {
    let connection = context.connection();
    let slot = connection
        .databases
        .get(db.index())
        .ok_or_else(|| internal("missing PRAGMA database"))?;
    copy_bytes(&slot.schema_name)
}

fn databases(
    context: &Context<'_, '_, '_>,
    only: Option<DbId>,
    open_only: bool,
) -> DbResult<Vec<DbId>> {
    let connection = context.connection();
    let mut ids = Vec::new();
    ids.try_reserve_exact(connection.databases.len())?;
    for (index, slot) in connection.databases.iter().enumerate() {
        let id = u8::try_from(index)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(|| internal("invalid PRAGMA database slot"))?;
        if only.is_none_or(|db| db == id) && (!open_only || slot.btree.is_some()) {
            ids.push(id);
        }
    }
    Ok(ids)
}

fn exact_i64(value: &[u8]) -> Option<i64> {
    match dec_or_hex_to_i64(value) {
        IntegerParse::Exact(n) => Some(n),
        _ => None,
    }
}

fn parsed_i64(value: &[u8]) -> i64 {
    match dec_or_hex_to_i64(value) {
        IntegerParse::Exact(n)
        | IntegerParse::TrailingText(n)
        | IntegerParse::NotInteger(n)
        | IntegerParse::Overflow(n) => n,
        IntegerParse::PositiveTwoTo63 => i64::MAX,
    }
}

fn unsigned_limit(argument: Option<&[u8]>) -> Option<u32> {
    argument
        .and_then(exact_i64)
        .filter(|&n| n >= 0)
        .map(|n| (n & 0x7fff_ffff) as u32)
}

fn journal_mode(argument: Option<&[u8]>, flags: ConnectionFlags) -> i32 {
    let query = i32::from(PAGER_JOURNALMODE_QUERY);
    let Some(argument) = argument else {
        return query;
    };
    (0..=storage::pager::JournalMode::Wal as i32)
        .find(|&mode| {
            sqlite3_journal_modename(mode).is_some_and(|name| {
                name.get(..argument.len())
                    .is_some_and(|prefix| prefix.eq_ignore_ascii_case(argument))
            })
        })
        .filter(|&mode| {
            mode != storage::pager::JournalMode::Off as i32
                || !flags.contains(ConnectionFlags::DEFENSIVE)
        })
        .unwrap_or(query)
}

fn checkpoint_mode(argument: Option<&[u8]>) -> i32 {
    const MODES: &[(&[u8], CheckpointMode)] = &[
        (b"full", CheckpointMode::Full),
        (b"restart", CheckpointMode::Restart),
        (b"truncate", CheckpointMode::Truncate),
        (b"noop", CheckpointMode::Noop),
    ];
    argument
        .and_then(|value| {
            MODES
                .iter()
                .find(|(name, _)| name.eq_ignore_ascii_case(value))
        })
        .map_or(CheckpointMode::Passive, |&(_, mode)| mode) as i32
}

fn synchronous_level(value: &[u8]) -> u8 {
    let level = if value.first().is_some_and(u8::is_ascii_digit) {
        atoi(value)
    } else {
        i32::from(get_safety_level(value, false, 1))
    };
    ((level.wrapping_add(1) as u8) & PAGER_SYNCHRONOUS_MASK).max(1)
}

fn set_flag(context: &mut Context<'_, '_, '_>, mask: ConnectionFlags, on: bool) -> DbResult<()> {
    let empty = ConnectionFlags(0);
    if on {
        context.set_connection_flags(mask, empty)
    } else {
        context.set_connection_flags(empty, mask)
    }
}

fn flag_pragma(
    context: &mut Context<'_, '_, '_>,
    mut mask: ConnectionFlags,
    argument: Option<&[u8]>,
) -> DbResult<()> {
    let flags = context.connection().flags;
    let Some(value) = argument else {
        return single_int(context, i64::from(flags.intersects(mask)));
    };
    if !context.connection().in_autocommit {
        mask.remove(ConnectionFlags::FOREIGN_KEYS);
    }
    if sqlite3_get_boolean(value, false) {
        if !mask.contains(ConnectionFlags::WRITE_SCHEMA)
            || !flags.contains(ConnectionFlags::DEFENSIVE)
        {
            set_flag(context, mask, true)?;
        }
    } else {
        set_flag(context, mask, false)?;
        if mask == ConnectionFlags::DEFER_FOREIGN_KEYS {
            context.edit_parse(|_, host| host.reset_deferred_foreign_key_counts())?;
        }
        if mask.contains(ConnectionFlags::WRITE_SCHEMA) && value.eq_ignore_ascii_case(b"reset") {
            context.edit_parse(|_, host| host.reset_all_schemas())?;
        }
    }
    op(context, Opcode::Expire, [ZERO; 3])?;
    context.edit_parse(|_, host| set_all_pager_flags(host))
}

fn encoding(context: &mut Context<'_, '_, '_>, argument: Option<&[u8]>) -> DbResult<()> {
    if let Some(value) = argument {
        if !context
            .connection()
            .db_flags
            .contains(DbFlags::ENCODING_FIXED)
        {
            let enc = ENCODING_NAMES
                .iter()
                .find(|name| name.name.eq_ignore_ascii_case(value))
                .ok_or_else(|| {
                    error_parts(ResultCode::ERROR, &[b"unsupported encoding: ", value])
                })?;
            context.set_text_encoding(enc.encoding)?;
        }
    } else {
        context.read_schema()?;
        let name = ENCODING_NAMES[context.connection().encoding as usize].name;
        single_text(context, Some(name))?;
    }
    Ok(())
}

fn ensure_registers(context: &mut Context<'_, '_, '_>, count: u32) -> DbResult<()> {
    context.with_parse(|parse| {
        crate::expr::matching_aggregates::touch_register(parse, Register(count));
        Ok(())
    })
}

fn single_int(context: &mut Context<'_, '_, '_>, value: i64) -> DbResult<()> {
    context.with_vdbe(|vdbe| return_single_int(vdbe.code(), value))
}

fn single_text(context: &mut Context<'_, '_, '_>, value: Option<&[u8]>) -> DbResult<()> {
    context.with_vdbe(|vdbe| return_single_text(vdbe.code(), value))
}

fn result_row(context: &mut Context<'_, '_, '_>, first: Register, count: i32) -> DbResult<()> {
    op(context, Opcode::ResultRow, [Reg(first), Int(count), ZERO])?;
    Ok(())
}

fn uses_btree(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<()> {
    let shared = context.catalog_schema(db)?.shared_cache;
    context.with_vdbe(|vdbe| {
        vdbe.code().uses_btree(db, shared);
        Ok(())
    })
}

fn default_cache_size(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    size: Option<i32>,
) -> DbResult<()> {
    uses_btree(context, db)?;
    let cookie = Int(BTREE_DEFAULT_CACHE_SIZE as i32);
    if let Some(size) = size {
        let size = size.saturating_abs();
        begin_write_operation(context, false, db)?;
        op(
            context,
            Opcode::SetCookie,
            [Database(db), cookie, Int(size)],
        )?;
        context.edit_parse(|_, host| host.set_database_cache_size(db, size))
    } else {
        ensure_registers(context, 4)?;
        let result = label(context)?;
        op(context, Opcode::Transaction, [Database(db), ZERO, ZERO])?;
        op(
            context,
            Opcode::ReadCookie,
            [Database(db), Reg(Register(1)), cookie],
        )?;
        op(
            context,
            Opcode::IfPos,
            [Reg(Register(1)), Lab(result), ZERO],
        )?;
        op(context, Opcode::Integer, [ZERO, Reg(Register(2)), ZERO])?;
        op(
            context,
            Opcode::Subtract,
            [Reg(Register(1)), Reg(Register(2)), Reg(Register(1))],
        )?;
        op(
            context,
            Opcode::IfPos,
            [Reg(Register(1)), Lab(result), ZERO],
        )?;
        op(
            context,
            Opcode::Integer,
            [Int(SQLITE_DEFAULT_CACHE_SIZE), Reg(Register(1)), ZERO],
        )?;
        context.resolve_label(result)?;
        result_row(context, Register(1), 1)
    }
}

fn header_value(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    cookie: i32,
    flags: PragmaFlags,
    argument: Option<&[u8]>,
    marker: Pc,
) -> DbResult<()> {
    uses_btree(context, db)?;
    if let Some(value) = argument.filter(|_| !flags.contains(PragmaFlags::READ_ONLY)) {
        op(context, Opcode::Transaction, [Database(db), Int(1), ZERO])?;
        if cookie == BTREE_SCHEMA_VERSION as i32
            && context
                .connection()
                .flags
                .contains(ConnectionFlags::DEFENSIVE)
        {
            op(context, Opcode::Noop, [ZERO; 3])?;
        } else {
            emit(
                context,
                Opcode::SetCookie,
                [Database(db), Int(cookie), Int(atoi(value))],
                P4::None,
                1,
            )?;
        }
    } else {
        op(context, Opcode::Transaction, [Database(db), ZERO, ZERO])?;
        op(
            context,
            Opcode::ReadCookie,
            [Database(db), Reg(Register(1)), Int(cookie)],
        )?;
        result_row(context, Register(1), 1)?;
        context.with_vdbe(|vdbe| vdbe.code().make_reusable(marker))?;
    }
    Ok(())
}

fn auto_vacuum(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    argument: Option<&[u8]>,
) -> DbResult<()> {
    let Some(mode) = argument.map(get_auto_vacuum) else {
        let mode = context.edit_parse(|_, host| host.database_auto_vacuum(db))?;
        return single_int(context, mode.into());
    };
    match context.edit_parse(|_, host| host.set_database_auto_vacuum(db, mode)) {
        Ok(()) => {}
        Err(error) if error.code == ResultCode::READONLY => return Ok(()),
        Err(error) => return Err(error),
    }
    if mode != 0 {
        let write = label(context)?;
        uses_btree(context, db)?;
        op(context, Opcode::Transaction, [Database(db), Int(1), ZERO])?;
        op(
            context,
            Opcode::ReadCookie,
            [
                Database(db),
                Reg(Register(1)),
                Int(BTREE_LARGEST_ROOT_PAGE as i32),
            ],
        )?;
        op(context, Opcode::If, [Reg(Register(1)), Lab(write), ZERO])?;
        op(context, Opcode::Halt, [ZERO; 3])?;
        context.resolve_label(write)?;
        op(
            context,
            Opcode::SetCookie,
            [
                Database(db),
                Int(BTREE_INCR_VACUUM as i32),
                Int(i32::from(mode - 1)),
            ],
        )?;
    }
    Ok(())
}

fn incremental_vacuum(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    argument: Option<&[u8]>,
) -> DbResult<()> {
    let count = argument
        .and_then(get_int32)
        .filter(|&n| n > 0)
        .unwrap_or(i32::MAX);
    begin_write_operation(context, false, db)?;
    let done = label(context)?;
    let counter = Reg(Register(1));
    op(context, Opcode::Integer, [Int(count), counter, ZERO])?;
    let top = op(context, Opcode::IncrVacuum, [Database(db), Lab(done), ZERO])?;
    op(context, Opcode::ResultRow, [counter, ZERO, ZERO])?;
    op(context, Opcode::AddImm, [counter, Int(-1), ZERO])?;
    op(context, Opcode::IfPos, [counter, Address(top), ZERO])?;
    context.resolve_label(done)
}

fn row(code: &mut ProgramBuilder, values: &[LoadLiteral<'_>]) -> DbResult<()> {
    code.emit_multi_load(Register(1), values, true)?;
    Ok(())
}

fn table_ids(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<Vec<TableId>> {
    let tables = &context.catalog_schema(db)?.schema.tables;
    let mut ids = Vec::new();
    ids.try_reserve_exact(tables.count())?;
    ids.extend(tables.iter().map(|entry| entry.data));
    Ok(ids)
}

fn primary_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    id: TableId,
) -> DbResult<Option<IndexId>> {
    let count = context.catalog_table(db, id)?.indexes.len();
    for position in 0..count {
        let index = context.catalog_table(db, id)?.indexes[position];
        if context.catalog_index(db, index)?.is_primary_key() {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn metadata_column(columns: &[Column], position: u16) -> DbResult<&Column> {
    columns
        .get(usize::from(position))
        .ok_or_else(|| internal("invalid PRAGMA column index"))
}

fn table_info(
    context: &mut Context<'_, '_, '_>,
    services: &mut (impl TriggerCodeServices + SelectOutputTypes),
    schema: Option<&[u8]>,
    name: &[u8],
    extended: bool,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<()> {
    code_verify_named_schema(context, schema)?;
    let Some((db, id)) = locate_table(context, LocateFlags::NO_ERROR, name, schema)? else {
        return Ok(());
    };
    let primary = primary_index(context, db, id)?;
    if !context.catalog_table(db, id)?.is_ordinary() {
        view_get_column_names(
            context,
            services,
            db,
            id,
            &ViewColumns::default(),
            random_suffix,
        )?;
    }
    ensure_registers(context, 7)?;
    context.edit_vdbe(|vdbe, host| {
        let table = host.table(id)?;
        let pk = primary.map(|id| host.index(id)).transpose()?;
        let mut cid = 0;
        for (index, column) in table.columns.iter().enumerate() {
            let hidden = if !column.flags.intersects(ColumnFlags::NO_INSERT) {
                0
            } else if !extended {
                continue;
            } else if column.flags.contains(ColumnFlags::VIRTUAL) {
                2
            } else if column.flags.contains(ColumnFlags::STORED) {
                3
            } else {
                1
            };
            let position = if !column.flags.contains(ColumnFlags::PRIMARY_KEY) {
                0
            } else if let Some(pk) = pk {
                let index = u16::try_from(index)
                    .map_err(|_| internal("invalid primary key column number"))?;
                table_column_to_index(pk, IndexedColumn::Column(index))
                    .ok_or_else(|| internal("primary key column missing from index"))?
                    as i32
                    + 1
            } else {
                1
            };
            let default = if hidden < 2 {
                column_expr(table, column).and_then(|expr| match &expr.literal {
                    ExprLiteral::Token(bytes) => Some(bytes.as_ref()),
                    _ => None,
                })
            } else {
                None
            };
            let ty = column
                .standard_type
                .standard_name()
                .or(column.declared_type.as_deref())
                .unwrap_or(b"");
            let values = [
                LoadLiteral::Integer(cid),
                LoadLiteral::String(Some(&column.name)),
                LoadLiteral::String(Some(ty)),
                LoadLiteral::Integer(i32::from(column.not_null != ConflictAction::None)),
                LoadLiteral::String(default),
                LoadLiteral::Integer(position),
                LoadLiteral::Integer(hidden),
            ];
            row(vdbe.code(), &values[..if extended { 7 } else { 6 }])?;
            cid += 1;
        }
        Ok(())
    })
}

fn append_identifier(sql: &mut Vec<u8>, name: &[u8]) -> DbResult<()> {
    let n_quote = name.iter().filter(|&&byte| byte == b'"').count();
    let needed = name
        .len()
        .checked_add(n_quote)
        .and_then(|n| n.checked_add(2))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "PRAGMA identifier too large"))?;
    sql.try_reserve(needed)?;
    sql.push(b'"');
    for &byte in name {
        if byte == b'"' {
            sql.push(b'"');
        }
        sql.push(byte);
    }
    sql.push(b'"');
    Ok(())
}

fn table_list(
    context: &mut Context<'_, '_, '_>,
    db: Option<DbId>,
    schema: Option<&[u8]>,
    name: Option<&[u8]>,
) -> DbResult<()> {
    ensure_registers(context, 6)?;
    code_verify_named_schema(context, schema)?;
    for db in databases(context, db, false)? {
        let count = context.catalog_schema(db)?.schema.tables.count();
        // A nested prepare may change the table hash. Restart each pass, as
        // SQLite does, but bound the attempts even if a table never resolves.
        for _ in 0..count {
            let mut missing = None;
            for id in table_ids(context, db)? {
                let table = context.catalog_table(db, id)?;
                if table.columns.is_empty() {
                    missing = Some(copy_bytes(&table.name)?);
                    break;
                }
            }
            let Some(missing) = missing else { break };
            let mut sql = Vec::new();
            sql.try_reserve_exact(b"SELECT*FROM".len())?;
            sql.extend_from_slice(b"SELECT*FROM");
            append_identifier(&mut sql, &missing)?;
            let host = context.sql_host();
            // Ordinary view or xConnect errors are local to the probe.
            match host.prepare(&sql, PrepareFlags(u32::from(SQLITE_PREPARE_DONT_LOG))) {
                Ok(Some(statement)) => {
                    let _ = host.finalize(statement);
                }
                Ok(None) => return Err(internal("table-list column probe prepared no statement")),
                Err(error) if error.code.primary() == ResultCode::NOMEM => return Err(error),
                Err(_) => {}
            }
            if context
                .connection_memory()
                .is_some_and(|memory| memory.malloc_failed())
            {
                return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
            }
            context.validate_planning_catalog()?;
        }
        let schema = database_name(context, db)?;
        for id in table_ids(context, db)? {
            context.catalog_table(db, id)?;
            context.edit_vdbe(|vdbe, host| {
                let table = host.table(id)?;
                if name.is_some_and(|name| !name.eq_ignore_ascii_case(&table.name)) {
                    return Ok(());
                }
                let kind: &[u8] = match table.kind {
                    TableKind::View { .. } => b"view",
                    TableKind::Virtual { .. } => b"virtual",
                    TableKind::Ordinary { .. } if table.flags.contains(TableFlags::SHADOW) => {
                        b"shadow"
                    }
                    TableKind::Ordinary { .. } => b"table",
                };
                row(
                    vdbe.code(),
                    &[
                        LoadLiteral::String(Some(&schema)),
                        LoadLiteral::String(Some(preferred_table_name(&table.name))),
                        LoadLiteral::String(Some(kind)),
                        LoadLiteral::Integer(table.columns.len() as i32),
                        LoadLiteral::Integer(i32::from(!table.has_rowid())),
                        LoadLiteral::Integer(i32::from(table.flags.contains(TableFlags::STRICT))),
                    ],
                )
            })?;
        }
    }
    Ok(())
}

fn collation_name(collation: &KeyCollation) -> &[u8] {
    match collation {
        KeyCollation::IntrinsicBinary => b"BINARY",
        KeyCollation::Named(name) => name,
    }
}

fn index_info(
    context: &mut Context<'_, '_, '_>,
    schema: Option<&[u8]>,
    name: &[u8],
    extended: bool,
) -> DbResult<()> {
    let found = find_index(context, name, schema)?;
    let (db, id) = if let Some(found) = found {
        found
    } else {
        let Some((db, table)) = locate_table(context, LocateFlags::NO_ERROR, name, schema)? else {
            return Ok(());
        };
        if context.catalog_table(db, table)?.has_rowid() {
            return Ok(());
        }
        let Some(id) = primary_index(context, db, table)? else {
            return Ok(());
        };
        (db, id)
    };
    code_verify_schema(context, db)?;
    let table = context.catalog_index(db, id)?.table;
    context.catalog_table(db, table)?;
    ensure_registers(context, if extended { 6 } else { 3 })?;
    context.edit_vdbe(|vdbe, host| {
        let index = host.index(id)?;
        let cols = &host.table(table)?.columns;
        let count = if extended {
            index.columns.len()
        } else {
            usize::from(index.key_columns)
        };
        for position in 0..count {
            let (cid, name) = match index
                .columns
                .get(position)
                .ok_or_else(|| internal("invalid index width"))?
            {
                IndexedColumn::Column(cid) => (
                    i32::from(*cid),
                    Some(metadata_column(cols, *cid)?.name.as_ref()),
                ),
                IndexedColumn::Rowid => (-1, None),
                IndexedColumn::Expression => (-2, None),
            };
            let (desc, coll) = if extended {
                let sort = index
                    .sort_orders
                    .get(position)
                    .ok_or_else(|| internal("missing index sort order"))?;
                let coll = index
                    .collations
                    .get(position)
                    .ok_or_else(|| internal("missing index collation"))?;
                (sort.contains(SortFlags::DESC), Some(collation_name(coll)))
            } else {
                (false, None)
            };
            let values = [
                LoadLiteral::Integer(position as i32),
                LoadLiteral::Integer(cid),
                LoadLiteral::String(name),
                LoadLiteral::Integer(i32::from(desc)),
                LoadLiteral::String(coll),
                LoadLiteral::Integer(i32::from(position < usize::from(index.key_columns))),
            ];
            row(vdbe.code(), &values[..if extended { 6 } else { 3 }])?;
        }
        Ok(())
    })
}

fn index_list(
    context: &mut Context<'_, '_, '_>,
    schema: Option<&[u8]>,
    name: &[u8],
) -> DbResult<()> {
    let Some((db, id)) = find_table(context, name, schema)? else {
        return Ok(());
    };
    code_verify_schema(context, db)?;
    context.catalog_table(db, id)?;
    ensure_registers(context, 5)?;
    context.edit_vdbe(|vdbe, host| {
        for (position, &index) in host.table(id)?.indexes.iter().enumerate() {
            let index = host.index(index)?;
            let origin: &[u8] = match index.kind {
                core::sqliteint::IndexKind::Application => b"c",
                core::sqliteint::IndexKind::Unique => b"u",
                core::sqliteint::IndexKind::PrimaryKey
                | core::sqliteint::IndexKind::IntegerPrimaryKey => b"pk",
            };
            row(
                vdbe.code(),
                &[
                    LoadLiteral::Integer(position as i32),
                    LoadLiteral::String(Some(&index.name)),
                    LoadLiteral::Integer(i32::from(index.is_unique())),
                    LoadLiteral::String(Some(origin)),
                    LoadLiteral::Integer(i32::from(index.predicate.is_some())),
                ],
            )?;
        }
        Ok(())
    })
}

fn database_list(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    ensure_registers(context, 3)?;
    for db in databases(context, None, true)? {
        let name = database_name(context, db)?;
        context.edit_vdbe(|vdbe, host| {
            let file = host.database_filename(db)?;
            row(
                vdbe.code(),
                &[
                    LoadLiteral::Integer(db.index() as i32),
                    LoadLiteral::String(Some(&name)),
                    LoadLiteral::String(file.as_deref()),
                ],
            )
        })?;
    }
    Ok(())
}

fn registry_list(context: &mut Context<'_, '_, '_>, collations: bool) -> DbResult<()> {
    context.edit_vdbe(|vdbe, host| {
        if collations {
            let mut seq = 0;
            host.visit_pragma_collations(&mut |name| {
                row(
                    vdbe.code(),
                    &[LoadLiteral::Integer(seq), LoadLiteral::String(Some(name))],
                )?;
                seq += 1;
                Ok(())
            })
        } else {
            host.visit_pragma_modules(&mut |name| return_single_text(vdbe.code(), Some(name)))
        }
    })
}

fn foreign_key_list(
    context: &mut Context<'_, '_, '_>,
    schema: Option<&[u8]>,
    name: &[u8],
) -> DbResult<()> {
    let Some((db, id)) = find_table(context, name, schema)? else {
        return Ok(());
    };
    if !has_foreign_keys(&context.catalog_table(db, id)?.kind) {
        return Ok(());
    }
    code_verify_schema(context, db)?;
    ensure_registers(context, 8)?;
    context.edit_vdbe(|vdbe, host| {
        let table = host.table(id)?;
        if let TableKind::Ordinary { foreign_keys, .. } = &table.kind {
            for (index, key) in foreign_keys.iter().enumerate() {
                for (position, column) in key.columns.iter().enumerate() {
                    let child = metadata_column(&table.columns, column.child_index)?;
                    row(
                        vdbe.code(),
                        &[
                            LoadLiteral::Integer(index as i32),
                            LoadLiteral::Integer(position as i32),
                            LoadLiteral::String(Some(&key.parent_name)),
                            LoadLiteral::String(Some(&child.name)),
                            LoadLiteral::String(column.parent_name.as_deref()),
                            LoadLiteral::String(Some(action_name(key.on_update))),
                            LoadLiteral::String(Some(action_name(key.on_delete))),
                            LoadLiteral::String(Some(b"NONE")),
                        ],
                    )?;
                }
            }
        }
        Ok(())
    })
}

fn has_foreign_keys(kind: &TableKind) -> bool {
    matches!(kind, TableKind::Ordinary { foreign_keys, .. } if !foreign_keys.is_empty())
}

fn copy_fk(key: &FKey) -> DbResult<FKey> {
    let mut columns = Vec::new();
    columns.try_reserve_exact(key.columns.len())?;
    for col in &key.columns {
        columns.push(ForeignKeyColumn {
            child_index: col.child_index,
            parent_name: col.parent_name.as_deref().map(copy_bytes).transpose()?,
        });
    }
    Ok(FKey {
        child: key.child,
        parent_name: copy_bytes(&key.parent_name)?,
        columns,
        deferred: key.deferred,
        on_delete: key.on_delete,
        on_update: key.on_update,
        action_triggers: key.action_triggers,
    })
}

fn count32(count: usize) -> DbResult<i32> {
    i32::try_from(count).map_err(|_| DbError::new(ResultCode::TOOBIG, "PRAGMA count out of range"))
}

fn width(count: usize) -> DbResult<NonZeroU32> {
    NonZeroU32::new(count32(count)? as u32)
        .ok_or_else(|| internal("expected a nonempty PRAGMA range"))
}

fn string(context: &mut Context<'_, '_, '_>, dest: Register, bytes: &[u8]) -> DbResult<()> {
    context.with_vdbe(|vdbe| vdbe.code().emit_load_string(dest, bytes).map(|_| ()))
}

struct ForeignKeyProbe {
    key: FKey,
    parent: Option<crate::fkey::ParentKey>,
    cursor: CursorId,
}

fn foreign_key_check(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    db: DbId,
    schema: Option<&[u8]>,
    name: Option<&[u8]>,
) -> DbResult<()> {
    let ids = table_ids(context, db)?;
    let mut targets = Vec::new();
    if let Some(name) = name {
        if !ids.is_empty() {
            if let Some(target) = locate_table(context, LocateFlags::default(), name, schema)? {
                targets.try_reserve_exact(1)?;
                targets.push(target);
            }
        }
    } else {
        targets.try_reserve_exact(ids.len())?;
        targets.extend(ids.into_iter().map(|id| (db, id)));
    }
    let result = context.alloc_registers(width(4)?)?;
    let rowid = register_at(result, 1)?;
    let parent_name = register_at(result, 2)?;
    let fkid = register_at(result, 3)?;
    for (db, id) in targets {
        let mut probes = Vec::new();
        if let TableKind::Ordinary { foreign_keys, .. } = &context.catalog_table(db, id)?.kind {
            probes.try_reserve_exact(foreign_keys.len())?;
            for key in foreign_keys {
                probes.push(ForeignKeyProbe {
                    key: copy_fk(key)?,
                    parent: None,
                    cursor: CursorId(0),
                });
            }
        }
        if probes.is_empty() {
            continue;
        }
        code_verify_schema(context, db)?;
        let table = context.catalog_table_owned(db, id)?;
        let data = context.alloc_cursors(width(probes.len() + 1)?)?;
        let scratch = probes
            .iter()
            .map(|probe| probe.key.columns.len())
            .max()
            .unwrap_or(0)
            .max(table.columns.len());
        let key_start = context.alloc_registers(width(scratch)?)?;
        sqlite3_open_table(context, db, &table, data, Opcode::OpenRead)?;
        string(context, result, &table.name)?;
        for (index, probe) in probes.iter_mut().enumerate() {
            let Some(parent) = find_table_in_schema(context, db, &probe.key.parent_name)? else {
                continue;
            };
            let parent_table = context.catalog_table_owned(db, parent)?;
            table_lock(context, db, &parent_table, false)?;
            let key = fk_locate_index(context, TriggerTable { db, id: parent }, &probe.key)?;
            let cursor = CursorId(data.0 + count32(index + 1)? as u32);
            if let Some(index) = key.index {
                open_index(context, db, index, cursor, Opcode::OpenRead, 0)?;
            } else {
                sqlite3_open_table(context, db, &parent_table, cursor, Opcode::OpenRead)?;
            }
            probe.parent = Some(key);
            probe.cursor = cursor;
        }
        let done = label(context)?;
        op(context, Opcode::Rewind, [Cursor(data), Lab(done), ZERO])?;
        let top = context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
        for (ordinal, probe) in probes.iter().enumerate() {
            let success = label(context)?;
            let count = count32(probe.key.columns.len())?;
            let mut mapping = probe.parent.as_ref().map(|key| key.child_columns());
            for (offset, column) in probe.key.columns.iter().enumerate() {
                let child = match &mut mapping {
                    Some(columns) => columns
                        .next()
                        .ok_or_else(|| internal("incomplete parent key column mapping"))?,
                    None => column.child_index,
                };
                let dest = register_at(key_start, offset)?;
                ExprEmitter::new(context, services).expr_code_get_column_of_table(
                    id,
                    data,
                    child.into(),
                    dest,
                )?;
                op(context, Opcode::IsNull, [Reg(dest), Lab(success), ZERO])?;
            }
            if let Some(parent) = &probe.parent {
                if let Some(index) = parent.index {
                    let index = context.catalog_index(db, index)?;
                    let affinities = index
                        .affinities
                        .get(..count as usize)
                        .ok_or_else(|| internal("missing parent-key affinities"))?;
                    let affinities = Arc::from(affinities);
                    emit(
                        context,
                        Opcode::Affinity,
                        [Reg(key_start), Int(count), ZERO],
                        P4::Affinities(affinities),
                        0,
                    )?;
                    emit(
                        context,
                        Opcode::Found,
                        [Cursor(probe.cursor), Lab(success), Reg(key_start)],
                        P4::Int32(count),
                        0,
                    )?;
                } else {
                    let missing = label(context)?;
                    op(
                        context,
                        Opcode::SeekRowid,
                        [Cursor(probe.cursor), Lab(missing), Reg(key_start)],
                    )?;
                    op(context, Opcode::Goto, [ZERO, Lab(success), ZERO])?;
                    context.resolve_label(missing)?;
                }
            }
            if table.has_rowid() {
                op(context, Opcode::Rowid, [Cursor(data), Reg(rowid), ZERO])?;
            } else {
                op(context, Opcode::Null, [ZERO, Reg(rowid), ZERO])?;
            }
            string(context, parent_name, &probe.key.parent_name)?;
            op(
                context,
                Opcode::Integer,
                [Int(count32(ordinal)?), Reg(fkid), ZERO],
            )?;
            result_row(context, result, 4)?;
            context.resolve_label(success)?;
        }
        op(context, Opcode::Next, [Cursor(data), Address(top), ZERO])?;
        context.resolve_label(done)?;
    }
    Ok(())
}

fn optimize(context: &mut Context<'_, '_, '_>, db: Option<DbId>, mask: u32) -> DbResult<()> {
    if mask & 2 == 0 {
        return Ok(());
    }
    let limit = if mask & 0x10 == 0 {
        0
    } else {
        let current = context.edit_parse(|_, host| host.analysis_limit(None))?;
        if (1..SQLITE_DEFAULT_OPTIMIZE_LIMIT).contains(&current) {
            0
        } else {
            SQLITE_DEFAULT_OPTIMIZE_LIMIT
        }
    };
    let debug = mask & 1 != 0;
    let cursor = context.alloc_cursors(NonZeroU32::MIN)?;
    let mut n_check = 0;
    let mut n_btree = 0u64;
    let mut statements = Vec::new();
    for db in databases(context, db, false)?
        .into_iter()
        .filter(|&id| id != DbId::TEMP)
    {
        code_verify_schema(context, db)?;
        let schema = database_name(context, db)?;
        for id in table_ids(context, db)? {
            let table = context.catalog_table(db, id)?;
            if !table.is_ordinary()
                || table
                    .name
                    .get(..7)
                    .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"sqlite_"))
            {
                continue;
            }
            let table = context.catalog_table_owned(db, id)?;
            let mut unanalyzed = false;
            for &index in &table.indexes {
                unanalyzed |= !context.catalog_index(db, index)?.has_stat1;
            }
            if !(unanalyzed
                || mask & 0x10000 != 0
                || table.flags.contains(TableFlags::MAYBE_REANALYZE))
            {
                continue;
            }
            n_check += 1;
            if n_check == 2 {
                begin_write_operation(context, false, db)?;
            }
            n_btree += table.indexes.len() as u64 + 1;
            sqlite3_open_table(context, db, &table, cursor, Opcode::OpenRead)?;
            let skip = label(context)?;
            let threshold = i32::from(table.row_estimate);
            if unanalyzed || threshold < 0 {
                op(context, Opcode::Rewind, [Cursor(cursor), Lab(skip), ZERO])?;
            } else {
                let low = if threshold >= 33 { threshold - 33 } else { -1 };
                emit(
                    context,
                    Opcode::IfSizeBetween,
                    [Cursor(cursor), Lab(skip), Int(low)],
                    P4::Int32(threshold + 33),
                    0,
                )?;
            }
            let mut sql = Vec::new();
            sql.try_reserve_exact(b"ANALYZE ".len())?;
            sql.extend_from_slice(b"ANALYZE ");
            append_identifier(&mut sql, &schema)?;
            sql.try_reserve(1)?;
            sql.push(b'.');
            append_identifier(&mut sql, &table.name)?;
            if debug {
                single_text(context, Some(&sql))?;
            } else {
                statements.try_reserve(1)?;
                statements.push(emit(
                    context,
                    Opcode::SqlExec,
                    [Int(if limit != 0 { 2 } else { 0 }), Int(limit as i32), ZERO],
                    P4::Bytes(sql.into()),
                    0,
                )?);
            }
            context.resolve_label(skip)?;
        }
    }
    op(context, Opcode::Expire, [ZERO; 3])?;
    if limit != 0 && n_btree > 100 {
        let scaled = ((100 * u64::from(limit) / n_btree).max(100)) as i32;
        context.with_vdbe(|vdbe| {
            for at in statements {
                vdbe.code().change_p2(at, Int(scaled))?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

const ERROR_BUDGET: Register = Register(1);
const REPORT: Register = Register(3);
const ROOT_COUNTS: Register = Register(8);

struct IntegrityTable {
    id: TableId,
    data_root: Option<Register>,
    first_index_root: Register,
}

fn integrity_result(
    context: &mut Context<'_, '_, '_>,
    cursor: CursorId,
    column: i32,
) -> DbResult<()> {
    context.with_vdbe(|vdbe| integrity_check_result_row(vdbe.code(), cursor, column).map(|_| ()))
}

fn integrity_message(context: &mut Context<'_, '_, '_>, pieces: &[&[u8]]) -> DbResult<()> {
    let length = pieces
        .iter()
        .try_fold(0usize, |len, part| len.checked_add(part.len()))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "integrity check message too large"))?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(length)?;
    for piece in pieces {
        bytes.extend_from_slice(piece);
    }
    string(context, REPORT, &bytes)
}

fn integrity_check(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    db: Option<DbId>,
    schema: Option<&[u8]>,
    argument: Option<&[u8]>,
    limit: Option<i32>,
    quick: bool,
) -> DbResult<()> {
    let only = match (limit, argument) {
        (None, Some(name)) => locate_table(context, LocateFlags::default(), name, schema)?,
        _ => None,
    };
    let max_errors = limit
        .filter(|&n| n > 0)
        .unwrap_or(SQLITE_INTEGRITY_CHECK_ERROR_MAX);
    ensure_registers(context, 7)?;
    op(
        context,
        Opcode::Integer,
        [Int(max_errors - 1), Reg(ERROR_BUDGET), ZERO],
    )?;
    for db in databases(context, db, false)? {
        code_verify_schema(context, db)?;
        context.with_parse(|parse| {
            parse.ok_const_factor = false;
            Ok(())
        })?;
        let mut roots = Vec::new();
        roots.try_reserve_exact(2)?;
        roots.push(0);
        if only.is_some() {
            roots.push(0); // Partial check: no orphan pages, and freelist only for root 1.
        }
        let ids = table_ids(context, db)?;
        let mut tables = Vec::new();
        tables.try_reserve_exact(ids.len())?;
        for id in ids {
            let table = context.catalog_table(db, id)?;
            if table_skip_integrity_check(id, table.flags, only.map(|(_, id)| id)) {
                continue;
            }
            let table = context.catalog_table_owned(db, id)?;
            roots.try_reserve(table.indexes.len() + usize::from(table.has_rowid()))?;
            let data_root = if table.has_rowid() {
                let reg = register_at(ROOT_COUNTS, roots.len() - 1)?;
                roots.push(integrity_root(table.root)?);
                Some(reg)
            } else {
                None
            };
            let first_index_root = register_at(ROOT_COUNTS, roots.len() - 1)?;
            for &index in &table.indexes {
                roots.push(integrity_root(context.catalog_index(db, index)?.root)?);
            }
            tables.push(IntegrityTable {
                id,
                data_root,
                first_index_root,
            });
        }
        if roots.len() == 1 + usize::from(only.is_some()) {
            continue;
        }
        let count = count32(roots.len() - 1)?;
        roots[0] = count as u32;
        let end = register_at(ROOT_COUNTS, count as usize)?;
        ensure_registers(context, end.0)?;
        context.with_parse(|parse| {
            parse.temporary_range = None;
            parse.temporary_registers.fill(None);
            Ok(())
        })?;
        op(context, Opcode::Null, [ZERO, Reg(ROOT_COUNTS), Reg(end)])?;
        emit(
            context,
            Opcode::IntegrityCk,
            [Reg(ERROR_BUDGET), Int(count), Reg(ROOT_COUNTS)],
            P4::IntArray(roots.into()),
            db.index() as u16,
        )?;
        let ok = label(context)?;
        op(context, Opcode::IsNull, [Reg(Register(2)), Lab(ok), ZERO])?;
        let schema = database_name(context, db)?;
        integrity_message(context, &[b"*** in database ", &schema, b" ***\n"])?;
        op(
            context,
            Opcode::Concat,
            [Reg(Register(2)), Reg(REPORT), Reg(REPORT)],
        )?;
        integrity_result(context, CursorId(0), -1)?;
        context.resolve_label(ok)?;

        for table in &tables {
            let indexes = context.catalog_table_owned(db, table.id)?.indexes;
            let data_root = if let Some(reg) = table.data_root {
                reg
            } else {
                let primary = primary_index(context, db, table.id)?;
                let pos = indexes
                    .iter()
                    .position(|&id| Some(id) == primary)
                    .ok_or_else(|| internal("missing WITHOUT ROWID primary key"))?;
                register_at(table.first_index_root, pos)?
            };
            for (position, index) in indexes.into_iter().enumerate() {
                let index = context.catalog_index(db, index)?;
                if index.predicate.is_some() {
                    continue;
                }
                let name = copy_bytes(&index.name)?;
                integrity_count_match(
                    context,
                    data_root,
                    register_at(table.first_index_root, position)?,
                    &name,
                )?;
            }
        }
        for table in &tables {
            if context.catalog_table(db, table.id)?.is_ordinary() {
                integrity_table_rows(context, services, db, table, quick)?;
            }
        }
        for table in tables {
            integrity_virtual_table(context, db, table.id, quick)?;
        }
    }
    parse_status(context)?;
    let halt = label(context)?;
    op(
        context,
        Opcode::AddImm,
        [Reg(ERROR_BUDGET), Int(1 - max_errors), ZERO],
    )?;
    op(
        context,
        Opcode::IfNotZero,
        [Reg(ERROR_BUDGET), Lab(halt), ZERO],
    )?;
    string(context, REPORT, b"ok")?;
    let result = op(context, Opcode::ResultRow, [Reg(REPORT), Int(1), ZERO])?;
    context.resolve_label(halt)?;
    op(context, Opcode::Halt, [ZERO; 3])?;
    let corrupt = context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
    string(context, REPORT, b"database disk image is malformed")?;
    op(context, Opcode::Goto, [ZERO, Address(result), ZERO])?;
    context.with_vdbe(|vdbe| vdbe.code().change_p3(Pc(0), Address(corrupt)))
}

fn integrity_root(root: SchemaRoot) -> DbResult<u32> {
    match root {
        SchemaRoot::Page(page) => Ok(page),
        SchemaRoot::Unassigned => Ok(0),
        SchemaRoot::CreateInstruction(_) => {
            Err(internal("integrity check requires a live schema root"))
        }
    }
}

fn integrity_count_match(
    context: &mut Context<'_, '_, '_>,
    expected: Register,
    observed: Register,
    index: &[u8],
) -> DbResult<()> {
    let ok = label(context)?;
    op(context, Opcode::Eq, [Reg(observed), Lab(ok), Reg(expected)])?;
    integrity_message(context, &[b"wrong # of entries in index ", index])?;
    integrity_result(context, CursorId(0), -1)?;
    context.resolve_label(ok)
}

fn typeof_column(context: &mut Context<'_, '_, '_>, cursor: CursorId, column: i32) -> DbResult<()> {
    op(
        context,
        Opcode::Column,
        [Cursor(cursor), Int(column), Reg(REPORT)],
    )?;
    context.with_vdbe(|vdbe| vdbe.code().typeof_column(REPORT))
}

fn integrity_table_rows(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    db: DbId,
    counts: &IntegrityTable,
    quick: bool,
) -> DbResult<()> {
    let id = counts.id;
    let table = context.catalog_table_owned(db, id)?;
    let primary = if table.has_rowid() {
        None
    } else {
        let id = primary_index(context, db, id)?
            .ok_or_else(|| internal("missing WITHOUT ROWID primary key"))?;
        Some((id, context.catalog_index_owned(db, id)?))
    };
    let previous_key = if let Some((_, primary)) = &primary {
        let width = u32::from(primary.key_columns);
        let first = context.with_parse(|parse| get_temp_range(parse, width))?;
        let last = register_at(first, (width - 1) as usize)?;
        op(context, Opcode::Null, [Int(1), Reg(first), Reg(last)])?;
        Some(first)
    } else {
        None
    };
    let cursors =
        sqlite3_open_table_and_indices(context, db, &table, Opcode::OpenRead, 0, None, None)?
            .ok_or_else(|| internal("integrity check did not open an ordinary table"))?;
    let data = cursors.data;
    let rightmost = primary
        .as_ref()
        .map_or(i32::from(table.non_virtual_columns), |(_, i)| {
            i.columns.len() as i32
        })
        - 1;
    if rightmost < 0 {
        return Err(internal("integrity check table has no stored columns"));
    }
    let row_number = Register(7);
    op(context, Opcode::Integer, [ZERO, Reg(row_number), ZERO])?;
    let mut partial = Vec::new();
    if !quick {
        partial.try_reserve_exact(table.indexes.len())?;
        for &index in &table.indexes {
            let reg = if context.catalog_index(db, index)?.predicate.is_some() {
                let counter = context.alloc_registers(NonZeroU32::MIN)?;
                op(context, Opcode::Integer, [ZERO, Reg(counter), ZERO])?;
                Some(counter)
            } else {
                None
            };
            partial.push(reg);
        }
    }
    let done = label(context)?;
    op(context, Opcode::Rewind, [Cursor(data), Lab(done), ZERO])?;
    let top = op(context, Opcode::AddImm, [Reg(row_number), Int(1), ZERO])?;
    typeof_column(context, data, rightmost)?;
    if let (Some((_, primary)), Some(first)) = (&primary, previous_key) {
        let ok = label(context)?;
        emit(
            context,
            Opcode::IdxGT,
            [Cursor(data), Lab(ok), Reg(first)],
            P4::Int32(i32::from(primary.key_columns)),
            0,
        )?;
        op(context, Opcode::IsNull, [Reg(first), Lab(ok), ZERO])?;
        integrity_message(
            context,
            &[b"row not in PRIMARY KEY order for ", &table.name],
        )?;
        integrity_result(context, data, rightmost)?;
        context.resolve_label(ok)?;
        let mut emitter = ExprEmitter::new(context, services);
        for pos in 0..usize::from(primary.key_columns) {
            emitter.expr_code_load_index_column(primary, data, pos, register_at(first, pos)?)?;
        }
    }
    for (position, column) in table.columns.iter().enumerate() {
        if table.integer_primary_key_column == Some(position as u16) {
            continue;
        }
        let check = if table.flags.contains(TableFlags::STRICT) {
            match column.standard_type {
                ColumnType::Blob => Some((0x18, b"BLOB".as_slice())),
                ColumnType::Int => Some((0x11, b"INT".as_slice())),
                ColumnType::Integer => Some((0x11, b"INTEGER".as_slice())),
                ColumnType::Real => Some((0x13, b"REAL".as_slice())),
                ColumnType::Text => Some((0x14, b"TEXT".as_slice())),
                ColumnType::Any | ColumnType::Custom => None,
            }
            .map(|(mask, name)| TypeCheck::Strict { mask, name })
        } else if column.affinity == Affinity::Text {
            Some(TypeCheck::Text)
        } else if (column.affinity as u8) >= Affinity::Numeric as u8 {
            Some(TypeCheck::Numeric)
        } else {
            None
        };
        if check.is_none() && column.not_null == ConflictAction::None {
            continue;
        }
        let column_check = IntegrityColumn {
            id,
            db,
            data,
            rightmost,
            position,
            column,
            table_name: &table.name,
        };
        integrity_column(
            context,
            services,
            column_check,
            primary.as_ref().map(|(_, i)| i),
            check,
        )?;
    }
    if !context
        .connection()
        .flags
        .contains(ConnectionFlags::IGNORE_CHECKS)
    {
        let checks = {
            let checks = &context.catalog_table(db, id)?.checks_or_view_column_names;
            let mut owned = Vec::new();
            owned.try_reserve_exact(checks.0.len())?;
            for check in &checks.0 {
                owned.push(services.duplicate_expr(&check.expr)?);
            }
            owned
        };
        if let Some((first, rest)) = checks.split_first() {
            let fault = label(context)?;
            let ok = label(context)?;
            ExprEmitter::new(context, services).with_self_table(
                SelfTable::Cursor(data),
                |emitter| {
                    for check in rest.iter().rev() {
                        emitter.expr_if_false(check, Lab(fault), false)?;
                    }
                    emitter.expr_if_true(first, Lab(ok), true)
                },
            )?;
            context.resolve_label(fault)?;
            integrity_message(context, &[b"CHECK constraint failed in ", &table.name])?;
            integrity_result(context, CursorId(0), -1)?;
            context.resolve_label(ok)?;
        }
    }
    let mut prior = None;
    for (position, &index_id) in table.indexes.iter().enumerate().filter(|_| !quick) {
        if primary.as_ref().is_some_and(|(id, _)| *id == index_id) {
            continue;
        }
        let cursor = CursorId(cursors.first_index.0 + count32(position)? as u32);
        let index = context.catalog_index_owned(db, index_id)?;
        let key = generate_index_key(
            context,
            services,
            IndexKeyInput {
                index: &index,
                data,
                output: None,
                prefix_only: false,
                skip_partial: true,
                prior: prior.as_ref().map(|(index, key)| (index, *key)),
            },
        )?;
        integrity_index(
            context,
            (db, index_id, &index),
            cursor,
            key,
            table.has_rowid(),
            partial[position],
            row_number,
        )?;
        prior = Some((index, key));
    }
    op(context, Opcode::Next, [Cursor(data), Address(top), ZERO])?;
    context.resolve_label(done)?;
    for (position, counter) in partial.into_iter().enumerate() {
        if let Some(counter) = counter {
            let name = copy_bytes(&context.catalog_index(db, table.indexes[position])?.name)?;
            integrity_count_match(
                context,
                counter,
                register_at(counts.first_index_root, position)?,
                &name,
            )?;
        }
    }
    if let (Some((_, primary)), Some(first)) = (&primary, previous_key) {
        context.with_parse(|parse| {
            release_temp_range(parse, first, primary.key_columns.into());
            Ok(())
        })?;
    }
    Ok(())
}

enum TypeCheck {
    Strict { mask: u16, name: &'static [u8] },
    Text,
    Numeric,
}

struct IntegrityColumn<'a> {
    id: TableId,
    db: DbId,
    data: CursorId,
    rightmost: i32,
    position: usize,
    column: &'a Column,
    table_name: &'a [u8],
}

fn storage_class(value: Option<&Value>) -> i32 {
    match value {
        Some(Value::Integer(_)) => 1,
        Some(Value::Real(_) | Value::IntReal(_)) => 2,
        Some(Value::Text { .. }) => 3,
        Some(Value::Blob(_) | Value::BlobWithZeros { .. } | Value::ZeroBlob(_)) => 4,
        _ => 5,
    }
}

fn integrity_column(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    check: IntegrityColumn<'_>,
    primary: Option<&core::sqliteint::Index>,
    datatype: Option<TypeCheck>,
) -> DbResult<()> {
    let IntegrityColumn {
        id,
        db,
        data,
        rightmost,
        position,
        column,
        table_name,
    } = check;
    let position =
        i16::try_from(position).map_err(|_| internal("invalid integrity-check column"))?;
    let virtual_column = column.flags.contains(ColumnFlags::VIRTUAL);
    let (cursor, field, default_type) = if virtual_column {
        ExprEmitter::new(context, services).expr_code_get_column_of_table(
            id,
            data,
            position.into(),
            REPORT,
        )?;
        (Int(-1), Reg(REPORT), storage_class(None))
    } else {
        let table = context.catalog_table(db, id)?;
        let stored = if let Some(primary) = primary {
            let index = table_column_to_index(primary, IndexedColumn::Column(position as u16))
                .ok_or_else(|| internal("column missing from WITHOUT ROWID record"))?;
            count32(index)?
        } else {
            i32::from(table_column_to_storage(table, position)?)
        };
        let expression = column_expr(table, column)
            .map(|expr| services.duplicate_expr(expr))
            .transpose()?;
        let value = if let Some(expression) = &expression {
            authorize_column_default(context, expression)?;
            let view = context.connection();
            let settings = ValueSettings {
                length_limit: usize::try_from(view.limits[0])
                    .map_err(|_| internal("invalid connection length limit"))?,
                ..ValueSettings::default()
            };
            value_from_expr(&settings, Some(expression), view.encoding, column.affinity)?
        } else {
            None
        };
        (Cursor(data), Int(stored), storage_class(value.as_ref()))
    };
    let ok = label(context)?;
    let error = label(context)?;
    if column.not_null != ConflictAction::None {
        let non_null = if datatype.is_some() {
            label(context)?
        } else {
            ok
        };
        emit(
            context,
            Opcode::IsType,
            [cursor, Lab(non_null), field],
            P4::Int32(default_type),
            if virtual_column { 0x0f } else { 0x0d },
        )?;
        if !virtual_column {
            // A REAL serial type may contain a NaN that OP_Column reads as NULL.
            let instruction = op(context, Opcode::Column, [cursor, field, Reg(REPORT)])?;
            sqlite3_column_default(
                context,
                services,
                TriggerTable { id, db },
                position as u16,
                REPORT,
                instruction,
            )?;
            op(context, Opcode::NotNull, [Reg(REPORT), Lab(non_null), ZERO])?;
        }
        integrity_message(
            context,
            &[b"NULL value in ", table_name, b".", &column.name],
        )?;
        if datatype.is_some() {
            op(context, Opcode::Goto, [ZERO, Lab(error), ZERO])?;
            context.resolve_label(non_null)?;
        }
    }
    if let Some(datatype) = datatype {
        let mask = match datatype {
            TypeCheck::Strict { mask, .. } => mask,
            TypeCheck::Text => 0x1c,
            TypeCheck::Numeric => 0x1b,
        };
        emit(
            context,
            Opcode::IsType,
            [cursor, Lab(ok), field],
            P4::Int32(default_type),
            mask,
        )?;
        match datatype {
            TypeCheck::Strict { name, .. } => {
                integrity_message(
                    context,
                    &[b"non-", name, b" value in ", table_name, b".", &column.name],
                )?;
            }
            TypeCheck::Text => integrity_message(
                context,
                &[b"NUMERIC value in ", table_name, b".", &column.name],
            )?,
            TypeCheck::Numeric => {
                if !virtual_column {
                    ExprEmitter::new(context, services).expr_code_get_column_of_table(
                        id,
                        data,
                        position.into(),
                        REPORT,
                    )?;
                }
                emit(
                    context,
                    Opcode::Affinity,
                    [Reg(REPORT), Int(1), ZERO],
                    P4::Affinities(Arc::new([Affinity::Numeric])),
                    0,
                )?;
                emit(
                    context,
                    Opcode::IsType,
                    [Int(-1), Lab(ok), Reg(REPORT)],
                    P4::Int32(default_type),
                    0x1c,
                )?;
                integrity_message(
                    context,
                    &[b"TEXT value in ", table_name, b".", &column.name],
                )?;
            }
        }
    }
    context.resolve_label(error)?;
    integrity_result(context, data, rightmost)?;
    context.resolve_label(ok)
}

fn integrity_row_error(
    context: &mut Context<'_, '_, '_>,
    row_number: Register,
    before: &[u8],
    after: &[u8],
    index: &[u8],
) -> DbResult<()> {
    string(context, REPORT, before)?;
    op(
        context,
        Opcode::Concat,
        [Reg(row_number), Reg(REPORT), Reg(REPORT)],
    )?;
    let suffix = Register(4);
    string(context, suffix, after)?;
    op(
        context,
        Opcode::Concat,
        [Reg(suffix), Reg(REPORT), Reg(REPORT)],
    )?;
    string(context, suffix, index)?;
    op(
        context,
        Opcode::Concat,
        [Reg(suffix), Reg(REPORT), Reg(REPORT)],
    )?;
    integrity_result(context, CursorId(0), -1)
}

fn integrity_index(
    context: &mut Context<'_, '_, '_>,
    (db, id, index): (DbId, IndexId, &Index),
    cursor: CursorId,
    key: IndexKey,
    has_rowid: bool,
    partial_count: Option<Register>,
    row_number: Register,
) -> DbResult<()> {
    if let Some(counter) = partial_count {
        op(context, Opcode::AddImm, [Reg(counter), Int(1), ZERO])?;
    }
    let found = label(context)?;
    let missing = label(context)?;
    let next = label(context)?;
    emit(
        context,
        Opcode::Found,
        [Cursor(cursor), Lab(found), Reg(key.first)],
        P4::Int32(i32::from(key.width)),
        0,
    )?;
    emit(
        context,
        Opcode::IFindKey,
        [Cursor(cursor), Lab(missing), Reg(key.first)],
        P4::Index(id),
        0,
    )?;
    string(context, REPORT, b"index ")?;
    let name = Register(4);
    string(context, name, &index.name)?;
    op(
        context,
        Opcode::Concat,
        [Reg(name), Reg(REPORT), Reg(REPORT)],
    )?;
    string(
        context,
        name,
        b" stores an imprecise floating-point value for row ",
    )?;
    op(
        context,
        Opcode::Concat,
        [Reg(name), Reg(REPORT), Reg(REPORT)],
    )?;
    op(
        context,
        Opcode::Concat,
        [Reg(row_number), Reg(REPORT), Reg(REPORT)],
    )?;
    integrity_result(context, CursorId(0), -1)?;
    op(context, Opcode::Goto, [ZERO, Lab(found), ZERO])?;
    context.resolve_label(missing)?;
    integrity_row_error(
        context,
        row_number,
        b"row ",
        b" missing from index ",
        &index.name,
    )?;
    op(context, Opcode::Goto, [ZERO, Lab(next), ZERO])?;
    context.resolve_label(found)?;

    if has_rowid {
        let ok = label(context)?;
        op(
            context,
            Opcode::IdxRowid,
            [Cursor(cursor), Reg(REPORT), ZERO],
        )?;
        let rowid = register_at(key.first, usize::from(key.width) - 1)?;
        op(context, Opcode::Eq, [Reg(REPORT), Lab(ok), Reg(rowid)])?;
        integrity_row_error(
            context,
            row_number,
            b"rowid not at end-of-record for row ",
            b" of index ",
            &index.name,
        )?;
        op(context, Opcode::Goto, [ZERO, Lab(next), ZERO])?;
        context.resolve_label(ok)?;
    }

    let mut mismatch = None;
    for (position, collation) in index
        .collations
        .iter()
        .take(usize::from(index.key_columns))
        .enumerate()
    {
        if matches!(collation, KeyCollation::IntrinsicBinary) {
            continue;
        }
        let fault = match mismatch {
            Some(label) => label,
            None => *mismatch.insert(label(context)?),
        };
        op(
            context,
            Opcode::Column,
            [Cursor(cursor), Int(count32(position)?), Reg(REPORT)],
        )?;
        op(
            context,
            Opcode::Ne,
            [
                Reg(REPORT),
                Lab(fault),
                Reg(register_at(key.first, position)?),
            ],
        )?;
    }
    if let Some(mismatch) = mismatch {
        let ok = label(context)?;
        op(context, Opcode::Goto, [ZERO, Lab(ok), ZERO])?;
        context.resolve_label(mismatch)?;
        integrity_row_error(
            context,
            row_number,
            b"row ",
            b" values differ from index ",
            &index.name,
        )?;
        op(context, Opcode::Goto, [ZERO, Lab(next), ZERO])?;
        context.resolve_label(ok)?;
    }

    if index.is_unique() {
        let cols = &context.catalog_table(db, index.table)?.columns;
        let mut nullable = Vec::new();
        nullable.try_reserve_exact(usize::from(index.key_columns))?;
        for (position, indexed) in index
            .columns
            .iter()
            .take(usize::from(index.key_columns))
            .enumerate()
        {
            if let IndexedColumn::Column(col) = indexed {
                if metadata_column(cols, *col)?.not_null != ConflictAction::None {
                    continue;
                }
            }
            nullable.push(register_at(key.first, position)?);
        }
        for reg in nullable {
            op(context, Opcode::IsNull, [Reg(reg), Lab(next), ZERO])?;
        }
        let compare = label(context)?;
        op(context, Opcode::Next, [Cursor(cursor), Lab(compare), ZERO])?;
        op(context, Opcode::Goto, [ZERO, Lab(next), ZERO])?;
        context.resolve_label(compare)?;
        emit(
            context,
            Opcode::IdxGT,
            [Cursor(cursor), Lab(next), Reg(key.first)],
            P4::Int32(i32::from(index.key_columns)),
            0,
        )?;
        integrity_message(context, &[b"non-unique entry in index ", &index.name])?;
        integrity_result(context, CursorId(0), -1)?;
    }
    context.resolve_label(next)?;
    if let Some(skip) = key.skip {
        context.resolve_label(skip)?;
    }
    Ok(())
}

fn integrity_virtual_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    id: TableId,
    quick: bool,
) -> DbResult<()> {
    let table = context.catalog_table(db, id)?;
    let TableKind::Virtual { arguments } = &table.kind else {
        return Ok(());
    };
    if table.columns.is_empty() {
        let module = arguments
            .first()
            .ok_or_else(|| internal("missing virtual table module name"))?;
        let module = copy_bytes(module)?;
        let registered = context.edit_parse(|_, host| {
            let mut found = false;
            host.visit_pragma_modules(&mut |name| {
                found |= name.eq_ignore_ascii_case(&module);
                Ok(())
            })?;
            Ok(found)
        })?;
        if !registered {
            return Ok(());
        }
    }
    let instance = context.connect_vtab(db, id)?;
    if !context.edit_parse(|_, host| host.vtab_has_integrity(instance))? {
        return Ok(());
    }
    emit(
        context,
        Opcode::VCheck,
        [Database(db), Reg(REPORT), Int(i32::from(quick))],
        P4::Table(id),
        0,
    )?;
    let ok = label(context)?;
    op(context, Opcode::IsNull, [Reg(REPORT), Lab(ok), ZERO])?;
    integrity_result(context, CursorId(0), -1)?;
    context.resolve_label(ok)
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use core::malloc::{ConnectionMemory, DbMemory};
    use core::sqliteint::{
        AuthorizerRequest, BlobId, BlobMode, BtreeId, CollationHost, ConnectionView, Db, DbMask,
        DiagnosticHost, Expr, FunctionResolution, Index, IndexSample, InterruptFlag, KeyInfo,
        Parse, SavepointOp, Schema, SchemaId, SqlHost, StatementId, StepOutcome, Table, Trigger,
        TriggerId, UnpackedRecord, VariableNumber, VirtualTableId,
    };
    use core::vdbemem::Mem;
    use storage::btmutex::{BtreeGuard, BtreeLocks};
    use storage::btree::{
        cursor::{close_cursor, open_cursor_locked},
        mutation::{create_table, insert, InsertHint, IntegrityOptions},
        page::IndexRecordOps,
        transaction::{begin_transaction, commit_phase_one, commit_phase_two, open, BeginOptions},
        BtCursor, Btree, BtreePayload, TransactionRequest, BTREE_BLOBKEY, BTREE_INTKEY,
        BTREE_MEMORY, BTREE_WRCSR,
    };
    use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};
    use vm::exec::sorter_index_schema::{
        DdlActivity, DeferredForeignKeys, IndexAccess, IndexFallback, IndexRecords, IndexSourceRun,
        IntegrityAccess, SchemaObject as VmSchemaObject, SorterIndexSchemaHost, SqlExecOptions,
    };
    use vm::vdbe::{
        AdmittedTree, AutocommitChange, BtreeSource, ChangeSite, HaltContext, HaltOutcome,
        LockedRun, PreUpdateInput, PreUpdateRecord, TransactionCursorHost,
        TransactionCursorServices, TransactionState, TriggerCounters,
    };
    use vm::vdbeaux::part_01::PreparedCode;
    use vm::vdbeaux::part_02::{record_compare, record_unpack};
    use vm::{Instruction, Step, VmHost, VmState};

    use super::*;
    use crate::auth::SQLITE_FUNCTION;
    use crate::build::catalog::finish_coding;
    use crate::delete::tests::{column, Host, Services, CHILD, INDEX};
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;

    macro_rules! unexpected {
        ($([$($borrow:tt)*] fn $name:ident($($arg:ty),*) $(-> $ret:ty)?;)*) => {$(
            fn $name($($borrow)* self, $(_: $arg),*) $(-> $ret)? {
                panic!("unexpected test service: {}", stringify!($name))
            }
        )*};
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Authorize(Box<[u8]>, Option<Box<[u8]>>, Option<Box<[u8]>>),
        AuthorizeFunction(Box<[u8]>),
        FileControl(DbId, Box<[u8]>, Option<Box<[u8]>>),
        ReadSchema,
        BusyTimeout(Option<i32>),
        SetEncoding(Encoding),
        OpenTemp,
        ConnectVtab(TableId),
        GetLockProxy(DbId),
        SetLockProxy(DbId, Option<Box<[u8]>>),
    }

    struct PragmaHost {
        catalog: Host,
        databases: [Db; 2],
        temp_schema: Schema,
        memory: ConnectionMemory,
        events: Vec<Event>,
        auth: AuthorizerDecision,
        deny_default_function: Option<&'static [u8]>,
        vfs: DbResult<ControlFlow<Option<Box<[u8]>>>>,
        proxy_get: Option<(ResultCode, Option<Box<[u8]>>)>,
        proxy_set: Option<ResultCode>,
        in_autocommit: bool,
        encoding: Encoding,
        fixed_encoding: bool,
        timeout: i32,
        page_size_resize: Option<DbResult<()>>,
        pending_page_size: Option<i32>,
        vtab_connect_error: Option<DbError>,
        fault_on_vtab_connect: bool,
    }

    impl Default for PragmaHost {
        fn default() -> Self {
            let catalog = Host::new();
            let main = &catalog.connection().databases[0];
            let main = Db {
                schema_name: main.schema_name.clone(),
                btree: main.btree,
                safety_level: main.safety_level,
                explicit_synchronous: main.explicit_synchronous,
                schema: main.schema,
            };
            Self {
                catalog,
                databases: [
                    main,
                    Db {
                        schema_name: b"temp".as_slice().into(),
                        btree: None,
                        safety_level: 0,
                        explicit_synchronous: false,
                        schema: SchemaId(1),
                    },
                ],
                temp_schema: Schema::default(),
                memory: DbMemory::default().memory(),
                events: Vec::new(),
                auth: AuthorizerDecision::Allow,
                deny_default_function: None,
                vfs: Ok(ControlFlow::Continue(())),
                proxy_get: None,
                proxy_set: None,
                in_autocommit: true,
                encoding: Encoding::Utf8,
                fixed_encoding: false,
                timeout: 0,
                page_size_resize: None,
                pending_page_size: None,
                vtab_connect_error: None,
                fault_on_vtab_connect: false,
            }
        }
    }

    impl CompileHost for PragmaHost {
        fn connection(&self) -> ConnectionView<'_> {
            let mut connection = self.catalog.connection();
            connection.databases = &self.databases;
            connection.encoding = self.encoding;
            connection.in_autocommit = self.in_autocommit;
            connection.db_flags.insert(DbFlags::SCHEMA_KNOWN_OK);
            if self.fixed_encoding {
                connection.db_flags.insert(DbFlags::ENCODING_FIXED);
            }
            connection
        }
        fn connection_memory(&self) -> Option<&ConnectionMemory> {
            Some(&self.memory)
        }
        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            if db == DbId::TEMP {
                return Ok(CatalogSchema {
                    id: self.databases[db.index()].schema,
                    schema: &self.temp_schema,
                    shared_cache: false,
                });
            }
            self.catalog.schema(db)
        }
        fn table(&self, id: TableId) -> DbResult<&Table> {
            self.catalog.table(id)
        }
        fn index(&self, id: IndexId) -> DbResult<&Index> {
            self.catalog.index(id)
        }
        fn index_key_info(
            &mut self,
            parse: &mut Parse<'_>,
            db: DbId,
            index: IndexId,
        ) -> DbResult<Arc<core::sqliteint::KeyInfo>> {
            self.catalog.index_key_info(parse, db, index)
        }
        fn trigger(&self, id: TriggerId) -> DbResult<&Trigger> {
            self.catalog.trigger(id)
        }
        fn index_samples(&self, id: IndexId) -> DbResult<&[IndexSample]> {
            self.catalog.index_samples(id)
        }
        fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()> {
            self.catalog.install_schema_object(db, object)
        }
        fn retained_binding(
            &self,
            statement: StatementId,
            parameter: NonZeroU32,
        ) -> DbResult<Option<&Mem<'_>>> {
            self.catalog.retained_binding(statement, parameter)
        }
        fn find_function(
            &self,
            name: &[u8],
            arity: i16,
            encoding: Encoding,
            builtin: bool,
        ) -> FunctionResolution<'_> {
            self.catalog.find_function(name, arity, encoding, builtin)
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            self.catalog.collations()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self.catalog.diagnostics()
        }
        fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            if request.action == SQLITE_FUNCTION {
                self.events
                    .push(Event::AuthorizeFunction(request.detail2.unwrap().into()));
                return Ok(if request.detail2 == self.deny_default_function {
                    AuthorizerDecision::Deny
                } else {
                    AuthorizerDecision::Allow
                });
            }
            assert_eq!(request.action, SQLITE_PRAGMA);
            self.events.push(Event::Authorize(
                request.detail1.unwrap().into(),
                request.detail2.map(Into::into),
                request.database.map(Into::into),
            ));
            Ok(self.auth)
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, table: TableId) -> DbResult<VirtualTableId> {
            self.events.push(Event::ConnectVtab(table));
            if self.fault_on_vtab_connect {
                self.memory.oom_fault();
            }
            Err(self
                .vtab_connect_error
                .clone()
                .expect("unexpected xConnect"))
        }
        fn best_index(
            &mut self,
            instance: VirtualTableId,
            request: VtabPlanRequest<'_>,
        ) -> DbResult<VtabPlan> {
            self.catalog.best_index(instance, request)
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            self.events.push(Event::ReadSchema);
            Ok(())
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            assert!(self.databases[DbId::TEMP.index()].btree.is_none());
            self.events.push(Event::OpenTemp);
            self.databases[DbId::TEMP.index()].btree = Some(BtreeId(2));
            Ok(())
        }
        fn set_database_page_size(&mut self, db: DbId, requested: i32) -> DbResult<()> {
            assert_eq!(db, DbId::MAIN);
            let Some(result) = &self.page_size_resize else {
                return self.catalog.set_database_page_size(db, requested);
            };
            self.pending_page_size = Some(requested);
            result.clone()
        }
        fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
            self.events.push(Event::SetEncoding(encoding));
            self.encoding = encoding;
            Ok(())
        }
        fn set_connection_flags(
            &mut self,
            set: ConnectionFlags,
            clear: ConnectionFlags,
        ) -> DbResult<()> {
            self.catalog.flags.insert(set);
            self.catalog.flags.remove(clear);
            Ok(())
        }
        fn pragma_file_control(
            &mut self,
            db: DbId,
            name: &[u8],
            argument: Option<&[u8]>,
        ) -> DbResult<ControlFlow<Option<Box<[u8]>>>> {
            self.events.push(Event::FileControl(
                db,
                name.into(),
                argument.map(Into::into),
            ));
            if self.databases[db.index()].btree.is_none() {
                return Err(DbError::new(ResultCode::ERROR, "SQL logic error"));
            }
            self.vfs.clone()
        }
        fn lock_proxy_file(&mut self, db: DbId) -> DbResult<(ResultCode, Option<Box<[u8]>>)> {
            self.events.push(Event::GetLockProxy(db));
            self.proxy_get
                .clone()
                .ok_or_else(|| internal("lock proxy GET dispatch failed"))
        }
        fn set_lock_proxy_file(&mut self, db: DbId, path: Option<&[u8]>) -> DbResult<ResultCode> {
            self.events
                .push(Event::SetLockProxy(db, path.map(Into::into)));
            self.proxy_set
                .ok_or_else(|| internal("lock proxy SET dispatch failed"))
        }
        fn busy_timeout(&mut self, timeout: Option<i32>) -> DbResult<i32> {
            self.events.push(Event::BusyTimeout(timeout));
            if let Some(timeout) = timeout {
                self.timeout = timeout.max(0);
            }
            Ok(self.timeout)
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            self
        }
    }

    impl SqlHost for PragmaHost {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            assert_eq!(sql, b"SELECT*FROM\"child\"");
            assert_eq!(flags.0, u32::from(SQLITE_PREPARE_DONT_LOG));
            let TableKind::Virtual { arguments } = &self.catalog.child.kind else {
                panic!("column probe must target the registered virtual table");
            };
            assert_eq!(&*arguments[0], b"failing_module");
            self.connect_vtab(&mut Parse::default(), CHILD)?;
            panic!("test xConnect must fail");
        }

        unexpected! {
            [&mut] fn bind(StatementId, VariableNumber, &Value) -> DbResult<()>;
            [&mut] fn step(StatementId) -> DbResult<StepOutcome>;
            [&] fn column(StatementId, usize) -> DbResult<&Value>;
            [&mut] fn column_blob(StatementId, usize) -> DbResult<Option<&[u8]>>;
            [&mut] fn reset(StatementId) -> DbResult<()>;
            [&mut] fn clear_bindings(StatementId) -> DbResult<()>;
            [&mut] fn finalize(StatementId) -> DbResult<()>;
            [&] fn changes() -> i64;
            [&] fn last_insert_rowid() -> i64;
            [&mut] fn set_last_insert_rowid(i64);
            [&mut] fn blob_open(&[u8], &[u8], &[u8], i64, BlobMode) -> DbResult<BlobId>;
            [&mut] fn blob_reopen(BlobId, i64) -> DbResult<()>;
            [&] fn blob_size(BlobId) -> DbResult<usize>;
            [&mut] fn blob_read(BlobId, usize, &mut [u8]) -> DbResult<()>;
            [&mut] fn blob_write(BlobId, usize, &[u8]) -> DbResult<()>;
            [&mut] fn blob_close(BlobId) -> DbResult<()>;
        }
    }

    impl SelectOutputTypes for Services {
        fn affinity(&mut self, _: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
            Ok(expr.affinity)
        }
        fn data_type(&mut self, _: &mut Context<'_, '_, '_>, _: &Expr) -> DbResult<u32> {
            panic!("unexpected view datatype inference")
        }
    }

    fn prepare(
        host: &mut PragmaHost,
        schema: Option<&[u8]>,
        name: &[u8],
        argument: Option<&[u8]>,
        minus: bool,
    ) -> Result<PreparedCode, ParseError> {
        prepare_explained(host, schema, name, argument, minus, 0)
    }

    fn prepare_explained(
        host: &mut PragmaHost,
        schema: Option<&[u8]>,
        name: &[u8],
        argument: Option<&[u8]>,
        minus: bool,
        explain: u8,
    ) -> Result<PreparedCode, ParseError> {
        fn token(bytes: &[u8]) -> Token<'_> {
            Token { bytes, offset: 0 }
        }
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 4_000);
        let mut context =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        context.tail().explain = explain;
        let mut services = Services::default();
        sqlite3_pragma(
            &mut context,
            &mut services,
            token(schema.unwrap_or(name)),
            schema.map(|_| token(name)),
            argument.map(token),
            minus,
            || Ok(0),
        )?;
        finish_coding(&mut context, &mut services)?;
        let tail = context.into_tail();
        Ok(state.finish(b"", tail, false, false, false)?.unwrap())
    }

    fn find(code: &PreparedCode, opcode: Opcode) -> &Instruction {
        code.program
            .instructions()
            .iter()
            .find(|op| op.opcode == opcode)
            .unwrap()
    }

    fn contains(code: &PreparedCode, opcode: Opcode) -> bool {
        code.program
            .instructions()
            .iter()
            .any(|op| op.opcode == opcode)
    }

    fn load_text(op: &Instruction) -> &[u8] {
        let P4::Bytes(value) = &op.p4 else {
            panic!("expected literal text")
        };
        value.strip_suffix(b"\0").unwrap_or(value)
    }

    fn scalar_integer(code: &PreparedCode) -> i64 {
        find(code, Opcode::Int64).packed_bits().unwrap() as i64
    }

    #[test]
    fn temp_qualified_explain_requires_an_already_open_temp_database() {
        let mut host = PragmaHost::default();
        let temp = Some(b"temp".as_slice());
        for (name, arg) in [
            (b"page_count".as_slice(), None),
            (b"user_version", Some(b"12".as_slice())),
        ] {
            let error = prepare_explained(&mut host, temp, name, arg, false, 1)
                .err()
                .expect("file control on unopened TEMP must fail");
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(
                host.events.last(),
                Some(&Event::FileControl(
                    DbId::TEMP,
                    name.into(),
                    arg.map(Into::into)
                ))
            );
        }
        assert!(!host.events.contains(&Event::OpenTemp));
        assert!(host.databases[DbId::TEMP.index()].btree.is_none());

        prepare(&mut host, temp, b"page_count", None, false).unwrap();
        assert!(host.databases[DbId::TEMP.index()].btree.is_some());
        assert_eq!(
            host.events
                .iter()
                .filter(|e| **e == Event::OpenTemp)
                .count(),
            1
        );
        host.events.clear();
        let count = prepare_explained(&mut host, temp, b"page_count", None, false, 1).unwrap();
        assert_eq!(find(&count, Opcode::Pagecount).p1, Database(DbId::TEMP));
        let write =
            prepare_explained(&mut host, temp, b"user_version", Some(b"12"), false, 1).unwrap();
        assert_eq!(find(&write, Opcode::SetCookie).p1, Database(DbId::TEMP));
        prepare(&mut host, temp, b"user_version", Some(b"12"), false).unwrap();
        assert!(!host.events.contains(&Event::OpenTemp));
    }

    #[test]
    #[cfg(target_vendor = "apple")]
    fn lock_proxy_file_distinguishes_callback_status_from_dispatch_failure() {
        let pragma = b"lock_proxy_file";
        let mut host = PragmaHost {
            proxy_get: Some((ResultCode::IOERR, Some(b"/proxy".as_slice().into()))),
            proxy_set: Some(ResultCode::INTERNAL),
            ..PragmaHost::default()
        };
        let get = prepare(&mut host, None, pragma, None, false).unwrap();
        assert_eq!(load_text(find(&get, Opcode::String8)), b"/proxy");
        assert_eq!(host.events.last(), Some(&Event::GetLockProxy(DbId::MAIN)));
        host.proxy_get = Some((ResultCode::NOTFOUND, None));
        let get = prepare(&mut host, None, pragma, None, false).unwrap();
        assert!(!contains(&get, Opcode::ResultRow));

        let set = prepare(&mut host, None, pragma, Some(b"':auto:'"), false)
            .err()
            .unwrap();
        assert_eq!(
            set.error,
            DbError::new(ResultCode::ERROR, "failed to set lock proxy file")
        );
        assert_eq!(
            host.events.last(),
            Some(&Event::SetLockProxy(
                DbId::MAIN,
                Some(b":auto:".as_slice().into())
            ))
        );
        host.proxy_set = Some(ResultCode::OK);
        let clear = prepare(&mut host, None, pragma, Some(b"''"), false).unwrap();
        assert!(!contains(&clear, Opcode::ResultRow));
        assert_eq!(
            host.events.last(),
            Some(&Event::SetLockProxy(DbId::MAIN, None))
        );

        host.proxy_get = None;
        host.proxy_set = None;
        for (arg, message) in [
            (None, "lock proxy GET dispatch failed"),
            (Some(b"'path'".as_slice()), "lock proxy SET dispatch failed"),
        ] {
            let error = prepare(&mut host, None, pragma, arg, false).err().unwrap();
            assert_eq!(error.error, internal(message));
        }
    }

    #[test]
    fn page_size_keeps_vacuum_request_when_immediate_resize_has_an_io_error() {
        let mut host = PragmaHost {
            page_size_resize: Some(Err(DbError::new(
                ResultCode::IOERR,
                "file size unavailable",
            ))),
            ..PragmaHost::default()
        };
        let code = prepare(&mut host, None, b"page_size", Some(b"8192"), false).unwrap();
        assert!(!contains(&code, Opcode::ResultRow));
        assert_eq!(host.pending_page_size, Some(8192));
        assert!(!host.memory.malloc_failed());
    }

    #[test]
    fn page_size_reports_oom_and_faults_the_connection_without_losing_the_request() {
        let failure = DbError::new(ResultCode::NOMEM, "pager allocation failed");
        let mut host = PragmaHost {
            page_size_resize: Some(Err(failure.clone())),
            ..PragmaHost::default()
        };
        let error = prepare(&mut host, None, b"page_size", Some(b"8192"), false)
            .err()
            .unwrap();
        assert_eq!(error.error, failure);
        assert_eq!(host.pending_page_size, Some(8192));
        assert!(host.memory.malloc_failed());
    }

    #[test]
    fn page_size_does_not_hide_a_missing_host_service() {
        let mut host = PragmaHost::default();
        let failure = host
            .catalog
            .set_database_page_size(DbId::MAIN, 8192)
            .unwrap_err();
        let error = prepare(&mut host, None, b"page_size", Some(b"8192"), false)
            .err()
            .unwrap();
        assert_eq!(error.error, failure);
        assert_eq!(host.pending_page_size, None);

        host.page_size_resize = Some(Err(DbError::new(ResultCode::INTERNAL, "resize refused")));
        prepare(&mut host, None, b"page_size", Some(b"4096"), false).unwrap();
        assert_eq!(host.pending_page_size, Some(4096));
    }

    #[test]
    fn authorizer_precedes_vfs_and_vfs_override_precedes_schema_loading() {
        let mut host = PragmaHost {
            vfs: Ok(ControlFlow::Break(Some(
                b"vendor payload".as_slice().into(),
            ))),
            ..PragmaHost::default()
        };
        let code = prepare(
            &mut host,
            Some(b"[MAIN]"),
            b"'page_count'",
            Some(b"15"),
            true,
        )
        .unwrap();
        assert_eq!(
            host.events,
            [
                Event::Authorize(
                    b"page_count".as_slice().into(),
                    Some(b"-15".as_slice().into()),
                    Some(b"main".as_slice().into())
                ),
                Event::FileControl(
                    DbId::MAIN,
                    b"page_count".as_slice().into(),
                    Some(b"-15".as_slice().into())
                ),
            ],
        );
        assert_eq!(
            code.columns.name(0, ColumnNameSlot::Name),
            Some(b"vendor payload".as_slice())
        );
        assert_eq!(load_text(find(&code, Opcode::String8)), b"vendor payload");
        assert!(!contains(&code, Opcode::Pagecount));
        host.events.clear();
        host.auth = AuthorizerDecision::Ignore;
        let code = prepare(&mut host, None, b"page_count", None, false).unwrap();
        assert_eq!(host.events.len(), 1);
        assert!(!contains(&code, Opcode::ResultRow));
        host.events.clear();
        host.auth = AuthorizerDecision::Deny;
        assert_eq!(
            prepare(&mut host, None, b"page_count", None, false)
                .err()
                .unwrap()
                .error
                .code,
            ResultCode::AUTH
        );
        assert_eq!(host.events.len(), 1);
        host.auth = AuthorizerDecision::Allow;
        let failure = DbError::from_bytes(ResultCode::IOERR, b"VFS\xff".as_slice());
        host.vfs = Err(failure.clone());
        assert_eq!(
            prepare(&mut host, None, b"page_count", None, false)
                .err()
                .unwrap()
                .error,
            failure
        );
        host.vfs = Ok(ControlFlow::Break(None));
        let code = prepare(&mut host, None, b"page_count", None, false).unwrap();
        assert_eq!(code.program.layout().result_columns, 1);
        assert!(!contains(&code, Opcode::ResultRow));
        host.vfs = Ok(ControlFlow::Continue(()));
        let unknown = prepare(&mut host, None, b"unknown_pragma", None, false).unwrap();
        assert!(!contains(&unknown, Opcode::ResultRow));
    }

    #[test]
    fn synchronous_and_busy_timeout_effects_follow_prepare_rules() {
        let mut host = PragmaHost {
            in_autocommit: false,
            ..PragmaHost::default()
        };
        let error = prepare(&mut host, None, b"synchronous", Some(b"OFF"), false)
            .err()
            .unwrap()
            .error;
        assert_eq!(
            error.message_bytes(),
            b"Safety level may not be changed inside a transaction"
        );
        assert_eq!(host.events.pop(), Some(Event::ReadSchema));
        let code = prepare(&mut host, None, b"busy_timeout", Some(b"2147483647"), false).unwrap();
        assert_eq!(host.events.pop(), Some(Event::BusyTimeout(Some(i32::MAX))));
        assert_eq!(scalar_integer(&code), i64::from(i32::MAX));
        let code = prepare(&mut host, None, b"busy_timeout", Some(b"2147483648"), false).unwrap();
        assert_eq!(host.events.pop(), Some(Event::BusyTimeout(None)));
        assert_eq!(scalar_integer(&code), i64::from(i32::MAX));
        let code = prepare(&mut host, None, b"busy_timeout", Some(b"1"), true).unwrap();
        assert_eq!(host.events.pop(), Some(Event::BusyTimeout(Some(-1))));
        assert_eq!(scalar_integer(&code), 0);
    }

    #[test]
    fn header_writes_are_defensive_and_queries_remain_reusable() {
        let mut host = PragmaHost::default();
        host.catalog.flags.insert(ConnectionFlags::DEFENSIVE);
        let blocked = prepare(&mut host, None, b"schema_version", Some(b"99"), false).unwrap();
        assert_eq!(blocked.program.layout().result_columns, 0);
        assert!(!contains(&blocked, Opcode::SetCookie));
        assert!(contains(&blocked, Opcode::Expire));
        let allowed = prepare(&mut host, None, b"user_version", Some(b"2147483648"), true).unwrap();
        assert_eq!(find(&allowed, Opcode::SetCookie).p3, Int(i32::MIN));
        let query = prepare(&mut host, None, b"data_version", Some(b"99"), false).unwrap();
        assert!(!contains(&query, Opcode::Expire));
        assert!(contains(&query, Opcode::ReadCookie));
        let max = prepare(
            &mut host,
            None,
            b"max_page_count",
            Some(b"0x100000000"),
            false,
        )
        .unwrap();
        assert_eq!(find(&max, Opcode::MaxPgcnt).p3, Int(-2));
        let vacuum = prepare(&mut host, None, b"incremental_vacuum", Some(b"0"), false).unwrap();
        assert_eq!(find(&vacuum, Opcode::Integer).p1, Int(i32::MAX));
        assert_eq!(find(&vacuum, Opcode::ResultRow).p2, ZERO);
    }

    #[test]
    fn encoding_aliases_read_schema_only_for_the_query() {
        let mut host = PragmaHost::default();
        let set = prepare(&mut host, None, b"encoding", Some(b"'utf16BE'"), false).unwrap();
        assert!(!contains(&set, Opcode::ResultRow));
        assert_eq!(
            host.events.pop(),
            Some(Event::SetEncoding(Encoding::Utf16Be))
        );
        assert!(!host.events.contains(&Event::ReadSchema));
        let query = prepare(&mut host, None, b"encoding", None, false).unwrap();
        assert_eq!(host.events.pop(), Some(Event::ReadSchema));
        assert_eq!(load_text(find(&query, Opcode::String8)), b"UTF-16be");
        let unsupported = prepare(&mut host, None, b"encoding", Some(b"'UTF32'"), false)
            .err()
            .unwrap();
        assert_eq!(
            unsupported.error.message_bytes(),
            b"unsupported encoding: UTF32"
        );
        host.fixed_encoding = true;
        prepare(&mut host, None, b"encoding", Some(b"'UTF32'"), false).unwrap();
        assert_eq!(host.encoding, Encoding::Utf16Be);
    }

    #[test]
    fn foreign_key_check_compiles_parent_rowid_probe_and_missing_parent_report() {
        let mut host = PragmaHost::default();
        host.catalog
            .parent
            .columns
            .push(column(b"id", Affinity::Integer));
        host.catalog.parent.integer_primary_key_column = Some(0);
        host.catalog.parent.non_virtual_columns = 1;
        host.catalog
            .child
            .columns
            .push(column(b"ref", Affinity::Integer));
        host.catalog.child.non_virtual_columns = 1;
        host.catalog.add_key(FKey {
            child: CHILD,
            parent_name: b"p".as_slice().into(),
            columns: vec![ForeignKeyColumn {
                child_index: 0,
                parent_name: None,
            }],
            deferred: false,
            on_delete: ConflictAction::None,
            on_update: ConflictAction::None,
            action_triggers: [None; 2],
        });
        let code = prepare(&mut host, Some(b"main"), b"foreign_key_check", None, false).unwrap();
        assert!(contains(&code, Opcode::SeekRowid));
        assert!(contains(&code, Opcode::IsNull));
        assert_eq!(find(&code, Opcode::ResultRow).p2, Int(4));
        host.catalog
            .schema
            .tables
            .insert(b"p".as_slice().into(), None)
            .unwrap();
        let missing =
            prepare(&mut host, None, b"foreign_key_check", Some(b"child"), false).unwrap();
        assert!(!contains(&missing, Opcode::SeekRowid));
        assert!(contains(&missing, Opcode::Rowid));
        assert_eq!(find(&missing, Opcode::ResultRow).p2, Int(4));
    }

    #[test]
    fn table_xinfo_exposes_generated_columns_with_null_defaults() {
        let mut host = PragmaHost::default();
        let table = &mut host.catalog.child;
        let mut generated = column(b"generated", Affinity::Integer);
        generated.flags.insert(ColumnFlags::VIRTUAL);
        table.columns = vec![
            column(b"before", Affinity::Integer),
            generated,
            column(b"after", Affinity::Integer),
        ];
        table.non_virtual_columns = 2;
        let mut expr = Expr::new(
            core::sqliteint::ExprOp::Token(syntax::parse::TK_INTEGER),
            core::sqliteint::ExprOrigin::Offset(0),
        );
        expr.literal = ExprLiteral::Token(b"42".as_slice().into());
        crate::build::catalog::column_set_expr(table, 1, expr).unwrap();
        let visible = prepare(&mut host, None, b"table_info", Some(b"child"), false).unwrap();
        let all = prepare(&mut host, None, b"table_xinfo", Some(b"child"), false).unwrap();
        let cids = |code: &PreparedCode| {
            code.program
                .instructions()
                .iter()
                .filter(|op| op.opcode == Opcode::Integer && op.p2.as_i32() == Ok(1))
                .map(|op| op.p1.as_i32().unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(cids(&visible), [0, 1]);
        assert_eq!(cids(&all), [0, 1, 2]);
        let instructions = all.program.instructions();
        let generated = instructions
            .iter()
            .position(|op| op.opcode == Opcode::String8 && load_text(op) == b"generated")
            .unwrap();
        assert_eq!(instructions[generated + 3].opcode, Opcode::Null);
        assert_eq!(instructions[generated + 5].p1, Int(2));
        assert_eq!(instructions[generated + 6].p2, Int(7));
    }

    #[test]
    fn optimize_debug_quotes_identifiers_without_executing_analyze() {
        let mut host = PragmaHost::default();
        host.catalog.child.name = b"with\"quote".as_slice().into();
        let mut index = crate::build::indexes::allocate_index_object(1).unwrap();
        index.table = CHILD;
        host.catalog.child.indexes.push(INDEX);
        host.catalog.index = Some(index);
        let debug = prepare(&mut host, None, b"optimize", Some(b"3"), false).unwrap();
        assert!(contains(&debug, Opcode::Rewind));
        assert!(!contains(&debug, Opcode::SqlExec));
        assert_eq!(
            load_text(find(&debug, Opcode::String8)),
            b"ANALYZE \"main\".\"with\"\"quote\""
        );
        let analyze = prepare(&mut host, None, b"optimize", Some(b"2"), false).unwrap();
        assert_eq!(
            load_text(find(&analyze, Opcode::SqlExec)),
            b"ANALYZE \"main\".\"with\"\"quote\""
        );
        assert!(!contains(&analyze, Opcode::ResultRow));
    }

    struct Records;

    fn compare_record(record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
        record_compare(record, key, &mut |_, _, _, _| {
            panic!("unexpected named collation")
        })
    }

    impl IndexRecords for Records {
        fn unpack(
            &self,
            key: &KeyInfo,
            record: &[u8],
            limit: usize,
            out: &mut Vec<Value>,
        ) -> DbResult<()> {
            record_unpack(key, record, out)?;
            out.truncate(limit);
            Ok(())
        }

        fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
            compare_record(record, key)
        }

        fn equal_field(
            &self,
            _: &KeyInfo,
            _: usize,
            left: &Value,
            right: &Value,
        ) -> DbResult<bool> {
            Ok(left == right)
        }
    }

    struct ReadVmHost<'a> {
        tree: &'a mut Btree,
        guard: &'a BtreeGuard<'a>,
        schema: &'a Schema,
        interrupt: InterruptFlag,
        state: TransactionState,
    }

    impl VmHost for ReadVmHost<'_> {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn with_btree_locks(&mut self, _: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
            run(self);
            Ok(())
        }

        fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
            assert_eq!(source, BtreeSource::Database(DbId::MAIN));
            Ok((self.tree, self.guard))
        }

        fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
            let (tree, guard) = self.btree(source)?;
            close_cursor(tree, guard, cursor).map(drop)
        }

        fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
            Ok(self)
        }

        fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
            Ok(self)
        }

        fn schema(&self, db: DbId) -> DbResult<&Schema> {
            assert_eq!(db, DbId::MAIN);
            Ok(self.schema)
        }

        fn expire_statements(&mut self, current_only: bool, deferred: bool) -> DbResult<()> {
            assert!(current_only && deferred);
            Ok(())
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, changes: i64) {
            assert_eq!(changes, 0);
        }

        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            match commit_phase_two(self.tree, self.guard, false, false) {
                Ok(()) => HaltOutcome::Complete,
                Err(error) => HaltOutcome::CleanupError(error),
            }
        }
    }

    impl TransactionCursorHost for ReadVmHost<'_> {
        fn transaction_cursor_services(&mut self) -> DbResult<&mut dyn TransactionCursorServices> {
            Ok(self)
        }
    }

    impl TransactionCursorServices for ReadVmHost<'_> {
        fn transaction_state(&mut self) -> &mut TransactionState {
            &mut self.state
        }

        fn begin_database(&mut self, db: DbId, mode: TransactionRequest) -> DbResult<Option<i32>> {
            assert_eq!((db, mode), (DbId::MAIN, TransactionRequest::Read));
            let mut cookie = 0;
            begin_transaction(
                self.tree,
                self.guard,
                mode,
                Some(&mut cookie),
                BeginOptions::default(),
            )?;
            Ok(Some(cookie as i32))
        }

        fn expired(&self) -> bool {
            false
        }

        unexpected! {
            [&mut] fn check_deferred_foreign_keys() -> DbResult<()>;
            [&mut] fn rollback_all(ResultCode);
            [&mut] fn stage_autocommit(AutocommitChange);
            [&] fn uses_statement_journal() -> bool;
            [&mut] fn remember_statement_constraints(NonZeroU32, (i64, i64));
            [&mut] fn trip_savepoint_cursors(DbId, ResultCode, bool) -> DbResult<()>;
            [&mut] fn apply_savepoint(DbId, SavepointOp, i32) -> DbResult<()>;
            [&mut] fn expire_and_reset_schemas() -> DbResult<()>;
            [&mut] fn expire_on_schema_mismatch();
            [&] fn schema_parse_active() -> bool;
            [&mut] fn schema_cookie_written(DbId, i32);
            [&mut] fn file_format_written(DbId, u8);
            [&mut] fn expire_for_temp_cookie();
            [&mut] fn btree_with_interrupt(BtreeSource) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)>;
            [&mut] fn btree_pair(BtreeSource, BtreeSource) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)>;
            [&] fn has_pre_update_hook() -> bool;
            [&] fn has_update_hook() -> bool;
            [&] fn trigger_depth() -> usize;
            [&mut] fn pre_update(&ChangeSite, Option<PreUpdateRecord<'_>>, Option<PreUpdateInput<'_>>) -> DbResult<()>;
            [&mut] fn post_update(&ChangeSite);
            [&mut] fn set_last_insert_rowid(i64);
        }
    }

    impl SorterIndexSchemaHost for ReadVmHost<'_> {
        fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
            let (tree, guard) = self.btree(source)?;
            Ok(IndexAccess {
                tree,
                guard,
                records: &Records,
            })
        }

        fn integrity_access(&mut self, db: DbId, max_errors: i32) -> DbResult<IntegrityAccess<'_>> {
            assert_eq!(db, DbId::MAIN);
            Ok(IntegrityAccess {
                tree: self.tree,
                guard: self.guard,
                options: IntegrityOptions::new(max_errors, &self.interrupt),
            })
        }

        fn index_fallback(&self, id: IndexId) -> DbResult<IndexFallback> {
            assert_eq!(id, INDEX);
            Ok(IndexFallback {
                columns: 2,
                approximate: 0,
            })
        }

        fn statement_expired(&self) -> bool {
            false
        }

        fn result_encoding(&self) -> Encoding {
            Encoding::Utf8
        }

        unexpected! {
            [&mut] fn with_index_source(BtreeSource, &mut IndexSourceRun<'_>) -> DbResult<()>;
            [&] fn ddl_activity() -> DdlActivity;
            [&] fn other_writer(DbId, u32) -> DbResult<bool>;
            [&mut] fn root_page_moved(DbId, u32, u32) -> DbResult<()>;
            [&mut] fn sql_exec(&[u8], SqlExecOptions) -> DbResult<()>;
            [&mut] fn parse_schema(DbId, Option<&[u8]>, u16, Option<u32>) -> DbResult<usize>;
            [&mut] fn reset_all_schemas_and_expire();
            [&mut] fn load_analysis(DbId) -> DbResult<()>;
            [&mut] fn unlink_schema_object(DbId, VmSchemaObject, &[u8]) -> DbResult<()>;
            [&] fn writable_schema() -> bool;
            [&mut] fn fk_counters() -> &mut DeferredForeignKeys;
            [&] fn trigger_depth_limit() -> usize;
            [&] fn length_limit() -> usize;
        }
    }

    fn memory_tree() -> (BtreeLocks, Btree) {
        let mut locks = BtreeLocks::default();
        let tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        (locks, tree)
    }

    fn run_rows(
        code: PreparedCode,
        schema: &Schema,
        tree: &mut Btree,
        guard: &BtreeGuard<'_>,
        limit: usize,
        mut row: impl FnMut(&mut [Mem<'static>]),
    ) {
        let mut host = ReadVmHost {
            tree,
            guard,
            schema,
            interrupt: InterruptFlag::default(),
            state: TransactionState::default(),
        };
        let mut vm = VmState::new(code.program, &host).unwrap();
        for _ in 0..=limit {
            match vm.step(&mut host).unwrap() {
                Step::Row(cells) => row(cells),
                Step::Done => return,
                Step::Busy(error) | Step::Reprepare(error) => panic!("unexpected VM exit: {error}"),
            }
        }
        panic!("PRAGMA exceeded its expected row limit");
    }

    fn table_list_host_with_failing_xconnect(error: DbError) -> PragmaHost {
        let mut host = PragmaHost {
            vtab_connect_error: Some(error),
            ..PragmaHost::default()
        };
        host.catalog.child.kind = TableKind::Virtual {
            arguments: vec![b"failing_module".as_slice().into()],
        };
        host.catalog
            .parent
            .columns
            .push(column(b"id", Affinity::Integer));
        host.catalog.parent.non_virtual_columns = 1;
        host
    }

    #[test]
    fn table_list_still_lists_ordinary_tables_when_vtab_xconnect_returns_internal() {
        let mut host = table_list_host_with_failing_xconnect(DbError::new(
            ResultCode::INTERNAL,
            "xConnect failed",
        ));
        let code = prepare(&mut host, Some(b"main"), b"table_list", None, false).unwrap();
        assert!(host.events.contains(&Event::ConnectVtab(CHILD)));
        let (locks, mut tree) = memory_tree();
        let guard = tree.enter(&locks).unwrap();
        let mut rows = Vec::new();
        run_rows(code, &host.catalog.schema, &mut tree, &guard, 2, |row| {
            rows.push((
                row[1].value_text(Encoding::Utf8).unwrap().unwrap().to_vec(),
                row[2].value_text(Encoding::Utf8).unwrap().unwrap().to_vec(),
                row[3].int_value(),
            ));
        });
        rows.sort();
        assert_eq!(
            rows,
            [
                (b"child".to_vec(), b"virtual".to_vec(), 0),
                (b"p".to_vec(), b"table".to_vec(), 1)
            ]
        );

        host.fault_on_vtab_connect = true;
        let error = prepare(&mut host, Some(b"main"), b"table_list", None, false)
            .err()
            .unwrap();
        assert_eq!(error.error.code, ResultCode::NOMEM);
    }

    #[test]
    fn table_list_propagates_xconnect_nomem_without_a_connection_oom_flag() {
        let injected = DbError::new(ResultCode::NOMEM, "xConnect allocation failed");
        let mut host = table_list_host_with_failing_xconnect(injected.clone());
        let error = prepare(&mut host, Some(b"main"), b"table_list", None, false)
            .err()
            .expect("an xConnect allocation failure must abort PRAGMA preparation");
        assert_eq!(error.error, injected);
        assert!(host.events.contains(&Event::ConnectVtab(CHILD)));
        assert!(!host.memory.malloc_failed());
    }

    #[test]
    fn integrity_check_authorizes_without_rowid_defaults_in_primary_key_then_table_order() {
        use core::sqliteint::{ExprArguments, ExprList, ExprOp, IndexKind};
        use syntax::parse::{TK_FUNCTION, TK_STRING};

        use crate::build::catalog::column_set_expr;
        use crate::expr::ast_affinity::{expr_alloc, expr_list_append};

        let mut host = PragmaHost::default();
        let table = &mut host.catalog.child;
        table
            .flags
            .insert(TableFlags::WITHOUT_ROWID.union(TableFlags::HAS_PRIMARY_KEY));
        table.columns = vec![column(b"a", Affinity::Text), column(b"b", Affinity::Text)];
        table.non_virtual_columns = 2;
        table.indexes.push(INDEX);
        for (pos, function) in [b"lower".as_slice(), b"upper"].into_iter().enumerate() {
            table.columns[pos].flags.insert(ColumnFlags::PRIMARY_KEY);
            table.columns[pos].not_null = ConflictAction::Abort;
            let mut default = expr_alloc(
                ExprOp::Token(TK_FUNCTION),
                Some(Token {
                    bytes: function,
                    offset: 0,
                }),
                false,
            )
            .unwrap();
            let mut args = ExprList::default();
            expr_list_append(
                &mut args,
                expr_alloc(
                    ExprOp::Token(TK_STRING),
                    Some(Token {
                        bytes: b"'a'",
                        offset: 0,
                    }),
                    true,
                )
                .unwrap(),
            )
            .unwrap();
            default.arguments = ExprArguments::List(args);
            column_set_expr(table, pos, default).unwrap();
        }
        let mut index = crate::build::indexes::allocate_index_object(2).unwrap();
        index.name = b"sqlite_autoindex_child_1".as_slice().into();
        index.table = CHILD;
        index.root = table.root;
        index.kind = IndexKind::PrimaryKey;
        index.columns = vec![IndexedColumn::Column(1), IndexedColumn::Column(0)];
        index.collations = vec![KeyCollation::IntrinsicBinary, KeyCollation::IntrinsicBinary];
        index.key_columns = 2;
        host.catalog.index = Some(index);

        for deny in [false, true] {
            host.events.clear();
            host.deny_default_function = deny.then_some(b"upper");
            let result = prepare(&mut host, None, b"integrity_check", Some(b"child"), false);
            if deny {
                let error = result.err().expect("denied default must not publish bytecode");
                assert_eq!(
                    error.error,
                    DbError::new(ResultCode::ERROR, "not authorized to use function: upper")
                );
            } else {
                assert!(contains(&result.unwrap(), Opcode::IdxGT));
            }
            let functions: Vec<&[u8]> = host
                .events
                .iter()
                .filter_map(|event| match event {
                    Event::AuthorizeFunction(name) => Some(name.as_ref()),
                    _ => None,
                })
                .collect();
            assert_eq!(
                functions,
                [b"upper".as_slice(), b"lower", b"lower", b"lower", b"upper", b"upper"]
            );
        }
    }

    #[test]
    fn integrity_check_reports_index_only_damage_and_honors_the_error_limit() {
        let mut host = PragmaHost::default();
        host.catalog.parent.root = SchemaRoot::Page(1);
        host.catalog
            .parent
            .columns
            .push(column(b"type", Affinity::Text));
        host.catalog.parent.non_virtual_columns = 1;
        host.catalog
            .child
            .columns
            .push(column(b"payload", Affinity::Numeric));
        host.catalog.child.columns[0].not_null = ConflictAction::Abort;
        host.catalog.child.non_virtual_columns = 1;
        let mut index = crate::build::indexes::allocate_index_object(2).unwrap();
        index.name = b"i".as_slice().into();
        index.table = CHILD;
        index.columns = vec![IndexedColumn::Column(0), IndexedColumn::Rowid];
        index.collations = vec![KeyCollation::IntrinsicBinary, KeyCollation::IntrinsicBinary];
        index.key_columns = 1;
        host.catalog.child.indexes.push(INDEX);
        host.catalog.index = Some(index);

        let mut check =
            |damaged: bool, pragma: &[u8], argument: Option<&[u8]>, expected: &[&[u8]]| {
                let (locks, mut tree) = memory_tree();
                let guard = tree.enter(&locks).unwrap();
                begin_transaction(
                    &mut tree,
                    &guard,
                    TransactionRequest::Write,
                    None,
                    BeginOptions::default(),
                )
                .unwrap();
                let table_root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
                let index_root = create_table(&tree, &guard, BTREE_BLOBKEY).unwrap();
                host.catalog.child.root = SchemaRoot::Page(table_root);
                host.catalog.index.as_mut().unwrap().root = SchemaRoot::Page(index_root);
                let key = host
                    .index_key_info(&mut Parse::default(), DbId::MAIN, INDEX)
                    .unwrap();
                let mut table =
                    open_cursor_locked(&tree, &guard, table_root, BTREE_WRCSR, None).unwrap();
                let mut index_cursor =
                    open_cursor_locked(&tree, &guard, index_root, BTREE_WRCSR, Some(key)).unwrap();
                let hint = InsertHint {
                    flags: 0,
                    seek: Ordering::Equal,
                };
                for (rowid, payload) in [(1u8, 41u8), (2, 42)] {
                    // Both trees contain two structurally valid records. Only the indexed value differs.
                    insert(
                        &mut tree,
                        &guard,
                        &mut table,
                        &BtreePayload::Table {
                            rowid: rowid.into(),
                            data: &[2, 1, payload],
                            zero_tail: 0,
                        },
                        hint,
                        None,
                    )
                    .unwrap();
                    let indexed = payload + if damaged { 10 } else { 0 };
                    insert(
                        &mut tree,
                        &guard,
                        &mut index_cursor,
                        &BtreePayload::Index {
                            encoded_key: &[3, 1, 1, indexed, rowid],
                            unpacked_key: &[
                                Value::Integer(indexed.into()),
                                Value::Integer(rowid.into()),
                            ],
                        },
                        hint,
                        Some(IndexRecordOps {
                            unpack: &mut record_unpack,
                            compare: &mut compare_record,
                        }),
                    )
                    .unwrap();
                }
                close_cursor(&tree, &guard, table).unwrap();
                close_cursor(&tree, &guard, index_cursor).unwrap();
                commit_phase_one(&tree, &guard, None, &mut Default::default()).unwrap();
                commit_phase_two(&mut tree, &guard, false, false).unwrap();

                let code = prepare(&mut host, Some(b"main"), pragma, argument, false).unwrap();
                let mut expected = expected.iter();
                let limit = expected.len();
                run_rows(
                    code,
                    &host.catalog.schema,
                    &mut tree,
                    &guard,
                    limit,
                    |row| {
                        assert_eq!(row.len(), 1);
                        assert_eq!(
                            row[0].value_text(Encoding::Utf8).unwrap().unwrap(),
                            *expected.next().expect("unexpected extra diagnostic row"),
                        );
                    },
                );
                assert_eq!(
                    expected.len(),
                    0,
                    "PRAGMA stopped before reporting all expected rows"
                );
            };
        check(false, b"integrity_check", Some(b"'child'"), &[b"ok"]);
        check(
            true,
            b"integrity_check",
            None,
            &[b"row 1 missing from index i", b"row 2 missing from index i"],
        );
        check(
            true,
            b"integrity_check",
            Some(b"1"),
            &[b"row 1 missing from index i"],
        );
        check(true, b"quick_check", None, &[b"ok"]);
    }
}
