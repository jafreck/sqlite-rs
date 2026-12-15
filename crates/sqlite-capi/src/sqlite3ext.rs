//! Loadable extension ABI (`src/sqlite3ext.h`).
//!
//! The C `SQLITE_EXTENSION_INIT*` and function-name macros operate on an
//! extension's own `sqlite3_api` pointer, not a symbol exported by the library.
//! The loader supplies the table and leaves disabled entries null without
//! removing their slots. An older host may supply only a prefix of the table:
//! check its version before accessing newer fields and do not form a reference
//! to the full struct unless the host supplies every slot.

use super::sqlite3::{
    sqlite3, sqlite3_backup, sqlite3_blob, sqlite3_callback, sqlite3_context,
    sqlite3_destructor_type, sqlite3_file, sqlite3_filename, sqlite3_index_info, sqlite3_int64,
    sqlite3_module, sqlite3_mutex, sqlite3_stmt, sqlite3_str, sqlite3_syscall_ptr, sqlite3_uint64,
    sqlite3_value, sqlite3_vfs, DestructorCallback, SqlFinal, SqlFunction, VaList,
};
use crate::connection::{c_vfs, filename, virtual_table};
use crate::{
    backup, blob, connection, exec, extensions, functions, hooks, image, library, mutex,
    sqlite3 as public_abi, statement, string, variadic,
};
use std::ffi::{c_char, c_double, c_int, c_uchar, c_uint, c_void};

#[allow(non_camel_case_types)]
pub type sqlite3_loadext_entry = Option<
    unsafe extern "C" fn(*mut sqlite3, *mut *mut c_char, *const sqlite3_api_routines) -> c_int,
>;

pub type BusyHandler = Option<unsafe extern "C" fn(*mut c_void, c_int) -> c_int>;
pub type CollationNeeded =
    Option<unsafe extern "C" fn(*mut c_void, *mut sqlite3, c_int, *const c_char)>;
pub type CollationNeeded16 =
    Option<unsafe extern "C" fn(*mut c_void, *mut sqlite3, c_int, *const c_void)>;
pub type Compare =
    Option<unsafe extern "C" fn(*mut c_void, c_int, *const c_void, c_int, *const c_void) -> c_int>;
pub type Progress = Option<unsafe extern "C" fn(*mut c_void) -> c_int>;
pub type Profile = Option<unsafe extern "C" fn(*mut c_void, *const c_char, sqlite3_uint64)>;
pub type Authorizer = Option<
    unsafe extern "C" fn(
        *mut c_void,
        c_int,
        *const c_char,
        *const c_char,
        *const c_char,
        *const c_char,
    ) -> c_int,
>;
pub type Trace = Option<unsafe extern "C" fn(*mut c_void, *const c_char)>;
pub type TraceV2 =
    Option<unsafe extern "C" fn(c_uint, *mut c_void, *mut c_void, *mut c_void) -> c_int>;
pub type UpdateHook =
    Option<unsafe extern "C" fn(*mut c_void, c_int, *const c_char, *const c_char, sqlite3_int64)>;
pub type UnlockNotify = Option<unsafe extern "C" fn(*mut *mut c_void, c_int)>;
pub type WalHook =
    Option<unsafe extern "C" fn(*mut c_void, *mut sqlite3, *const c_char, c_int) -> c_int>;
pub type AutovacuumPages =
    Option<unsafe extern "C" fn(*mut c_void, *const c_char, c_uint, c_uint, c_uint) -> c_uint>;

macro_rules! extension_api {
    ($($slot:ident $(=> $symbol:ident)? ($($args:tt)*) $(-> $ret:ty)?;)*) => {
        /// Append-only extension dispatch table. The first field is slot zero;
        /// there is no version header or length field before it.
        #[repr(C)]
        #[derive(Default)]
        pub struct sqlite3_api_routines {
            $(pub $slot: Option<unsafe extern "C" fn($($args)*) $(-> $ret)?>,)*
        }

        impl sqlite3_api_routines {
            const EMPTY: Self = Self { $($slot: None,)* };
        }

        pub(super) mod declarations {
            use super::*;

            unsafe extern "C" {
                $(extension_api!(@declare [$($symbol)?] ($($args)*) $(-> $ret)?);)*
            }
        }
    };
    (@declare [$symbol:ident] ($($args:tt)*) $(-> $ret:ty)?) => {
        pub fn $symbol($($args)*) $(-> $ret)?;
    };
    (@declare [] ($($args:tt)*) $(-> $ret:ty)?) => {};
}

extension_api! {
    aggregate_context => sqlite3_aggregate_context(ctx: *mut sqlite3_context, bytes: c_int) -> *mut c_void;
    aggregate_count => sqlite3_aggregate_count(ctx: *mut sqlite3_context) -> c_int;
    bind_blob => sqlite3_bind_blob(stmt: *mut sqlite3_stmt, index: c_int, data: *const c_void, size: c_int, destroy: sqlite3_destructor_type) -> c_int;
    bind_double => sqlite3_bind_double(stmt: *mut sqlite3_stmt, index: c_int, value: c_double) -> c_int;
    bind_int => sqlite3_bind_int(stmt: *mut sqlite3_stmt, index: c_int, value: c_int) -> c_int;
    bind_int64 => sqlite3_bind_int64(stmt: *mut sqlite3_stmt, index: c_int, value: sqlite3_int64) -> c_int;
    bind_null => sqlite3_bind_null(stmt: *mut sqlite3_stmt, index: c_int) -> c_int;
    bind_parameter_count => sqlite3_bind_parameter_count(stmt: *mut sqlite3_stmt) -> c_int;
    bind_parameter_index => sqlite3_bind_parameter_index(stmt: *mut sqlite3_stmt, name: *const c_char) -> c_int;
    bind_parameter_name => sqlite3_bind_parameter_name(stmt: *mut sqlite3_stmt, index: c_int) -> *const c_char;
    bind_text => sqlite3_bind_text(stmt: *mut sqlite3_stmt, index: c_int, text: *const c_char, size: c_int, destroy: sqlite3_destructor_type) -> c_int;
    bind_text16 => sqlite3_bind_text16(stmt: *mut sqlite3_stmt, index: c_int, text: *const c_void, size: c_int, destroy: sqlite3_destructor_type) -> c_int;
    bind_value => sqlite3_bind_value(stmt: *mut sqlite3_stmt, index: c_int, value: *const sqlite3_value) -> c_int;
    busy_handler => sqlite3_busy_handler(db: *mut sqlite3, callback: BusyHandler, arg: *mut c_void) -> c_int;
    busy_timeout => sqlite3_busy_timeout(db: *mut sqlite3, ms: c_int) -> c_int;
    changes => sqlite3_changes(db: *mut sqlite3) -> c_int;
    close => sqlite3_close(db: *mut sqlite3) -> c_int;
    collation_needed => sqlite3_collation_needed(db: *mut sqlite3, arg: *mut c_void, callback: CollationNeeded) -> c_int;
    collation_needed16 => sqlite3_collation_needed16(db: *mut sqlite3, arg: *mut c_void, callback: CollationNeeded16) -> c_int;
    column_blob => sqlite3_column_blob(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_bytes => sqlite3_column_bytes(stmt: *mut sqlite3_stmt, column: c_int) -> c_int;
    column_bytes16 => sqlite3_column_bytes16(stmt: *mut sqlite3_stmt, column: c_int) -> c_int;
    column_count => sqlite3_column_count(stmt: *mut sqlite3_stmt) -> c_int;
    column_database_name => sqlite3_column_database_name(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_char;
    column_database_name16 => sqlite3_column_database_name16(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_decltype => sqlite3_column_decltype(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_char;
    column_decltype16 => sqlite3_column_decltype16(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_double => sqlite3_column_double(stmt: *mut sqlite3_stmt, column: c_int) -> c_double;
    column_int => sqlite3_column_int(stmt: *mut sqlite3_stmt, column: c_int) -> c_int;
    column_int64 => sqlite3_column_int64(stmt: *mut sqlite3_stmt, column: c_int) -> sqlite3_int64;
    column_name => sqlite3_column_name(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_char;
    column_name16 => sqlite3_column_name16(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_origin_name => sqlite3_column_origin_name(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_char;
    column_origin_name16 => sqlite3_column_origin_name16(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_table_name => sqlite3_column_table_name(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_char;
    column_table_name16 => sqlite3_column_table_name16(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_text => sqlite3_column_text(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_uchar;
    column_text16 => sqlite3_column_text16(stmt: *mut sqlite3_stmt, column: c_int) -> *const c_void;
    column_type => sqlite3_column_type(stmt: *mut sqlite3_stmt, column: c_int) -> c_int;
    column_value => sqlite3_column_value(stmt: *mut sqlite3_stmt, column: c_int) -> *mut sqlite3_value;
    commit_hook => sqlite3_commit_hook(db: *mut sqlite3, callback: Progress, arg: *mut c_void) -> *mut c_void;
    complete => sqlite3_complete(sql: *const c_char) -> c_int;
    complete16 => sqlite3_complete16(sql: *const c_void) -> c_int;
    create_collation => sqlite3_create_collation(db: *mut sqlite3, name: *const c_char, encoding: c_int, arg: *mut c_void, compare: Compare) -> c_int;
    create_collation16 => sqlite3_create_collation16(db: *mut sqlite3, name: *const c_void, encoding: c_int, arg: *mut c_void, compare: Compare) -> c_int;
    create_function => sqlite3_create_function(db: *mut sqlite3, name: *const c_char, argc: c_int, encoding: c_int, arg: *mut c_void, function: SqlFunction, step: SqlFunction, finalizer: SqlFinal) -> c_int;
    create_function16 => sqlite3_create_function16(db: *mut sqlite3, name: *const c_void, argc: c_int, encoding: c_int, arg: *mut c_void, function: SqlFunction, step: SqlFunction, finalizer: SqlFinal) -> c_int;
    create_module => sqlite3_create_module(db: *mut sqlite3, name: *const c_char, module: *const sqlite3_module, arg: *mut c_void) -> c_int;
    data_count => sqlite3_data_count(stmt: *mut sqlite3_stmt) -> c_int;
    db_handle => sqlite3_db_handle(stmt: *mut sqlite3_stmt) -> *mut sqlite3;
    declare_vtab => sqlite3_declare_vtab(db: *mut sqlite3, sql: *const c_char) -> c_int;
    enable_shared_cache => sqlite3_enable_shared_cache(enabled: c_int) -> c_int;
    errcode => sqlite3_errcode(db: *mut sqlite3) -> c_int;
    errmsg => sqlite3_errmsg(db: *mut sqlite3) -> *const c_char;
    errmsg16 => sqlite3_errmsg16(db: *mut sqlite3) -> *const c_void;
    exec => sqlite3_exec(db: *mut sqlite3, sql: *const c_char, callback: sqlite3_callback, arg: *mut c_void, error: *mut *mut c_char) -> c_int;
    expired => sqlite3_expired(stmt: *mut sqlite3_stmt) -> c_int;
    finalize => sqlite3_finalize(stmt: *mut sqlite3_stmt) -> c_int;
    free => sqlite3_free(data: *mut c_void);
    free_table => sqlite3_free_table(table: *mut *mut c_char);
    get_autocommit => sqlite3_get_autocommit(db: *mut sqlite3) -> c_int;
    get_auxdata => sqlite3_get_auxdata(ctx: *mut sqlite3_context, index: c_int) -> *mut c_void;
    get_table => sqlite3_get_table(db: *mut sqlite3, sql: *const c_char, table: *mut *mut *mut c_char, rows: *mut c_int, columns: *mut c_int, error: *mut *mut c_char) -> c_int;
    global_recover => sqlite3_global_recover() -> c_int;
    interruptx => sqlite3_interrupt(db: *mut sqlite3);
    last_insert_rowid => sqlite3_last_insert_rowid(db: *mut sqlite3) -> sqlite3_int64;
    libversion() -> *const c_char;
    libversion_number() -> c_int;
    malloc => sqlite3_malloc(size: c_int) -> *mut c_void;
    mprintf => sqlite3_mprintf(format: *const c_char, ...) -> *mut c_char;
    open => sqlite3_open(filename: *const c_char, db: *mut *mut sqlite3) -> c_int;
    open16 => sqlite3_open16(filename: *const c_void, db: *mut *mut sqlite3) -> c_int;
    prepare => sqlite3_prepare(db: *mut sqlite3, sql: *const c_char, size: c_int, stmt: *mut *mut sqlite3_stmt, tail: *mut *const c_char) -> c_int;
    prepare16 => sqlite3_prepare16(db: *mut sqlite3, sql: *const c_void, size: c_int, stmt: *mut *mut sqlite3_stmt, tail: *mut *const c_void) -> c_int;
    profile => sqlite3_profile(db: *mut sqlite3, callback: Profile, arg: *mut c_void) -> *mut c_void;
    progress_handler => sqlite3_progress_handler(db: *mut sqlite3, instructions: c_int, callback: Progress, arg: *mut c_void);
    realloc => sqlite3_realloc(data: *mut c_void, size: c_int) -> *mut c_void;
    reset => sqlite3_reset(stmt: *mut sqlite3_stmt) -> c_int;
    result_blob => sqlite3_result_blob(ctx: *mut sqlite3_context, data: *const c_void, size: c_int, destroy: sqlite3_destructor_type);
    result_double => sqlite3_result_double(ctx: *mut sqlite3_context, value: c_double);
    result_error => sqlite3_result_error(ctx: *mut sqlite3_context, msg: *const c_char, size: c_int);
    result_error16 => sqlite3_result_error16(ctx: *mut sqlite3_context, msg: *const c_void, size: c_int);
    result_int => sqlite3_result_int(ctx: *mut sqlite3_context, value: c_int);
    result_int64 => sqlite3_result_int64(ctx: *mut sqlite3_context, value: sqlite3_int64);
    result_null => sqlite3_result_null(ctx: *mut sqlite3_context);
    result_text => sqlite3_result_text(ctx: *mut sqlite3_context, text: *const c_char, size: c_int, destroy: sqlite3_destructor_type);
    result_text16 => sqlite3_result_text16(ctx: *mut sqlite3_context, text: *const c_void, size: c_int, destroy: sqlite3_destructor_type);
    result_text16be => sqlite3_result_text16be(ctx: *mut sqlite3_context, text: *const c_void, size: c_int, destroy: sqlite3_destructor_type);
    result_text16le => sqlite3_result_text16le(ctx: *mut sqlite3_context, text: *const c_void, size: c_int, destroy: sqlite3_destructor_type);
    result_value => sqlite3_result_value(ctx: *mut sqlite3_context, value: *mut sqlite3_value);
    rollback_hook => sqlite3_rollback_hook(db: *mut sqlite3, callback: Option<DestructorCallback>, arg: *mut c_void) -> *mut c_void;
    set_authorizer => sqlite3_set_authorizer(db: *mut sqlite3, callback: Authorizer, arg: *mut c_void) -> c_int;
    set_auxdata => sqlite3_set_auxdata(ctx: *mut sqlite3_context, index: c_int, arg: *mut c_void, destroy: Option<DestructorCallback>);
    xsnprintf => sqlite3_snprintf(size: c_int, out: *mut c_char, format: *const c_char, ...) -> *mut c_char;
    step => sqlite3_step(stmt: *mut sqlite3_stmt) -> c_int;
    table_column_metadata => sqlite3_table_column_metadata(db: *mut sqlite3, schema: *const c_char, table: *const c_char, column: *const c_char, type_name: *mut *const c_char, collation: *mut *const c_char, not_null: *mut c_int, primary_key: *mut c_int, autoincrement: *mut c_int) -> c_int;
    thread_cleanup => sqlite3_thread_cleanup();
    total_changes => sqlite3_total_changes(db: *mut sqlite3) -> c_int;
    trace => sqlite3_trace(db: *mut sqlite3, callback: Trace, arg: *mut c_void) -> *mut c_void;
    transfer_bindings => sqlite3_transfer_bindings(from: *mut sqlite3_stmt, to: *mut sqlite3_stmt) -> c_int;
    update_hook => sqlite3_update_hook(db: *mut sqlite3, callback: UpdateHook, arg: *mut c_void) -> *mut c_void;
    user_data => sqlite3_user_data(ctx: *mut sqlite3_context) -> *mut c_void;
    value_blob => sqlite3_value_blob(value: *mut sqlite3_value) -> *const c_void;
    value_bytes => sqlite3_value_bytes(value: *mut sqlite3_value) -> c_int;
    value_bytes16 => sqlite3_value_bytes16(value: *mut sqlite3_value) -> c_int;
    value_double => sqlite3_value_double(value: *mut sqlite3_value) -> c_double;
    value_int => sqlite3_value_int(value: *mut sqlite3_value) -> c_int;
    value_int64 => sqlite3_value_int64(value: *mut sqlite3_value) -> sqlite3_int64;
    value_numeric_type => sqlite3_value_numeric_type(value: *mut sqlite3_value) -> c_int;
    value_text => sqlite3_value_text(value: *mut sqlite3_value) -> *const c_uchar;
    value_text16 => sqlite3_value_text16(value: *mut sqlite3_value) -> *const c_void;
    value_text16be => sqlite3_value_text16be(value: *mut sqlite3_value) -> *const c_void;
    value_text16le => sqlite3_value_text16le(value: *mut sqlite3_value) -> *const c_void;
    value_type => sqlite3_value_type(value: *mut sqlite3_value) -> c_int;
    vmprintf => sqlite3_vmprintf(format: *const c_char, args: VaList) -> *mut c_char;
    overload_function => sqlite3_overload_function(db: *mut sqlite3, name: *const c_char, argc: c_int) -> c_int;
    prepare_v2 => sqlite3_prepare_v2(db: *mut sqlite3, sql: *const c_char, size: c_int, stmt: *mut *mut sqlite3_stmt, tail: *mut *const c_char) -> c_int;
    prepare16_v2 => sqlite3_prepare16_v2(db: *mut sqlite3, sql: *const c_void, size: c_int, stmt: *mut *mut sqlite3_stmt, tail: *mut *const c_void) -> c_int;
    clear_bindings => sqlite3_clear_bindings(stmt: *mut sqlite3_stmt) -> c_int;
    create_module_v2 => sqlite3_create_module_v2(db: *mut sqlite3, name: *const c_char, module: *const sqlite3_module, arg: *mut c_void, destroy: Option<DestructorCallback>) -> c_int;
    bind_zeroblob => sqlite3_bind_zeroblob(stmt: *mut sqlite3_stmt, index: c_int, size: c_int) -> c_int;
    blob_bytes => sqlite3_blob_bytes(blob: *mut sqlite3_blob) -> c_int;
    blob_close => sqlite3_blob_close(blob: *mut sqlite3_blob) -> c_int;
    blob_open => sqlite3_blob_open(db: *mut sqlite3, schema: *const c_char, table: *const c_char, column: *const c_char, rowid: sqlite3_int64, flags: c_int, blob: *mut *mut sqlite3_blob) -> c_int;
    blob_read => sqlite3_blob_read(blob: *mut sqlite3_blob, out: *mut c_void, size: c_int, offset: c_int) -> c_int;
    blob_write => sqlite3_blob_write(blob: *mut sqlite3_blob, data: *const c_void, size: c_int, offset: c_int) -> c_int;
    create_collation_v2 => sqlite3_create_collation_v2(db: *mut sqlite3, name: *const c_char, encoding: c_int, arg: *mut c_void, compare: Compare, destroy: Option<DestructorCallback>) -> c_int;
    file_control => sqlite3_file_control(db: *mut sqlite3, schema: *const c_char, op: c_int, arg: *mut c_void) -> c_int;
    memory_highwater => sqlite3_memory_highwater(reset: c_int) -> sqlite3_int64;
    memory_used => sqlite3_memory_used() -> sqlite3_int64;
    mutex_alloc => sqlite3_mutex_alloc(kind: c_int) -> *mut sqlite3_mutex;
    mutex_enter => sqlite3_mutex_enter(mutex: *mut sqlite3_mutex);
    mutex_free => sqlite3_mutex_free(mutex: *mut sqlite3_mutex);
    mutex_leave => sqlite3_mutex_leave(mutex: *mut sqlite3_mutex);
    mutex_try => sqlite3_mutex_try(mutex: *mut sqlite3_mutex) -> c_int;
    open_v2 => sqlite3_open_v2(filename: *const c_char, db: *mut *mut sqlite3, flags: c_int, vfs: *const c_char) -> c_int;
    release_memory => sqlite3_release_memory(bytes: c_int) -> c_int;
    result_error_nomem => sqlite3_result_error_nomem(ctx: *mut sqlite3_context);
    result_error_toobig => sqlite3_result_error_toobig(ctx: *mut sqlite3_context);
    sleep => sqlite3_sleep(ms: c_int) -> c_int;
    soft_heap_limit => sqlite3_soft_heap_limit(bytes: c_int);
    vfs_find => sqlite3_vfs_find(name: *const c_char) -> *mut sqlite3_vfs;
    vfs_register => sqlite3_vfs_register(vfs: *mut sqlite3_vfs, make_default: c_int) -> c_int;
    vfs_unregister => sqlite3_vfs_unregister(vfs: *mut sqlite3_vfs) -> c_int;
    xthreadsafe => sqlite3_threadsafe() -> c_int;
    result_zeroblob => sqlite3_result_zeroblob(ctx: *mut sqlite3_context, size: c_int);
    result_error_code => sqlite3_result_error_code(ctx: *mut sqlite3_context, code: c_int);
    test_control => sqlite3_test_control(op: c_int, ...) -> c_int;
    randomness => sqlite3_randomness(size: c_int, out: *mut c_void);
    context_db_handle => sqlite3_context_db_handle(ctx: *mut sqlite3_context) -> *mut sqlite3;
    extended_result_codes => sqlite3_extended_result_codes(db: *mut sqlite3, enabled: c_int) -> c_int;
    limit => sqlite3_limit(db: *mut sqlite3, limit: c_int, value: c_int) -> c_int;
    next_stmt => sqlite3_next_stmt(db: *mut sqlite3, stmt: *mut sqlite3_stmt) -> *mut sqlite3_stmt;
    sql => sqlite3_sql(stmt: *mut sqlite3_stmt) -> *const c_char;
    status => sqlite3_status(op: c_int, current: *mut c_int, highwater: *mut c_int, reset: c_int) -> c_int;
    backup_finish => sqlite3_backup_finish(backup: *mut sqlite3_backup) -> c_int;
    backup_init => sqlite3_backup_init(dest: *mut sqlite3, dest_name: *const c_char, src: *mut sqlite3, src_name: *const c_char) -> *mut sqlite3_backup;
    backup_pagecount => sqlite3_backup_pagecount(backup: *mut sqlite3_backup) -> c_int;
    backup_remaining => sqlite3_backup_remaining(backup: *mut sqlite3_backup) -> c_int;
    backup_step => sqlite3_backup_step(backup: *mut sqlite3_backup, pages: c_int) -> c_int;
    compileoption_get => sqlite3_compileoption_get(index: c_int) -> *const c_char;
    compileoption_used => sqlite3_compileoption_used(name: *const c_char) -> c_int;
    create_function_v2 => sqlite3_create_function_v2(db: *mut sqlite3, name: *const c_char, argc: c_int, encoding: c_int, arg: *mut c_void, function: SqlFunction, step: SqlFunction, finalizer: SqlFinal, destroy: Option<DestructorCallback>) -> c_int;
    db_config => sqlite3_db_config(db: *mut sqlite3, op: c_int, ...) -> c_int;
    db_mutex => sqlite3_db_mutex(db: *mut sqlite3) -> *mut sqlite3_mutex;
    db_status => sqlite3_db_status(db: *mut sqlite3, op: c_int, current: *mut c_int, highwater: *mut c_int, reset: c_int) -> c_int;
    extended_errcode => sqlite3_extended_errcode(db: *mut sqlite3) -> c_int;
    log => sqlite3_log(code: c_int, format: *const c_char, ...);
    soft_heap_limit64 => sqlite3_soft_heap_limit64(bytes: sqlite3_int64) -> sqlite3_int64;
    sourceid() -> *const c_char;
    stmt_status => sqlite3_stmt_status(stmt: *mut sqlite3_stmt, op: c_int, reset: c_int) -> c_int;
    strnicmp => sqlite3_strnicmp(left: *const c_char, right: *const c_char, size: c_int) -> c_int;
    unlock_notify => sqlite3_unlock_notify(db: *mut sqlite3, callback: UnlockNotify, arg: *mut c_void) -> c_int;
    wal_autocheckpoint => sqlite3_wal_autocheckpoint(db: *mut sqlite3, pages: c_int) -> c_int;
    wal_checkpoint => sqlite3_wal_checkpoint(db: *mut sqlite3, schema: *const c_char) -> c_int;
    wal_hook => sqlite3_wal_hook(db: *mut sqlite3, callback: WalHook, arg: *mut c_void) -> *mut c_void;
    blob_reopen => sqlite3_blob_reopen(blob: *mut sqlite3_blob, rowid: sqlite3_int64) -> c_int;
    vtab_config => sqlite3_vtab_config(db: *mut sqlite3, op: c_int, ...) -> c_int;
    vtab_on_conflict => sqlite3_vtab_on_conflict(db: *mut sqlite3) -> c_int;

    // SQLite 3.7.16+
    close_v2 => sqlite3_close_v2(db: *mut sqlite3) -> c_int;
    db_filename => sqlite3_db_filename(db: *mut sqlite3, schema: *const c_char) -> sqlite3_filename;
    db_readonly => sqlite3_db_readonly(db: *mut sqlite3, schema: *const c_char) -> c_int;
    db_release_memory => sqlite3_db_release_memory(db: *mut sqlite3) -> c_int;
    errstr => sqlite3_errstr(code: c_int) -> *const c_char;
    stmt_busy => sqlite3_stmt_busy(stmt: *mut sqlite3_stmt) -> c_int;
    stmt_readonly => sqlite3_stmt_readonly(stmt: *mut sqlite3_stmt) -> c_int;
    stricmp => sqlite3_stricmp(left: *const c_char, right: *const c_char) -> c_int;
    uri_boolean => sqlite3_uri_boolean(filename: sqlite3_filename, param: *const c_char, default: c_int) -> c_int;
    uri_int64 => sqlite3_uri_int64(filename: sqlite3_filename, param: *const c_char, default: sqlite3_int64) -> sqlite3_int64;
    uri_parameter => sqlite3_uri_parameter(filename: sqlite3_filename, param: *const c_char) -> *const c_char;
    xvsnprintf => sqlite3_vsnprintf(size: c_int, out: *mut c_char, format: *const c_char, args: VaList) -> *mut c_char;
    wal_checkpoint_v2 => sqlite3_wal_checkpoint_v2(db: *mut sqlite3, schema: *const c_char, mode: c_int, log: *mut c_int, checkpointed: *mut c_int) -> c_int;

    // SQLite 3.8.7+
    auto_extension => sqlite3_auto_extension(entry: sqlite3_syscall_ptr) -> c_int;
    bind_blob64 => sqlite3_bind_blob64(stmt: *mut sqlite3_stmt, index: c_int, data: *const c_void, size: sqlite3_uint64, destroy: sqlite3_destructor_type) -> c_int;
    bind_text64 => sqlite3_bind_text64(stmt: *mut sqlite3_stmt, index: c_int, text: *const c_char, size: sqlite3_uint64, destroy: sqlite3_destructor_type, encoding: c_uchar) -> c_int;
    cancel_auto_extension => sqlite3_cancel_auto_extension(entry: sqlite3_syscall_ptr) -> c_int;
    load_extension => sqlite3_load_extension(db: *mut sqlite3, file: *const c_char, entry: *const c_char, error: *mut *mut c_char) -> c_int;
    malloc64 => sqlite3_malloc64(size: sqlite3_uint64) -> *mut c_void;
    msize => sqlite3_msize(data: *mut c_void) -> sqlite3_uint64;
    realloc64 => sqlite3_realloc64(data: *mut c_void, size: sqlite3_uint64) -> *mut c_void;
    reset_auto_extension => sqlite3_reset_auto_extension();
    result_blob64 => sqlite3_result_blob64(ctx: *mut sqlite3_context, data: *const c_void, size: sqlite3_uint64, destroy: sqlite3_destructor_type);
    result_text64 => sqlite3_result_text64(ctx: *mut sqlite3_context, text: *const c_char, size: sqlite3_uint64, destroy: sqlite3_destructor_type, encoding: c_uchar);
    strglob => sqlite3_strglob(pattern: *const c_char, text: *const c_char) -> c_int;

    // SQLite 3.8.11+
    value_dup => sqlite3_value_dup(value: *const sqlite3_value) -> *mut sqlite3_value;
    value_free => sqlite3_value_free(value: *mut sqlite3_value);
    result_zeroblob64 => sqlite3_result_zeroblob64(ctx: *mut sqlite3_context, size: sqlite3_uint64) -> c_int;
    bind_zeroblob64 => sqlite3_bind_zeroblob64(stmt: *mut sqlite3_stmt, index: c_int, size: sqlite3_uint64) -> c_int;
    value_subtype => sqlite3_value_subtype(value: *mut sqlite3_value) -> c_uint;
    result_subtype => sqlite3_result_subtype(ctx: *mut sqlite3_context, subtype: c_uint);
    status64 => sqlite3_status64(op: c_int, current: *mut sqlite3_int64, highwater: *mut sqlite3_int64, reset: c_int) -> c_int;
    strlike => sqlite3_strlike(pattern: *const c_char, text: *const c_char, escape: c_uint) -> c_int;
    db_cacheflush => sqlite3_db_cacheflush(db: *mut sqlite3) -> c_int;
    system_errno => sqlite3_system_errno(db: *mut sqlite3) -> c_int;
    trace_v2 => sqlite3_trace_v2(db: *mut sqlite3, mask: c_uint, callback: TraceV2, arg: *mut c_void) -> c_int;
    expanded_sql => sqlite3_expanded_sql(stmt: *mut sqlite3_stmt) -> *mut c_char;
    set_last_insert_rowid => sqlite3_set_last_insert_rowid(db: *mut sqlite3, rowid: sqlite3_int64);

    // SQLite 3.20.0+
    prepare_v3 => sqlite3_prepare_v3(db: *mut sqlite3, sql: *const c_char, size: c_int, flags: c_uint, stmt: *mut *mut sqlite3_stmt, tail: *mut *const c_char) -> c_int;
    prepare16_v3 => sqlite3_prepare16_v3(db: *mut sqlite3, sql: *const c_void, size: c_int, flags: c_uint, stmt: *mut *mut sqlite3_stmt, tail: *mut *const c_void) -> c_int;
    bind_pointer => sqlite3_bind_pointer(stmt: *mut sqlite3_stmt, index: c_int, ptr: *mut c_void, kind: *const c_char, destroy: Option<DestructorCallback>) -> c_int;
    result_pointer => sqlite3_result_pointer(ctx: *mut sqlite3_context, ptr: *mut c_void, kind: *const c_char, destroy: Option<DestructorCallback>);
    value_pointer => sqlite3_value_pointer(value: *mut sqlite3_value, kind: *const c_char) -> *mut c_void;
    vtab_nochange => sqlite3_vtab_nochange(ctx: *mut sqlite3_context) -> c_int;
    value_nochange => sqlite3_value_nochange(value: *mut sqlite3_value) -> c_int;
    vtab_collation => sqlite3_vtab_collation(info: *mut sqlite3_index_info, constraint: c_int) -> *const c_char;

    // SQLite 3.24.0+
    keyword_count => sqlite3_keyword_count() -> c_int;
    keyword_name => sqlite3_keyword_name(index: c_int, name: *mut *const c_char, length: *mut c_int) -> c_int;
    keyword_check => sqlite3_keyword_check(word: *const c_char, length: c_int) -> c_int;
    str_new => sqlite3_str_new(db: *mut sqlite3) -> *mut sqlite3_str;
    str_finish => sqlite3_str_finish(str: *mut sqlite3_str) -> *mut c_char;
    str_appendf => sqlite3_str_appendf(str: *mut sqlite3_str, format: *const c_char, ...);
    str_vappendf => sqlite3_str_vappendf(str: *mut sqlite3_str, format: *const c_char, args: VaList);
    str_append => sqlite3_str_append(str: *mut sqlite3_str, text: *const c_char, size: c_int);
    str_appendall => sqlite3_str_appendall(str: *mut sqlite3_str, text: *const c_char);
    str_appendchar => sqlite3_str_appendchar(str: *mut sqlite3_str, count: c_int, ch: c_char);
    str_reset => sqlite3_str_reset(str: *mut sqlite3_str);
    str_errcode => sqlite3_str_errcode(str: *mut sqlite3_str) -> c_int;
    str_length => sqlite3_str_length(str: *mut sqlite3_str) -> c_int;
    str_value => sqlite3_str_value(str: *mut sqlite3_str) -> *mut c_char;
    create_window_function => sqlite3_create_window_function(db: *mut sqlite3, name: *const c_char, argc: c_int, encoding: c_int, arg: *mut c_void, step: SqlFunction, finalizer: SqlFinal, value: SqlFinal, inverse: SqlFunction, destroy: Option<DestructorCallback>) -> c_int;
    // SQLITE_ENABLE_NORMALIZE is off in this profile, but its slot still exists.
    normalized_sql(stmt: *mut sqlite3_stmt) -> *const c_char;
    stmt_isexplain => sqlite3_stmt_isexplain(stmt: *mut sqlite3_stmt) -> c_int;
    value_frombind => sqlite3_value_frombind(value: *mut sqlite3_value) -> c_int;
    drop_modules => sqlite3_drop_modules(db: *mut sqlite3, keep: *mut *const c_char) -> c_int;
    hard_heap_limit64 => sqlite3_hard_heap_limit64(bytes: sqlite3_int64) -> sqlite3_int64;
    uri_key => sqlite3_uri_key(filename: sqlite3_filename, index: c_int) -> *const c_char;
    filename_database => sqlite3_filename_database(filename: sqlite3_filename) -> *const c_char;
    filename_journal => sqlite3_filename_journal(filename: sqlite3_filename) -> *const c_char;
    filename_wal => sqlite3_filename_wal(filename: sqlite3_filename) -> *const c_char;
    create_filename => sqlite3_create_filename(db: *const c_char, journal: *const c_char, wal: *const c_char, count: c_int, params: *mut *const c_char) -> sqlite3_filename;
    free_filename => sqlite3_free_filename(filename: sqlite3_filename);
    database_file_object => sqlite3_database_file_object(filename: *const c_char) -> *mut sqlite3_file;
    txn_state => sqlite3_txn_state(db: *mut sqlite3, schema: *const c_char) -> c_int;
    changes64 => sqlite3_changes64(db: *mut sqlite3) -> sqlite3_int64;
    total_changes64 => sqlite3_total_changes64(db: *mut sqlite3) -> sqlite3_int64;
    autovacuum_pages => sqlite3_autovacuum_pages(db: *mut sqlite3, callback: AutovacuumPages, arg: *mut c_void, destroy: Option<DestructorCallback>) -> c_int;
    error_offset => sqlite3_error_offset(db: *mut sqlite3) -> c_int;
    vtab_rhs_value => sqlite3_vtab_rhs_value(info: *mut sqlite3_index_info, constraint: c_int, value: *mut *mut sqlite3_value) -> c_int;
    vtab_distinct => sqlite3_vtab_distinct(info: *mut sqlite3_index_info) -> c_int;
    vtab_in => sqlite3_vtab_in(info: *mut sqlite3_index_info, constraint: c_int, handle: c_int) -> c_int;
    vtab_in_first => sqlite3_vtab_in_first(value: *mut sqlite3_value, out: *mut *mut sqlite3_value) -> c_int;
    vtab_in_next => sqlite3_vtab_in_next(value: *mut sqlite3_value, out: *mut *mut sqlite3_value) -> c_int;
    deserialize => sqlite3_deserialize(db: *mut sqlite3, schema: *const c_char, data: *mut c_uchar, size: sqlite3_int64, capacity: sqlite3_int64, flags: c_uint) -> c_int;
    serialize => sqlite3_serialize(db: *mut sqlite3, schema: *const c_char, size: *mut sqlite3_int64, flags: c_uint) -> *mut c_uchar;
    db_name => sqlite3_db_name(db: *mut sqlite3, index: c_int) -> *const c_char;
    value_encoding => sqlite3_value_encoding(value: *mut sqlite3_value) -> c_int;
    is_interrupted => sqlite3_is_interrupted(db: *mut sqlite3) -> c_int;
    stmt_explain => sqlite3_stmt_explain(stmt: *mut sqlite3_stmt, mode: c_int) -> c_int;
    get_clientdata => sqlite3_get_clientdata(db: *mut sqlite3, name: *const c_char) -> *mut c_void;
    set_clientdata => sqlite3_set_clientdata(db: *mut sqlite3, name: *const c_char, arg: *mut c_void, destroy: Option<DestructorCallback>) -> c_int;
    setlk_timeout => sqlite3_setlk_timeout(db: *mut sqlite3, ms: c_int, flags: c_int) -> c_int;
    set_errmsg => sqlite3_set_errmsg(db: *mut sqlite3, code: c_int, msg: *const c_char) -> c_int;
    db_status64 => sqlite3_db_status64(db: *mut sqlite3, op: c_int, current: *mut sqlite3_int64, highwater: *mut sqlite3_int64, reset: c_int) -> c_int;
    str_truncate => sqlite3_str_truncate(str: *mut sqlite3_str, size: c_int);
    str_free => sqlite3_str_free(str: *mut sqlite3_str);
    carray_bind => sqlite3_carray_bind(stmt: *mut sqlite3_stmt, index: c_int, data: *mut c_void, count: c_int, flags: c_int, destroy: sqlite3_destructor_type) -> c_int;
    carray_bind_v2 => sqlite3_carray_bind_v2(stmt: *mut sqlite3_stmt, index: c_int, data: *mut c_void, count: c_int, flags: c_int, destroy: sqlite3_destructor_type, arg: *mut c_void) -> c_int;
    incomplete => sqlite3_incomplete(sql: *const c_char) -> sqlite3_int64;
    result_str => sqlite3_result_str(ctx: *mut sqlite3_context, str: *mut sqlite3_str, code: c_int);
}

// Reference only implemented functions. In particular do not reference an
// unresolved foreign declaration just because its field exists in the ABI.
macro_rules! implemented_slots {
    ($($module:ident { $($slot:ident => $symbol:ident),* $(,)? })*) => {
        pub(super) static SQLITE3_APIS: sqlite3_api_routines = sqlite3_api_routines {
            $($($slot: Some($module::$symbol),)*)*
            ..sqlite3_api_routines::EMPTY
        };
    };
}

implemented_slots! {
    public_abi {
        libversion => sqlite3_libversion,
        libversion_number => sqlite3_libversion_number,
        sourceid => sqlite3_sourceid,
    }
    backup {
        backup_finish => sqlite3_backup_finish,
        backup_init => sqlite3_backup_init,
        backup_pagecount => sqlite3_backup_pagecount,
        backup_remaining => sqlite3_backup_remaining,
        backup_step => sqlite3_backup_step,
    }
    blob {
        blob_bytes => sqlite3_blob_bytes,
        blob_close => sqlite3_blob_close,
        blob_open => sqlite3_blob_open,
        blob_read => sqlite3_blob_read,
        blob_reopen => sqlite3_blob_reopen,
        blob_write => sqlite3_blob_write,
    }
    connection {
        busy_timeout => sqlite3_busy_timeout,
        setlk_timeout => sqlite3_setlk_timeout,
        changes => sqlite3_changes,
        changes64 => sqlite3_changes64,
        close => sqlite3_close,
        close_v2 => sqlite3_close_v2,
        db_cacheflush => sqlite3_db_cacheflush,
        db_mutex => sqlite3_db_mutex,
        db_name => sqlite3_db_name,
        db_readonly => sqlite3_db_readonly,
        db_release_memory => sqlite3_db_release_memory,
        db_status => sqlite3_db_status,
        db_status64 => sqlite3_db_status64,
        errcode => sqlite3_errcode,
        errmsg => sqlite3_errmsg,
        errmsg16 => sqlite3_errmsg16,
        error_offset => sqlite3_error_offset,
        extended_errcode => sqlite3_extended_errcode,
        extended_result_codes => sqlite3_extended_result_codes,
        file_control => sqlite3_file_control,
        get_autocommit => sqlite3_get_autocommit,
        get_clientdata => sqlite3_get_clientdata,
        interruptx => sqlite3_interrupt,
        is_interrupted => sqlite3_is_interrupted,
        last_insert_rowid => sqlite3_last_insert_rowid,
        limit => sqlite3_limit,
        open => sqlite3_open,
        open16 => sqlite3_open16,
        open_v2 => sqlite3_open_v2,
        overload_function => sqlite3_overload_function,
        set_clientdata => sqlite3_set_clientdata,
        set_errmsg => sqlite3_set_errmsg,
        set_last_insert_rowid => sqlite3_set_last_insert_rowid,
        system_errno => sqlite3_system_errno,
        table_column_metadata => sqlite3_table_column_metadata,
        total_changes => sqlite3_total_changes,
        total_changes64 => sqlite3_total_changes64,
        txn_state => sqlite3_txn_state,
    }
    exec {
        exec => sqlite3_exec,
        free_table => sqlite3_free_table,
        get_table => sqlite3_get_table,
    }
    filename {
        create_filename => sqlite3_create_filename,
        database_file_object => sqlite3_database_file_object,
        db_filename => sqlite3_db_filename,
        filename_database => sqlite3_filename_database,
        filename_journal => sqlite3_filename_journal,
        filename_wal => sqlite3_filename_wal,
        free_filename => sqlite3_free_filename,
        uri_boolean => sqlite3_uri_boolean,
        uri_int64 => sqlite3_uri_int64,
        uri_key => sqlite3_uri_key,
        uri_parameter => sqlite3_uri_parameter,
    }
    c_vfs {
        vfs_find => sqlite3_vfs_find,
        vfs_register => sqlite3_vfs_register,
        vfs_unregister => sqlite3_vfs_unregister,
    }
    extensions {
        auto_extension => sqlite3_auto_extension,
        cancel_auto_extension => sqlite3_cancel_auto_extension,
        load_extension => sqlite3_load_extension,
        reset_auto_extension => sqlite3_reset_auto_extension,
    }
    functions {
        aggregate_count => sqlite3_aggregate_count,
        aggregate_context => sqlite3_aggregate_context,
        context_db_handle => sqlite3_context_db_handle,
        create_function => sqlite3_create_function,
        create_function16 => sqlite3_create_function16,
        create_function_v2 => sqlite3_create_function_v2,
        create_window_function => sqlite3_create_window_function,
        get_auxdata => sqlite3_get_auxdata,
        result_blob => sqlite3_result_blob,
        result_blob64 => sqlite3_result_blob64,
        result_double => sqlite3_result_double,
        result_error => sqlite3_result_error,
        result_error16 => sqlite3_result_error16,
        result_error_code => sqlite3_result_error_code,
        result_error_nomem => sqlite3_result_error_nomem,
        result_error_toobig => sqlite3_result_error_toobig,
        result_int => sqlite3_result_int,
        result_int64 => sqlite3_result_int64,
        result_null => sqlite3_result_null,
        result_pointer => sqlite3_result_pointer,
        result_subtype => sqlite3_result_subtype,
        result_text => sqlite3_result_text,
        result_text16 => sqlite3_result_text16,
        result_text16be => sqlite3_result_text16be,
        result_text16le => sqlite3_result_text16le,
        result_text64 => sqlite3_result_text64,
        result_value => sqlite3_result_value,
        result_zeroblob => sqlite3_result_zeroblob,
        result_zeroblob64 => sqlite3_result_zeroblob64,
        set_auxdata => sqlite3_set_auxdata,
        user_data => sqlite3_user_data,
        value_blob => sqlite3_value_blob,
        value_bytes => sqlite3_value_bytes,
        value_bytes16 => sqlite3_value_bytes16,
        value_double => sqlite3_value_double,
        value_dup => sqlite3_value_dup,
        value_encoding => sqlite3_value_encoding,
        value_free => sqlite3_value_free,
        value_frombind => sqlite3_value_frombind,
        value_int => sqlite3_value_int,
        value_int64 => sqlite3_value_int64,
        value_nochange => sqlite3_value_nochange,
        value_numeric_type => sqlite3_value_numeric_type,
        value_pointer => sqlite3_value_pointer,
        value_subtype => sqlite3_value_subtype,
        value_text => sqlite3_value_text,
        value_text16 => sqlite3_value_text16,
        value_text16be => sqlite3_value_text16be,
        value_text16le => sqlite3_value_text16le,
        value_type => sqlite3_value_type,
        vtab_nochange => sqlite3_vtab_nochange,
    }
    virtual_table {
        create_module => sqlite3_create_module,
        create_module_v2 => sqlite3_create_module_v2,
        declare_vtab => sqlite3_declare_vtab,
        drop_modules => sqlite3_drop_modules,
        vtab_collation => sqlite3_vtab_collation,
        vtab_distinct => sqlite3_vtab_distinct,
        vtab_in => sqlite3_vtab_in,
        vtab_in_first => sqlite3_vtab_in_first,
        vtab_in_next => sqlite3_vtab_in_next,
        vtab_on_conflict => sqlite3_vtab_on_conflict,
        vtab_rhs_value => sqlite3_vtab_rhs_value,
    }
    hooks {
        autovacuum_pages => sqlite3_autovacuum_pages,
        busy_handler => sqlite3_busy_handler,
        collation_needed => sqlite3_collation_needed,
        collation_needed16 => sqlite3_collation_needed16,
        commit_hook => sqlite3_commit_hook,
        create_collation => sqlite3_create_collation,
        create_collation16 => sqlite3_create_collation16,
        create_collation_v2 => sqlite3_create_collation_v2,
        profile => sqlite3_profile,
        progress_handler => sqlite3_progress_handler,
        rollback_hook => sqlite3_rollback_hook,
        set_authorizer => sqlite3_set_authorizer,
        trace => sqlite3_trace,
        trace_v2 => sqlite3_trace_v2,
        update_hook => sqlite3_update_hook,
        wal_autocheckpoint => sqlite3_wal_autocheckpoint,
        wal_checkpoint => sqlite3_wal_checkpoint,
        wal_checkpoint_v2 => sqlite3_wal_checkpoint_v2,
        wal_hook => sqlite3_wal_hook,
    }
    image {
        deserialize => sqlite3_deserialize,
        serialize => sqlite3_serialize,
    }
    library {
        complete => sqlite3_complete,
        complete16 => sqlite3_complete16,
        compileoption_get => sqlite3_compileoption_get,
        compileoption_used => sqlite3_compileoption_used,
        enable_shared_cache => sqlite3_enable_shared_cache,
        errstr => sqlite3_errstr,
        free => sqlite3_free,
        hard_heap_limit64 => sqlite3_hard_heap_limit64,
        incomplete => sqlite3_incomplete,
        keyword_check => sqlite3_keyword_check,
        keyword_count => sqlite3_keyword_count,
        keyword_name => sqlite3_keyword_name,
        malloc => sqlite3_malloc,
        malloc64 => sqlite3_malloc64,
        memory_highwater => sqlite3_memory_highwater,
        memory_used => sqlite3_memory_used,
        msize => sqlite3_msize,
        randomness => sqlite3_randomness,
        realloc => sqlite3_realloc,
        realloc64 => sqlite3_realloc64,
        release_memory => sqlite3_release_memory,
        sleep => sqlite3_sleep,
        soft_heap_limit => sqlite3_soft_heap_limit,
        soft_heap_limit64 => sqlite3_soft_heap_limit64,
        status => sqlite3_status,
        status64 => sqlite3_status64,
        strglob => sqlite3_strglob,
        stricmp => sqlite3_stricmp,
        strnicmp => sqlite3_strnicmp,
        strlike => sqlite3_strlike,
        thread_cleanup => sqlite3_thread_cleanup,
        xthreadsafe => sqlite3_threadsafe,
    }
    mutex {
        mutex_alloc => sqlite3_mutex_alloc,
        mutex_enter => sqlite3_mutex_enter,
        mutex_free => sqlite3_mutex_free,
        mutex_leave => sqlite3_mutex_leave,
        mutex_try => sqlite3_mutex_try,
    }
    statement {
        expired => sqlite3_expired,
        bind_blob => sqlite3_bind_blob,
        bind_blob64 => sqlite3_bind_blob64,
        bind_double => sqlite3_bind_double,
        bind_int => sqlite3_bind_int,
        bind_int64 => sqlite3_bind_int64,
        bind_null => sqlite3_bind_null,
        bind_parameter_count => sqlite3_bind_parameter_count,
        bind_parameter_index => sqlite3_bind_parameter_index,
        bind_parameter_name => sqlite3_bind_parameter_name,
        bind_pointer => sqlite3_bind_pointer,
        bind_text => sqlite3_bind_text,
        bind_text16 => sqlite3_bind_text16,
        bind_text64 => sqlite3_bind_text64,
        bind_value => sqlite3_bind_value,
        bind_zeroblob => sqlite3_bind_zeroblob,
        bind_zeroblob64 => sqlite3_bind_zeroblob64,
        clear_bindings => sqlite3_clear_bindings,
        column_blob => sqlite3_column_blob,
        column_bytes => sqlite3_column_bytes,
        column_bytes16 => sqlite3_column_bytes16,
        column_count => sqlite3_column_count,
        column_decltype => sqlite3_column_decltype,
        column_decltype16 => sqlite3_column_decltype16,
        column_double => sqlite3_column_double,
        column_int => sqlite3_column_int,
        column_int64 => sqlite3_column_int64,
        column_name => sqlite3_column_name,
        column_name16 => sqlite3_column_name16,
        column_text => sqlite3_column_text,
        column_text16 => sqlite3_column_text16,
        column_type => sqlite3_column_type,
        column_value => sqlite3_column_value,
        data_count => sqlite3_data_count,
        db_handle => sqlite3_db_handle,
        expanded_sql => sqlite3_expanded_sql,
        finalize => sqlite3_finalize,
        next_stmt => sqlite3_next_stmt,
        prepare => sqlite3_prepare,
        prepare16 => sqlite3_prepare16,
        prepare16_v2 => sqlite3_prepare16_v2,
        prepare16_v3 => sqlite3_prepare16_v3,
        prepare_v2 => sqlite3_prepare_v2,
        prepare_v3 => sqlite3_prepare_v3,
        reset => sqlite3_reset,
        sql => sqlite3_sql,
        step => sqlite3_step,
        stmt_busy => sqlite3_stmt_busy,
        stmt_explain => sqlite3_stmt_explain,
        stmt_isexplain => sqlite3_stmt_isexplain,
        stmt_readonly => sqlite3_stmt_readonly,
        stmt_status => sqlite3_stmt_status,
        transfer_bindings => sqlite3_transfer_bindings,
    }
    variadic {
        str_vappendf => sqlite3_str_vappendf,
        vmprintf => sqlite3_vmprintf,
        xvsnprintf => sqlite3_vsnprintf,
    }
    string {
        result_str => sqlite3_result_str,
        str_append => sqlite3_str_append,
        str_appendall => sqlite3_str_appendall,
        str_appendchar => sqlite3_str_appendchar,
        str_errcode => sqlite3_str_errcode,
        str_finish => sqlite3_str_finish,
        str_free => sqlite3_str_free,
        str_length => sqlite3_str_length,
        str_new => sqlite3_str_new,
        str_reset => sqlite3_str_reset,
        str_truncate => sqlite3_str_truncate,
        str_value => sqlite3_str_value,
    }
    declarations {
        db_config => sqlite3_db_config,
        log => sqlite3_log,
        mprintf => sqlite3_mprintf,
        str_appendf => sqlite3_str_appendf,
        test_control => sqlite3_test_control,
        vtab_config => sqlite3_vtab_config,
        xsnprintf => sqlite3_snprintf,
    }
}

const _: () = {
    use std::mem::{align_of, offset_of, size_of};

    type Slot = Option<unsafe extern "C" fn()>;
    let slot = size_of::<Slot>();
    assert!(size_of::<sqlite3_loadext_entry>() == slot);
    assert!(align_of::<sqlite3_api_routines>() == align_of::<Slot>());
    assert!(size_of::<sqlite3_api_routines>() == 279 * slot);
    assert!(offset_of!(sqlite3_api_routines, aggregate_context) == 0);
    assert!(offset_of!(sqlite3_api_routines, libversion_number) == 67 * slot);
    assert!(offset_of!(sqlite3_api_routines, backup_step) == 159 * slot);
    assert!(offset_of!(sqlite3_api_routines, xvsnprintf) == 190 * slot);
    assert!(offset_of!(sqlite3_api_routines, normalized_sql) == 240 * slot);
    assert!(offset_of!(sqlite3_api_routines, incomplete) == 277 * slot);
    assert!(offset_of!(sqlite3_api_routines, result_str) == 278 * slot);
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sqlite3::{
        sqlite3_libversion_number, SQLITE_DONE, SQLITE_ERROR, SQLITE_MISUSE, SQLITE_OK, SQLITE_RANGE,
        SQLITE_ROW, SQLITE_UTF8,
    };
    use std::ptr;

    unsafe extern "C" fn legacy_version() -> c_int {
        3_053_000
    }

    #[test]
    fn extension_table_exposes_lock_timeout_and_aggregate_count() {
        unsafe extern "C" fn step(ctx: *mut sqlite3_context, _: c_int, _: *mut *mut sqlite3_value) {
            let api = &SQLITE3_APIS;
            let count = unsafe { api.aggregate_count.unwrap()(ctx) };
            let state = unsafe { api.aggregate_context.unwrap()(ctx, size_of::<c_int>() as c_int) }
                .cast::<c_int>();
            assert!(!state.is_null());
            assert_eq!(count, unsafe { state.read() } + 1);
            unsafe { state.write(count) };
        }
        unsafe extern "C" fn finish(ctx: *mut sqlite3_context) {
            let api = &SQLITE3_APIS;
            let count = unsafe { api.aggregate_count.unwrap()(ctx) };
            unsafe { api.result_int.unwrap()(ctx, count) };
        }

        unsafe {
            let api = &SQLITE3_APIS;
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(api.setlk_timeout.unwrap()(db, -2, 0), SQLITE_RANGE);
            assert_eq!(api.setlk_timeout.unwrap()(db, -1, 0), SQLITE_OK);
            assert_eq!(api.create_function.unwrap()(db, c"nsteps".as_ptr(), 1, SQLITE_UTF8,
                ptr::null_mut(), None, Some(step), Some(finish)), SQLITE_OK);
            let mut stmt = ptr::null_mut();
            assert_eq!(api.prepare_v2.unwrap()(db,
                c"SELECT nsteps(column1) FROM (VALUES(3), (4))".as_ptr(),
                -1, &mut stmt, ptr::null_mut()), SQLITE_OK);
            assert_eq!(api.step.unwrap()(stmt), SQLITE_ROW);
            assert_eq!(api.column_int.unwrap()(stmt, 0), 2);
            assert_eq!(api.finalize.unwrap()(stmt), SQLITE_OK);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn autovacuum_slot_transfers_callback_ownership() {
        unsafe extern "C" fn callback(
            _: *mut c_void, _: *const c_char, _: c_uint, pages: c_uint, _: c_uint,
        ) -> c_uint {
            pages
        }

        unsafe extern "C" fn destroy(arg: *mut c_void) {
            unsafe { *arg.cast::<usize>() += 1 };
        }

        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(connection::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let register = SQLITE3_APIS.autovacuum_pages.unwrap();
            let (mut original, mut replacement) = (0usize, 0usize);
            assert_eq!(register(db, Some(callback), ptr::from_mut(&mut original).cast(), Some(destroy)), SQLITE_OK);
            assert_eq!(original, 0);
            assert_eq!(register(db, None, ptr::from_mut(&mut replacement).cast(), Some(destroy)), SQLITE_OK);
            assert_eq!((original, replacement), (1, 0));
            assert_eq!(connection::sqlite3_close(db), SQLITE_OK);
            assert_eq!((original, replacement), (1, 1));
        }
    }

    unsafe extern "C" fn entry(
        _db: *mut sqlite3,
        _error: *mut *mut c_char,
        api: *const sqlite3_api_routines,
    ) -> c_int {
        // SAFETY: Both test tables include the original version slot.
        let version = unsafe { (&raw const (*api).libversion_number).read() }.unwrap();
        // SAFETY: Both tables use one of the no-argument version callbacks above.
        if unsafe { version() } < 3_054_000 {
            return SQLITE_ERROR;
        }
        // SAFETY: Only full tables here report a version at least 3.54.
        let Some(incomplete) = (unsafe { (&raw const (*api).incomplete).read() }) else {
            return SQLITE_MISUSE;
        };
        // SAFETY: The C string lives for the duration of the callback.
        if unsafe { incomplete(c"SELECT 1;".as_ptr()) } == 0 {
            SQLITE_OK
        } else {
            SQLITE_MISUSE
        }
    }

    #[test]
    fn extension_entry_handles_versioned_and_nullable_slots() {
        fn invoke(entry: sqlite3_loadext_entry, table: *const sqlite3_api_routines) -> c_int {
            // SAFETY: The test tables supply the prefix expected by the entry;
            // the callback ignores the connection and error-message parameters.
            unsafe { entry.unwrap()(ptr::null_mut(), ptr::null_mut(), table) }
        }

        #[repr(C)]
        struct LegacyPrefix {
            earlier_slots: [Option<unsafe extern "C" fn()>; 67],
            libversion_number: Option<unsafe extern "C" fn() -> c_int>,
        }

        let legacy = LegacyPrefix {
            earlier_slots: [None; 67],
            libversion_number: Some(legacy_version),
        };
        assert_eq!(
            invoke(Some(entry), ptr::from_ref(&legacy).cast()),
            SQLITE_ERROR
        );

        let table = sqlite3_api_routines {
            libversion_number: Some(sqlite3_libversion_number),
            ..Default::default()
        };
        assert_eq!(invoke(Some(entry), &table), SQLITE_MISUSE);
        assert_eq!(invoke(Some(entry), &SQLITE3_APIS), SQLITE_OK);
    }

    #[test]
    fn extension_table_registers_a_collation_from_the_utf16_needed_callback() {
        unsafe extern "C" fn reverse(
            _: *mut c_void,
            a_len: c_int,
            a: *const c_void,
            b_len: c_int,
            b: *const c_void,
        ) -> c_int {
            let a = unsafe { std::slice::from_raw_parts(a.cast::<u8>(), a_len as usize) };
            let b = unsafe { std::slice::from_raw_parts(b.cast::<u8>(), b_len as usize) };
            b.cmp(a) as c_int
        }

        unsafe extern "C" fn needed(
            calls: *mut c_void,
            db: *mut sqlite3,
            encoding: c_int,
            name: *const c_void,
        ) {
            let expected = [0x00e9_u16, 0];
            assert_eq!(unsafe { name.cast::<u16>().read_unaligned() }, expected[0]);
            assert_eq!(unsafe { name.cast::<u16>().add(1).read_unaligned() }, expected[1]);
            unsafe {
                *calls.cast::<c_int>() += 1;
                assert_eq!(
                    SQLITE3_APIS.create_collation16.unwrap()(
                        db, name, encoding, ptr::null_mut(), Some(reverse),
                    ),
                    SQLITE_OK,
                );
            }
        }

        let api = &SQLITE3_APIS;
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let mut calls: c_int = 0;
            assert_eq!(
                api.collation_needed16.unwrap()(
                    db, ptr::from_mut(&mut calls).cast(), Some(needed),
                ),
                SQLITE_OK,
            );
            let mut stmt = ptr::null_mut();
            assert_eq!(
                api.prepare_v2.unwrap()(
                    db, c"SELECT 'a' COLLATE \"\u{e9}\" > 'b'".as_ptr(), -1,
                    &mut stmt, ptr::null_mut(),
                ),
                SQLITE_OK,
            );
            assert_eq!(calls, 1);
            assert_eq!(api.step.unwrap()(stmt), SQLITE_ROW);
            assert_eq!(api.column_int.unwrap()(stmt, 0), 1);
            assert_eq!(api.finalize.unwrap()(stmt), SQLITE_OK);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn extension_log_slot_formats_variadic_arguments_and_honors_disabled_logging() {
        const CHILD: &str = "SQLITE_CAPI_EXTENSION_LOG_TEST_CHILD";
        const TEST: &str = "sqlite3ext::tests::extension_log_slot_formats_variadic_arguments_and_honors_disabled_logging";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", TEST])
                .env(CHILD, "1")
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }

        type Log = unsafe extern "C" fn(*mut c_void, c_int, *const c_char);

        unsafe extern "C" fn capture(arg: *mut c_void, code: c_int, text: *const c_char) {
            let entries = unsafe { &mut *arg.cast::<Vec<(c_int, Vec<u8>)>>() };
            entries.push((code, unsafe { crate::library::c_bytes(text) }.unwrap().to_vec()));
        }

        let log = SQLITE3_APIS.log.unwrap();
        let mut entries = Vec::<(c_int, Vec<u8>)>::new();
        unsafe {
            assert_eq!(
                crate::sqlite3::sqlite3_config(
                    crate::sqlite3::SQLITE_CONFIG_LOG,
                    Some(capture as Log), ptr::from_mut(&mut entries).cast::<c_void>(),
                ),
                SQLITE_OK,
            );
            let mut len: c_int = -1;
            log(SQLITE_ERROR, c"%s: %d / %.1f%n".as_ptr(), c"message".as_ptr(), 42, 4.5_f64, &raw mut len);
            let message = b"message: 42 / 4.5";
            assert_eq!(entries, [(SQLITE_ERROR, message.to_vec())]);
            assert_eq!(len, message.len() as c_int);
            assert_eq!(
                crate::sqlite3::sqlite3_config(
                    crate::sqlite3::SQLITE_CONFIG_LOG, None::<Log>, ptr::null_mut::<c_void>(),
                ),
                SQLITE_OK,
            );
            log(SQLITE_ERROR, c"%n".as_ptr(), &raw mut len);
            assert_eq!(len, message.len() as c_int);
            assert_eq!(entries.len(), 1);
        }
    }

    #[test]
    fn extension_table_reports_live_column_metadata_and_keywords() {
        use crate::library::c_bytes;
        use std::slice;

        let api = &SQLITE3_APIS;
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(api.db_readonly.unwrap()(db, c"main".as_ptr()), 0);
            assert_eq!(api.db_readonly.unwrap()(db, c"missing".as_ptr()), -1);
            assert_eq!(
                api.exec.unwrap()(
                    db, c"CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, v TEXT COLLATE NOCASE NOT NULL)".as_ptr(),
                    None, ptr::null_mut(), ptr::null_mut(),
                ),
                SQLITE_OK,
            );
            let mut kind = ptr::null();
            let mut collation = ptr::null();
            let mut not_null = -1;
            let mut primary = -1;
            let mut autoincrement = -1;
            for (column, expected) in [(c"v", SQLITE_OK), (c"missing", SQLITE_ERROR)] {
                assert_eq!(
                    api.table_column_metadata.unwrap()(
                        db, ptr::null(), c"t".as_ptr(), column.as_ptr(),
                        &mut kind, &mut collation, &mut not_null, &mut primary, &mut autoincrement,
                    ),
                    expected,
                );
                if expected == SQLITE_OK {
                    assert_eq!(c_bytes(kind), Some(b"TEXT".as_slice()));
                    assert_eq!(c_bytes(collation), Some(b"NOCASE".as_slice()));
                    assert_eq!((not_null, primary, autoincrement), (1, 0, 0));
                } else {
                    assert!(kind.is_null() && collation.is_null());
                    assert_eq!((not_null, primary, autoincrement), (0, 0, 0));
                }
            }
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);

            let count = api.keyword_count.unwrap()();
            let mut keyword = ptr::null();
            let mut len = 0;
            assert_eq!(api.keyword_name.unwrap()(count - 1, &mut keyword, &mut len), SQLITE_OK);
            assert!(!slice::from_raw_parts(keyword.cast::<u8>(), len as usize).contains(&0));
            let check = api.keyword_check.unwrap();
            assert_eq!(check(keyword, len), 1);
            assert_eq!(check(c"selective".as_ptr(), 6), 1);
            assert_eq!(check(c"selective".as_ptr(), 9), 0);
        }
    }

    #[test]
    fn extension_table_enumerates_live_statements_and_updates_rowid() {
        unsafe extern "C" fn trace(
            _: c_uint,
            db: *mut c_void,
            stmt: *mut c_void,
            _: *mut c_void,
        ) -> c_int {
            let api = &SQLITE3_APIS;
            unsafe {
                let reader = api.next_stmt.unwrap()(db.cast(), stmt.cast());
                assert!(!reader.is_null());
                assert_eq!(api.stmt_readonly.unwrap()(reader), 1);
                assert_eq!(api.stmt_readonly.unwrap()(stmt.cast()), 0);
            }
            0
        }

        unsafe extern "C" fn inspect(
            db: *mut c_void,
            _: c_int,
            _: *mut *mut c_char,
            _: *mut *mut c_char,
        ) -> c_int {
            let api = &SQLITE3_APIS;
            unsafe {
                let stmt = api.next_stmt.unwrap()(db.cast(), ptr::null_mut());
                assert!(!stmt.is_null());
                assert_eq!(api.data_count.unwrap()(stmt), 1);
                assert_eq!(api.column_int.unwrap()(stmt, 0), 41);
            }
            0
        }

        unsafe {
            let api = &SQLITE3_APIS;
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let exec = api.exec.unwrap();
            assert_eq!(
                exec(db, c"CREATE TABLE t(x)".as_ptr(), None, ptr::null_mut(), ptr::null_mut()),
                SQLITE_OK,
            );
            api.set_last_insert_rowid.unwrap()(db, 41);
            assert_eq!(crate::sqlite3::sqlite3_last_insert_rowid(db), 41);
            assert_eq!(
                exec(
                    db,
                    c"SELECT last_insert_rowid()".as_ptr(),
                    Some(inspect),
                    db.cast(),
                    ptr::null_mut(),
                ),
                SQLITE_OK,
            );
            let prepare = |sql: &std::ffi::CStr| {
                let mut stmt = ptr::null_mut();
                assert_eq!(
                    api.prepare_v2.unwrap()(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()),
                    SQLITE_OK,
                );
                stmt
            };
            let reader = prepare(c"SELECT * FROM t");
            let writer = prepare(c"INSERT INTO t VALUES (1)");
            let next = api.next_stmt.unwrap();
            let readonly = api.stmt_readonly.unwrap();
            assert_eq!(next(db, ptr::null_mut()), writer);
            assert_eq!(next(db, writer), reader);
            assert!(next(db, reader).is_null());
            assert_eq!(readonly(reader), 1);
            assert_eq!(readonly(writer), 0);
            assert_eq!(readonly(ptr::null_mut()), 1);
            assert_eq!(
                api.trace_v2.unwrap()(
                    db, crate::sqlite3::SQLITE_TRACE_STMT as c_uint, Some(trace), db.cast(),
                ),
                SQLITE_OK,
            );
            assert_eq!(api.step.unwrap()(writer), SQLITE_DONE);
            assert_eq!(api.finalize.unwrap()(writer), SQLITE_OK);
            assert_eq!(crate::sqlite3::sqlite3_next_stmt(db, ptr::null_mut()), reader);
            assert_eq!(api.finalize.unwrap()(reader), SQLITE_OK);
            assert!(next(db, ptr::null_mut()).is_null());
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn extension_table_preserves_utf16_parameters_and_callback_errors() {
        use crate::sqlite3::SQLITE_TRANSIENT;
        use std::ffi::CStr;

        unsafe extern "C" fn reject(
            ctx: *mut sqlite3_context,
            argc: c_int,
            argv: *mut *mut sqlite3_value,
        ) {
            let api = &SQLITE3_APIS;
            unsafe {
                assert_eq!(argc, 1);
                assert_eq!(api.value_bytes16.unwrap()(*argv), 6);
                assert_eq!(api.user_data.unwrap()(ctx), api.context_db_handle.unwrap()(ctx).cast());
                api.result_error.unwrap()(ctx, c"rejected by extension".as_ptr(), -1);
                api.result_error_code.unwrap()(ctx, crate::sqlite3::SQLITE_CONSTRAINT);
            }
        }

        unsafe {
            let api = &SQLITE3_APIS;
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let name: Vec<_> = "r\u{e9}ject".encode_utf16().chain([0]).collect();
            assert_eq!(api.create_function16.unwrap()(
                db, name.as_ptr().cast(), 1, SQLITE_UTF8, db.cast(), Some(reject), None, None,
            ), SQLITE_OK);
            let mut stmt = ptr::null_mut();
            assert_eq!(api.prepare_v2.unwrap()(
                db, c"SELECT r\u{e9}ject(?1)".as_ptr(), -1, &mut stmt, ptr::null_mut(),
            ), SQLITE_OK);
            let text = [u16::from(b'a'), u16::from(b'\''), 0x03b2, 0];
            assert_eq!(api.bind_text16.unwrap()(stmt, 1, text.as_ptr().cast(), -1, SQLITE_TRANSIENT), SQLITE_OK);
            let expanded = api.expanded_sql.unwrap()(stmt);
            assert!(!expanded.is_null());
            assert_eq!(CStr::from_ptr(expanded).to_bytes(), b"SELECT r\xc3\xa9ject('a''\xce\xb2')");
            api.free.unwrap()(expanded.cast());
            assert_eq!(api.step.unwrap()(stmt), crate::sqlite3::SQLITE_CONSTRAINT);
            assert_eq!(CStr::from_ptr(api.errmsg.unwrap()(db)).to_bytes(), b"rejected by extension");
            assert_eq!(api.finalize.unwrap()(stmt), crate::sqlite3::SQLITE_CONSTRAINT);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn extension_table_copies_bound_values_and_preserves_constant_auxdata() {
        unsafe extern "C" fn destroy(arg: *mut c_void) {
            unsafe { *arg.cast::<c_int>() += 1 };
        }

        unsafe extern "C" fn lookup(
            ctx: *mut sqlite3_context,
            _argc: c_int,
            argv: *mut *mut sqlite3_value,
        ) {
            let api = &SQLITE3_APIS;
            unsafe {
                let arg = api.user_data.unwrap()(ctx);
                let saved = api.get_auxdata.unwrap()(ctx, 0);
                let value = api.value_int.unwrap()(argv.read());
                if saved.is_null() {
                    api.set_auxdata.unwrap()(ctx, 0, arg, Some(destroy));
                    api.result_int.unwrap()(ctx, value);
                } else {
                    assert_eq!(saved, arg);
                    api.result_int.unwrap()(ctx, value + 1);
                }
            }
        }

        let api = &SQLITE3_APIS;
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let mut drops: c_int = 0;
            assert_eq!(
                api.create_function.unwrap()(
                    db,
                    c"aux_lookup".as_ptr(),
                    1,
                    SQLITE_UTF8,
                    ptr::from_mut(&mut drops).cast(),
                    Some(lookup),
                    None,
                    None,
                ),
                SQLITE_OK
            );
            let prepare = |sql: &std::ffi::CStr| {
                let mut stmt = ptr::null_mut();
                assert_eq!(
                    api.prepare_v2.unwrap()(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()),
                    SQLITE_OK
                );
                stmt
            };
            let source = prepare(c"SELECT 41");
            let target = prepare(c"SELECT aux_lookup(?1) FROM (SELECT 1 UNION ALL SELECT 2)");
            assert_eq!(api.step.unwrap()(source), SQLITE_ROW);
            assert_eq!(
                api.bind_value.unwrap()(target, 1, api.column_value.unwrap()(source, 0)),
                SQLITE_OK
            );
            assert_eq!(api.finalize.unwrap()(source), SQLITE_OK);
            assert_eq!(api.step.unwrap()(target), SQLITE_ROW);
            assert_eq!(api.column_int.unwrap()(target, 0), 41);
            assert_eq!(api.step.unwrap()(target), SQLITE_ROW);
            assert_eq!(api.column_int.unwrap()(target, 0), 42);
            assert_eq!(api.finalize.unwrap()(target), SQLITE_OK);
            assert_eq!(drops, 1);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn extension_table_passes_pointer_values_and_borrows_result_cells() {
        struct Payload {
            freed: *mut usize,
            value: i64,
        }

        unsafe extern "C" fn destroy(pointer: *mut c_void) {
            let payload = unsafe { Box::from_raw(pointer.cast::<Payload>()) };
            unsafe { *payload.freed += 1 };
        }

        unsafe extern "C" fn relay(
            ctx: *mut sqlite3_context,
            _argc: c_int,
            argv: *mut *mut sqlite3_value,
        ) {
            let pointer = unsafe {
                SQLITE3_APIS.value_pointer.unwrap()(argv.read(), c"payload".as_ptr())
            };
            unsafe {
                SQLITE3_APIS.result_pointer.unwrap()(ctx, pointer, c"relayed".as_ptr(), None)
            };
        }

        unsafe extern "C" fn read(
            ctx: *mut sqlite3_context,
            _argc: c_int,
            argv: *mut *mut sqlite3_value,
        ) {
            let pointer = unsafe {
                SQLITE3_APIS.value_pointer.unwrap()(argv.read(), c"relayed".as_ptr())
            };
            if let Some(payload) = unsafe { pointer.cast::<Payload>().as_ref() } {
                unsafe { SQLITE3_APIS.result_int64.unwrap()(ctx, payload.value) };
            }
        }

        unsafe {
            let api = &SQLITE3_APIS;
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            for (name, callback) in [
                (c"relay", relay as unsafe extern "C" fn(_, _, _)),
                (c"read_ptr", read),
            ] {
                assert_eq!(
                    api.create_function.unwrap()(
                        db,
                        name.as_ptr(),
                        1,
                        SQLITE_UTF8,
                        ptr::null_mut(),
                        Some(callback),
                        None,
                        None,
                    ),
                    SQLITE_OK
                );
            }
            let mut stmt = ptr::null_mut();
            assert_eq!(
                api.prepare_v2.unwrap()(
                    db,
                    c"SELECT read_ptr(relay(?1))".as_ptr(),
                    -1,
                    &mut stmt,
                    ptr::null_mut(),
                ),
                SQLITE_OK
            );
            let mut freed = 0;
            for (index, expected) in [(2, SQLITE_RANGE), (1, SQLITE_OK)] {
                let payload = Box::into_raw(Box::new(Payload {
                    freed: &mut freed,
                    value: 42,
                }));
                assert_eq!(
                    api.bind_pointer.unwrap()(
                        stmt,
                        index,
                        payload.cast(),
                        c"payload".as_ptr(),
                        Some(destroy),
                    ),
                    expected
                );
            }
            assert_eq!(freed, 1);
            assert_eq!(api.data_count.unwrap()(stmt), 0);
            assert_eq!(api.step.unwrap()(stmt), SQLITE_ROW);
            assert_eq!(api.data_count.unwrap()(stmt), 1);
            let value = api.column_value.unwrap()(stmt, 0);
            assert_eq!(api.value_int64.unwrap()(value), 42);
            assert_eq!(api.step.unwrap()(stmt), SQLITE_DONE);
            assert_eq!(api.data_count.unwrap()(stmt), 0);
            assert_eq!(api.finalize.unwrap()(stmt), SQLITE_OK);
            assert_eq!(freed, 2);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn transfer_bindings_moves_values_and_ownership_through_extension_table() {
        unsafe extern "C" fn destroy(pointer: *mut c_void) {
            unsafe { *pointer.cast::<c_int>() += 1 };
        }

        unsafe {
            let api = &SQLITE3_APIS;
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let prepare = |sql: &std::ffi::CStr| {
                let mut stmt = ptr::null_mut();
                assert_eq!(
                    api.prepare_v2.unwrap()(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()),
                    SQLITE_OK
                );
                stmt
            };
            let source = prepare(c"SELECT ?1, ?2");
            let target = prepare(c"SELECT ?1, ?2");
            let mismatch = prepare(c"SELECT ?1");
            let (mut source_drops, mut target_drops) = (0, 0);
            assert_eq!(api.bind_int.unwrap()(source, 1, 42), SQLITE_OK);
            for (stmt, counter) in [(source, &mut source_drops), (target, &mut target_drops)] {
                assert_eq!(
                    api.bind_pointer.unwrap()(
                        stmt, 2, ptr::from_mut(counter).cast(), c"counter".as_ptr(), Some(destroy),
                    ),
                    SQLITE_OK
                );
            }
            assert_eq!(declarations::sqlite3_transfer_bindings(source, mismatch), SQLITE_ERROR);
            assert_eq!((source_drops, target_drops), (0, 0));
            assert_eq!(api.transfer_bindings.unwrap()(source, target), SQLITE_OK);
            assert_eq!((source_drops, target_drops), (0, 1));
            assert_eq!(api.step.unwrap()(source), SQLITE_ROW);
            assert_eq!(api.column_type.unwrap()(source, 0), crate::sqlite3::SQLITE_NULL);
            assert_eq!(api.step.unwrap()(target), SQLITE_ROW);
            assert_eq!(api.column_int.unwrap()(target, 0), 42);
            assert_eq!(api.finalize.unwrap()(source), SQLITE_OK);
            assert_eq!(source_drops, 0);
            assert_eq!(api.finalize.unwrap()(target), SQLITE_OK);
            assert_eq!(source_drops, 1);
            assert_eq!(api.finalize.unwrap()(mismatch), SQLITE_OK);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn clear_bindings_destructors_can_read_the_serialized_connection() {
        struct Payload {
            db: *mut sqlite3,
            order: *mut Vec<c_int>,
            slot: c_int,
        }

        unsafe extern "C" fn destroy(pointer: *mut c_void) {
            let payload = unsafe { &*pointer.cast::<Payload>() };
            assert_eq!(unsafe { SQLITE3_APIS.get_autocommit.unwrap()(payload.db) }, 0);
            unsafe { (*payload.order).push(payload.slot) };
        }

        let (send, receive) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || unsafe {
            let api = &SQLITE3_APIS;
            let mut db = ptr::null_mut();
            let mut stmt = ptr::null_mut();
            let mut order = Vec::new();
            assert_eq!(
                api.open_v2.unwrap()(
                    c":memory:".as_ptr(), &mut db,
                    crate::sqlite3::SQLITE_OPEN_READWRITE
                        | crate::sqlite3::SQLITE_OPEN_CREATE
                        | crate::sqlite3::SQLITE_OPEN_FULLMUTEX,
                    ptr::null(),
                ),
                SQLITE_OK
            );
            assert_eq!(
                api.exec.unwrap()(db, c"BEGIN".as_ptr(), None, ptr::null_mut(), ptr::null_mut()),
                SQLITE_OK
            );
            assert_eq!(
                api.prepare_v2.unwrap()(
                    db, c"SELECT ?1, ?2".as_ptr(), -1, &mut stmt, ptr::null_mut(),
                ),
                SQLITE_OK
            );
            let mut payloads = [Payload { db, order: &mut order, slot: 2 },
                                Payload { db, order: &mut order, slot: 1 }];
            for payload in &mut payloads {
                assert_eq!(
                    api.bind_pointer.unwrap()(
                        stmt, payload.slot, ptr::from_mut(payload).cast(), c"payload".as_ptr(),
                        Some(destroy),
                    ),
                    SQLITE_OK
                );
            }
            assert_eq!(api.clear_bindings.unwrap()(stmt), SQLITE_OK);
            assert_eq!(order, [1, 2]);
            assert_eq!(api.finalize.unwrap()(stmt), SQLITE_OK);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
            assert_eq!(order, [1, 2]);
            send.send(()).unwrap();
        });
        receive.recv_timeout(std::time::Duration::from_secs(10)).expect("binding release blocked");
        worker.join().unwrap();
    }

    #[test]
    fn extension_table_reports_statement_busy_and_applies_numeric_affinity() {
        unsafe extern "C" fn number_type(
            ctx: *mut sqlite3_context,
            _: c_int,
            argv: *mut *mut sqlite3_value,
        ) {
            let api = &SQLITE3_APIS;
            unsafe {
                let arg = argv.read();
                let kind = api.value_numeric_type.unwrap()(arg);
                assert_eq!(api.value_type.unwrap()(arg), kind);
                api.result_int.unwrap()(ctx, kind);
            }
        }

        let api = &SQLITE3_APIS;
        unsafe {
            let mut db = ptr::null_mut();
            let mut stmt = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(
                api.create_function.unwrap()(
                    db, c"num_type".as_ptr(), 1, SQLITE_UTF8, ptr::null_mut(),
                    Some(number_type), None, None,
                ),
                SQLITE_OK
            );
            assert_eq!(
                api.prepare_v2.unwrap()(
                    db, c"SELECT num_type('42'), num_type('4.25'), num_type('42x')".as_ptr(),
                    -1, &mut stmt, ptr::null_mut(),
                ),
                SQLITE_OK
            );
            assert_eq!(api.stmt_busy.unwrap()(stmt), 0);
            assert_eq!(api.step.unwrap()(stmt), SQLITE_ROW);
            assert_eq!(api.stmt_busy.unwrap()(stmt), 1);
            let kinds = [crate::sqlite3::SQLITE_INTEGER, crate::sqlite3::SQLITE_FLOAT,
                         crate::sqlite3::SQLITE_TEXT];
            for (column, kind) in kinds.into_iter().enumerate() {
                assert_eq!(api.column_int.unwrap()(stmt, column as c_int), kind);
            }
            assert_eq!(api.step.unwrap()(stmt), SQLITE_DONE);
            assert_eq!(api.stmt_busy.unwrap()(stmt), 0);
            assert_eq!(api.finalize.unwrap()(stmt), SQLITE_OK);
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }

    #[test]
    fn extension_table_exposes_live_transaction_interrupt_and_error_state() {
        use crate::sqlite3::{SQLITE_INTERRUPT, SQLITE_TXN_NONE, SQLITE_TXN_WRITE};

        let api = &SQLITE3_APIS;
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(api.open.unwrap()(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let txn_state = api.txn_state.unwrap();
            let exec = |sql: &std::ffi::CStr| {
                api.exec.unwrap()(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut())
            };
            assert_eq!(txn_state(db, c"main".as_ptr()), SQLITE_TXN_NONE);
            assert_eq!(txn_state(db, c"absent".as_ptr()), -1);
            assert_eq!(exec(c"BEGIN; CREATE TABLE t(x); INSERT INTO t VALUES (1)"), SQLITE_OK);
            assert_eq!(txn_state(db, ptr::null()), SQLITE_TXN_WRITE);
            assert_eq!(api.db_cacheflush.unwrap()(db), SQLITE_OK);
            assert_eq!(exec(c"ROLLBACK"), SQLITE_OK);
            assert_eq!(txn_state(db, c"main".as_ptr()), SQLITE_TXN_NONE);

            assert_eq!(api.is_interrupted.unwrap()(db), 0);
            api.interruptx.unwrap()(db);
            assert_eq!(api.is_interrupted.unwrap()(db), 1);
            assert_eq!(exec(c"SELECT 1"), SQLITE_OK);
            assert_eq!(api.is_interrupted.unwrap()(db), 0);

            assert_eq!(
                api.set_errmsg.unwrap()(db, SQLITE_INTERRUPT, c"an explicit diagnostic".as_ptr()),
                SQLITE_OK
            );
            assert_eq!(api.errcode.unwrap()(db), SQLITE_INTERRUPT);
            assert_eq!(
                crate::library::c_bytes(api.errmsg.unwrap()(db)), Some(b"an explicit diagnostic".as_slice())
            );
            assert_eq!(api.close.unwrap()(db), SQLITE_OK);
        }
    }
}
