use crate::connection::{with_callback_runtime, Handle};
use crate::library::{c_bytes, c_utf16, code, log, misuse, terminated, CallbackArg};
use crate::sqlite3::{
    sqlite3, sqlite3_value, DestructorCallback, PreupdateHook, SQLITE_CHECKPOINT_PASSIVE,
    SQLITE_DELETE, SQLITE_INSERT, SQLITE_TRACE_CLOSE, SQLITE_TRACE_PROFILE, SQLITE_TRACE_ROW,
    SQLITE_TRACE_STMT, SQLITE_UPDATE,
};
use crate::sqlite3ext::{
    Authorizer, AutovacuumPages, BusyHandler, CollationNeeded, CollationNeeded16, Compare, Profile,
    Progress, Trace, TraceV2, UpdateHook, WalHook,
};
use crate::statement::{defer_trace_row, with_traced_statement};
use core::sqliteint::{
    AuthorizerDecision, AuthorizerRequest, AutoVacuumHook, ChangeOp, CollationComparator, DbError,
    DbResult, Encoding, PreUpdate, ResultCode, TraceEvent, TraceHook, UpdateEvent,
    SQLITE_UTF16NATIVE,
};
use core::vdbemem::Mem;
use engine::main::{
    part_01 as main,
    part_02::{self, CollationFactory, CollationRegistration},
};
use std::cell::{Cell, RefCell, UnsafeCell};
use std::ffi::{c_char, c_int, c_uint, c_void};
use std::ptr;
use std::sync::Arc;

#[derive(Default)]
pub(super) struct HookArgs {
    commit: Option<CallbackArg>,
    rollback: Option<CallbackArg>,
    update: Option<CallbackArg>,
    preupdate: Option<CallbackArg>,
    trace: Option<CallbackArg>,
    pub(super) statement_trace: c_int,
    profile: Option<CallbackArg>,
    wal: Option<(u64, CallbackArg)>,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_busy_handler(
    db: *mut sqlite3,
    callback: BusyHandler,
    arg: *mut c_void,
) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("busy_handler requires a connection");
    };
    let arg = CallbackArg(arg);
    main::sqlite3_busy_handler(
        db.lock().runtime.connection_mut(),
        callback.map(|callback| {
            Box::new(move |count| unsafe { callback(arg.get(), count) != 0 })
                as Box<dyn FnMut(i32) -> bool + Send>
        }),
    );
    ResultCode::OK.0
}

fn progress(callback: Progress, arg: CallbackArg) -> Option<main::CommitHook> {
    callback
        .map(|callback| Arc::new(move || unsafe { callback(arg.get()) != 0 }) as main::CommitHook)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_progress_handler(
    db: *mut sqlite3,
    instructions: c_int,
    callback: Progress,
    arg: *mut c_void,
) {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("progress_handler requires a connection");
        return;
    };
    let db = CallbackArg(db.cast());
    let arg = CallbackArg(arg);
    handle.lock().runtime.set_scoped_progress_handler(
        instructions,
        callback.map(|callback| move |runtime: &mut engine::ConnectionRuntime| unsafe {
            with_callback_runtime(db.get().cast(), runtime, || callback(arg.get()) != 0)
        }),
    );
}

fn replace_arg(slot: &mut Option<CallbackArg>, arg: CallbackArg) -> *mut c_void {
    slot.replace(arg).map_or(ptr::null_mut(), CallbackArg::get)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_autovacuum_pages(
    db: *mut sqlite3,
    callback: AutovacuumPages,
    arg: *mut c_void,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let arg = CallbackArg(arg);
    let destructor = arg.destructor(destroy);
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("autovacuum_pages requires a connection");
    };
    let hook = callback.map(|call| -> AutoVacuumHook {
        Arc::new(move |schema, pages, free, page_size| match terminated(schema) {
            Ok(schema) => unsafe { call(arg.get(), schema.as_ptr().cast(), pages, free, page_size) },
            Err(error) => {
                log(error.code, error.message_bytes());
                0
            }
        })
    });
    main::sqlite3_autovacuum_pages(db.lock().runtime.connection_mut(), hook, destructor).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_commit_hook(
    db: *mut sqlite3,
    callback: Progress,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("commit_hook requires a connection");
        return ptr::null_mut();
    };
    let arg = CallbackArg(arg);
    let mut state = db.lock();
    main::sqlite3_commit_hook(state.runtime.connection_mut(), progress(callback, arg));
    replace_arg(&mut db.hooks.lock().expect("C hook arguments").commit, arg)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_rollback_hook(
    db: *mut sqlite3,
    callback: Option<DestructorCallback>,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("rollback_hook requires a connection");
        return ptr::null_mut();
    };
    let arg = CallbackArg(arg);
    let mut state = db.lock();
    main::sqlite3_rollback_hook(
        state.runtime.connection_mut(),
        callback
            .map(|callback| Arc::new(move || unsafe { callback(arg.get()) }) as main::RollbackHook),
    );
    replace_arg(&mut db.hooks.lock().expect("C hook arguments").rollback, arg)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_update_hook(
    db: *mut sqlite3,
    callback: UpdateHook,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("update_hook requires a connection");
        return ptr::null_mut();
    };
    let arg = CallbackArg(arg);
    let mut state = db.lock();
    main::sqlite3_update_hook(
        state.runtime.connection_mut(),
        callback.map(|callback| {
            Arc::new(move |event: UpdateEvent<'_>| {
                let op = change_op(event.op);
                let (database, table) = match (terminated(event.database), terminated(event.table))
                {
                    (Ok(database), Ok(table)) => (database, table),
                    _ => {
                        crate::library::log(ResultCode::NOMEM, b"cannot marshal update hook names");
                        return;
                    }
                };
                unsafe {
                    callback(
                        arg.get(),
                        op,
                        database.as_ptr().cast(),
                        table.as_ptr().cast(),
                        event.rowid,
                    )
                };
            }) as core::sqliteint::UpdateHook
        }),
    );
    replace_arg(&mut db.hooks.lock().expect("C hook arguments").update, arg)
}

fn change_op(op: ChangeOp) -> c_int {
    match op {
        ChangeOp::Delete => SQLITE_DELETE,
        ChangeOp::Insert => SQLITE_INSERT,
        ChangeOp::Update => SQLITE_UPDATE,
    }
}

type PreupdateCells<'a> = RefCell<Vec<(u16, Box<UnsafeCell<Mem<'a>>>)>>;

struct PreupdateCall<'a> {
    db: *mut sqlite3,
    event: PreUpdate<'a>,
    old: PreupdateCells<'a>,
    new: PreupdateCells<'a>,
    previous: *const (),
}

thread_local! {
    static PREUPDATE: Cell<*const ()> = const { Cell::new(ptr::null()) };
}

fn preupdate_for<T>(db: *mut sqlite3, inspect: impl FnOnce(&PreupdateCall<'_>) -> T) -> Option<T> {
    let mut current = PREUPDATE.get();
    // The erased contexts are all stack-local to active callbacks on this thread.
    while let Some(call) = unsafe { current.cast::<PreupdateCall<'_>>().as_ref() } {
        if call.db == db {
            return Some(inspect(call));
        }
        current = call.previous;
    }
    None
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_preupdate_hook(
    db: *mut sqlite3,
    callback: PreupdateHook,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("preupdate_hook requires a connection");
        return ptr::null_mut();
    };
    let c_db = CallbackArg(db.cast());
    let arg = CallbackArg(arg);
    let mut state = handle.lock();
    main::sqlite3_preupdate_hook(
        state.runtime.connection_mut(),
        callback.map(|callback| {
            Arc::new(move |event: PreUpdate<'_>| {
                let (database, table) = match (terminated(event.database), terminated(event.table)) {
                    (Ok(database), Ok(table)) => (database, table),
                    (Err(error), _) | (_, Err(error)) => {
                        log(error.code, b"cannot marshal preupdate hook names");
                        return;
                    }
                };
                struct Restore(*const ());
                impl Drop for Restore {
                    fn drop(&mut self) {
                        PREUPDATE.set(self.0);
                    }
                }
                let call = PreupdateCall {
                    db: c_db.get().cast(),
                    event,
                    old: RefCell::default(),
                    new: RefCell::default(),
                    previous: PREUPDATE.get(),
                };
                let _restore = Restore(PREUPDATE.replace(ptr::from_ref(&call).cast()));
                let old = call.event.old_rowid;
                let new = call.event.new_rowid;
                unsafe {
                    callback(
                        arg.get(),
                        call.db,
                        change_op(call.event.op),
                        database.as_ptr().cast(),
                        table.as_ptr().cast(),
                        old.or(new).unwrap_or(0),
                        new.or(old).unwrap_or(0),
                    )
                };
            }) as core::sqliteint::PreUpdateHook
        }),
    );
    replace_arg(&mut handle.hooks.lock().expect("C hook arguments").preupdate, arg)
}

fn preupdate_value(
    db: *mut sqlite3,
    column: c_int,
    out: *mut *mut sqlite3_value,
    old: bool,
) -> c_int {
    if out.is_null() {
        return misuse("preupdate value requires an output pointer");
    }
    let result = preupdate_for(db, |call| -> DbResult<*mut sqlite3_value> {
        let event = &call.event;
        if (old && event.op == ChangeOp::Insert) || (!old && event.op == ChangeOp::Delete) {
            return Err(DbError::new(ResultCode::MISUSE, "preupdate row is unavailable"));
        }
        if column >= c_int::from(event.column_count) {
            return Err(DbError::new(ResultCode::MISUSE, "column exceeds table column count"));
        }
        let index = u16::try_from(column)
            .map_err(|_| DbError::new(ResultCode::RANGE, "preupdate column is out of range"))?;
        let mut cache = if old { &call.old } else { &call.new }.borrow_mut();
        if let Some((_, cell)) = cache.iter().find(|(index_in_cache, _)| *index_in_cache == index) {
            return Ok(cell.get().cast());
        }
        let cell = if old {
            Mem::try_from_value(event.values.old(index)?, Default::default())?
        } else {
            event.values.new_cell(index)?
        };
        cache.try_reserve(1)?;
        cache.push((index, Box::new(UnsafeCell::new(cell))));
        Ok(cache.last().expect("cached preupdate cell").1.get().cast())
    });
    match result {
        Some(Ok(value)) => {
            unsafe { out.write(value) };
            ResultCode::OK.0
        }
        Some(Err(error)) => {
            log(error.code, error.message_bytes());
            error.code.0
        }
        None => misuse("preupdate value requires an active callback"),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_preupdate_old(
    db: *mut sqlite3,
    column: c_int,
    out: *mut *mut sqlite3_value,
) -> c_int {
    preupdate_value(db, column, out, true)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_preupdate_new(
    db: *mut sqlite3,
    column: c_int,
    out: *mut *mut sqlite3_value,
) -> c_int {
    preupdate_value(db, column, out, false)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_preupdate_count(db: *mut sqlite3) -> c_int {
    preupdate_for(db, |call| c_int::from(call.event.column_count)).unwrap_or(0)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_preupdate_depth(db: *mut sqlite3) -> c_int {
    preupdate_for(db, |call| call.event.trigger_depth as c_int).unwrap_or(0)
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_preupdate_blobwrite(db: *mut sqlite3) -> c_int {
    preupdate_for(db, |call| call.event.blob_write_column)
        .flatten()
        .map(c_int::from)
        .unwrap_or(-1)
}

fn with_sql_string(sql: &[u8], run: impl FnOnce(*const c_char)) {
    match terminated(sql) {
        Ok(sql) => run(sql.as_ptr().cast()),
        Err(error) => crate::library::log(error.code, b"cannot marshal trace SQL"),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_trace(
    db: *mut sqlite3,
    callback: Trace,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("trace requires a connection");
        return ptr::null_mut();
    };
    let arg = CallbackArg(arg);
    let mut state = db.lock();
    main::sqlite3_trace(
        state.runtime.connection_mut(),
        callback.map(|callback| {
            Arc::new(move |sql: &[u8]| {
                with_sql_string(sql, |sql| unsafe { callback(arg.get(), sql) });
            }) as main::LegacyTraceHook
        }),
    );
    let mut hooks = db.hooks.lock().expect("C hook arguments");
    hooks.statement_trace = 0;
    replace_arg(&mut hooks.trace, arg)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_trace_v2(
    db: *mut sqlite3,
    mask: c_uint,
    callback: TraceV2,
    arg: *mut c_void,
) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("trace_v2 requires a connection");
    };
    let db = CallbackArg(db.cast());
    let arg = CallbackArg(arg);
    let mut state = handle.lock();
    main::sqlite3_trace_v2(
        state.runtime.connection_mut(),
        mask & (SQLITE_TRACE_STMT | SQLITE_TRACE_PROFILE | SQLITE_TRACE_ROW | SQLITE_TRACE_CLOSE)
            as c_uint,
        callback.map(|callback| {
            Arc::new(move |event: TraceEvent<'_>| {
                let db = db.get();
                let call = |kind: c_int, subject, data| unsafe {
                    callback(kind as c_uint, arg.get(), subject, data);
                };
                match event {
                    TraceEvent::Statement { id, text } => {
                        with_traced_statement(db.cast(), id, Some(text), SQLITE_TRACE_STMT, |subject| {
                            with_sql_string(text, |text| {
                                call(SQLITE_TRACE_STMT, subject, text.cast_mut().cast());
                            });
                        });
                    }
                    TraceEvent::Profile { id, mut elapsed_ns } => {
                        with_traced_statement(db.cast(), id, None, SQLITE_TRACE_PROFILE, |subject| {
                            call(SQLITE_TRACE_PROFILE, subject, ptr::from_mut(&mut elapsed_ns).cast());
                        });
                    }
                    TraceEvent::Row(id) => {
                        if !defer_trace_row(db.cast(), id, Some(callback), arg) {
                            with_traced_statement(db.cast(), id, None, SQLITE_TRACE_ROW, |subject| {
                                call(SQLITE_TRACE_ROW, subject, ptr::null_mut());
                            });
                        }
                    }
                    TraceEvent::Close(_) => call(SQLITE_TRACE_CLOSE, db, ptr::null_mut()),
                }
            }) as TraceHook
        }),
    );
    let mut hooks = handle.hooks.lock().expect("C hook arguments");
    hooks.trace = Some(arg);
    hooks.statement_trace = if callback.is_some() {
        mask as c_int & (SQLITE_TRACE_STMT | SQLITE_TRACE_PROFILE | SQLITE_TRACE_ROW)
    } else {
        0
    };
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_wal_hook(
    db: *mut sqlite3,
    callback: WalHook,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("wal_hook requires a connection");
        return ptr::null_mut();
    };
    let db = CallbackArg(db.cast());
    let arg = CallbackArg(arg);
    let mut state = handle.lock();
    let version = main::wal_hook_version(state.runtime.connection());
    let old = main::sqlite3_wal_hook(
        state.runtime.connection_mut(),
        callback.map(|callback| {
            Arc::new(move |_, schema: &[u8], frames| {
                let schema = terminated(schema)?;
                let rc =
                    unsafe { callback(arg.get(), db.get().cast(), schema.as_ptr().cast(), frames) };
                if rc == 0 {
                    Ok(())
                } else {
                    Err(DbError::new(ResultCode(rc), main::sqlite3_errstr(ResultCode(rc))))
                }
            }) as core::sqliteint::WalHook
        }),
    );
    let new_version = main::wal_hook_version(state.runtime.connection());
    let old_arg = handle
        .hooks
        .lock()
        .expect("C hook arguments")
        .wal
        .replace((new_version, arg))
        .filter(|(prior, _)| *prior == version)
        .map_or(ptr::null_mut(), |(_, arg)| arg.get());
    match old {
        Some(main::WalRegistration::Auto(frames)) => ptr::without_provenance_mut(frames as usize),
        _ => old_arg,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_wal_autocheckpoint(db: *mut sqlite3, frames: c_int) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("wal_autocheckpoint requires a connection");
    };
    let mut state = db.lock();
    main::sqlite3_wal_autocheckpoint(state.runtime.connection_mut(), frames);
    db.hooks.lock().expect("C hook arguments").wal = None;
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_wal_checkpoint(db: *mut sqlite3, schema: *const c_char) -> c_int {
    unsafe {
        sqlite3_wal_checkpoint_v2(
            db,
            schema,
            SQLITE_CHECKPOINT_PASSIVE,
            ptr::null_mut(),
            ptr::null_mut(),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_wal_checkpoint_v2(
    db: *mut sqlite3,
    schema: *const c_char,
    mode: c_int,
    log: *mut c_int,
    backfilled: *mut c_int,
) -> c_int {
    let mut nlog = -1;
    let mut nbackfilled = -1;
    let result = match unsafe { Handle::get(db) } {
        Some(db) => main::sqlite3_wal_checkpoint_v2(
            db.lock().runtime.connection_mut(),
            unsafe { c_bytes(schema) },
            mode,
            Some(&mut nlog),
            Some(&mut nbackfilled),
        )
        .0,
        None => misuse("wal_checkpoint requires a connection"),
    };
    if !log.is_null() {
        unsafe { log.write(nlog) };
    }
    if !backfilled.is_null() {
        unsafe { backfilled.write(nbackfilled) };
    }
    result
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_profile(
    db: *mut sqlite3,
    callback: Profile,
    arg: *mut c_void,
) -> *mut c_void {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("profile requires a connection");
        return ptr::null_mut();
    };
    let arg = CallbackArg(arg);
    let mut state = db.lock();
    main::sqlite3_profile(
        state.runtime.connection_mut(),
        callback.map(|callback| {
            Arc::new(move |sql: &[u8], elapsed| {
                with_sql_string(sql, |sql| unsafe { callback(arg.get(), sql, elapsed) });
            }) as main::ProfileHook
        }),
    );
    replace_arg(&mut db.hooks.lock().expect("C hook arguments").profile, arg)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_set_authorizer(
    db: *mut sqlite3,
    callback: Authorizer,
    arg: *mut c_void,
) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("set_authorizer requires a connection");
    };
    let arg = CallbackArg(arg);
    code(db.lock().runtime.set_authorizer(callback.map(|callback| {
        Arc::new(move |request: AuthorizerRequest<'_>| {
            let arguments = [
                request.detail1,
                request.detail2,
                request.database,
                request.context,
            ]
            .map(|bytes| bytes.map(terminated).transpose());
            let [a, b, schema, context] = arguments;
            let strings = [a?, b?, schema?, context?];
            let [a, b, schema, context] = strings
                .each_ref()
                .map(|arg| arg.as_ref().map_or(ptr::null(), |s| s.as_ptr().cast()));
            AuthorizerDecision::try_from(unsafe {
                callback(arg.get(), request.action, a, b, schema, context)
            })
        }) as core::sqliteint::Authorizer
    })))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_collation(
    db: *mut sqlite3,
    name: *const c_char,
    encoding: c_int,
    arg: *mut c_void,
    compare: Compare,
) -> c_int {
    unsafe { sqlite3_create_collation_v2(db, name, encoding, arg, compare, None) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_collation_v2(
    db: *mut sqlite3,
    name: *const c_char,
    encoding: c_int,
    arg: *mut c_void,
    compare: Compare,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let Some(name) = (unsafe { c_bytes(name) }) else {
        return misuse("create_collation requires a connection and name");
    };
    unsafe { register_collation(db, name, encoding, arg, compare, destroy) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_collation16(
    db: *mut sqlite3,
    name: *const c_void,
    encoding: c_int,
    arg: *mut c_void,
    compare: Compare,
) -> c_int {
    let Some(name) = (unsafe { c_utf16(name) }) else {
        return misuse("create_collation16 requires a name");
    };
    match core::utf::utf16_to_utf8(name, SQLITE_UTF16NATIVE) {
        Ok(name) => unsafe { register_collation(db, &name, encoding, arg, compare, None) },
        Err(error) => {
            log(error.code, error.message_bytes());
            error.code.0
        }
    }
}

unsafe fn register_collation(
    db: *mut sqlite3,
    name: &[u8],
    encoding: c_int,
    arg: *mut c_void,
    compare: Compare,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("create_collation requires a connection");
    };
    let arg = CallbackArg(arg);
    let destroy = destroy.map(|call| {
        Box::new(move || unsafe { call(arg.get()) }) as Box<dyn FnOnce() + Send + Sync>
    });
    let compare = compare.map(|compare| {
        Box::new(move |a: &[u8], b: &[u8]| unsafe {
            compare(
                arg.get(),
                a.len() as c_int,
                a.as_ptr().cast(),
                b.len() as c_int,
                b.as_ptr().cast(),
            )
            .cmp(&0)
        }) as Box<CollationComparator>
    });
    if let Some((_, port)) = COLLATION_SCOPE.get().filter(|(owner, _)| *owner == db) {
        // The callback runs synchronously while the engine lends this port.
        // No connection-state mutex may be reacquired through this path.
        return code(
            main::collation_sequence(name, encoding as u8, compare, destroy).and_then(|sequence| {
                let _scope = CollationScope(COLLATION_SCOPE.replace(None));
                let registration = unsafe { &mut *port.cast::<&mut dyn CollationRegistration>() };
                registration.register(sequence)
            }),
        );
    }
    main::sqlite3_create_collation_v2(
        handle.lock().runtime.connection_mut(),
        name,
        encoding,
        compare,
        destroy,
    )
    .0
}

type CollationScopeState = Option<(*mut sqlite3, *mut c_void)>;
thread_local! {
    static COLLATION_SCOPE: Cell<CollationScopeState> = const { Cell::new(None) };
}

struct CollationScope(CollationScopeState);
impl Drop for CollationScope {
    fn drop(&mut self) {
        COLLATION_SCOPE.set(self.0);
    }
}

fn with_collation_port(
    db: *mut sqlite3,
    mut port: &mut dyn CollationRegistration,
    call: impl FnOnce(),
) {
    let port = ptr::from_mut(&mut port).cast();
    let _scope = CollationScope(COLLATION_SCOPE.replace(Some((db, port))));
    call();
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_collation_needed(
    db: *mut sqlite3,
    arg: *mut c_void,
    callback: CollationNeeded,
) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("collation_needed requires a connection");
    };
    let db = CallbackArg(db.cast());
    let arg = CallbackArg(arg);
    let state = handle.lock();
    part_02::sqlite3_collation_needed(
        &state.runtime.connection().collations.needed,
        callback.map(|callback| {
            Arc::new(
                move |port: &mut dyn CollationRegistration, encoding: Encoding, name: &[u8]| {
                    let db = db.get().cast();
                    with_collation_port(db, port, || {
                        with_sql_string(name, |name| unsafe {
                            callback(arg.get(), db, encoding as c_int, name)
                        });
                    });
                },
            ) as CollationFactory
        }),
    )
    .0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_collation_needed16(
    db: *mut sqlite3,
    arg: *mut c_void,
    callback: CollationNeeded16,
) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("collation_needed16 requires a connection");
    };
    let db = CallbackArg(db.cast());
    let arg = CallbackArg(arg);
    let state = handle.lock();
    part_02::sqlite3_collation_needed16(
        &state.runtime.connection().collations.needed,
        callback.map(|callback| {
            Arc::new(
                move |port: &mut dyn CollationRegistration, encoding: Encoding, name: &[u8]| {
                    let db = db.get().cast();
                    with_collation_port(db, port, || unsafe {
                        callback(arg.get(), db, encoding as c_int, name.as_ptr().cast());
                    });
                },
            ) as CollationFactory
        }),
    )
    .0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{sqlite3_close, sqlite3_open};
    use crate::exec::sqlite3_exec;
    use crate::functions::{
        sqlite3_create_function, sqlite3_result_error, sqlite3_result_int64, sqlite3_user_data,
    };
    use crate::sqlite3::{sqlite3_context, sqlite3_value, SQLITE_CHECKPOINT_NOOP, SQLITE_UTF8};
    use crate::statement::{
        sqlite3_column_int64, sqlite3_finalize, sqlite3_prepare_v2, sqlite3_reset, sqlite3_step,
    };
    use std::ffi::CString;
    use std::sync::mpsc;
    use std::time::Duration;

    #[test]
    fn trace_v2_expands_bindings_and_reads_the_live_outer_row() {
        use crate::functions::sqlite3_value_int;
        use crate::library::sqlite3_free;
        use crate::statement::{
            sqlite3_bind_int, sqlite3_column_count, sqlite3_column_name, sqlite3_column_text,
            sqlite3_column_value, sqlite3_data_count, sqlite3_expanded_sql,
        };

        type Row = (Vec<Vec<u8>>, i64, Vec<u8>, c_int);

        #[derive(Default)]
        struct Trace {
            expanded: Option<Vec<u8>>,
            rows: Vec<Row>,
        }

        unsafe extern "C" fn trace(
            event: c_uint,
            arg: *mut c_void,
            subject: *mut c_void,
            detail: *mut c_void,
        ) -> c_int {
            let trace = unsafe { &mut *arg.cast::<Trace>() };
            let stmt = subject.cast();
            unsafe {
                if event == SQLITE_TRACE_STMT as c_uint
                    && c_bytes(detail.cast()) == Some(b"SELECT ?1 AS bound")
                {
                    let expanded = sqlite3_expanded_sql(stmt);
                    trace.expanded = c_bytes(expanded).map(<[u8]>::to_vec);
                    sqlite3_free(expanded.cast());
                } else if event == SQLITE_TRACE_ROW as c_uint {
                    let columns = (0..sqlite3_column_count(stmt))
                        .map(|column| c_bytes(sqlite3_column_name(stmt, column)).unwrap().to_vec())
                        .collect();
                    assert_eq!(sqlite3_data_count(stmt), sqlite3_column_count(stmt));
                    trace.rows.push((
                        columns,
                        sqlite3_column_int64(stmt, 0),
                        c_bytes(sqlite3_column_text(stmt, 0).cast()).unwrap().to_vec(),
                        sqlite3_value_int(sqlite3_column_value(stmt, 0)),
                    ));
                }
            }
            0
        }

        let (send, receive) = mpsc::channel();
        let worker = std::thread::spawn(move || unsafe {
            let mut db = ptr::null_mut();
            let mut stmt = ptr::null_mut();
            let mut observed = Trace::default();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), 0);
            let exec = |sql: &std::ffi::CStr| {
                assert_eq!(
                    sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut()), 0,
                );
            };
            exec(c"CREATE TABLE t(a); INSERT INTO t VALUES (17)");
            let prepare = |sql: &std::ffi::CStr, stmt: &mut _| {
                assert_eq!(sqlite3_prepare_v2(db, sql.as_ptr(), -1, stmt, ptr::null_mut()), 0);
            };
            prepare(c"SELECT * FROM t", &mut stmt);
            exec(c"ALTER TABLE t ADD COLUMN b");
            let mask = (SQLITE_TRACE_STMT | SQLITE_TRACE_ROW) as c_uint;
            assert_eq!(
                sqlite3_trace_v2(db, mask, Some(trace), ptr::from_mut(&mut observed).cast()), 0,
            );
            assert_eq!(sqlite3_step(stmt), ResultCode::ROW.0);
            assert_eq!(sqlite3_finalize(stmt), 0);
            prepare(c"SELECT ?1 AS bound", &mut stmt);
            assert_eq!(sqlite3_bind_int(stmt, 1, 42), 0);
            assert_eq!(sqlite3_step(stmt), ResultCode::ROW.0);
            assert_eq!(sqlite3_finalize(stmt), 0);
            assert_eq!(observed.expanded.as_deref(), Some(b"SELECT 42 AS bound".as_slice()));
            assert_eq!(
                observed.rows,
                [
                    (vec![b"a".to_vec(), b"b".to_vec()], 17, b"17".to_vec(), 17),
                    (vec![b"bound".to_vec()], 42, b"42".to_vec(), 42),
                ],
            );
            assert_eq!(sqlite3_close(db), 0);
            send.send(()).unwrap();
        });
        receive.recv_timeout(Duration::from_secs(10)).expect("trace hook did not finish");
        worker.join().unwrap();
    }

    #[test]
    fn trace_v2_reports_outer_metadata_and_native_nested_statements() {
        use crate::statement::{
            sqlite3_bind_parameter_count, sqlite3_column_count, sqlite3_column_name,
            sqlite3_db_handle, sqlite3_expanded_sql, sqlite3_sql,
        };
        use std::collections::HashMap;

        struct Trace {
            db: *mut sqlite3,
            select_columns: c_int,
            select_parameters: c_int,
            select_name: Option<Vec<u8>>,
            nested: HashMap<usize, Vec<u8>>,
            nested_rows: usize,
            nested_profiles: usize,
        }

        unsafe extern "C" fn trace(
            kind: c_uint,
            arg: *mut c_void,
            subject: *mut c_void,
            detail: *mut c_void,
        ) -> c_int {
            let trace = unsafe { &mut *arg.cast::<Trace>() };
            let stmt = subject.cast();
            let id = subject.addr();
            assert_eq!(unsafe { sqlite3_db_handle(stmt) }, trace.db);
            match kind as c_int {
                SQLITE_TRACE_STMT => {
                    let sql = unsafe { c_bytes(detail.cast()) }.unwrap();
                    if sql == b"SELECT ?1 AS n" {
                        trace.select_columns = unsafe { sqlite3_column_count(stmt) };
                        trace.select_parameters = unsafe { sqlite3_bind_parameter_count(stmt) };
                        trace.select_name =
                            unsafe { c_bytes(sqlite3_column_name(stmt, 0)) }.map(<[u8]>::to_vec);
                    } else if let Some(sql) = sql.strip_prefix(b"-- ") {
                        assert_eq!(unsafe { c_bytes(sqlite3_sql(stmt)) }, Some(sql));
                        let expanded = unsafe { sqlite3_expanded_sql(stmt) };
                        let expected: Vec<_> = sql
                            .split_inclusive(|&byte| byte == b'\n')
                            .flat_map(|line| b"-- ".iter().chain(line).copied())
                            .collect();
                        assert_eq!(unsafe { c_bytes(expanded) }, Some(expected.as_slice()));
                        unsafe { crate::library::sqlite3_free(expanded.cast()) };
                        trace.nested.insert(id, sql.to_vec());
                    }
                }
                SQLITE_TRACE_ROW if trace.nested.contains_key(&id) => {
                    trace.nested_rows += 1;
                }
                SQLITE_TRACE_PROFILE if trace.nested.remove(&id).is_some() => {
                    trace.nested_profiles += 1;
                }
                _ => {}
            }
            0
        }

        let (send, receive) = mpsc::channel();
        let worker = std::thread::spawn(move || unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), ResultCode::OK.0);
            assert_eq!(
                sqlite3_exec(
                    db, c"CREATE VIRTUAL TABLE docs USING fts4(body)".as_ptr(),
                    None, ptr::null_mut(), ptr::null_mut(),
                ),
                ResultCode::OK.0,
            );
            let mut trace_state = Trace {
                db, select_columns: -1, select_parameters: -1, select_name: None,
                nested: HashMap::new(), nested_rows: 0, nested_profiles: 0,
            };
            let mask = (SQLITE_TRACE_STMT | SQLITE_TRACE_ROW | SQLITE_TRACE_PROFILE) as c_uint;
            assert_eq!(
                sqlite3_trace_v2(db, mask, Some(trace), ptr::from_mut(&mut trace_state).cast()),
                ResultCode::OK.0,
            );
            for sql in [
                c"SELECT ?1 AS n",
                c"INSERT INTO docs VALUES ('trace events')",
                c"SELECT * FROM docs WHERE docs MATCH 'trace'",
            ] {
                assert_eq!(
                    sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut()),
                    ResultCode::OK.0,
                );
            }
            assert_eq!(trace_state.select_columns, 1);
            assert_eq!(trace_state.select_parameters, 1);
            assert_eq!(trace_state.select_name.as_deref(), Some(b"n".as_slice()));
            assert!(trace_state.nested_profiles > 0);
            assert!(trace_state.nested_rows > 0);
            assert_eq!(sqlite3_close(db), ResultCode::OK.0);
            send.send(()).unwrap();
        });
        receive.recv_timeout(Duration::from_secs(10)).expect("trace hook did not finish");
        worker.join().unwrap();
    }

    #[test]
    fn progress_hook_can_unregister_and_query_the_running_connection() {
        struct Hook {
            db: *mut sqlite3,
            nested_count: i64,
        }

        unsafe extern "C" fn query(arg: *mut c_void) -> c_int {
            let hook = unsafe { &mut *arg.cast::<Hook>() };
            let mut statement = ptr::null_mut();
            unsafe {
                sqlite3_progress_handler(hook.db, 0, None, ptr::null_mut());
                if sqlite3_prepare_v2(
                    hook.db,
                    c"SELECT count(*) FROM t".as_ptr(),
                    -1,
                    &mut statement,
                    ptr::null_mut(),
                ) != ResultCode::OK.0
                {
                    return 1;
                }
                if sqlite3_step(statement) == ResultCode::ROW.0 {
                    hook.nested_count = sqlite3_column_int64(statement, 0);
                }
                c_int::from(sqlite3_finalize(statement) != ResultCode::OK.0)
            }
        }

        let (send, receive) = mpsc::channel();
        let worker = std::thread::spawn(move || unsafe {
            let mut db = ptr::null_mut();
            let mut statement = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), ResultCode::OK.0);
            assert_eq!(
                sqlite3_exec(
                    db,
                    c"CREATE TABLE t(a); INSERT INTO t VALUES (1), (2), (3)".as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                ResultCode::OK.0,
            );
            assert_eq!(
                sqlite3_prepare_v2(
                    db,
                    c"SELECT sum(a) FROM t".as_ptr(),
                    -1,
                    &mut statement,
                    ptr::null_mut(),
                ),
                ResultCode::OK.0,
            );
            let mut hook = Hook { db, nested_count: -1 };
            sqlite3_progress_handler(db, 1, Some(query), ptr::from_mut(&mut hook).cast());
            assert_eq!(sqlite3_step(statement), ResultCode::ROW.0);
            assert_eq!(sqlite3_column_int64(statement, 0), 6);
            assert_eq!(hook.nested_count, 3);
            assert_eq!(sqlite3_step(statement), ResultCode::DONE.0);
            assert_eq!(sqlite3_finalize(statement), ResultCode::OK.0);
            assert_eq!(sqlite3_close(db), ResultCode::OK.0);
            send.send(()).unwrap();
        });
        receive
            .recv_timeout(Duration::from_secs(10))
            .expect("progress hook did not finish");
        worker.join().unwrap();
    }

    #[test]
    fn scalar_callback_can_run_nested_sql_on_the_same_connection() {
        use crate::statement::sqlite3_bind_int64;
        use std::ffi::CStr;

        unsafe extern "C" fn trace(arg: *mut c_void, sql: *const c_char) {
            let traces = unsafe { &mut *arg.cast::<Vec<Vec<u8>>>() };
            traces.push(unsafe { CStr::from_ptr(sql) }.to_bytes().to_vec());
        }

        unsafe extern "C" fn trace_v2(
            kind: c_uint,
            arg: *mut c_void,
            stmt: *mut c_void,
            sql: *mut c_void,
        ) -> c_int {
            assert_eq!(kind, SQLITE_TRACE_STMT as c_uint);
            unsafe {
                trace(arg, sql.cast());
                if c_bytes(sql.cast()).is_some_and(|sql| sql.starts_with(b"-- ")) {
                    let expanded = crate::statement::sqlite3_expanded_sql(stmt.cast());
                    assert_eq!(
                        c_bytes(expanded),
                        Some(b"-- SELECT sum(a) + coalesce(:inner, 0)\n-- FROM t".as_slice())
                    );
                    crate::library::sqlite3_free(expanded.cast());
                }
            }
            0
        }

        unsafe extern "C" fn sum(
            ctx: *mut sqlite3_context,
            _: c_int,
            _: *mut *mut sqlite3_value,
        ) {
            unsafe {
                let db = sqlite3_user_data(ctx).cast();
                let mut statement = ptr::null_mut();
                let rc = sqlite3_prepare_v2(
                    db,
                    c"SELECT sum(a) + coalesce(:inner, 0)\nFROM t".as_ptr(),
                    -1,
                    &mut statement,
                    ptr::null_mut(),
                );
                if rc == ResultCode::OK.0 && sqlite3_step(statement) == ResultCode::ROW.0 {
                    sqlite3_result_int64(ctx, sqlite3_column_int64(statement, 0));
                } else {
                    sqlite3_result_error(ctx, c"nested query failed".as_ptr(), -1);
                }
                sqlite3_finalize(statement);
            }
        }

        let (send, receive) = mpsc::channel();
        let worker = std::thread::spawn(move || unsafe {
            let mut db = ptr::null_mut();
            let mut statement = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), ResultCode::OK.0);
            assert_eq!(
                sqlite3_exec(
                    db,
                    c"CREATE TABLE t(a); INSERT INTO t VALUES (1), (2), (3)".as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                ResultCode::OK.0,
            );
            assert_eq!(
                sqlite3_create_function(
                    db,
                    c"nested_sum".as_ptr(),
                    0,
                    SQLITE_UTF8,
                    db.cast(),
                    Some(sum),
                    None,
                    None,
                ),
                ResultCode::OK.0,
            );
            for (legacy, outer, nested) in [
                (
                    true,
                    b"SELECT nested_sum() + a + 0 FROM t ORDER BY a".as_slice(),
                    b"-- SELECT sum(a) + coalesce(:inner, 0)\n-- FROM t".as_slice(),
                ),
                (
                    false,
                    b"SELECT nested_sum() + a + :outer FROM t ORDER BY a",
                    b"-- SELECT sum(a) + coalesce(:inner, 0)\nFROM t",
                ),
            ] {
                let mut traces: Vec<Vec<u8>> = Vec::new();
                let arg = ptr::from_mut(&mut traces).cast();
                if legacy {
                    sqlite3_trace(db, Some(trace), arg);
                } else {
                    assert_eq!(
                        sqlite3_trace_v2(db, SQLITE_TRACE_STMT as c_uint, Some(trace_v2), arg),
                        ResultCode::OK.0,
                    );
                }
                assert_eq!(
                    sqlite3_prepare_v2(
                        db,
                        c"SELECT nested_sum() + a + :outer FROM t ORDER BY a".as_ptr(),
                        -1,
                        &mut statement,
                        ptr::null_mut(),
                    ),
                    ResultCode::OK.0,
                );
                assert_eq!(sqlite3_bind_int64(statement, 1, 0), ResultCode::OK.0);
                for value in [7, 8, 9] {
                    assert_eq!(sqlite3_step(statement), ResultCode::ROW.0);
                    assert_eq!(sqlite3_column_int64(statement, 0), value);
                }
                assert_eq!(sqlite3_step(statement), ResultCode::DONE.0);
                assert_eq!(sqlite3_finalize(statement), ResultCode::OK.0);
                sqlite3_trace_v2(db, 0, None, ptr::null_mut());
                assert_eq!(traces, [outer, nested, nested, nested]);
            }
            assert_eq!(sqlite3_close(db), ResultCode::OK.0);
            send.send(()).unwrap();
        });
        receive
            .recv_timeout(Duration::from_secs(10))
            .expect("scalar callback did not finish");
        worker.join().unwrap();
    }

    #[test]
    fn wal_hook_can_checkpoint_on_the_committing_connection() {
        #[derive(Default)]
        struct Hook {
            calls: u32,
            frames: c_int,
            failure: c_int,
        }

        unsafe extern "C" fn checkpoint(
            arg: *mut c_void,
            db: *mut sqlite3,
            schema: *const c_char,
            frames: c_int,
        ) -> c_int {
            let result = unsafe {
                sqlite3_exec(
                    db,
                    c"PRAGMA wal_checkpoint".as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                )
            };
            if result != ResultCode::OK.0 {
                return result;
            }
            let (mut log, mut backfilled) = (-1, -1);
            let result = unsafe {
                sqlite3_wal_checkpoint_v2(
                    db,
                    schema,
                    SQLITE_CHECKPOINT_NOOP,
                    &mut log,
                    &mut backfilled,
                )
            };
            if result != ResultCode::OK.0 || log != frames || backfilled != frames {
                return ResultCode::ERROR.0;
            }
            let hook = unsafe { &mut *arg.cast::<Hook>() };
            hook.calls += 1;
            hook.frames = frames;
            hook.failure
        }

        let path = std::env::temp_dir().join(format!("capi-wal-hook-{}.db", std::process::id()));
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        let filename = CString::new(path.to_str().unwrap()).unwrap();
        let (send, receive) = mpsc::channel();
        let worker = std::thread::spawn(move || unsafe {
            let mut db = ptr::null_mut();
            let mut stmt = ptr::null_mut();
            assert_eq!(sqlite3_open(filename.as_ptr(), &mut db), ResultCode::OK.0);
            let exec = |sql: &std::ffi::CStr| {
                sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut())
            };
            assert_eq!(
                exec(c"PRAGMA page_size=1024; PRAGMA journal_mode=wal; \
                       PRAGMA synchronous=normal; CREATE TABLE t(x PRIMARY KEY, y)"),
                ResultCode::OK.0
            );
            let mut hook = Hook::default();
            sqlite3_wal_hook(db, Some(checkpoint), ptr::from_mut(&mut hook).cast());
            assert_eq!(exec(c"INSERT INTO t VALUES (1, 'one')"), ResultCode::OK.0);
            assert_eq!((hook.calls, hook.frames), (1, 5));

            hook.failure = ResultCode::IOERR.0;
            assert_eq!(
                sqlite3_prepare_v2(
                    db,
                    c"INSERT INTO t VALUES (2, 'two')".as_ptr(),
                    -1,
                    &mut stmt,
                    ptr::null_mut(),
                ),
                ResultCode::OK.0
            );
            assert_eq!(sqlite3_step(stmt), ResultCode::ERROR.0);
            assert_eq!(hook.calls, 2);
            assert_eq!(sqlite3_reset(stmt), ResultCode::IOERR.0);
            assert_eq!(sqlite3_finalize(stmt), ResultCode::OK.0);
            assert_eq!(exec(c"PRAGMA wal_autocheckpoint=0"), ResultCode::OK.0);
            assert!(sqlite3_wal_hook(db, None, ptr::null_mut()).is_null());
            assert_eq!(sqlite3_wal_autocheckpoint(db, 10), ResultCode::OK.0);
            assert_eq!(
                sqlite3_wal_hook(db, None, ptr::null_mut()).addr(),
                10
            );
            assert_eq!(sqlite3_close(db), ResultCode::OK.0);
            send.send(()).unwrap();
        });
        receive
            .recv_timeout(Duration::from_secs(10))
            .expect("WAL hook did not finish");
        worker.join().unwrap();
        std::fs::remove_file(path).unwrap();
    }
}
