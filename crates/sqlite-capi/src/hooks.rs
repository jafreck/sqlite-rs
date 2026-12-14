use crate::connection::Handle;
use crate::library::{c_bytes, code, misuse, terminated, CallbackArg};
use crate::sqlite3::{sqlite3, DestructorCallback, SQLITE_DELETE, SQLITE_INSERT, SQLITE_UPDATE};
use crate::sqlite3ext::{Authorizer, BusyHandler, Compare, Profile, Progress, Trace, UpdateHook};
use core::sqliteint::{
    AuthorizerDecision, AuthorizerRequest, ChangeOp, CollationComparator, ResultCode, UpdateEvent,
};
use engine::main::part_01 as main;
use std::ffi::{c_char, c_int, c_void};
use std::ptr;
use std::sync::Arc;

#[derive(Default)]
pub(super) struct HookArgs {
    commit: Option<CallbackArg>,
    rollback: Option<CallbackArg>,
    update: Option<CallbackArg>,
    trace: Option<CallbackArg>,
    profile: Option<CallbackArg>,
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
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("progress_handler requires a connection");
        return;
    };
    main::sqlite3_progress_handler(
        db.lock().runtime.connection_mut(),
        instructions,
        progress(callback, CallbackArg(arg)),
    );
}

fn replace_arg(slot: &mut Option<CallbackArg>, arg: CallbackArg) -> *mut c_void {
    slot.replace(arg).map_or(ptr::null_mut(), CallbackArg::get)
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
    replace_arg(&mut state.hooks.commit, arg)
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
    replace_arg(&mut state.hooks.rollback, arg)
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
                let op = match event.op {
                    ChangeOp::Delete => SQLITE_DELETE,
                    ChangeOp::Insert => SQLITE_INSERT,
                    ChangeOp::Update => SQLITE_UPDATE,
                };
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
    replace_arg(&mut state.hooks.update, arg)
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
    replace_arg(&mut state.hooks.trace, arg)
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
    replace_arg(&mut state.hooks.profile, arg)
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
    let (Some(db), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        return misuse("create_collation requires a connection and name");
    };
    let arg = CallbackArg(arg);
    main::sqlite3_create_collation(
        db.lock().runtime.connection_mut(),
        name,
        encoding,
        compare.map(|compare| {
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
        }),
    )
    .0
}
