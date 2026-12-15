use crate::connection::Handle;
use crate::library::{c_bytes, code, misuse, CallbackArg};
use crate::sqlite3::{
    sqlite3, sqlite3_rtree_geometry, sqlite3_rtree_query_info, DestructorCallback,
    RtreeGeometryCallback, RtreeQueryCallback,
};
use core::sqliteint::{DbError, DbResult, FuncDestructor, ResultCode};
use core::vdbemem::Mem;
use rtree::{CallbackUser, GeometryInput, QueryInput, QueryOutput, Within};
use std::ffi::{c_char, c_int, c_void};
use std::ptr;
use std::sync::Arc;

struct UserData {
    ptr: CallbackArg,
    destroy: Option<DestructorCallback>,
}

impl Drop for UserData {
    fn drop(&mut self) {
        if let Some(destroy) = self.destroy {
            unsafe { destroy(self.ptr.get()) };
        }
    }
}

fn user_data(user: &mut CallbackUser) -> &mut UserData {
    user.get_or_insert_with(|| {
        Box::new(UserData {
            ptr: CallbackArg(ptr::null_mut()),
            destroy: None,
        })
    })
    .downcast_mut()
    .expect("C R-tree callback user data")
}

fn scratch<T: Copy>(values: &[T]) -> DbResult<Vec<T>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(values.len())?;
    copy.extend_from_slice(values);
    Ok(copy)
}

fn callback_result(rc: c_int) -> DbResult<()> {
    if rc == ResultCode::OK.0 {
        Ok(())
    } else {
        let code = ResultCode(rc);
        Err(DbError::new(
            code,
            engine::main::part_01::sqlite3_errstr(code),
        ))
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_rtree_geometry_callback(
    db: *mut sqlite3,
    name: *const c_char,
    callback: RtreeGeometryCallback,
    context: *mut c_void,
) -> c_int {
    let (Some(handle), Some(name), Some(callback)) = (
        unsafe { Handle::get(db) },
        unsafe { c_bytes(name) },
        callback,
    ) else {
        return misuse("rtree geometry registration requires a connection, name and callback");
    };
    let context = CallbackArg(context);
    let adapter = move |input: GeometryInput<'_>, user: &mut CallbackUser| {
        let mut parameters = scratch(input.parameters)?;
        let mut coords = scratch(input.coords)?;
        let user = user_data(user);
        let mut geometry = sqlite3_rtree_geometry {
            pContext: context.get(),
            nParam: parameters.len() as c_int,
            aParam: parameters.as_mut_ptr(),
            pUser: user.ptr.get(),
            xDelUser: user.destroy,
        };
        let mut found = 0;
        let rc = unsafe {
            callback(
                &mut geometry,
                coords.len() as c_int,
                coords.as_mut_ptr(),
                &mut found,
            )
        };
        user.ptr = CallbackArg(geometry.pUser);
        user.destroy = geometry.xDelUser;
        callback_result(rc)?;
        Ok(found != 0)
    };
    code(
        handle
            .lock()
            .runtime
            .register_rtree_geometry(name, Arc::new(adapter)),
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_rtree_query_callback(
    db: *mut sqlite3,
    name: *const c_char,
    callback: RtreeQueryCallback,
    context: *mut c_void,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let context = CallbackArg(context);
    let destructor =
        destroy.map(|destroy| FuncDestructor::new(move || unsafe { destroy(context.get()) }));
    let (Some(handle), Some(name), Some(callback)) = (
        unsafe { Handle::get(db) },
        unsafe { c_bytes(name) },
        callback,
    ) else {
        return misuse("rtree query registration requires a connection, name and callback");
    };
    let adapter =
        move |input: QueryInput<'_>, user: &mut CallbackUser, output: &mut QueryOutput| {
            let mut parameters = scratch(input.geometry.parameters)?;
            let mut coords = scratch(input.geometry.coords)?;
            let mut queue = scratch(input.queue)?;
            let mut args = Vec::new();
            args.try_reserve_exact(input.geometry.sql_parameters.len())?;
            for arg in input.geometry.sql_parameters {
                let mut cell = Mem::try_from_value(&arg.value, Default::default())?;
                cell.change_encoding(arg.encoding)?;
                if arg.from_bind {
                    cell.mark_from_bind();
                }
                cell.set_subtype(arg.subtype);
                args.push(cell);
            }
            let mut argv = Vec::new();
            argv.try_reserve_exact(args.len())?;
            argv.extend(args.iter_mut().map(|cell| ptr::from_mut(cell).cast()));
            let user = user_data(user);
            let mut info = sqlite3_rtree_query_info {
                pContext: context.get(),
                nParam: parameters.len() as c_int,
                aParam: parameters.as_mut_ptr(),
                pUser: user.ptr.get(),
                xDelUser: user.destroy,
                aCoord: coords.as_mut_ptr(),
                anQueue: queue.as_mut_ptr(),
                nCoord: coords.len() as c_int,
                iLevel: input.level as c_int,
                mxLevel: input.max_level as c_int,
                iRowid: input.rowid.unwrap_or_default(),
                rParentScore: input.parent_score,
                eParentWithin: input.parent_within as c_int,
                eWithin: output.within as c_int,
                rScore: output.score,
                apSqlParam: argv.as_mut_ptr(),
            };
            let rc = unsafe { callback(&mut info) };
            user.ptr = CallbackArg(info.pUser);
            user.destroy = info.xDelUser;
            callback_result(rc)?;
            output.within = match info.eWithin {
                0 => Within::Not,
                1 => Within::Partly,
                2 => Within::Fully,
                _ => {
                    return Err(DbError::new(
                        ResultCode::ERROR,
                        "invalid R-tree containment",
                    ))
                }
            };
            output.score = info.rScore;
            Ok(())
        };
    code(
        handle
            .lock()
            .runtime
            .register_rtree_query(name, Arc::new(adapter), destructor),
    )
}
