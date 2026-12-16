//! C virtual-table modules live in the same registry as native modules.

use super::{with_callback_access, with_callback_runtime, CallbackRuntime, Handle};
use crate::functions::{function_step, with_result_context};
use crate::library::{c_bytes, code, log, misuse, sqlite3_free, terminated, CallbackArg};
use crate::sqlite3::*;
use compiler::whereint::VtabPlanAttempt;
use compiler::{VtabConstraintUse, VtabPlan, VtabPlanRequest};
use core::sqliteint::{
    ConflictAction, DbError, DbResult, Encoding, FuncDef, FunctionImplementation, ResultCode,
    SavepointOp, VirtualTableId, SQLITE_FUNC_ADAPTER_SCOPED,
};
use core::vdbemem::Mem;
use engine::main::part_01::sqlite3_errstr;
use engine::virtual_tables::{
    RuntimeVtabCursor, RuntimeVtabFilterHost, RuntimeVtabModule, RuntimeVtabTable,
};
use engine::vtab::{self, Constructor, VtabCall, VtabMethods, VtabRegistration};
use engine::ConnectionRuntime;
use std::borrow::Cow;
use std::cell::{Cell, RefCell, RefMut};
use std::ffi::{c_char, c_int, c_void};
use std::num::NonZeroU32;
use std::ptr;
use std::sync::{Arc, Mutex};
use vm::exec::exit::AbortError;

struct Text(*mut c_char);

impl Text {
    fn copy(&self) -> DbResult<Option<Vec<u8>>> {
        unsafe { c_bytes(self.0) }.map(copy_bytes).transpose()
    }
}

impl Drop for Text {
    fn drop(&mut self) {
        unsafe { sqlite3_free(self.0.cast()) };
    }
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(bytes.len())?;
    buffer.extend_from_slice(bytes);
    Ok(buffer)
}

fn status(rc: c_int, message: Option<Vec<u8>>) -> DbResult<()> {
    let rc = ResultCode(rc);
    if rc == ResultCode::OK {
        Ok(())
    } else {
        Err(message.map_or_else(
            || DbError::new(rc, sqlite3_errstr(rc)),
            |message| DbError::from_bytes(rc, message),
        ))
    }
}

fn required<T>(method: Option<T>) -> DbResult<T> {
    method.ok_or_else(|| DbError::new(ResultCode::ERROR, "missing virtual-table callback"))
}

fn array<T>(length: usize) -> DbResult<Vec<T>> {
    let mut result = Vec::new();
    result.try_reserve_exact(length)?;
    Ok(result)
}

#[derive(Clone, Copy)]
struct Module {
    db: CallbackArg,
    arg: CallbackArg,
    module: CallbackArg,
}

impl Module {
    fn db(self) -> *mut sqlite3 {
        self.db.get().cast()
    }

    fn pointer(self) -> *const sqlite3_module {
        self.module.get().cast()
    }

    fn invoke<T>(self, runtime: &mut ConnectionRuntime, call: impl FnOnce() -> T) -> T {
        unsafe { with_callback_runtime(self.db(), runtime, call) }
    }
}

impl RuntimeVtabModule for Module {
    fn construct(
        &self,
        runtime: &mut ConnectionRuntime,
        _: VirtualTableId,
        create: bool,
        arguments: &[&[u8]],
    ) -> DbResult<Arc<dyn RuntimeVtabTable>> {
        let module = self.pointer();
        let constructor = required(unsafe {
            if create {
                (*module).xCreate
            } else {
                (*module).xConnect
            }
        })?;
        let mut strings = array(arguments.len())?;
        for value in arguments {
            strings.push(terminated(value)?);
        }
        let mut argv = array(strings.len())?;
        argv.extend(strings.iter().map(|value| value.as_ptr().cast::<c_char>()));
        let schema = terminated(arguments[1])?;
        let name = terminated(arguments[2])?;
        let (mut output, mut message) = (ptr::null_mut(), ptr::null_mut());
        let rc = self.invoke(runtime, || unsafe {
            constructor(
                self.db(),
                self.arg.get(),
                argv.len() as c_int,
                argv.as_ptr(),
                &mut output,
                &mut message,
            )
        });
        let message = Text(message);
        status(
            rc,
            if rc == SQLITE_OK {
                None
            } else {
                message.copy()?
            },
        )?;
        if output.is_null() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "virtual-table constructor returned no instance",
            ));
        }
        unsafe {
            output.write(sqlite3_vtab {
                pModule: module,
                nRef: 0,
                zErrMsg: ptr::null_mut(),
            });
        }
        Ok(Arc::new(Table {
            module: *self,
            table: CallbackArg(output.cast()),
            schema,
            name: Arc::new(Mutex::new(name)),
        }))
    }

    fn shadow_name(&self, suffix: &[u8]) -> bool {
        let module = self.pointer();
        if unsafe { (*module).iVersion } < 3 {
            return false;
        }
        let Some(shadow_name) = (unsafe { (*module).xShadowName }) else {
            return false;
        };
        match terminated(suffix) {
            Ok(suffix) => unsafe { shadow_name(suffix.as_ptr().cast()) != 0 },
            Err(error) => {
                log(error.code, error.message_bytes());
                false
            }
        }
    }
}

#[derive(Clone)]
struct Table {
    module: Module,
    table: CallbackArg,
    schema: Vec<u8>,
    name: MutexName,
}

type MutexName = Arc<Mutex<Vec<u8>>>;

impl Table {
    fn pointer(&self) -> *mut sqlite3_vtab {
        self.table.get().cast()
    }

    fn finish(&self, rc: c_int) -> DbResult<()> {
        let message = self.take_message();
        status(
            rc,
            if rc == SQLITE_OK {
                None
            } else {
                message.copy()?
            },
        )
    }

    fn take_message(&self) -> Text {
        Text(unsafe { std::mem::replace(&mut (*self.pointer()).zErrMsg, ptr::null_mut()) })
    }

    fn plan(
        &self,
        runtime: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
        attempt: Option<&VtabPlanAttempt<'_>>,
    ) -> DbResult<VtabPlan> {
        let callback = required(unsafe { (*self.module.pointer()).xBestIndex })?;
        let mut constraints = array(request.constraints.len())?;
        let mut usage = array(request.constraints.len())?;
        let mut order = array(request.order_by.len())?;
        for (index, item) in request.constraints.iter().enumerate() {
            constraints.push(sqlite3_index_constraint {
                iColumn: item.column,
                op: item.op,
                usable: u8::from(item.usable),
                iTermOffset: index as c_int,
            });
            usage.push(sqlite3_index_constraint_usage {
                argvIndex: 0,
                omit: 0,
            });
        }
        order.extend(request.order_by.iter().map(|item| sqlite3_index_orderby {
            iColumn: item.column,
            desc: u8::from(item.descending),
        }));
        let mut info = sqlite3_index_info {
            nConstraint: constraints.len() as c_int,
            aConstraint: constraints.as_mut_ptr(),
            nOrderBy: order.len() as c_int,
            aOrderBy: order.as_mut_ptr(),
            aConstraintUsage: usage.as_mut_ptr(),
            idxNum: 0,
            idxStr: ptr::null_mut(),
            needToFreeIdxStr: 0,
            orderByConsumed: 0,
            estimatedCost: f64::MAX / 2.0,
            estimatedRows: 25,
            idxFlags: 0,
            colUsed: request.columns_used,
        };
        let info_ptr = ptr::from_mut(&mut info);
        let mut metadata = array(constraints.len())?;
        metadata.resize_with(constraints.len(), ConstraintMetadata::default);
        let frame = PlanFrame {
            db: self.module.db(),
            info: info_ptr,
            request,
            attempt,
            metadata: RefCell::new(metadata),
            previous: PLAN.get(),
        };
        let rc = {
            let _restore = RestorePlan(PLAN.replace(ptr::from_ref(&frame).cast()));
            self.module
                .invoke(runtime, || unsafe { callback(self.pointer(), info_ptr) })
        };
        let _owned_index = (info.needToFreeIdxStr != 0).then(|| Text(info.idxStr));
        self.finish(rc)?;
        let index_string = unsafe { c_bytes(info.idxStr) }
            .map(copy_bytes)
            .transpose()?;
        let mut selected = array(usage.len())?;
        for item in usage {
            selected.push(VtabConstraintUse {
                argument: u32::try_from(item.argvIndex).ok().and_then(NonZeroU32::new),
                omit: item.omit != 0,
                all_in: false,
            });
        }
        Ok(VtabPlan {
            usage: selected,
            index_number: info.idxNum,
            index_string: index_string.map(Vec::into_boxed_slice),
            order_consumed: info.orderByConsumed != 0,
            estimated_cost: info.estimatedCost,
            estimated_rows: info.estimatedRows,
            unique: info.idxFlags & SQLITE_INDEX_SCAN_UNIQUE != 0,
            explain_index_hex: info.idxFlags & SQLITE_INDEX_SCAN_HEX != 0,
        })
    }

    fn find_function(
        &self,
        runtime: &mut ConnectionRuntime,
        name: &[u8],
        arity: i16,
    ) -> DbResult<(c_int, SqlFunction, CallbackArg)> {
        let (mut function, mut arg) = (None, ptr::null_mut());
        let Some(find) = (unsafe { (*self.module.pointer()).xFindFunction }) else {
            return Ok((0, function, CallbackArg(arg)));
        };
        let name = terminated(name)?;
        let op = self.module.invoke(runtime, || unsafe {
            find(
                self.pointer(),
                arity.into(),
                name.as_ptr().cast(),
                &mut function,
                &mut arg,
            )
        });
        Ok((op, function, CallbackArg(arg)))
    }
}

impl RuntimeVtabTable for Table {
    fn best_index(
        &self,
        runtime: &mut ConnectionRuntime,
        request: &VtabPlanRequest<'_>,
    ) -> DbResult<VtabPlan> {
        self.plan(runtime, request, None)
    }

    fn best_index_scoped(
        &self,
        runtime: &mut ConnectionRuntime,
        attempt: &VtabPlanAttempt<'_>,
    ) -> DbResult<VtabPlan> {
        self.plan(runtime, attempt.request(), Some(attempt))
    }

    fn open(&self, runtime: &mut ConnectionRuntime) -> DbResult<Box<dyn RuntimeVtabCursor>> {
        let module = self.module.pointer();
        let open = required(unsafe { (*module).xOpen })?;
        required(unsafe { (*module).xEof })?;
        required(unsafe { (*module).xClose })?;
        let mut cursor = ptr::null_mut();
        let rc = self
            .module
            .invoke(runtime, || unsafe { open(self.pointer(), &mut cursor) });
        self.finish(rc)?;
        if cursor.is_null() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "virtual-table xOpen returned no cursor",
            ));
        }
        unsafe { (*cursor).pVtab = self.pointer() };
        Ok(Box::new(Cursor {
            table: self.clone(),
            cursor: CallbackArg(cursor.cast()),
        }))
    }

    fn lifecycle(&self, runtime: &mut ConnectionRuntime, call: VtabCall) -> DbResult<()> {
        let module = self.module.pointer();
        let table = self.pointer();
        match call {
            VtabCall::Savepoint(op, index) => {
                let callback = unsafe {
                    if (*module).iVersion < 2 {
                        None
                    } else {
                        match op {
                            SavepointOp::Begin => (*module).xSavepoint,
                            SavepointOp::Release => (*module).xRelease,
                            SavepointOp::Rollback => (*module).xRollbackTo,
                        }
                    }
                };
                callback.map_or(Ok(()), |call| {
                    self.finish(
                        self.module
                            .invoke(runtime, || unsafe { call(table, index) }),
                    )
                })
            }
            VtabCall::Disconnect | VtabCall::Destroy => {
                let callback = required(unsafe {
                    if call == VtabCall::Destroy {
                        (*module).xDestroy
                    } else {
                        (*module).xDisconnect
                    }
                })?;
                drop(self.take_message());
                let rc = self.module.invoke(runtime, || unsafe { callback(table) });
                if call == VtabCall::Destroy && rc != SQLITE_OK {
                    self.finish(rc)
                } else {
                    status(rc, None)
                }
            }
            call => {
                let callback = unsafe {
                    match call {
                        VtabCall::Begin => (*module).xBegin,
                        VtabCall::Sync => (*module).xSync,
                        VtabCall::Commit => (*module).xCommit,
                        VtabCall::Rollback => (*module).xRollback,
                        _ => unreachable!("other lifecycle callbacks handled above"),
                    }
                };
                callback.map_or(Ok(()), |call| {
                    self.finish(self.module.invoke(runtime, || unsafe { call(table) }))
                })
            }
        }
    }

    fn sync(&self, runtime: &mut ConnectionRuntime) -> (DbResult<()>, Option<Cow<'static, [u8]>>) {
        let Some(sync) = (unsafe { (*self.module.pointer()).xSync }) else {
            return (Ok(()), None);
        };
        let rc = self
            .module
            .invoke(runtime, || unsafe { sync(self.pointer()) });
        match self.take_message().copy() {
            Ok(message) => (status(rc, None), message.map(Cow::Owned)),
            Err(error) => (Err(error), None),
        }
    }

    fn supports_rename(&self) -> bool {
        unsafe { (*self.module.pointer()).xRename.is_some() }
    }

    fn rename(&self, runtime: &mut ConnectionRuntime, name: &[u8]) -> DbResult<()> {
        let rename = required(unsafe { (*self.module.pointer()).xRename })?;
        let name = terminated(name)?;
        self.finish(self.module.invoke(runtime, || unsafe {
            rename(self.pointer(), name.as_ptr().cast())
        }))?;
        *self.name.lock().expect("virtual table name") = name;
        Ok(())
    }

    fn supports_integrity(&self) -> bool {
        let module = self.module.pointer();
        unsafe { (*module).iVersion >= 4 && (*module).xIntegrity.is_some() }
    }

    fn integrity(&self, runtime: &mut ConnectionRuntime, flags: i32) -> DbResult<Option<Vec<u8>>> {
        let integrity = required(unsafe { (*self.module.pointer()).xIntegrity })?;
        let name = copy_bytes(&self.name.lock().expect("virtual table name"))?;
        let mut message = ptr::null_mut();
        let rc = self.module.invoke(runtime, || unsafe {
            integrity(
                self.pointer(),
                self.schema.as_ptr().cast(),
                name.as_ptr().cast(),
                flags,
                &mut message,
            )
        });
        let message = Text(message);
        status(rc, None)?;
        message.copy()
    }

    fn update(
        &self,
        runtime: &mut ConnectionRuntime,
        args: &mut [Mem<'static>],
        _: ConflictAction,
    ) -> Result<i64, AbortError> {
        let update = required(unsafe { (*self.module.pointer()).xUpdate })?;
        let mut argv = values(args)?;
        let mut rowid = 0;
        let rc = self.module.invoke(runtime, || unsafe {
            update(
                self.pointer(),
                argv.len() as c_int,
                argv.as_mut_ptr(),
                &mut rowid,
            )
        });
        let message = self.take_message();
        if rc != SQLITE_OK {
            let code = ResultCode(rc);
            return Err(match message.copy()? {
                Some(message) => AbortError::Diagnostic(DbError::from_bytes(code, message)),
                None => AbortError::Code(code),
            });
        }
        Ok(rowid)
    }

    fn function(
        &self,
        runtime: &mut ConnectionRuntime,
        name: &[u8],
        arity: i16,
    ) -> DbResult<Option<FuncDef>> {
        let (found, callback, arg) = self.find_function(runtime, name, arity)?;
        if found == 0 {
            return Ok(None);
        }
        let callback = required(callback)?;
        Ok(Some(FuncDef {
            name: Arc::from(copy_bytes(name)?),
            arity,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32 | SQLITE_FUNC_ADAPTER_SCOPED,
            implementation: FunctionImplementation::Scalar(function_step(
                callback,
                arg,
                self.module.db,
            )),
            destructor: None,
        }))
    }

    fn function_constraint(
        &self,
        runtime: &mut ConnectionRuntime,
        name: &[u8],
        arity: i16,
    ) -> DbResult<i32> {
        self.find_function(runtime, name, arity)
            .map(|(op, _, _)| op)
    }
}

fn values(args: &mut [Mem<'static>]) -> DbResult<Vec<*mut sqlite3_value>> {
    let mut pointers = array(args.len())?;
    pointers.extend(args.iter_mut().map(|value| ptr::from_mut(value).cast()));
    Ok(pointers)
}

struct Cursor {
    table: Table,
    cursor: CallbackArg,
}

impl Cursor {
    fn pointer(&self) -> *mut sqlite3_vtab_cursor {
        self.cursor.get().cast()
    }

    fn run_filter(
        &mut self,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
        invoke: impl FnOnce(*mut Mem<'static>, usize, &mut dyn FnMut() -> c_int) -> c_int,
    ) -> DbResult<()> {
        let filter = required(unsafe { (*self.table.module.pointer()).xFilter })?;
        let plan = plan.map(terminated).transpose()?;
        let plan = plan
            .as_ref()
            .map_or(ptr::null(), |text| text.as_ptr().cast());
        let mut argv = values(args)?;
        let base = argv.first().copied().unwrap_or(ptr::null_mut()).cast();
        let rc = invoke(base, argv.len(), &mut || unsafe {
            filter(
                self.pointer(),
                index,
                plan,
                argv.len() as c_int,
                argv.as_mut_ptr(),
            )
        });
        self.table.finish(rc)
    }
}

impl RuntimeVtabCursor for Cursor {
    fn filter(
        &mut self,
        runtime: &mut ConnectionRuntime,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let module = self.table.module;
        self.run_filter(index, plan, args, |_, _, call| module.invoke(runtime, call))
    }

    fn filter_with_in(
        &mut self,
        host: &mut dyn RuntimeVtabFilterHost,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        let mut output = array(args.len())?;
        output.resize_with(args.len(), || None);
        let db = self.table.module.db();
        self.run_filter(index, plan, args, |args, count, call| {
            let frame = FilterFrame {
                host: RefCell::new(host),
                output: RefCell::new(output),
                args,
                count,
                previous: FILTER.get(),
            };
            let _restore = RestoreFilter(FILTER.replace(ptr::from_ref(&frame).cast()));
            unsafe { with_callback_access(db, &frame, call) }
        })
    }

    fn next(&mut self, runtime: &mut ConnectionRuntime) -> DbResult<()> {
        let next = required(unsafe { (*self.table.module.pointer()).xNext })?;
        self.table.finish(
            self.table
                .module
                .invoke(runtime, || unsafe { next(self.pointer()) }),
        )
    }

    fn eof(&self) -> bool {
        let eof = unsafe { (*self.table.module.pointer()).xEof }.expect("registered xEof");
        unsafe { eof(self.pointer()) != 0 }
    }

    fn column(
        &mut self,
        runtime: &mut ConnectionRuntime,
        column: i32,
        no_change: bool,
        output: &mut Mem<'static>,
    ) -> DbResult<()> {
        let call = required(unsafe { (*self.table.module.pointer()).xColumn })?;
        let module = self.table.module;
        output.call_virtual_column(|context| {
            let rc = module.invoke(runtime, || {
                with_result_context(
                    context,
                    CallbackArg(ptr::null_mut()),
                    module.db,
                    no_change,
                    |ctx| unsafe { call(self.pointer(), ctx, column) },
                )
            });
            self.table.finish(rc)
        })
    }

    fn rowid(&mut self, runtime: &mut ConnectionRuntime) -> DbResult<i64> {
        let rowid = required(unsafe { (*self.table.module.pointer()).xRowid })?;
        let mut result = 0;
        self.table.finish(
            self.table
                .module
                .invoke(runtime, || unsafe { rowid(self.pointer(), &mut result) }),
        )?;
        Ok(result)
    }

    fn close(self: Box<Self>, runtime: &mut ConnectionRuntime) -> DbResult<()> {
        let close = required(unsafe { (*self.table.module.pointer()).xClose })?;
        self.table.finish(
            self.table
                .module
                .invoke(runtime, || unsafe { close(self.pointer()) }),
        )
    }
}

#[derive(Default)]
struct ConstraintMetadata {
    rhs: Option<Box<Mem<'static>>>,
    collation: Option<Vec<u8>>,
}

struct PlanFrame<'a> {
    db: *mut sqlite3,
    info: *mut sqlite3_index_info,
    request: &'a VtabPlanRequest<'a>,
    attempt: Option<&'a VtabPlanAttempt<'a>>,
    metadata: RefCell<Vec<ConstraintMetadata>>,
    previous: *const (),
}

thread_local! {
    static PLAN: Cell<*const ()> = const { Cell::new(ptr::null()) };
    static FILTER: Cell<*const ()> = const { Cell::new(ptr::null()) };
}

struct FilterFrame<'a> {
    host: RefCell<&'a mut dyn RuntimeVtabFilterHost>,
    output: RefCell<Vec<Option<Box<Mem<'static>>>>>,
    args: *mut Mem<'static>,
    count: usize,
    previous: *const (),
}

impl CallbackRuntime for FilterFrame<'_> {
    fn borrow_runtime(&self) -> RefMut<'_, ConnectionRuntime> {
        RefMut::map(self.host.borrow_mut(), |host| host.runtime())
    }
}

struct RestoreFilter(*const ());

impl Drop for RestoreFilter {
    fn drop(&mut self) {
        FILTER.set(self.0);
    }
}

struct RestorePlan(*const ());

impl Drop for RestorePlan {
    fn drop(&mut self) {
        PLAN.set(self.0);
    }
}

fn with_plan<T>(info: *mut sqlite3_index_info, run: impl FnOnce(&PlanFrame<'_>) -> T) -> Option<T> {
    let mut current = PLAN.get();
    while let Some(frame) = unsafe { current.cast::<PlanFrame<'_>>().as_ref() } {
        if frame.info == info {
            return Some(run(frame));
        }
        current = frame.previous;
    }
    None
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_rhs_value(
    info: *mut sqlite3_index_info,
    constraint: c_int,
    output: *mut *mut sqlite3_value,
) -> c_int {
    let Some(output) = (unsafe { output.as_mut() }) else {
        return misuse("vtab_rhs_value requires an output pointer");
    };
    *output = ptr::null_mut();
    with_plan(info, |frame| {
        let Ok(index) = usize::try_from(constraint) else {
            return misuse("invalid xBestIndex constraint");
        };
        let Some(entry) = frame.request.constraints.get(index) else {
            return misuse("invalid xBestIndex constraint");
        };
        let result: DbResult<Option<*mut sqlite3_value>> = (|| {
            if let Some(value) = frame.metadata.borrow_mut()[index].rhs.as_deref_mut() {
                return Ok(Some(ptr::from_mut(value).cast()));
            }
            let rhs = match frame.attempt {
                Some(attempt) => attempt.rhs_value(index)?,
                None => entry.rhs,
            };
            let Some(rhs) = rhs else { return Ok(None) };
            let mut cell = Box::<Mem>::default();
            cell.copy_from(&rhs.copy_cell()?)?;
            let value = ptr::from_mut(&mut *cell).cast();
            frame.metadata.borrow_mut()[index].rhs = Some(cell);
            Ok(Some(value))
        })();
        match result {
            Ok(Some(value)) => {
                *output = value;
                SQLITE_OK
            }
            Ok(None) => SQLITE_NOTFOUND,
            Err(error) => error.code.0,
        }
    })
    .unwrap_or_else(|| misuse("vtab_rhs_value requires an active xBestIndex call"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_collation(
    info: *mut sqlite3_index_info,
    constraint: c_int,
) -> *const c_char {
    with_plan(info, |frame| {
        let Ok(index) = usize::try_from(constraint) else {
            return ptr::null();
        };
        if let Some(name) = frame
            .metadata
            .borrow()
            .get(index)
            .and_then(|slot| slot.collation.as_ref())
        {
            return name.as_ptr().cast();
        }
        let result: DbResult<Option<Vec<u8>>> = (|| {
            let Some(attempt) = frame.attempt else {
                return Ok(None);
            };
            let db = unsafe { Handle::get(frame.db) }.expect("active virtual table connection");
            let name = attempt.collation(index, &mut *db.lock().runtime)?;
            name.map(terminated).transpose()
        })();
        match result {
            Ok(Some(name)) => {
                let result = name.as_ptr().cast();
                frame.metadata.borrow_mut()[index].collation = Some(name);
                result
            }
            Ok(None) => ptr::null(),
            Err(error) => {
                log(error.code, error.message_bytes());
                ptr::null()
            }
        }
    })
    .unwrap_or(ptr::null())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_distinct(info: *mut sqlite3_index_info) -> c_int {
    with_plan(info, |frame| frame.request.distinct as c_int).unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_in(
    info: *mut sqlite3_index_info,
    constraint: c_int,
    handle: c_int,
) -> c_int {
    let Ok(constraint) = usize::try_from(constraint) else {
        return 0;
    };
    c_int::from(
        with_plan(info, |frame| {
            frame.attempt.is_some_and(|attempt| {
                attempt.in_constraint(constraint, (handle >= 0).then_some(handle != 0))
            })
        })
        .unwrap_or(false),
    )
}

unsafe fn vtab_in_value(
    value: *mut sqlite3_value,
    output: *mut *mut sqlite3_value,
    first: bool,
) -> c_int {
    let Some(output) = (unsafe { output.as_mut() }) else {
        return misuse("vtab_in requires an output pointer");
    };
    *output = ptr::null_mut();
    if value.is_null() {
        return misuse("vtab_in requires an argument");
    }
    let mut current = FILTER.get();
    while let Some(frame) = unsafe { current.cast::<FilterFrame<'_>>().as_ref() } {
        let Some(index) =
            (0..frame.count).find(|&index| frame.args.wrapping_add(index).cast() == value)
        else {
            current = frame.previous;
            continue;
        };
        let argument = unsafe { &*value.cast::<Mem<'static>>() };
        let mut cells = frame.output.borrow_mut();
        let cell = cells[index].get_or_insert_with(Box::default);
        return match frame.host.borrow_mut().in_value(argument, first, cell) {
            Ok(true) => {
                *output = ptr::from_mut(&mut **cell).cast();
                SQLITE_OK
            }
            Ok(false) => SQLITE_DONE,
            Err(error) => error.code.0,
        };
    }
    SQLITE_ERROR
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_in_first(
    value: *mut sqlite3_value,
    output: *mut *mut sqlite3_value,
) -> c_int {
    unsafe { vtab_in_value(value, output, true) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_in_next(
    value: *mut sqlite3_value,
    output: *mut *mut sqlite3_value,
) -> c_int {
    unsafe { vtab_in_value(value, output, false) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vtab_on_conflict(db: *mut sqlite3) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("vtab_on_conflict requires a connection");
    };
    vtab::sqlite3_vtab_on_conflict(&*db.lock().runtime).unwrap_or_else(|error| error.code.0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_declare_vtab(db: *mut sqlite3, sql: *const c_char) -> c_int {
    let (Some(db), Some(sql)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(sql) }) else {
        return misuse("declare_vtab requires a connection and SQL");
    };
    code(db.lock().runtime.declare_virtual_table(sql))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_drop_modules(db: *mut sqlite3, keep: *mut *const c_char) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("drop_modules requires a connection");
    };
    let result = (|| {
        let mut names = Vec::new();
        if !keep.is_null() {
            let mut next = keep;
            while let Some(name) = unsafe { c_bytes(next.read()) } {
                names.try_reserve(1)?;
                names.push(name);
                next = unsafe { next.add(1) };
            }
        }
        vtab::sqlite3_drop_modules(&mut *db.lock().runtime, &names)
    })();
    code(result)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_module(
    db: *mut sqlite3,
    name: *const c_char,
    module: *const sqlite3_module,
    arg: *mut c_void,
) -> c_int {
    unsafe { sqlite3_create_module_v2(db, name, module, arg, None) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_module_v2(
    db: *mut sqlite3,
    name: *const c_char,
    module: *const sqlite3_module,
    arg: *mut c_void,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let arg = CallbackArg(arg);
    let destructor = arg.destructor(destroy);
    let (Some(handle), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        return misuse("create_module requires a connection and module name");
    };
    let registration = if module.is_null() {
        None
    } else {
        let methods = unsafe {
            let version = (*module).iVersion;
            let constructor = match ((*module).xCreate, (*module).xConnect) {
                (None, _) => Constructor::ConnectOnly,
                (Some(create), Some(connect)) if std::ptr::fn_addr_eq(create, connect) => {
                    Constructor::Shared
                }
                _ => Constructor::Separate,
            };
            VtabMethods {
                version,
                constructor,
                update: (*module).xUpdate.is_some(),
                destroy: (*module).xDestroy.is_some(),
                begin: (*module).xBegin.is_some(),
                sync: (*module).xSync.is_some(),
                commit: (*module).xCommit.is_some(),
                rollback: (*module).xRollback.is_some(),
                savepoint: version >= 2 && (*module).xSavepoint.is_some(),
                release: version >= 2 && (*module).xRelease.is_some(),
                rollback_to: version >= 2 && (*module).xRollbackTo.is_some(),
            }
        };
        Some(VtabRegistration {
            callbacks: Arc::new(Module {
                db: CallbackArg(db.cast()),
                arg,
                module: CallbackArg(module.cast_mut().cast()),
            }) as Arc<dyn RuntimeVtabModule>,
            methods,
            destructor,
        })
    };
    code(
        handle
            .lock()
            .runtime
            .register_virtual_table_module(name, registration),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sqlite3ext::SQLITE3_APIS;

    #[repr(C)]
    struct Scan {
        base: sqlite3_vtab_cursor,
        values: Vec<i64>,
        position: usize,
    }

    unsafe extern "C" fn connect(
        db: *mut sqlite3,
        _: *mut c_void,
        argc: c_int,
        argv: *const *const c_char,
        table: *mut *mut sqlite3_vtab,
        _: *mut *mut c_char,
    ) -> c_int {
        unsafe {
            assert_eq!(argc, 3);
            assert_eq!(c_bytes(argv.read()), Some(b"c_scan".as_slice()));
            assert_eq!(
                SQLITE3_APIS.vtab_config.unwrap()(db, SQLITE_VTAB_INNOCUOUS),
                SQLITE_OK
            );
            let rc = SQLITE3_APIS.declare_vtab.unwrap()(db, c"CREATE TABLE x(v INTEGER)".as_ptr());
            if rc == SQLITE_OK {
                table.write(Box::into_raw(Box::new(sqlite3_vtab {
                    pModule: ptr::null(),
                    nRef: 0,
                    zErrMsg: ptr::null_mut(),
                })));
            }
            rc
        }
    }

    unsafe extern "C" fn disconnect(table: *mut sqlite3_vtab) -> c_int {
        drop(unsafe { Box::from_raw(table) });
        SQLITE_OK
    }

    unsafe extern "C" fn best_index(_: *mut sqlite3_vtab, info: *mut sqlite3_index_info) -> c_int {
        unsafe {
            for index in 0..(*info).nConstraint {
                let constraint = &*(*info).aConstraint.add(index as usize);
                if constraint.op != SQLITE_INDEX_CONSTRAINT_EQ as u8 || constraint.usable == 0 {
                    continue;
                }
                assert_eq!(
                    c_bytes(SQLITE3_APIS.vtab_collation.unwrap()(info, index)),
                    Some(b"BINARY".as_slice())
                );
                let mut rhs = ptr::null_mut();
                if SQLITE3_APIS.vtab_in.unwrap()(info, index, 1) != 0 {
                    (*info).idxNum = 2;
                } else {
                    assert_eq!(
                        SQLITE3_APIS.vtab_rhs_value.unwrap()(info, index, &mut rhs),
                        SQLITE_OK
                    );
                    assert_eq!(sqlite3_value_int64(rhs), 37);
                    let mut again = ptr::null_mut();
                    assert_eq!(
                        SQLITE3_APIS.vtab_rhs_value.unwrap()(info, index, &mut again),
                        SQLITE_OK
                    );
                    assert_eq!(again, rhs);
                    (*info).idxNum = 1;
                }
                (*info).aConstraintUsage.add(index as usize).write(
                    sqlite3_index_constraint_usage {
                        argvIndex: 1,
                        omit: 1,
                    },
                );
                (*info).estimatedCost = 1.0;
                (*info).estimatedRows = 1;
                break;
            }
        }
        SQLITE_OK
    }

    unsafe extern "C" fn open(_: *mut sqlite3_vtab, out: *mut *mut sqlite3_vtab_cursor) -> c_int {
        unsafe {
            out.write(
                Box::into_raw(Box::new(Scan {
                    base: sqlite3_vtab_cursor {
                        pVtab: ptr::null_mut(),
                    },
                    values: Vec::new(),
                    position: 0,
                }))
                .cast(),
            )
        };
        SQLITE_OK
    }

    unsafe extern "C" fn close(cursor: *mut sqlite3_vtab_cursor) -> c_int {
        drop(unsafe { Box::from_raw(cursor.cast::<Scan>()) });
        SQLITE_OK
    }

    unsafe extern "C" fn filter(
        cursor: *mut sqlite3_vtab_cursor,
        index: c_int,
        _: *const c_char,
        argc: c_int,
        argv: *mut *mut sqlite3_value,
    ) -> c_int {
        let scan = unsafe { &mut *cursor.cast::<Scan>() };
        scan.values.clear();
        scan.position = 0;
        if index != 0 {
            assert_eq!(argc, 1);
            let arg = unsafe { argv.read() };
            if index == 1 {
                scan.values.push(unsafe { sqlite3_value_int64(arg) });
            } else {
                let mut value = ptr::null_mut();
                let mut rc = unsafe { SQLITE3_APIS.vtab_in_first.unwrap()(arg, &mut value) };
                while rc == SQLITE_OK {
                    scan.values.push(unsafe { sqlite3_value_int64(value) });
                    rc = unsafe { SQLITE3_APIS.vtab_in_next.unwrap()(arg, &mut value) };
                }
                assert!(value.is_null());
                if rc != SQLITE_DONE {
                    return rc;
                }
            }
        }
        SQLITE_OK
    }

    unsafe extern "C" fn next(cursor: *mut sqlite3_vtab_cursor) -> c_int {
        unsafe { (*cursor.cast::<Scan>()).position += 1 };
        SQLITE_OK
    }

    unsafe extern "C" fn eof(cursor: *mut sqlite3_vtab_cursor) -> c_int {
        let scan = unsafe { &*cursor.cast::<Scan>() };
        c_int::from(scan.position >= scan.values.len())
    }

    unsafe extern "C" fn column(
        cursor: *mut sqlite3_vtab_cursor,
        output: *mut sqlite3_context,
        _: c_int,
    ) -> c_int {
        let scan = unsafe { &*cursor.cast::<Scan>() };
        unsafe { sqlite3_result_int64(output, scan.values[scan.position]) };
        SQLITE_OK
    }

    thread_local! {
        static INTEGRITY_CODE: Cell<c_int> = const { Cell::new(SQLITE_OK) };
    }

    unsafe extern "C" fn integrity(
        _: *mut sqlite3_vtab,
        _: *const c_char,
        _: *const c_char,
        _: c_int,
        report: *mut *mut c_char,
    ) -> c_int {
        let text = crate::library::alloc_string(b"virtual integrity report");
        assert!(!text.is_null());
        unsafe { report.write(text) };
        INTEGRITY_CODE.get()
    }

    const SCAN_MODULE: sqlite3_module = sqlite3_module {
        iVersion: 4,
        xCreate: Some(connect),
        xConnect: Some(connect),
        xBestIndex: Some(best_index),
        xDisconnect: Some(disconnect),
        xDestroy: Some(disconnect),
        xOpen: Some(open),
        xClose: Some(close),
        xFilter: Some(filter),
        xNext: Some(next),
        xEof: Some(eof),
        xColumn: Some(column),
        xRowid: None,
        xUpdate: None,
        xBegin: None,
        xSync: None,
        xCommit: None,
        xRollback: None,
        xFindFunction: None,
        xRename: None,
        xSavepoint: None,
        xRelease: None,
        xRollbackTo: None,
        xShadowName: None,
        xIntegrity: Some(integrity),
    };

    unsafe extern "C" fn nocase_best_index(
        _: *mut sqlite3_vtab,
        info: *mut sqlite3_index_info,
    ) -> c_int {
        unsafe {
            for index in 0..(*info).nConstraint {
                let constraint = &*(*info).aConstraint.add(index as usize);
                if constraint.op != SQLITE_INDEX_CONSTRAINT_EQ as u8 || constraint.usable == 0 {
                    continue;
                }
                if c_bytes(SQLITE3_APIS.vtab_collation.unwrap()(info, index))
                    != Some(b"NOCASE".as_slice())
                {
                    return SQLITE_ERROR;
                }
                (*info).aConstraintUsage.add(index as usize).write(
                    sqlite3_index_constraint_usage {
                        argvIndex: 1,
                        omit: 0,
                    },
                );
                (*info).idxNum = 1;
                (*info).estimatedCost = 1.0;
                (*info).estimatedRows = 1;
                return SQLITE_OK;
            }
        }
        SQLITE_CONSTRAINT
    }

    #[test]
    fn xbestindex_resolves_transient_column_collations() {
        let module = sqlite3_module {
            xBestIndex: Some(nocase_best_index),
            ..SCAN_MODULE
        };
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(
                SQLITE3_APIS.create_module_v2.unwrap()(
                    db,
                    c"c_scan".as_ptr(),
                    &module,
                    ptr::null_mut(),
                    None,
                ),
                SQLITE_OK
            );
            assert_eq!(
                sqlite3_exec(
                    db,
                    c"CREATE TABLE stored(x COLLATE NOCASE); INSERT INTO stored VALUES(37)"
                        .as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                SQLITE_OK
            );
            for query in [
                c"SELECT v FROM stored CROSS JOIN c_scan ON stored.x = c_scan.v",
                c"WITH c(x) AS MATERIALIZED (SELECT 37 COLLATE NOCASE)
                  SELECT v FROM c CROSS JOIN c_scan ON c.x = c_scan.v",
            ] {
                let mut stmt = ptr::null_mut();
                let rc = sqlite3_prepare_v2(db, query.as_ptr(), -1, &mut stmt, ptr::null_mut());
                assert_eq!(
                    rc,
                    SQLITE_OK,
                    "{query:?}: {:?}",
                    c_bytes(sqlite3_errmsg(db))
                );
                assert_eq!(sqlite3_step(stmt), SQLITE_ROW);
                assert_eq!(sqlite3_column_int64(stmt, 0), 37);
                assert_eq!(sqlite3_step(stmt), SQLITE_DONE);
                assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            }
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn c_module_negotiates_constraints_and_executes_through_extension_slots() {
        let module = SCAN_MODULE;
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(
                SQLITE3_APIS.create_module_v2.unwrap()(
                    db,
                    c"c_scan".as_ptr(),
                    &module,
                    ptr::null_mut(),
                    None
                ),
                SQLITE_OK
            );
            for (query, expected) in [
                (c"SELECT v FROM c_scan WHERE v=37", &[37][..]),
                (
                    c"SELECT v FROM c_scan WHERE v IN (17,5) ORDER BY v",
                    &[5, 17][..],
                ),
            ] {
                let mut stmt = ptr::null_mut();
                let rc = sqlite3_prepare_v2(db, query.as_ptr(), -1, &mut stmt, ptr::null_mut());
                assert_eq!(rc, SQLITE_OK, "{:?}", c_bytes(sqlite3_errmsg(db)));
                for &value in expected {
                    assert_eq!(sqlite3_step(stmt), SQLITE_ROW);
                    assert_eq!(sqlite3_column_int64(stmt, 0), value);
                }
                assert_eq!(sqlite3_step(stmt), SQLITE_DONE);
                assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            }
            assert_eq!(sqlite3_exec(db, c"CREATE VIRTUAL TABLE check_probe USING c_scan".as_ptr(),
                None, ptr::null_mut(), ptr::null_mut()), SQLITE_OK);
            let mut stmt = ptr::null_mut();
            let sql = c"PRAGMA integrity_check";
            assert_eq!(sqlite3_prepare_v2(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()), SQLITE_OK);
            assert_eq!(sqlite3_step(stmt), SQLITE_ROW);
            assert_eq!(c_bytes(sqlite3_column_text(stmt, 0).cast()), Some(b"virtual integrity report".as_slice()));
            assert_eq!(sqlite3_step(stmt), SQLITE_DONE);
            assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            INTEGRITY_CODE.set(SQLITE_IOERR);
            assert_eq!(sqlite3_prepare_v2(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()), SQLITE_OK);
            assert_eq!(sqlite3_step(stmt), SQLITE_IOERR);
            assert_eq!(c_bytes(sqlite3_errmsg(db)), Some(b"disk I/O error".as_slice()));
            assert_eq!(sqlite3_finalize(stmt), SQLITE_IOERR);
            INTEGRITY_CODE.set(SQLITE_OK);
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }
}
