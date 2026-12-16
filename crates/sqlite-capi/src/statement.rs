//! C statement handles retain their native connection through finalization.

use super::connection::Handle;
use super::library::{
    alloc_string, c_bytes, c_utf16, code, import_temp_directory, log, misuse,
    publish_temp_directory, terminated, CallbackArg,
};
use super::sqlite3::{
    sqlite3, sqlite3_destructor_type, sqlite3_stmt, sqlite3_value, Destructor, DestructorCallback,
    SQLITE_DONE, SQLITE_NULL, SQLITE_OK, SQLITE_ROW, SQLITE_STMTSTATUS_AUTOINDEX,
    SQLITE_STMTSTATUS_FILTER_HIT, SQLITE_STMTSTATUS_FILTER_MISS, SQLITE_STMTSTATUS_FULLSCAN_STEP,
    SQLITE_STMTSTATUS_MEMUSED, SQLITE_STMTSTATUS_REPREPARE, SQLITE_STMTSTATUS_RUN,
    SQLITE_STMTSTATUS_SORT, SQLITE_STMTSTATUS_VM_STEP, SQLITE_TRACE_PROFILE, SQLITE_TRACE_ROW,
    SQLITE_UTF16, SQLITE_UTF16BE, SQLITE_UTF16LE, SQLITE_UTF8, SQLITE_UTF8_ZT,
};
use super::sqlite3ext::TraceV2;
use core::sqliteint::{
    DbError, DbResult, Encoding, FuncDestructor, ResultCode, StatementId, StepOutcome, Value,
    SQLITE_UTF16NATIVE,
};
use core::vdbemem::{ByteLength, ByteSource, Mem, ValueRef};
use engine::main::part_01::sqlite3_set_errmsg;
use engine::ConnectionRuntime;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::ffi::{c_char, c_double, c_int, c_uchar, c_uint, c_void, CStr};
use std::mem::ManuallyDrop;
use std::ops::Deref;
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::{Arc, Mutex};
use vm::vdbeapi::{InputBytes, Statement, StatementHost, TextEncoding};
use vm::vdbeaux::part_01::ReadyStatement;
use vm::vdbeint::ColumnNameSlot;
use vm::{Instruction, Opcode, ProgramBuilder, ProgramLayout, VmState};

pub(super) struct HandleStmt {
    db: Arc<Handle>,
    pub(super) id: StatementId,
    sql: Option<Vec<u8>>,
    parameter_count: c_int,
    parameter_names: Vec<(c_int, Vec<u8>)>,
    columns: AtomicI32,
    readonly: AtomicBool,
    explain: AtomicI32,
    strings: Mutex<StatementStrings>,
    file_control_row: Mutex<HashMap<c_int, Box<Mem<'static>>>>,
    trace_only: bool,
    nested_trace_limit: Option<u32>,
}

pub(super) struct OwnedStmt(NonNull<HandleStmt>);

impl OwnedStmt {
    pub(super) fn new(db: Arc<Handle>, id: StatementId, runtime: &ConnectionRuntime) -> DbResult<Self> {
        let statement = runtime.statement(id)?;
        let sql = statement.sql().map(terminated).transpose()?;
        // Reprepare recompiles the same SQL, so parameter metadata is invariant.
        let parameter_count = statement.parameter_count() as c_int;
        let mut parameter_names = Vec::new();
        for index in 1..=parameter_count {
            if let Some(name) = statement.parameter_name(index) {
                parameter_names.try_reserve(1)?;
                parameter_names.push((index, terminated(name)?));
            }
        }
        let mut statements = db.statements.lock().expect("C statement list");
        statements.try_reserve(1)?;
        let handle = Box::new(HandleStmt {
            db: Arc::clone(&db),
            id,
            sql,
            parameter_count,
            parameter_names,
            columns: AtomicI32::new(statement.column_count() as c_int),
            readonly: AtomicBool::new(statement.readonly()),
            explain: AtomicI32::new(statement.is_explain()),
            strings: Mutex::default(),
            file_control_row: Mutex::default(),
            trace_only: false,
            nested_trace_limit: None,
        });
        let pointer = NonNull::from(Box::leak(handle));
        statements.push(CallbackArg(pointer.as_ptr().cast()));
        Ok(Self(pointer))
    }

    fn into_raw(self) -> *mut sqlite3_stmt {
        ManuallyDrop::new(self).0.as_ptr().cast()
    }
}

impl Deref for OwnedStmt {
    type Target = HandleStmt;

    fn deref(&self) -> &HandleStmt {
        unsafe { self.0.as_ref() }
    }
}

impl Drop for OwnedStmt {
    fn drop(&mut self) {
        let mut statements = self.db.statements.lock().expect("C statement list");
        let index = statements
            .iter()
            .position(|entry| entry.get() == self.0.as_ptr().cast())
            .expect("registered C statement");
        statements.remove(index);
        drop(statements);
        drop(unsafe { Box::from_raw(self.0.as_ptr()) });
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum ColumnString {
    Name,
    Name16,
    DeclaredType,
    DeclaredType16,
}

impl ColumnString {
    fn slot(self) -> ColumnNameSlot {
        match self {
            Self::Name | Self::Name16 => ColumnNameSlot::Name,
            Self::DeclaredType | Self::DeclaredType16 => ColumnNameSlot::DeclaredType,
        }
    }

    fn utf16(self) -> bool {
        matches!(self, Self::Name16 | Self::DeclaredType16)
    }
}

type ColumnKey = (c_int, ColumnString);

thread_local! {
    static TRACED: Cell<*const TraceFrame> = const { Cell::new(ptr::null()) };
    static NULL_COLUMN: RefCell<core::vdbemem::Mem<'static>> = RefCell::default();
    static BINDING_RELEASES: RefCell<Option<BindingReleases>> = const { RefCell::new(None) };
}

#[derive(Default)]
struct BindingReleases(Option<Box<BindingRelease>>);

struct BindingRelease {
    arg: CallbackArg,
    call: DestructorCallback,
    next: Option<Box<Self>>,
}

fn binding_destructor(arg: CallbackArg, call: DestructorCallback) -> FuncDestructor {
    // Allocate the queue node when binding, not when clearing the bindings.
    let node = Box::new(BindingRelease { arg, call, next: None });
    FuncDestructor::new(move || {
        let run = BINDING_RELEASES.with(|releases| {
            let mut releases = releases.borrow_mut();
            let mut node = node;
            if let Some(releases) = releases.as_mut() {
                node.next = releases.0.take();
                releases.0 = Some(node);
                None
            } else {
                Some(node)
            }
        });
        if let Some(node) = run {
            unsafe { (node.call)(node.arg.get()) };
        }
    })
}

impl BindingReleases {
    fn defer<T>(run: impl FnOnce() -> T) -> T {
        let previous = BINDING_RELEASES.replace(Some(Self::default()));
        let result = run();
        let releases = BINDING_RELEASES.replace(previous).expect("binding release queue");
        releases.run();
        result
    }

    fn run(self) {
        // Binding operations visit slots in index order; preserve destructor order.
        let (mut pending, mut ordered) = (self.0, None);
        while let Some(mut node) = pending {
            pending = node.next.take();
            node.next = ordered;
            ordered = Some(node);
        }
        while let Some(mut node) = ordered {
            ordered = node.next.take();
            unsafe { (node.call)(node.arg.get()) };
        }
    }
}

struct TraceFrame {
    outer: *const HandleStmt,
    columns: c_int,
    event: Cell<c_int>,
    expanded: DbResult<Option<Vec<u8>>>,
    length_limit: u32,
    row: Cell<Option<RowTrace>>,
    nested: RefCell<HashMap<u32, Box<HandleStmt>>>,
    previous: *const Self,
}

type RowTrace = (unsafe extern "C" fn(c_uint, *mut c_void, *mut c_void, *mut c_void) -> c_int, CallbackArg);

pub(super) fn defer_trace_row(
    db: *mut sqlite3,
    id: StatementId,
    callback: TraceV2,
    arg: CallbackArg,
) -> bool {
    let Some(frame) = (unsafe { TRACED.get().as_ref() }) else {
        return false;
    };
    let outer = unsafe { &*frame.outer };
    if outer.id != id || Arc::as_ptr(&outer.db).cast_mut().cast() != db {
        return false;
    }
    frame.row.set(callback.map(|call| (call, arg)));
    true
}

pub(super) fn with_traced_statement(
    db: *mut sqlite3,
    id: StatementId,
    sql: Option<&[u8]>,
    event: c_int,
    callback: impl FnOnce(*mut c_void),
) {
    let mut current = TRACED.get();
    let new_handle = |length_limit: Option<u32>| HandleStmt {
        // The trace hook runs while its C connection still has a live owner.
        db: unsafe { Handle::retain(db) },
        id,
        sql: sql.and_then(|sql| {
            terminated(sql.strip_prefix(b"-- ").unwrap_or(sql))
                .inspect_err(|error| super::library::log(error.code, error.message_bytes()))
                .ok()
        }),
        parameter_count: 0,
        parameter_names: Vec::new(),
        columns: AtomicI32::new(0),
        readonly: AtomicBool::new(false),
        explain: AtomicI32::new(0),
        strings: Mutex::default(),
        file_control_row: Mutex::default(),
        trace_only: true,
        nested_trace_limit: length_limit.filter(|_| sql.is_some_and(|sql| sql.starts_with(b"-- "))),
    };
    while let Some(frame) = unsafe { current.as_ref() } {
        let outer = unsafe { &*frame.outer };
        if Arc::as_ptr(&outer.db).cast_mut().cast() == db {
            if outer.id == id {
                struct RestoreEvent<'a>(&'a Cell<c_int>, c_int);
                impl Drop for RestoreEvent<'_> {
                    fn drop(&mut self) {
                        self.0.set(self.1);
                    }
                }
                let _restore = RestoreEvent(&frame.event, frame.event.replace(event));
                callback(frame.outer.cast_mut().cast());
                return;
            }
            let mut nested = frame.nested.borrow_mut();
            if !nested.contains_key(&id.0) && nested.try_reserve(1).is_err() {
                drop(nested);
                super::library::log(ResultCode::NOMEM, b"cannot retain nested trace handle");
                break;
            }
            let stmt = ptr::from_ref(
                &**nested
                    .entry(id.0)
                    .or_insert_with(|| Box::new(new_handle(Some(frame.length_limit)))),
            );
            drop(nested);
            callback(stmt.cast_mut().cast());
            if event == SQLITE_TRACE_PROFILE {
                frame.nested.borrow_mut().remove(&id.0);
            }
            return;
        }
        current = frame.previous;
    }
    let stmt = new_handle(None);
    callback(ptr::from_ref(&stmt).cast_mut().cast());
}

#[derive(Default)]
struct StatementStrings {
    reprepare: u32,
    buffers: HashMap<ColumnKey, StatementString>,
    columns_cached: bool,
}

pub(super) struct FileControlStatement {
    pub(super) id: StatementId,
    data_count: c_int,
    busy: bool,
    counters: [c_int; FILE_CONTROL_COUNTERS.len()],
}

const FILE_CONTROL_COUNTERS: [c_int; 9] = [
    SQLITE_STMTSTATUS_FULLSCAN_STEP,
    SQLITE_STMTSTATUS_SORT,
    SQLITE_STMTSTATUS_AUTOINDEX,
    SQLITE_STMTSTATUS_VM_STEP,
    SQLITE_STMTSTATUS_REPREPARE,
    SQLITE_STMTSTATUS_RUN,
    SQLITE_STMTSTATUS_FILTER_MISS,
    SQLITE_STMTSTATUS_FILTER_HIT,
    SQLITE_STMTSTATUS_MEMUSED,
];

enum StatementString {
    Utf8(Vec<u8>),
    Utf16(Vec<u16>),
}

impl StatementString {
    fn pointer(&self) -> *const c_char {
        match self {
            Self::Utf8(bytes) => bytes.as_ptr().cast(),
            Self::Utf16(units) => units.as_ptr().cast(),
        }
    }
}

impl StatementStrings {
    fn clear_columns(&mut self) {
        self.buffers.clear();
        self.columns_cached = false;
    }

    fn sync_reprepare(&mut self, statement: &Statement) {
        let reprepare = statement.code.reprepare_count();
        if self.reprepare != reprepare {
            self.clear_columns();
            self.reprepare = reprepare;
        }
    }

    fn get(&self, key: ColumnKey) -> *const c_char {
        self.buffers
            .get(&key)
            .map_or(ptr::null(), StatementString::pointer)
    }

    fn load(&mut self, statement: &Statement, key: ColumnKey) -> DbResult<*const c_char> {
        if let Some(buffer) = self.buffers.get(&key) {
            return Ok(buffer.pointer());
        }
        let (index, kind) = key;
        let buffer = if kind.utf16() {
            let Some(bytes) = statement.column_name16(index, kind.slot())? else {
                return Ok(ptr::null());
            };
            let (pairs, remainder) = bytes.as_chunks::<2>();
            debug_assert!(remainder.is_empty());
            let mut units = Vec::new();
            units.try_reserve_exact(pairs.len() + 1)?;
            units.extend(pairs.iter().copied().map(u16::from_ne_bytes));
            units.push(0);
            StatementString::Utf16(units)
        } else {
            let Some(bytes) = statement.column_name(index, kind.slot()) else {
                return Ok(ptr::null());
            };
            StatementString::Utf8(terminated(bytes)?)
        };
        let text = buffer.pointer();
        self.buffers.try_reserve(1)?;
        self.buffers.insert(key, buffer);
        Ok(text)
    }

    fn cache_columns(&mut self, statement: &Statement, columns: c_int) -> DbResult<()> {
        self.sync_reprepare(statement);
        if !self.columns_cached {
            for index in 0..columns {
                for kind in [
                    ColumnString::Name,
                    ColumnString::Name16,
                    ColumnString::DeclaredType,
                    ColumnString::DeclaredType16,
                ] {
                    self.load(statement, (index, kind))?;
                }
            }
            self.columns_cached = true;
        }
        Ok(())
    }
}

pub(super) fn snapshot_file_control_statements(
    db: &Handle,
    runtime: &mut ConnectionRuntime,
) -> DbResult<Vec<FileControlStatement>> {
    let handles = db.statements.lock().expect("C statement list");
    let mut snapshot = Vec::new();
    snapshot.try_reserve_exact(handles.len())?;
    for handle in handles.iter() {
        // The list guard keeps these handles alive through the snapshot.
        let stmt = unsafe { &*handle.get().cast::<HandleStmt>() };
        if runtime.statement(stmt.id).is_ok() {
            let counters = runtime.with_statement(stmt.id, |native, _| {
                let mut counters = [0; FILE_CONTROL_COUNTERS.len()];
                for (value, selector) in counters.iter_mut().zip(FILE_CONTROL_COUNTERS) {
                    *value = native.status(selector, false)?;
                }
                Ok(counters)
            })?;
            let native = runtime.statement(stmt.id)?;
            let columns = native.column_count() as c_int;
            let data_count = if native.borrow_column_value(0).is_ok() { columns } else { 0 };
            snapshot.push(FileControlStatement {
                id: stmt.id,
                data_count,
                busy: native.busy(),
                counters,
            });
        }
    }
    Ok(snapshot)
}

impl HandleStmt {
    fn clear_file_control_row(&self) {
        self.file_control_row.lock().expect("C yielded row").clear();
    }

    fn with_file_control_cell<T>(
        &self,
        column: c_int,
        read: impl FnOnce(&mut Mem<'static>) -> DbResult<T>,
    ) -> Option<T> {
        let count = self.db.with_file_control_statement(self.id, |stmt| stmt.data_count)?;
        if !(0..count).contains(&column) {
            return None;
        }
        self.db.with_file_control_runtime(|runtime| {
            let mut row = self.file_control_row.lock().expect("C yielded row");
            if !row.contains_key(&column) {
                row.try_reserve(1)?;
                let source = runtime.statement(self.id)?.borrow_column_value(column as usize)?;
                let source = source.copy_cell()?;
                let mut cell = Mem::default();
                match source.value_ref()? {
                    ValueRef::Blob { prefix, zero_tail, .. } if zero_tail != 0 => {
                        let mut bytes = Vec::new();
                        bytes.try_reserve_exact(prefix.len())?;
                        bytes.extend_from_slice(prefix);
                        cell.set_value(Value::BlobWithZeros { prefix: bytes, tail: zero_tail });
                        cell.set_subtype(source.subtype());
                        if source.is_from_bind() {
                            cell.mark_from_bind();
                        }
                    }
                    _ => cell.copy_from(&source)?,
                }
                // Keep C pointers to values and conversions stable until step/reset.
                row.insert(column, Box::new(cell));
            }
            read(row.get_mut(&column).expect("cached file-control cell"))
        })?
            .inspect_err(|error| log(error.code, error.message_bytes()))
            .ok()
    }

    pub(super) fn with_trace<T>(&self, run: impl FnOnce(&mut ConnectionRuntime) -> T) -> T {
        let mut state = self.db.lock();
        struct Restore(*const TraceFrame);
        impl Drop for Restore {
            fn drop(&mut self) {
                TRACED.set(self.0);
            }
        }
        // The engine takes the running statement out of its slot before tracing.
        let trace_mask = self.db.hooks.lock().expect("C hook arguments").statement_trace;
        let columns = state.runtime.statement(self.id).map_or(0, |stmt| {
            let columns = stmt.column_count() as c_int;
            if trace_mask != 0 {
                let result = self.strings
                    .lock()
                    .expect("C statement metadata")
                    .cache_columns(stmt, columns);
                if let Err(error) = result {
                    super::library::log(error.code, error.message_bytes());
                }
            }
            columns
        });
        let length_limit = state.runtime.connection().limits[0] as u32;
        let previous = TRACED.get();
        let expanded = if trace_mask & (super::sqlite3::SQLITE_TRACE_STMT | SQLITE_TRACE_PROFILE) != 0 {
            let mut depth = 1;
            let mut current = previous;
            while let Some(frame) = unsafe { current.as_ref() } {
                if Arc::ptr_eq(&unsafe { &*frame.outer }.db, &self.db) {
                    depth += 1;
                }
                current = frame.previous;
            }
            state.runtime.statement(self.id).and_then(|stmt| stmt.expanded_sql(depth, length_limit))
        } else {
            Ok(None)
        };
        let frame = TraceFrame {
            outer: self,
            columns,
            event: Cell::new(0),
            expanded,
            length_limit,
            row: Cell::new(None),
            nested: RefCell::default(),
            previous,
        };
        let result = {
            let _restore = Restore(TRACED.replace(&frame));
            run(&mut state.runtime)
        };
        if let Ok(stmt) = state.runtime.statement(self.id) {
            self.columns
                .store(stmt.column_count() as c_int, Ordering::Relaxed);
            self.readonly.store(stmt.readonly(), Ordering::Relaxed);
        }
        // ResultRow immediately yields to this caller. The live row, including
        // any replacement program, is now back in the statement slot.
        drop(state);
        if let Some((callback, arg)) = frame.row.get() {
            unsafe {
                callback(SQLITE_TRACE_ROW as c_uint, arg.get(), frame.outer.cast_mut().cast(), ptr::null_mut());
            }
        }
        result
    }

    fn with_binding_runtime<T>(&self, run: impl FnOnce(&mut ConnectionRuntime) -> T) -> T {
        let db = Arc::clone(&self.db);
        // Keep admission while foreign destructors run without a runtime borrow.
        let _admission = db.admit();
        BindingReleases::defer(|| run(&mut db.lock().runtime))
    }

    fn with_bindings(
        &self,
        run: impl FnOnce(&mut Statement, &mut dyn StatementHost) -> DbResult<()>,
    ) -> c_int {
        code(self.with_binding_runtime(|runtime| runtime.with_statement(self.id, run)))
    }

    pub(super) fn step(&self) -> DbResult<StepOutcome> {
        let _admission = self.db.admit();
        self.clear_file_control_row();
        let result = self.with_trace(|runtime| {
            let previous = import_temp_directory();
            let result = runtime.step_before_wal(self.id);
            publish_temp_directory(previous.as_deref());
            result
        })?;
        if let Some(outcome) = result {
            return Ok(outcome);
        }

        let mut index = 0;
        let mut failure = None;
        loop {
            let callback = self
                .db
                .lock()
                .runtime
                .next_step_wal_callback(&mut index, failure.is_none());
            match callback {
                Ok(Some(callback)) => failure = callback().err().map(|error| error.code),
                Ok(None) => break,
                Err(error) => failure = failure.or(Some(error.code)),
            }
        }
        self.with_trace(|runtime| runtime.finish_step_wal(self.id, failure))?;
        Ok(StepOutcome::Done)
    }

    /// A non-null pointer must be a live C statement allocated by prepare.
    unsafe fn get<'a>(stmt: *mut sqlite3_stmt) -> Option<&'a Self> {
        unsafe { stmt.cast::<Self>().as_ref() }
    }

    fn trace_frame(&self) -> Option<&TraceFrame> {
        let mut current = TRACED.get();
        while let Some(frame) = unsafe { current.as_ref() } {
            if ptr::eq(frame.outer, self) {
                return Some(frame);
            }
            current = frame.previous;
        }
        None
    }

    fn traced_metadata(&self) -> Option<(c_int, c_int)> {
        self.trace_frame().map(|frame| (frame.columns, frame.event.get()))
    }

    fn column_string(&self, key: ColumnKey) -> *const c_char {
        if self.trace_only {
            return ptr::null();
        }
        if self.traced_metadata().is_some() {
            return self.strings.lock().expect("C statement metadata").get(key);
        }
        if let Some(text) = self.db.with_file_control_runtime(|runtime| {
            let statement = runtime.statement(self.id)?;
            let mut strings = self.strings.lock().expect("C statement metadata");
            strings.sync_reprepare(statement);
            strings.load(statement, key)
        }) {
            return text.inspect_err(|error| log(error.code, error.message_bytes())).unwrap_or(ptr::null());
        }
        let mut state = self.db.lock();
        let Ok(statement) = state.runtime.statement(self.id) else {
            return ptr::null();
        };
        let mut strings = self.strings.lock().expect("C statement metadata");
        strings.sync_reprepare(statement);
        match strings.load(statement, key) {
            Ok(text) => text,
            Err(error) => {
                sqlite3_set_errmsg(state.runtime.connection_mut(), error.code, None);
                ptr::null()
            }
        }
    }
}

unsafe fn prepare(
    db: *mut sqlite3,
    sql: *const c_char,
    size: c_int,
    flags: Option<c_uint>,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_char,
) -> c_int {
    unsafe { prepare_encoded(db, sql.cast(), size, flags, stmt, tail.cast(), false) }
}

unsafe fn prepare_encoded(
    db: *mut sqlite3,
    sql: *const c_void,
    size: c_int,
    flags: Option<c_uint>,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_void,
    utf16: bool,
) -> c_int {
    if stmt.is_null() {
        return misuse("prepare requires a statement output pointer");
    }
    unsafe { stmt.write(ptr::null_mut()) };
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("prepare requires a connection");
    };
    let bytes = if sql.is_null() {
        None
    } else if size >= 0 {
        Some(unsafe { slice::from_raw_parts(sql.cast(), size as usize) })
    } else if utf16 {
        unsafe { c_utf16(sql) }
    } else {
        unsafe { c_bytes(sql.cast()) }
    };
    let mut state = handle.lock();
    let previous = import_temp_directory();
    let result = match (utf16, flags) {
        (false, None) => state.runtime.prepare(bytes, size),
        (false, Some(flags)) => state.runtime.prepare_v3(bytes, size, flags),
        (true, None) => state.runtime.prepare16(bytes, size),
        (true, Some(flags)) => state.runtime.prepare16_v3(bytes, size, flags),
    };
    let offset = match &result {
        Ok(prepared) => Some(prepared.tail),
        Err(error) => error.tail,
    };
    if !tail.is_null() && !sql.is_null() {
        if let Some(offset) = offset {
            debug_assert!(bytes.is_some_and(|bytes| offset <= bytes.len()));
            unsafe { tail.write(sql.cast::<u8>().add(offset).cast()) };
        }
    }
    publish_temp_directory(previous.as_deref());
    match result {
        Ok(prepared) => {
            if let Some(id) = prepared.statement {
                let handle = match OwnedStmt::new(unsafe { Handle::retain(db) }, id, &state.runtime) {
                    Ok(handle) => handle,
                    Err(error) => {
                        let _ = state.runtime.finalize(id);
                        sqlite3_set_errmsg(state.runtime.connection_mut(), error.code, Some(error.message_bytes()));
                        return error.code.0;
                    }
                };
                unsafe { stmt.write(handle.into_raw()) };
            }
            SQLITE_OK
        }
        Err(error) => error.error.code.0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_prepare(
    db: *mut sqlite3,
    sql: *const c_char,
    size: c_int,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_char,
) -> c_int {
    unsafe { prepare(db, sql, size, None, stmt, tail) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_prepare_v2(
    db: *mut sqlite3,
    sql: *const c_char,
    size: c_int,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_char,
) -> c_int {
    unsafe { prepare(db, sql, size, Some(0), stmt, tail) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_prepare_v3(
    db: *mut sqlite3,
    sql: *const c_char,
    size: c_int,
    flags: c_uint,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_char,
) -> c_int {
    unsafe { prepare(db, sql, size, Some(flags), stmt, tail) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_prepare16(
    db: *mut sqlite3,
    sql: *const c_void,
    size: c_int,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_void,
) -> c_int {
    unsafe { prepare_encoded(db, sql, size, None, stmt, tail, true) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_prepare16_v2(
    db: *mut sqlite3,
    sql: *const c_void,
    size: c_int,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_void,
) -> c_int {
    unsafe { sqlite3_prepare16_v3(db, sql, size, 0, stmt, tail) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_prepare16_v3(
    db: *mut sqlite3,
    sql: *const c_void,
    size: c_int,
    flags: c_uint,
    stmt: *mut *mut sqlite3_stmt,
    tail: *mut *const c_void,
) -> c_int {
    unsafe { prepare_encoded(db, sql, size, Some(flags), stmt, tail, true) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_handle(stmt: *mut sqlite3_stmt) -> *mut sqlite3 {
    unsafe { HandleStmt::get(stmt) }.map_or(ptr::null_mut(), |stmt| {
        Arc::as_ptr(&stmt.db).cast_mut().cast()
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_next_stmt(
    db: *mut sqlite3,
    stmt: *mut sqlite3_stmt,
) -> *mut sqlite3_stmt {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("next_stmt requires a connection");
        return ptr::null_mut();
    };
    let _admission = db.admit();
    let statements = db.statements.lock().expect("C statement list");
    let mut newest_first = statements.iter().rev();
    if !stmt.is_null() && !newest_first.any(|entry| entry.get() == stmt.cast()) {
        return ptr::null_mut();
    }
    newest_first.next().map_or(ptr::null_mut(), |entry| entry.get().cast())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_stmt_readonly(stmt: *mut sqlite3_stmt) -> c_int {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return 1;
    };
    if stmt.trace_only {
        misuse("read-only metadata is unavailable for a nested trace handle");
        return 0;
    }
    stmt.readonly.load(Ordering::Relaxed).into()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_stmt_isexplain(stmt: *mut sqlite3_stmt) -> c_int {
    unsafe { HandleStmt::get(stmt) }.map_or(0, |stmt| stmt.explain.load(Ordering::Relaxed))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_stmt_explain(stmt: *mut sqlite3_stmt, mode: c_int) -> c_int {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return misuse("stmt_explain requires a prepared statement");
    };
    if stmt.trace_only {
        return misuse("cannot change EXPLAIN mode on a nested trace handle");
    }
    if stmt.trace_frame().is_some() {
        return if mode == stmt.explain.load(Ordering::Relaxed) {
            SQLITE_OK
        } else if (0..=2).contains(&mode) {
            ResultCode::BUSY.0
        } else {
            ResultCode::ERROR.0
        };
    }
    code(stmt.db.lock().runtime.with_statement(stmt.id, |native, host| {
        let old_mode = native.is_explain();
        let include_triggers = host.trigger_eqp();
        native.explain(host, mode, include_triggers)?;
        if native.is_explain() != old_mode {
            stmt.clear_file_control_row();
            stmt.explain.store(native.is_explain(), Ordering::Relaxed);
            stmt.columns
                .store(native.column_count() as c_int, Ordering::Relaxed);
            stmt.readonly.store(native.readonly(), Ordering::Relaxed);
            stmt.strings.lock().expect("C statement metadata").clear_columns();
        }
        Ok(())
    }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_step(stmt: *mut sqlite3_stmt) -> c_int {
    let Some(handle) = (unsafe { HandleStmt::get(stmt) }) else {
        return misuse("step requires a prepared statement");
    };
    if handle.trace_only {
        return misuse("cannot step a nested trace handle");
    }
    match handle.step() {
        Ok(StepOutcome::Row) => SQLITE_ROW,
        Ok(StepOutcome::Done) => SQLITE_DONE,
        Err(error) => error.code.0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_reset(stmt: *mut sqlite3_stmt) -> c_int {
    unsafe { HandleStmt::get(stmt) }.map_or(SQLITE_OK, |stmt| {
        if stmt.trace_only {
            return misuse("cannot reset a nested trace handle");
        }
        code(stmt.with_trace(|runtime| {
            stmt.clear_file_control_row();
            runtime.reset(stmt.id)
        }))
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_finalize(stmt: *mut sqlite3_stmt) -> c_int {
    if stmt.is_null() {
        return SQLITE_OK;
    }
    if unsafe { (*stmt.cast::<HandleStmt>()).trace_only } {
        return misuse("cannot finalize a nested trace handle");
    }
    // Finalization consumes this C handle, regardless of the statement result.
    let stmt = OwnedStmt(NonNull::new(stmt.cast::<HandleStmt>()).expect("non-null C statement"));
    let db = Arc::clone(&stmt.db);
    let _admission = db.admit();
    let (result, finalized) = BindingReleases::defer(|| {
        stmt.with_trace(|runtime| runtime.finalize_before_retire(stmt.id))
    });
    if let Some(finalized) = finalized {
        db.lock().runtime.retire_finalized(finalized);
    }
    drop(stmt);
    code(result)
}

macro_rules! bind_value {
    ($api:ident, $native:ident $(, $value:ident : $ty:ty)?) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(stmt: *mut sqlite3_stmt, index: c_int $(, $value: $ty)?) -> c_int {
            let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
                return misuse("bind requires a prepared statement");
            };
            if stmt.trace_only {
                return misuse("cannot bind to a nested trace handle");
            }
            stmt.with_bindings(|statement, host| {
                statement.$native(host, index $(, $value)?)
            })
        }
    };
}

bind_value!(sqlite3_bind_null, bind_null);
bind_value!(sqlite3_bind_int, bind_int, value: c_int);
bind_value!(sqlite3_bind_int64, bind_int64, value: i64);
bind_value!(sqlite3_bind_double, bind_double, value: c_double);
bind_value!(sqlite3_bind_zeroblob, bind_zeroblob, size: c_int);
bind_value!(sqlite3_bind_zeroblob64, bind_zeroblob64, size: u64);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_value(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    value: *const sqlite3_value,
) -> c_int {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return misuse("bind requires a prepared statement");
    };
    if stmt.trace_only {
        return misuse("cannot bind to a nested trace handle");
    }
    let Some(value) = (unsafe { value.cast::<core::vdbemem::Mem<'_>>().as_ref() }) else {
        return misuse("bind_value requires a value");
    };
    stmt.with_bindings(|statement, host| statement.bind_value(host, index, value))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_pointer(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    value: *mut c_void,
    tag: *const c_char,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let value = CallbackArg(value);
    let destructor = destroy.map(|call| binding_destructor(value, call));
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return misuse("bind_pointer requires a prepared statement");
    };
    if stmt.trace_only || stmt.traced_metadata().is_some() {
        return misuse("cannot bind to a running trace handle");
    }
    let tag = unsafe { c_bytes(tag) }.unwrap_or(b"");
    stmt.with_bindings(|statement, host| {
        statement.bind_pointer(host, index, value, tag, destructor)
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_clear_bindings(stmt: *mut sqlite3_stmt) -> c_int {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return misuse("clear_bindings requires a prepared statement");
    };
    if stmt.trace_only || stmt.trace_frame().is_some() {
        return misuse("cannot clear bindings on a running trace handle");
    }
    stmt.with_bindings(|statement, _| statement.clear_bindings())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_transfer_bindings(
    source: *mut sqlite3_stmt,
    target: *mut sqlite3_stmt,
) -> c_int {
    let (Some(source), Some(target)) =
        (unsafe { HandleStmt::get(source) }, unsafe { HandleStmt::get(target) })
    else {
        return misuse("transfer_bindings requires two prepared statements");
    };
    if source.parameter_count != target.parameter_count {
        return ResultCode::ERROR.0;
    }
    if !Arc::ptr_eq(&source.db, &target.db)
        || source.trace_only
        || target.trace_only
        || source.trace_frame().is_some()
        || target.trace_frame().is_some()
    {
        return misuse("cannot transfer bindings between these statements");
    }
    if source.parameter_count == 0 {
        return SQLITE_OK;
    }
    code(source.with_binding_runtime(|runtime| {
        runtime.statement(target.id)?;
        // The runtime lends one statement at a time. Stage the native cells
        // without copying values or releasing their foreign destructors.
        let (mut staging, expiration) = runtime.with_statement(source.id, |source, host| {
            let mut program = ProgramBuilder::new(ProgramLayout {
                parameters: source.parameter_count(),
                ..Default::default()
            });
            program.emit(Instruction::new(Opcode::Halt, 0, 0, 0))?;
            let vm = VmState::new(Arc::new(program.finish()?), host)?;
            let mut staging = Statement::new(
                source.id,
                source.connection,
                ReadyStatement {
                    vm,
                    columns: Default::default(),
                    metadata: Default::default(),
                    reprepare_on_bind: Default::default(),
                    uses_statement_journal: false,
                    max_arguments: 0,
                    explain: None,
                },
            );
            let expiration = source.expiration;
            source.transfer_bindings_to(&mut staging, true)?;
            Ok((staging, expiration))
        })?;
        if ptr::eq(source, target) {
            // Moving a cell onto itself releases its binding in SQLite.
            return Ok(());
        }
        let result = runtime.with_statement(target.id, |target, _| {
            staging.transfer_bindings_to(target, true)
        });
        if result.is_err() {
            runtime.with_statement(source.id, |source, _| {
                staging.transfer_bindings_to(source, false)?;
                source.expiration = expiration;
                Ok(())
            })?;
        }
        result
    }))
}

unsafe fn bind_data(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    data: *const c_void,
    length: ByteLength,
    text: Option<TextEncoding>,
    destroy: sqlite3_destructor_type,
) -> c_int {
    let destroy = unsafe { destroy.decode() };
    let destructor = if let (false, Destructor::Callback(destroy)) = (data.is_null(), destroy) {
        let data = CallbackArg(data.cast_mut());
        Some(binding_destructor(data, destroy))
    } else {
        None
    };
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return misuse("bind requires a prepared statement");
    };
    if stmt.trace_only {
        return misuse("cannot bind to a nested trace handle");
    }
    stmt.with_bindings(|statement, host| {
        statement.bind_byte_input(host, index, length, text, move |limit| {
            if data.is_null() {
                return Ok(None);
            }
            let bytes = match length {
                ByteLength::Exact(n) => {
                    if n > limit {
                        return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
                    }
                    let n = n + usize::from(matches!(text, Some(TextEncoding::Utf8Terminated)));
                    unsafe { slice::from_raw_parts(data.cast::<u8>(), n) }
                }
                ByteLength::NulTerminated => {
                    if matches!(text, Some(TextEncoding::Utf16Native)) {
                        let len = unsafe { c_utf16(data) }.expect("non-null text").len();
                        if len > limit {
                            return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
                        }
                        unsafe { slice::from_raw_parts(data.cast::<u8>(), len + 2) }
                    } else {
                        let bytes = unsafe { CStr::from_ptr(data.cast()) }.to_bytes_with_nul();
                        if bytes.len() - 1 > limit {
                            return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
                        }
                        bytes
                    }
                }
            };
            // C lifetime promises cannot be represented by a Rust 'static
            // borrow. Copy the bytes but keep any release callback with the cell.
            let mut owned = Vec::new();
            owned.try_reserve_exact(bytes.len())?;
            owned.extend_from_slice(bytes);
            Ok(Some(match destructor {
                Some(destroy) => InputBytes::Managed(owned, destroy),
                None if matches!(destroy, Destructor::Transient) => {
                    InputBytes::Bytes(ByteSource::TransientOwned(owned))
                }
                None => InputBytes::Bytes(ByteSource::Owned(owned)),
            }))
        })
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_blob64(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    data: *const c_void,
    length: u64,
    destroy: sqlite3_destructor_type,
) -> c_int {
    let length = ByteLength::Exact(usize::try_from(length).unwrap_or(usize::MAX));
    unsafe { bind_data(stmt, index, data, length, None, destroy) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_blob(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    data: *const c_void,
    length: c_int,
    destroy: sqlite3_destructor_type,
) -> c_int {
    if length < 0 && !data.is_null() {
        return misuse("blob length cannot be negative");
    }
    unsafe { sqlite3_bind_blob64(stmt, index, data, length as u64, destroy) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_text(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    text: *const c_char,
    length: c_int,
    destroy: sqlite3_destructor_type,
) -> c_int {
    let length = usize::try_from(length).map_or(ByteLength::NulTerminated, ByteLength::Exact);
    unsafe {
        bind_data(
            stmt,
            index,
            text.cast(),
            length,
            Some(TextEncoding::Utf8),
            destroy,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_text16(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    text: *const c_void,
    length: c_int,
    destroy: sqlite3_destructor_type,
) -> c_int {
    let length =
        usize::try_from(length).map_or(ByteLength::NulTerminated, |n| ByteLength::Exact(n & !1));
    unsafe { bind_data(stmt, index, text, length, Some(TextEncoding::Utf16Native), destroy) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_text64(
    stmt: *mut sqlite3_stmt,
    index: c_int,
    text: *const c_char,
    length: u64,
    destroy: sqlite3_destructor_type,
    encoding: c_uchar,
) -> c_int {
    let mut length = usize::try_from(length).unwrap_or(usize::MAX);
    let encoding = match c_int::from(encoding) {
        SQLITE_UTF8 => TextEncoding::Utf8,
        SQLITE_UTF8_ZT => TextEncoding::Utf8Terminated,
        SQLITE_UTF16 | SQLITE_UTF16LE | SQLITE_UTF16BE => {
            length &= !1;
            match c_int::from(encoding) {
                SQLITE_UTF16LE => TextEncoding::Utf16Le,
                SQLITE_UTF16BE => TextEncoding::Utf16Be,
                _ => TextEncoding::Utf16Native,
            }
        }
        _ => return misuse("invalid bind text encoding"),
    };
    unsafe {
        bind_data(
            stmt,
            index,
            text.cast(),
            ByteLength::Exact(length),
            Some(encoding),
            destroy,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_stmt_busy(stmt: *mut sqlite3_stmt) -> c_int {
    unsafe { HandleStmt::get(stmt) }.map_or(0, |stmt| {
        if let Some(frame) = stmt.trace_frame() {
            c_int::from(frame.event.get() == super::sqlite3::SQLITE_TRACE_STMT)
        } else if stmt.trace_only {
            0
        } else if stmt.db.in_file_control_callback() {
            stmt.db.with_file_control_statement(stmt.id, |snapshot| snapshot.busy)
                .unwrap_or(false)
                .into()
        } else {
            stmt.db.lock().runtime.statement(stmt.id).is_ok_and(Statement::busy).into()
        }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_parameter_count(stmt: *mut sqlite3_stmt) -> c_int {
    unsafe { HandleStmt::get(stmt) }.map_or(0, |stmt| stmt.parameter_count)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_parameter_index(
    stmt: *mut sqlite3_stmt,
    name: *const c_char,
) -> c_int {
    match (unsafe { HandleStmt::get(stmt) }, unsafe { c_bytes(name) }) {
        (Some(stmt), Some(name)) => stmt
            .parameter_names
            .iter()
            .find_map(|(index, bytes)| (bytes.strip_suffix(&[0]) == Some(name)).then_some(*index))
            .unwrap_or(0),
        _ => 0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_bind_parameter_name(
    stmt: *mut sqlite3_stmt,
    index: c_int,
) -> *const c_char {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return ptr::null();
    };
    stmt.parameter_names
        .binary_search_by_key(&index, |(index, _)| *index)
        .map_or(ptr::null(), |slot| stmt.parameter_names[slot].1.as_ptr().cast())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_sql(stmt: *mut sqlite3_stmt) -> *const c_char {
    unsafe { HandleStmt::get(stmt) }
        .and_then(|stmt| stmt.sql.as_ref())
        .map_or(ptr::null(), |sql| sql.as_ptr().cast())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_expanded_sql(stmt: *mut sqlite3_stmt) -> *mut c_char {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return ptr::null_mut();
    };
    if let Some(frame) = stmt.trace_frame() {
        return expanded_c_string(frame.expanded.as_ref());
    }
    if stmt.trace_only {
        let expanded = stmt
            .sql
            .as_deref()
            .zip(stmt.nested_trace_limit)
            .map(|(sql, length_limit)| {
                vm::vdbetrace::expand_sql(
                    sql,
                    &[],
                    &vm::vdbetrace::TraceExpander {
                        names: &core::util::VList::default(),
                        execution_depth: 2,
                        length_limit,
                        trace_size_limit: None,
                    },
                )
            })
            .transpose()
            .map(|sql| sql.filter(|sql| !sql.is_empty()));
        return expanded_c_string(expanded.as_ref());
    }
    let expand = |runtime: &ConnectionRuntime| {
        let length_limit = runtime.connection().limits[0] as u32;
        runtime.statement(stmt.id).and_then(|native| native.expanded_sql(0, length_limit))
    };
    let expanded = stmt.db.with_file_control_runtime(expand)
        .unwrap_or_else(|| expand(&stmt.db.lock().runtime));
    expanded_c_string(expanded.as_ref())
}

fn expanded_c_string(expanded: Result<&Option<Vec<u8>>, &DbError>) -> *mut c_char {
    match expanded {
        Ok(Some(sql)) => alloc_string(sql),
        Ok(None) => ptr::null_mut(),
        Err(error) => {
            log(error.code, error.message_bytes());
            ptr::null_mut()
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_column_count(stmt: *mut sqlite3_stmt) -> c_int {
    unsafe { HandleStmt::get(stmt) }.map_or(0, |stmt| {
        // A VFS callback can inspect this while its caller holds the runtime.
        let _admission = stmt.db.admit();
        stmt.columns.load(Ordering::Relaxed)
    })
}

macro_rules! column_metadata {
    ($api:ident, $kind:ident, $unit:ty) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(stmt: *mut sqlite3_stmt, column: c_int) -> *const $unit {
            unsafe { HandleStmt::get(stmt) }.map_or(ptr::null(), |stmt| {
                stmt.column_string((column, ColumnString::$kind))
                    .cast()
            })
        }
    };
}

column_metadata!(sqlite3_column_name, Name, c_char);
column_metadata!(sqlite3_column_name16, Name16, c_void);
column_metadata!(sqlite3_column_decltype, DeclaredType, c_char);
column_metadata!(sqlite3_column_decltype16, DeclaredType16, c_void);

unsafe fn with_stmt<T>(
    stmt: *mut sqlite3_stmt,
    default: T,
    read: impl FnOnce(&mut ConnectionRuntime, StatementId) -> Option<T>,
) -> T {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return default;
    };
    if stmt.trace_only || stmt.trace_frame().is_some() {
        return default;
    }
    read(&mut stmt.db.lock().runtime, stmt.id).unwrap_or(default)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_expired(stmt: *mut sqlite3_stmt) -> c_int {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return 1;
    };
    let expired = |runtime: &ConnectionRuntime| {
        runtime.statement(stmt.id).map_or(true, Statement::expired)
    };
    if let Some(result) = stmt.db.with_file_control_runtime(expired) {
        return c_int::from(result);
    }
    if stmt.trace_only || stmt.trace_frame().is_some() {
        return 0;
    }
    // Merge execution's pending expiration flag before reporting it.
    c_int::from(stmt.db.lock().runtime.with_statement(stmt.id, |native, _| Ok(native.expired()))
        .unwrap_or(true))
}

macro_rules! column_result {
    ($api:ident, $native:ident, $reader:expr, $ret:ty, $default:expr, $to_c:expr $(, $arg:expr)?) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(stmt: *mut sqlite3_stmt, column: c_int) -> $ret {
            if let Some(handle) = unsafe { HandleStmt::get(stmt) } {
                if handle.db.in_file_control_callback() {
                    return handle
                        .with_file_control_cell(column, |cell| {
                            ($reader)(cell $(, $arg)?).map($to_c)
                        })
                        .unwrap_or($default);
                }
            }
            unsafe {
                with_stmt(stmt, $default, |runtime, id| {
                    runtime.with_statement(id, |statement, host| {
                        statement.$native(host, column $(, $arg)?).map($to_c)
                    }).ok()
                })
            }
        }
    };
}

column_result!(
    sqlite3_column_double,
    column_double,
    vm::vdbeapi::value_double,
    c_double,
    0.0,
    std::convert::identity
);
column_result!(
    sqlite3_column_int,
    column_int,
    |cell: &mut Mem<'static>| Ok(vm::vdbeapi::value_int(cell)),
    c_int,
    0,
    std::convert::identity
);
column_result!(
    sqlite3_column_int64,
    column_int64,
    |cell: &mut Mem<'static>| Ok(vm::vdbeapi::value_int64(cell)),
    i64,
    0,
    std::convert::identity
);
column_result!(
    sqlite3_column_type,
    column_type,
    |cell: &mut Mem<'static>| vm::vdbeapi::value_type(cell),
    c_int,
    SQLITE_NULL,
    |kind| kind as c_int
);
column_result!(
    sqlite3_column_bytes,
    column_bytes,
    vm::vdbeapi::value_bytes,
    c_int,
    0,
    |n| n as c_int,
    Encoding::Utf8
);
column_result!(
    sqlite3_column_bytes16,
    column_bytes,
    vm::vdbeapi::value_bytes,
    c_int,
    0,
    |n| n as c_int,
    SQLITE_UTF16NATIVE
);
column_result!(
    sqlite3_column_blob,
    column_blob,
    vm::vdbeapi::value_blob,
    *const c_void,
    ptr::null(),
    |data: Option<&[u8]>| data
        .filter(|data| !data.is_empty())
        .map_or(ptr::null(), |data| data.as_ptr().cast())
);
column_result!(
    sqlite3_column_text,
    column_terminated_text,
    Mem::terminated_text,
    *const c_uchar,
    ptr::null(),
    |data: Option<&[u8]>| data.map_or(ptr::null(), <[u8]>::as_ptr),
    Encoding::Utf8
);
column_result!(
    sqlite3_column_text16,
    column_terminated_text,
    Mem::terminated_text,
    *const c_void,
    ptr::null(),
    |data: Option<&[u8]>| data.map_or(ptr::null(), |bytes| bytes.as_ptr().cast()),
    SQLITE_UTF16NATIVE
);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_column_value(
    stmt: *mut sqlite3_stmt,
    column: c_int,
) -> *mut sqlite3_value {
    let reentrant = unsafe { HandleStmt::get(stmt) }
        .filter(|handle| handle.db.in_file_control_callback());
    let value: *mut sqlite3_value = if let Some(handle) = reentrant {
        handle
            .with_file_control_cell(column, |cell| Ok(ptr::from_mut(cell).cast()))
            .unwrap_or(ptr::null_mut())
    } else {
        unsafe {
            with_stmt(stmt, ptr::null_mut(), |runtime, id| {
                runtime
                    .with_statement(id, |statement, host| {
                        statement
                            .column_value(host, column)
                            .map(|value| ptr::from_mut(value).cast())
                    })
                    .ok()
            })
        }
    };
    if value.is_null() {
        NULL_COLUMN.with(|value| value.as_ptr().cast())
    } else {
        value
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_data_count(stmt: *mut sqlite3_stmt) -> c_int {
    let Some(stmt) = (unsafe { HandleStmt::get(stmt) }) else {
        return 0;
    };
    if let Some((columns, event)) = stmt.traced_metadata() {
        return if event == SQLITE_TRACE_ROW { columns } else { 0 };
    }
    if stmt.trace_only {
        return 0;
    }
    if stmt.db.in_file_control_callback() {
        return stmt.db.with_file_control_statement(stmt.id, |snapshot| snapshot.data_count)
            .unwrap_or(0);
    }
    stmt.db
        .lock()
        .runtime
        .with_statement(stmt.id, |statement, _| Ok(statement.data_count() as c_int))
        .unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_stmt_status(
    stmt: *mut sqlite3_stmt,
    op: c_int,
    reset: c_int,
) -> c_int {
    if let Some(stmt) =
        unsafe { HandleStmt::get(stmt) }.filter(|stmt| stmt.db.in_file_control_callback())
    {
        if reset != 0 && op != SQLITE_STMTSTATUS_MEMUSED && op != 0 {
            misuse("cannot reset a statement counter inside xFileControl");
            return 0;
        }
        if let Some(index) = FILE_CONTROL_COUNTERS.iter().position(|&selector| selector == op) {
            return stmt
                .db
                .with_file_control_statement(stmt.id, |snapshot| snapshot.counters[index])
                .unwrap_or(0);
        }
        if op != 0 {
            misuse("invalid statement status counter");
        }
        return 0;
    }
    unsafe {
        with_stmt(stmt, 0, |runtime, id| {
            runtime
                .with_statement(id, |statement, _| statement.status(op, reset != 0))
                .ok()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{
        sqlite3_close, sqlite3_get_autocommit, sqlite3_open, with_callback_runtime,
    };

    struct ReleaseProbe {
        db: *mut sqlite3,
        calls: Cell<usize>,
        autocommit: Cell<c_int>,
    }

    unsafe extern "C" fn release_pointer(arg: *mut c_void) {
        let probe = unsafe { &*arg.cast::<ReleaseProbe>() };
        probe
            .autocommit
            .set(unsafe { sqlite3_get_autocommit(probe.db) });
        probe.calls.set(probe.calls.get() + 1);
    }

    fn with_probe(run: impl FnOnce(*mut sqlite3_stmt, &ReleaseProbe)) {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let mut stmt = ptr::null_mut();
            assert_eq!(
                sqlite3_prepare_v2(db, c"SELECT ?1".as_ptr(), -1, &mut stmt, ptr::null_mut()),
                SQLITE_OK
            );
            run(
                stmt,
                &ReleaseProbe {
                    db,
                    calls: Cell::new(0),
                    autocommit: Cell::new(-1),
                },
            );
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn binding_destructors_can_reenter_a_lent_runtime() {
        with_probe(|stmt, probe| unsafe {
            let arg = ptr::from_ref(probe).cast_mut().cast();
            let bind = |index| {
                sqlite3_bind_pointer(stmt, index, arg, c"probe".as_ptr(), Some(release_pointer))
            };
            let mut state = Handle::get(probe.db).unwrap().lock();
            with_callback_runtime(probe.db, &mut state.runtime, || {
                assert_eq!(bind(1), SQLITE_OK);
                assert_eq!(probe.calls.get(), 0);
                assert_eq!(sqlite3_bind_null(stmt, 1), SQLITE_OK);
                assert_eq!(probe.calls.get(), 1);
                assert_eq!(bind(2), ResultCode::RANGE.0);
                assert_eq!(probe.calls.get(), 2);
                assert_eq!(bind(1), SQLITE_OK);
                assert_eq!(probe.calls.get(), 2);
                assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
                assert_eq!(probe.calls.get(), 3);
                assert_eq!(probe.autocommit.get(), 1);
            });
        });
    }

    #[test]
    fn null_pointer_type_keeps_the_binding_until_clear_or_finalize() {
        with_probe(|stmt, probe| unsafe {
            let arg = ptr::from_ref(probe).cast_mut().cast();
            let bind = || sqlite3_bind_pointer(stmt, 1, arg, ptr::null(), Some(release_pointer));
            assert_eq!(bind(), SQLITE_OK);
            assert_eq!(probe.calls.get(), 0);
            assert_eq!(sqlite3_clear_bindings(stmt), SQLITE_OK);
            assert_eq!(probe.calls.get(), 1);
            assert_eq!(bind(), SQLITE_OK);
            assert_eq!(probe.calls.get(), 1);
            assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            assert_eq!(probe.calls.get(), 2);
        });
    }
}
