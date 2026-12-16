//! C variadic entry points. The naked shims only build the platform va_list;
//! argument dispatch and formatting use the normal Rust implementations.

use crate::connection::Handle;
use crate::library::{
    allocator_config, c_bytes, code, log, misuse, register_allocation, take_allocation, terminated,
    CAllocation, CallbackArg,
};
use crate::sqlite3::*;
use core::malloc::{LookasideBacking, LookasideBuffer};
use core::printf::{self, FormattedString, NativePrintfArguments, PrintfArg};
use core::sqliteint::{
    DbError, DbResult, FaultHook, ImposterMode, LocalTime, LocaltimeHook, PageCacheBacking, ResultCode,
};
use engine::main::{
    part_01 as main,
    part_02::{self, TestControl},
};
use std::arch::naked_asm;
use std::cell::Cell;
use std::ffi::{c_char, c_int, c_long, c_void};
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::{Arc, Mutex};

#[path = "page_cache.rs"]
mod page_cache;

#[cfg(all(unix, target_arch = "x86_64"))]
type RawVaList = SysvVaList;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
type RawVaList = VaList;
#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
type RawVaList = c_char;

struct Arguments {
    prefix: c_int,
    #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
    stack: *const u8,
    #[cfg(not(all(target_vendor = "apple", target_arch = "aarch64")))]
    list: RawVaList,
}

impl Arguments {
    unsafe fn new(list: *mut RawVaList) -> Self {
        #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
        {
            Self { prefix: 0, stack: list.cast() }
        }
        #[cfg(not(all(target_vendor = "apple", target_arch = "aarch64")))]
        {
            Self {
                prefix: 0,
                list: unsafe { list.read() },
            }
        }
    }

    // All supported promoted scalar types fit in one 8-byte integer or
    // stack slot. The vector register save area uses 16-byte slots.
    unsafe fn next<T>(&mut self, real: bool) -> T {
        #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
        let slot = {
            let _ = real;
            let slot = self.stack;
            self.stack = unsafe { slot.add(8) };
            slot
        };
        #[cfg(all(unix, target_arch = "x86_64"))]
        let slot = {
            let (offset, end, stride) = if real {
                (&mut self.list.fp_offset, 176, 16)
            } else {
                (&mut self.list.gp_offset, 48, 8)
            };
            if *offset < end {
                let slot = unsafe { self.list.reg_save_area.cast::<u8>().add(*offset as usize) };
                *offset += stride;
                slot
            } else {
                let slot = self.list.overflow_arg_area.cast::<u8>();
                self.list.overflow_arg_area = unsafe { slot.add(8) }.cast();
                slot
            }
        };
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        let slot = {
            let (top, offset, stride) = if real {
                (self.list.vr_top, &mut self.list.vr_offs, 16)
            } else {
                (self.list.gr_top, &mut self.list.gr_offs, 8)
            };
            if *offset < 0 {
                let slot = unsafe { top.cast::<u8>().offset(*offset as isize) };
                *offset += stride;
                slot
            } else {
                let slot = self.list.stack.cast::<u8>();
                self.list.stack = unsafe { slot.add(8) }.cast();
                slot
            }
        };
        unsafe { slot.cast::<T>().read() }
    }
}

impl NativePrintfArguments for Arguments {
    fn integer(&mut self, wide: bool) -> i64 {
        unsafe {
            if wide {
                self.next(false)
            } else {
                i64::from(self.next::<c_int>(false))
            }
        }
    }

    fn pointer(&mut self) -> usize {
        unsafe { self.next::<*const c_void>(false) }.addr()
    }

    fn real(&mut self) -> f64 {
        unsafe { self.next(true) }
    }

    fn text(&mut self, precision: Option<usize>, chars: bool, json: bool) -> Option<&[u8]> {
        let text = unsafe { self.next::<*const u8>(false) };
        if text.is_null() {
            return None;
        }
        let Some(mut remaining) = precision else {
            return unsafe { c_bytes(text.cast()) };
        };
        // A precision-limited input need not contain a terminator.
        let mut len = 0;
        while remaining != 0 {
            let byte = unsafe { text.add(len).read() };
            if byte == 0 {
                break;
            }
            len += 1;
            if !chars || !json || byte & 0xc0 != 0x80 {
                remaining -= 1;
            }
            if chars && (json && remaining == 0 || !json && byte >= 0xc0) {
                while unsafe { text.add(len).read() } & 0xc0 == 0x80 {
                    len += 1;
                }
            }
        }
        Some(unsafe { slice::from_raw_parts(text, len) })
    }

    fn owned_text(&mut self) -> DbResult<Option<FormattedString>> {
        let text = unsafe { self.next::<*mut c_void>(false) };
        if text.is_null() {
            return Ok(None);
        }
        let allocation = take_allocation(text)
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "%z requires a SQLite allocation"))?;
        let allocation = match allocation {
            CAllocation::Rust(allocation) => allocation,
            CAllocation::Foreign(_owner) => {
                let bytes = unsafe { c_bytes(text.cast()) }.expect("non-null %z input");
                let len = bytes.len() + 1;
                let mut native = core::malloc::global_heap().allocate(len)?;
                native.as_mut()[..bytes.len()].copy_from_slice(bytes);
                native.as_mut()[bytes.len()] = 0;
                native
            }
        };
        FormattedString::from_terminated_allocation(allocation).map(Some)
    }

    fn set_count(&mut self, count: i32) {
        unsafe { self.next::<*mut c_int>(false).write(self.prefix.saturating_add(count)) };
    }
}

macro_rules! variadic {
    ($name:ident ($($arg:ident: $ty:ty),+) -> $ret:ty, $target:ident, $fixed:literal, $reg:literal) => {
        #[unsafe(naked)]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name($($arg: $ty),+) -> $ret {
            #[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
            naked_asm!(concat!("mov ", $reg, ", sp"), "b {target}", target = sym $target);

            #[cfg(all(unix, target_arch = "x86_64"))]
            naked_asm!(
                "sub rsp, 200",
                "mov [rsp], rdi", "mov [rsp+8], rsi", "mov [rsp+16], rdx",
                "mov [rsp+24], rcx", "mov [rsp+32], r8", "mov [rsp+40], r9",
                "movaps [rsp+48], xmm0", "movaps [rsp+64], xmm1",
                "movaps [rsp+80], xmm2", "movaps [rsp+96], xmm3",
                "movaps [rsp+112], xmm4", "movaps [rsp+128], xmm5",
                "movaps [rsp+144], xmm6", "movaps [rsp+160], xmm7",
                "mov dword ptr [rsp+176], {gp}", "mov dword ptr [rsp+180], 48",
                "lea rax, [rsp+208]", "mov [rsp+184], rax", "mov [rsp+192], rsp",
                concat!("lea ", $reg, ", [rsp+176]"),
                "call {target}", "add rsp, 200", "ret",
                gp = const $fixed * 8, target = sym $target,
            );

            #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
            naked_asm!(
                "sub sp, sp, #240", "str x30, [sp, #224]",
                "stp q0, q1, [sp]", "stp q2, q3, [sp, #32]",
                "stp q4, q5, [sp, #64]", "stp q6, q7, [sp, #96]",
                "stp x0, x1, [sp, #128]", "stp x2, x3, [sp, #144]",
                "stp x4, x5, [sp, #160]", "stp x6, x7, [sp, #176]",
                "add x9, sp, #240", "add x10, sp, #192", "add x11, sp, #128",
                "stp x9, x10, [sp, #192]", "str x11, [sp, #208]",
                "mov w9, #{gp}", "mov w10, #-128", "stp w9, w10, [sp, #216]",
                concat!("add ", $reg, ", sp, #192"),
                "bl {target}", "ldr x30, [sp, #224]", "add sp, sp, #240", "ret",
                gp = const ($fixed * 8 - 64i32), target = sym $target,
            );
        }
    };
}

// Named C arguments here are all in general-purpose registers.
macro_rules! export_variadic {
    ($name:ident ($($arg:ident: $ty:ty),+) -> $ret:ty, $target:ident, $fixed:literal, $arm:literal, $x86:literal) => {
        #[cfg(target_arch = "aarch64")]
        variadic!($name($($arg: $ty),+) -> $ret, $target, $fixed, $arm);
        #[cfg(target_arch = "x86_64")]
        variadic!($name($($arg: $ty),+) -> $ret, $target, $fixed, $x86);
    };
}

export_variadic!(
    sqlite3_mprintf(format: *const c_char) -> *mut c_char,
    mprintf,
    1,
    "x1",
    "rsi"
);
export_variadic!(
    sqlite3_snprintf(size: c_int, out: *mut c_char, format: *const c_char) -> *mut c_char,
    snprintf,
    3,
    "x3",
    "rcx"
);
export_variadic!(
    sqlite3_db_config(db: *mut sqlite3, op: c_int) -> c_int,
    db_config,
    2,
    "x2",
    "rdx"
);
export_variadic!(
    sqlite3_config(op: c_int) -> c_int,
    config,
    1,
    "x1",
    "rsi"
);
export_variadic!(
    sqlite3_test_control(op: c_int) -> c_int,
    test_control,
    1,
    "x1",
    "rsi"
);
export_variadic!(
    sqlite3_vtab_config(db: *mut sqlite3, op: c_int) -> c_int,
    vtab_config,
    2,
    "x2",
    "rdx"
);
export_variadic!(
    sqlite3_str_appendf(string: *mut sqlite3_str, format: *const c_char) -> (),
    str_appendf,
    2,
    "x2",
    "rdx"
);
export_variadic!(
    sqlite3_log(result_code: c_int, format: *const c_char) -> (),
    log_message,
    2,
    "x2",
    "rdx"
);

unsafe extern "C" fn log_message(code: c_int, format: *const c_char, list: *mut RawVaList) {
    let sink = core::global::SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .log
        .clone();
    if let Some(sink) = sink {
        let format = unsafe { c_bytes(format) }.unwrap_or_default();
        let mut buffer = [0; printf::SQLITE_MAX_LOG_MESSAGE];
        let len = match printf::vsnprintf_native(
            &mut buffer,
            format,
            &mut unsafe { Arguments::new(list) },
        ) {
            Ok(len) => len,
            // SQLite delivers the accumulated prefix even if formatting fails.
            Err(_) => buffer.iter().position(|&byte| byte == 0).expect("terminated log"),
        };
        let message = buffer[..len].split(|&byte| byte == 0).next().expect("log prefix");
        sink(ResultCode(code), message);
    }
}

unsafe extern "C" fn str_appendf(
    string: *mut sqlite3_str,
    format: *const c_char,
    list: *mut RawVaList,
) {
    use crate::string::{append_bytes, sqlite3_str_length};

    let Some(mut format) = (unsafe { c_bytes(format) }) else {
        return;
    };
    let mut args = unsafe { Arguments::new(list) };
    // Let the native formatter render each field, but commit it and any
    // preceding literal to the live accumulator before the next field.
    while let Some(percent) = format.iter().position(|&byte| byte == b'%') {
        let (literal, rest) = format.split_at(percent);
        unsafe { append_bytes(string, literal) };
        if rest.len() == 1 {
            unsafe { append_bytes(string, rest) };
            return;
        }
        let field = PrintfField::parse(rest);
        let end = field.end;
        match field.conversion {
            Some(b'n') => {
                args.prefix = unsafe { sqlite3_str_length(string) };
                // %n emits nothing, so even a failed builder needs no allocation
                // to consume the arguments and store the current length.
                printf::vsnprintf_native(&mut [0], &rest[..end], &mut args)
                    .expect("count-only printf field");
            }
            Some(b'd' | b'i' | b'u' | b'x' | b'X' | b'p' | b'o' | b'r' | b'f' | b'e' | b'E'
                | b'g' | b'G' | b'c' | b'%' | b'z' | b's' | b'q' | b'Q' | b'w' | b'j' | b'J') => {
                if !unsafe { field.append(string, &rest[..end], &mut args) } {
                    return;
                }
            }
            _ => return, // Unknown or incomplete fields terminate the native formatter.
        }
        format = &rest[end..];
    }
    unsafe { append_bytes(string, format) };
}

enum PrintfNumber {
    Missing,
    Constant(usize),
    Argument,
}

impl PrintfNumber {
    fn parse(format: &[u8], at: &mut usize) -> Self {
        if format.get(*at) == Some(&b'*') {
            *at += 1;
            return Self::Argument;
        }
        let mut number = 0u32;
        while let Some(&digit) = format.get(*at).filter(|byte| byte.is_ascii_digit()) {
            number = number.wrapping_mul(10).wrapping_add(u32::from(digit - b'0'));
            *at += 1;
        }
        Self::Constant((number & 0x7fff_ffff) as usize)
    }

    fn read(
        self,
        args: &mut Arguments,
        values: &mut [PrintfArg<'_>],
        next: &mut usize,
    ) -> Option<usize> {
        match self {
            Self::Missing => None,
            Self::Constant(n) => Some(n),
            Self::Argument => {
                let value = args.integer(false);
                values[*next] = PrintfArg::Integer(value);
                *next += 1;
                (value as c_int).checked_abs().map(|n| n as usize)
            }
        }
    }
}

struct PrintfField {
    end: usize,
    conversion: Option<u8>,
    chars: bool,
    wide: bool,
    width: PrintfNumber,
    precision: PrintfNumber,
}

impl PrintfField {
    fn parse(format: &[u8]) -> Self {
        let mut at = 1;
        while matches!(format.get(at), Some(b'-' | b'+' | b' ' | b'#' | b'!' | b'0' | b',')) {
            at += 1;
        }
        let chars = format[1..at].contains(&b'!');
        let width = PrintfNumber::parse(format, &mut at);
        let precision = if format.get(at) == Some(&b'.') {
            at += 1;
            PrintfNumber::parse(format, &mut at)
        } else {
            PrintfNumber::Missing
        };
        let wide = format.get(at) == Some(&b'l');
        if wide {
            at += 1;
            at += usize::from(format.get(at) == Some(&b'l'));
        }
        let conversion = format.get(at).copied();
        Self {
            end: at + usize::from(conversion.is_some()),
            conversion,
            chars,
            wide,
            width,
            precision,
        }
    }

    unsafe fn append(self, string: *mut sqlite3_str, format: &[u8], args: &mut Arguments) -> bool {
        use crate::string::{append_format, fail_format};

        let reached_end = Cell::new(-1);
        let mut owned = Cell::new(None);
        let mut values: [PrintfArg<'_>; 4] = std::array::from_fn(|_| PrintfArg::Integer(0));
        let mut next = 0;
        self.width.read(args, &mut values, &mut next);
        let precision = self.precision.read(args, &mut values, &mut next);
        let code = self.conversion.expect("supported printf conversion");
        let value = match code {
            b'd' | b'i' | b'u' | b'x' | b'X' | b'o' | b'r' => {
                Some(PrintfArg::Integer(args.integer(self.wide)))
            }
            b'p' => Some(PrintfArg::Unsigned(args.pointer() as u64)),
            b'c' => Some(PrintfArg::Integer(args.integer(false))),
            b'f' | b'e' | b'E' | b'g' | b'G' => Some(PrintfArg::Real(args.real())),
            b's' | b'q' | b'Q' | b'w' | b'j' | b'J' => Some(PrintfArg::Text(args.text(
                precision,
                self.chars,
                matches!(code, b'j' | b'J'),
            ))),
            b'z' => match args.owned_text() {
                Ok(text) => {
                    *owned.get_mut() = text;
                    Some(PrintfArg::OwnedText(&owned))
                }
                Err(error) => {
                    log(error.code, error.message_bytes());
                    unsafe { fail_format(string, error.code) };
                    return false;
                }
            },
            b'%' => None,
            _ => unreachable!("unsupported printf conversion"),
        };
        if let Some(value) = value {
            values[next] = value;
            next += 1;
        }
        // The native formatter executes this marker after ordinary output overflow,
        // but never after a conversion aborts.
        values[next] = PrintfArg::Count(&reached_end);
        let mut stack = [0; 64];
        let mut heap = Vec::new();
        let needed = format.len() + 2;
        let buffer = if needed <= stack.len() {
            &mut stack[..needed]
        } else {
            if heap.try_reserve_exact(needed).is_err() {
                unsafe { fail_format(string, ResultCode::NOMEM) };
                return false;
            }
            heap.resize(needed, 0);
            &mut heap
        };
        buffer[..format.len()].copy_from_slice(format);
        buffer[format.len()..].copy_from_slice(b"%n");
        unsafe { append_format(string, buffer, &values[..=next]) };
        reached_end.get() >= 0
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_str_vappendf(
    string: *mut sqlite3_str,
    format: *const c_char,
    args: VaList,
) {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let args = &mut { args };
    unsafe { str_appendf(string, format, args) };
}

unsafe extern "C" fn mprintf(format: *const c_char, list: *mut RawVaList) -> *mut c_char {
    let Some(format) = (unsafe { c_bytes(format) }) else {
        return ptr::null_mut();
    };
    match printf::vmprintf_native(format, &mut unsafe { Arguments::new(list) }) {
        Ok(text) => {
            register_allocation(text.into_allocation().expect("mprintf heap result")).cast()
        }
        Err(error) => {
            log(error.code, error.message_bytes());
            ptr::null_mut()
        }
    }
}

unsafe extern "C" fn snprintf(
    size: c_int,
    out: *mut c_char,
    format: *const c_char,
    list: *mut RawVaList,
) -> *mut c_char {
    if size > 0 && !out.is_null() {
        let buffer = unsafe { slice::from_raw_parts_mut(out.cast(), size as usize) };
        let format = unsafe { c_bytes(format) }.unwrap_or_default();
        if let Err(error) =
            printf::vsnprintf_native(buffer, format, &mut unsafe { Arguments::new(list) })
        {
            log(error.code, error.message_bytes());
        }
    }
    out
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vmprintf(format: *const c_char, args: VaList) -> *mut c_char {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let args = &mut { args };
    unsafe { mprintf(format, args) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_vsnprintf(
    size: c_int,
    out: *mut c_char,
    format: *const c_char,
    args: VaList,
) -> *mut c_char {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let args = &mut { args };
    unsafe { snprintf(size, out, format, args) }
}

struct Lookaside {
    data: *mut u8,
    remaining: usize,
}

// These ranges are disjoint exclusive leases; the C caller keeps the backing
// memory valid until SQLite replaces the lookaside pool or closes the handle.
unsafe impl Send for Lookaside {}
unsafe impl Sync for Lookaside {}

impl AsRef<[u8]> for Lookaside {
    fn as_ref(&self) -> &[u8] {
        unsafe { slice::from_raw_parts(self.data, self.remaining) }
    }
}

impl AsMut<[u8]> for Lookaside {
    fn as_mut(&mut self) -> &mut [u8] {
        unsafe { slice::from_raw_parts_mut(self.data, self.remaining) }
    }
}

impl LookasideBacking for Lookaside {
    fn available(&self) -> usize {
        self.remaining
    }

    fn take_slot(&mut self, size: usize) -> DbResult<Box<dyn LookasideBuffer>> {
        if size > self.remaining {
            return Err(DbError::new(ResultCode::MISUSE, "short lookaside buffer"));
        }
        let data = self.data;
        self.data = unsafe { data.add(size) };
        self.remaining -= size;
        Ok(Box::new(Self {
            data,
            remaining: size,
        }))
    }
}

struct CPageCacheBuffer {
    address: CallbackArg,
    size: usize,
    initialized: Vec<Mutex<bool>>,
}

impl PageCacheBacking for CPageCacheBuffer {
    fn with_slot(&self, index: usize, len: usize, visit: &mut dyn FnMut(&mut [u8])) {
        assert!(len <= self.size);
        let mut initialized = self.initialized[index].lock().expect("C page cache slot");
        // The application lends the aligned buffer while SQLite is initialized.
        // Slots are disjoint, and the slot guard excludes concurrent visits.
        unsafe {
            let slot = self.address.get().cast::<u8>().add(index * self.size);
            if !*initialized {
                slot.write_bytes(0, self.size);
                *initialized = true;
            }
            visit(slice::from_raw_parts_mut(slot, len));
        }
    }
}

fn page_cache_buffer(
    address: *mut c_void,
    size: i32,
    count: i32,
) -> DbResult<Arc<dyn PageCacheBacking>> {
    let size = size.max(0) as usize & !7;
    let count = if size == 0 { 0 } else { count.max(0) as usize };
    if count != 0
        && (!address.addr().is_multiple_of(8)
            || size
                .checked_mul(count)
                .is_none_or(|length| length > isize::MAX as usize))
    {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "invalid C page cache buffer",
        ));
    }
    let mut initialized = Vec::new();
    initialized.try_reserve_exact(count)?;
    initialized.resize_with(count, || Mutex::new(false));
    Ok(Arc::new(CPageCacheBuffer {
        address: CallbackArg(address),
        size,
        initialized,
    }))
}

unsafe extern "C" fn config(op: c_int, list: *mut RawVaList) -> c_int {
    use main::LibraryConfig;
    type Log = unsafe extern "C" fn(*mut c_void, c_int, *const c_char);
    let mut args = unsafe { Arguments::new(list) };
    let request = unsafe {
        match op {
            SQLITE_CONFIG_SINGLETHREAD => LibraryConfig::SingleThread,
            SQLITE_CONFIG_MULTITHREAD => LibraryConfig::MultiThread,
            SQLITE_CONFIG_SERIALIZED => LibraryConfig::Serialized,
            SQLITE_CONFIG_MUTEX | SQLITE_CONFIG_GETMUTEX => {
                return crate::mutex::configure(args.next(false), op == SQLITE_CONFIG_GETMUTEX);
            }
            SQLITE_CONFIG_MALLOC | SQLITE_CONFIG_GETMALLOC => {
                return allocator_config::configure(args.next(false), op == SQLITE_CONFIG_GETMALLOC);
            }
            SQLITE_CONFIG_PCACHE2 | SQLITE_CONFIG_GETPCACHE2 => {
                return page_cache::configure(args.next(false), op == SQLITE_CONFIG_GETPCACHE2);
            }
            SQLITE_CONFIG_MEMSTATUS => LibraryConfig::MemStatus(args.next::<c_int>(false) != 0),
            SQLITE_CONFIG_SMALL_MALLOC => LibraryConfig::SmallMalloc(args.next::<c_int>(false) != 0),
            SQLITE_CONFIG_URI => LibraryConfig::Uri(args.next::<c_int>(false) != 0),
            SQLITE_CONFIG_COVERING_INDEX_SCAN => {
                LibraryConfig::CoveringIndexScan(args.next::<c_int>(false) != 0)
            }
            SQLITE_CONFIG_LOOKASIDE => LibraryConfig::Lookaside(args.next(false), args.next(false)),
            SQLITE_CONFIG_MMAP_SIZE => LibraryConfig::MmapSize(args.next(false), args.next(false)),
            SQLITE_CONFIG_PMASZ => LibraryConfig::PmaSize(args.next(false)),
            SQLITE_CONFIG_STMTJRNL_SPILL => LibraryConfig::StatementJournalSpill(args.next(false)),
            SQLITE_CONFIG_MEMDB_MAXSIZE => LibraryConfig::MemdbMaxSize(args.next(false)),
            SQLITE_CONFIG_PCACHE => LibraryConfig::LegacyPageCache,
            SQLITE_CONFIG_GETPCACHE => LibraryConfig::GetLegacyPageCache,
            SQLITE_CONFIG_PCACHE_HDRSZ | SQLITE_CONFIG_ROWID_IN_VIEW => {
                let out = args.next::<*mut c_int>(false);
                if out.is_null() {
                    return misuse("sqlite3_config requires an output pointer for this option");
                }
                let mut value = 0;
                let request = if op == SQLITE_CONFIG_PCACHE_HDRSZ {
                    LibraryConfig::PageCacheHeaderSize(&mut value)
                } else {
                    LibraryConfig::RowidInView(&mut value)
                };
                let result = main::sqlite3_config(request);
                if result.is_ok() {
                    out.write(value);
                }
                return code(result);
            }
            SQLITE_CONFIG_PAGECACHE => {
                let buffer = args.next::<*mut c_void>(false);
                let size = args.next(false);
                let count = args.next(false);
                if !buffer.is_null() {
                    match page_cache_buffer(buffer, size, count) {
                        Ok(buffer) => LibraryConfig::ExternalPageCacheBuffer { buffer, size, count },
                        Err(error) => {
                            log(error.code, error.message_bytes());
                            return error.code.0;
                        }
                    }
                } else {
                    LibraryConfig::PageCacheBuffer { buffer: None, size, count }
                }
            }
            SQLITE_CONFIG_LOG => {
                let callback = args.next::<Option<Log>>(false);
                let arg = CallbackArg(args.next(false));
                LibraryConfig::Log(callback.map(|callback| -> core::sqliteint::LogSink {
                    Arc::new(move |code, message| match terminated(message) {
                        Ok(bytes) => callback(arg.get(), code.0, bytes.as_ptr().cast()),
                        Err(error) => callback(arg.get(), error.code.0, c"out of memory".as_ptr()),
                    })
                }))
            }
            _ => LibraryConfig::Unsupported,
        }
    };
    code(main::sqlite3_config(request))
}

unsafe extern "C" fn vtab_config(db: *mut sqlite3, op: c_int, list: *mut RawVaList) -> c_int {
    use engine::vtab::VtabConfig;
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("vtab_config requires a connection");
    };
    let request = match op {
        SQLITE_VTAB_CONSTRAINT_SUPPORT => {
            VtabConfig::ConstraintSupport(unsafe { Arguments::new(list).next(false) })
        }
        SQLITE_VTAB_INNOCUOUS => VtabConfig::Innocuous,
        SQLITE_VTAB_DIRECTONLY => VtabConfig::DirectOnly,
        SQLITE_VTAB_USES_ALL_SCHEMAS => VtabConfig::UsesAllSchemas,
        _ => VtabConfig::Unknown,
    };
    code(db.lock().runtime.configure_virtual_table(request))
}

unsafe extern "C" fn db_config(db: *mut sqlite3, op: c_int, list: *mut RawVaList) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("db_config requires a connection");
    };
    let mut args = unsafe { Arguments::new(list) };
    if (SQLITE_DBCONFIG_ENABLE_FKEY..=SQLITE_DBCONFIG_ENABLE_COMMENTS).contains(&op) {
        let on = unsafe { args.next::<c_int>(false) };
        let output = unsafe { args.next::<*mut c_int>(false) };
        let write = |enabled| {
            if !output.is_null() {
                unsafe { output.write(enabled) };
            }
        };
        if let (true, Some(enabled)) = (on < 0, db.file_control_config_flag(op)) {
            write(enabled);
            return SQLITE_OK;
        }
        let mut state = db.lock();
        let mut enabled = 0;
        return code(
            main::sqlite3_db_config(
                state.runtime.connection_mut(),
                main::DbConfig::Flag { op, on, result: Some(&mut enabled) },
            )
            .map(|()| {
                if op == SQLITE_DBCONFIG_ENABLE_FTS3_TOKENIZER {
                    db.set_tokenizer_enabled(enabled != 0);
                }
                write(enabled);
            }),
        );
    }
    let mut state = db.lock();
    let conn = state.runtime.connection_mut();
    code(match op {
        SQLITE_DBCONFIG_MAINDBNAME => {
            let Some(name) = (unsafe { c_bytes(args.next(false)) }) else {
                return misuse("db_config requires a main database name");
            };
            main::sqlite3_db_config(conn, main::DbConfig::MainDbName(name))
        }
        SQLITE_DBCONFIG_LOOKASIDE => {
            let data = unsafe { args.next::<*mut u8>(false) };
            let size: c_int = unsafe { args.next(false) };
            let count: c_int = unsafe { args.next(false) };
            let mut backing = Lookaside {
                data,
                remaining: size.max(0) as usize * count.max(0) as usize,
            };
            main::sqlite3_db_config(
                conn,
                main::DbConfig::Lookaside {
                    backing: (!data.is_null()).then_some(&mut backing as &mut dyn LookasideBacking),
                    size,
                    count,
                },
            )
        }
        // Upstream removed this option to avoid stale indexes.
        SQLITE_DBCONFIG_FP_DIGITS => return SQLITE_ERROR,
        _ => Err(DbError::new(
            ResultCode::ERROR,
            "unsupported database configuration option",
        )),
    })
}

unsafe extern "C" fn test_control(op: c_int, list: *mut RawVaList) -> c_int {
    let mut args = unsafe { Arguments::new(list) };
    match unsafe { run_test_control(op, &mut args) } {
        Ok(result) => result,
        Err(error) => {
            log(error.code, error.message_bytes());
            error.code.0
        }
    }
}

fn test_pointer<T>(pointer: *mut T) -> DbResult<NonNull<T>> {
    NonNull::new(pointer)
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "null sqlite3_test_control argument"))
}

unsafe fn run_test_control(op: c_int, args: &mut Arguments) -> DbResult<i32> {
    type FaultCallback = unsafe extern "C" fn(c_int) -> c_int;
    type BenignCallback = unsafe extern "C" fn();
    let run = part_02::sqlite3_test_control;
    let control = match op {
        SQLITE_TESTCTRL_PRNG_SAVE => TestControl::PrngSave,
        SQLITE_TESTCTRL_PRNG_RESTORE => TestControl::PrngRestore,
        SQLITE_TESTCTRL_PRNG_SEED => {
            let seed = unsafe { args.next(false) };
            let db = unsafe { Handle::get(args.next(false)) };
            let main_schema_cookie = db.map(|db| db.lock().runtime.main_schema_cookie());
            crate::library::initialize_platform()?;
            TestControl::PrngSeed {
                seed,
                main_schema_cookie,
            }
        }
        SQLITE_TESTCTRL_BITVEC_TEST => {
            let size = unsafe { args.next(false) };
            let program = test_pointer(unsafe { args.next::<*mut c_int>(false) })?.as_ptr();
            // The C program has no length argument; a zero opcode terminates it.
            let mut end = 0;
            loop {
                end += match unsafe { program.add(end).read() } {
                    0 => break,
                    1 | 2 | 5 => 4,
                    6.. => 1,
                    _ => 2,
                };
            }
            return run(TestControl::BitvecTest(size, unsafe {
                slice::from_raw_parts_mut(program, end + 1)
            }));
        }
        SQLITE_TESTCTRL_FAULT_INSTALL => {
            let callback: Option<FaultCallback> = unsafe { args.next(false) };
            let hook = callback.map(|call| -> FaultHook {
                Arc::new(move |id| ResultCode(unsafe { call(id) }))
            });
            TestControl::FaultInstall(hook)
        }
        SQLITE_TESTCTRL_BENIGN_MALLOC_HOOKS => {
            let hook = |callback: Option<BenignCallback>| {
                callback.map(|call| -> core::fault::BenignMallocHook {
                    Arc::new(move || unsafe { call() })
                })
            };
            TestControl::BenignMallocHooks(
                hook(unsafe { args.next(false) }),
                hook(unsafe { args.next(false) }),
            )
        }
        SQLITE_TESTCTRL_PENDING_BYTE => TestControl::PendingByte(unsafe { args.next(false) }),
        SQLITE_TESTCTRL_ASSERT => TestControl::Assert,
        SQLITE_TESTCTRL_ALWAYS => TestControl::Always(unsafe { args.next(false) }),
        SQLITE_TESTCTRL_BYTEORDER => TestControl::ByteOrder,
        SQLITE_TESTCTRL_ISINIT => TestControl::IsInitialized,
        SQLITE_TESTCTRL_LOCALTIME_FAULT => {
            let mode = unsafe { args.next(false) };
            let hook = if mode == 2 {
                localtime_hook(unsafe { args.next(false) })
            } else {
                None
            };
            TestControl::LocaltimeFault(mode, hook)
        }
        SQLITE_TESTCTRL_NEVER_CORRUPT => {
            TestControl::NeverCorrupt(unsafe { args.next::<c_int>(false) } != 0)
        }
        SQLITE_TESTCTRL_EXTRA_SCHEMA_CHECKS => {
            TestControl::ExtraSchemaChecks(unsafe { args.next::<c_int>(false) } != 0)
        }
        SQLITE_TESTCTRL_ONCE_RESET_THRESHOLD => {
            TestControl::OnceResetThreshold(unsafe { args.next(false) })
        }
        // These controls do not consume arguments in the default upstream profile.
        SQLITE_TESTCTRL_VDBE_COVERAGE => TestControl::VdbeCoverage,
        SQLITE_TESTCTRL_PARSER_COVERAGE => TestControl::ParserCoverage,
        SQLITE_TESTCTRL_TUNE => TestControl::Tune,
        SQLITE_TESTCTRL_JSON_SELFCHECK => TestControl::JsonSelfcheck,
        SQLITE_TESTCTRL_FK_NO_ACTION
        | SQLITE_TESTCTRL_OPTIMIZATIONS
        | SQLITE_TESTCTRL_GETOPT
        | SQLITE_TESTCTRL_INTERNAL_FUNCTIONS
        | SQLITE_TESTCTRL_SORTER_MMAP
        | SQLITE_TESTCTRL_IMPOSTER
        | SQLITE_TESTCTRL_EXPIRE_STMTS => return unsafe { connection_test_control(op, args) },
        SQLITE_TESTCTRL_RESULT_INTREAL => {
            return unsafe { crate::functions::test_result_int_real(args.next(false)) };
        }
        SQLITE_TESTCTRL_SEEK_COUNT => {
            let _: *mut sqlite3 = unsafe { args.next(false) };
            let output = test_pointer(unsafe { args.next::<*mut u64>(false) })?;
            let mut count = 0;
            let rc = run(TestControl::SeekCount(&mut count))?;
            unsafe { output.as_ptr().write(count) };
            return Ok(rc);
        }
        SQLITE_TESTCTRL_TRACEFLAGS => {
            let mode = unsafe { args.next(false) };
            let ptr: *mut u32 = unsafe { args.next(false) };
            if !(0..=3).contains(&mode) {
                return run(TestControl::TraceFlags(mode, &mut 0));
            }
            let ptr = test_pointer(ptr)?.as_ptr();
            let writing = mode & 1 != 0;
            let mut value = if writing { unsafe { ptr.read() } } else { 0 };
            let rc = run(TestControl::TraceFlags(mode, &mut value))?;
            if !writing {
                unsafe { ptr.write(value) };
            }
            return Ok(rc);
        }
        SQLITE_TESTCTRL_LOGEST => {
            let value = unsafe { args.next(true) };
            let estimate = test_pointer(unsafe { args.next::<*mut c_int>(false) })?;
            let integer = test_pointer(unsafe { args.next::<*mut u64>(false) })?;
            let round_trip = test_pointer(unsafe { args.next::<*mut c_int>(false) })?;
            let (mut log, mut int, mut back) = (0, 0, 0);
            let rc = run(TestControl::LogEst(value, &mut log, &mut int, &mut back))?;
            unsafe {
                estimate.as_ptr().write(log);
                integer.as_ptr().write(int);
                round_trip.as_ptr().write(back);
            }
            return Ok(rc);
        }
        SQLITE_TESTCTRL_ATOF => {
            let text = unsafe { c_bytes(args.next(false)) }
                .ok_or_else(|| DbError::new(ResultCode::MISUSE, "ATOF requires input text"))?;
            let output = test_pointer(unsafe { args.next::<*mut f64>(false) })?;
            let mut value = 0.0;
            let rc = run(TestControl::Atof(text, &mut value))?;
            unsafe { output.as_ptr().write(value) };
            return Ok(rc);
        }
        SQLITE_TESTCTRL_FP_DIGITS => {
            let db = unsafe { Handle::get(args.next(false)) };
            let new = unsafe { args.next(false) };
            let output: *mut c_int = unsafe { args.next(false) };
            let state = db.map(Handle::lock);
            let mut digits = 0;
            let rc = run(TestControl::FloatDigits(
                state.as_ref().map(|state| state.runtime.float_digits()),
                new,
                (!output.is_null()).then_some(&mut digits),
            ))?;
            if !output.is_null() {
                unsafe { output.write(digits) };
            }
            return Ok(rc);
        }
        _ => TestControl::Unknown,
    };
    run(control)
}

unsafe fn connection_test_control(op: c_int, args: &mut Arguments) -> DbResult<i32> {
    let db = unsafe { Handle::get(args.next(false)) }.ok_or_else(|| {
        DbError::new(ResultCode::MISUSE, "sqlite3_test_control requires a connection")
    })?;
    let mut state = db.lock();
    let runtime = &mut *state.runtime;
    let run = part_02::sqlite3_test_control;
    let control = match op {
        SQLITE_TESTCTRL_FK_NO_ACTION => TestControl::ForeignKeyNoAction(
            &mut runtime.connection_mut().flags,
            unsafe { args.next::<c_int>(false) } != 0,
        ),
        SQLITE_TESTCTRL_OPTIMIZATIONS => TestControl::Optimizations(
            &mut runtime.connection_mut().disabled_optimizations,
            unsafe { args.next(false) },
        ),
        SQLITE_TESTCTRL_GETOPT => {
            let output = test_pointer(unsafe { args.next::<*mut u64>(false) })?;
            let mut flags = 0;
            let rc = run(TestControl::GetOptimizations(
                runtime.connection().disabled_optimizations,
                &mut flags,
            ))?;
            unsafe { output.as_ptr().write(flags) };
            return Ok(rc);
        }
        SQLITE_TESTCTRL_INTERNAL_FUNCTIONS => {
            TestControl::InternalFunctions(&mut runtime.connection_mut().db_flags)
        }
        SQLITE_TESTCTRL_SORTER_MMAP => TestControl::SorterMmap(
            &mut runtime.connection_mut().sorter_mmap_limit,
            unsafe { args.next(false) },
        ),
        SQLITE_TESTCTRL_IMPOSTER => {
            let schema = unsafe { c_bytes(args.next(false)) };
            return run(TestControl::Imposter {
                host: runtime,
                schema,
                settings: &mut || {
                    let mode = match unsafe { args.next::<c_int>(false) } {
                        0 => ImposterMode::Off,
                        1 => ImposterMode::Writable,
                        2 => ImposterMode::ReadOnly,
                        _ => return Err(DbError::new(ResultCode::MISUSE, "invalid imposter mode")),
                    };
                    Ok((mode, unsafe { args.next::<c_int>(false) } as u32))
                },
            });
        }
        SQLITE_TESTCTRL_EXPIRE_STMTS => {
            return runtime.test_expire_statements(unsafe { args.next(false) });
        }
        _ => unreachable!("not a connection test-control opcode"),
    };
    run(control)
}

type LocaltimeCallback = unsafe extern "C" fn(*const c_void, *mut c_void) -> c_int;

fn localtime_hook(callback: Option<LocaltimeCallback>) -> Option<LocaltimeHook> {
    // POSIX struct tm on the supported 64-bit Unix ABIs.
    #[repr(C)]
    struct Tm {
        second: c_int,
        minute: c_int,
        hour: c_int,
        day: c_int,
        month: c_int,
        year: c_int,
        weekday: c_int,
        yearday: c_int,
        is_dst: c_int,
        gmt_offset: c_long,
        zone: *const c_char,
    }

    callback.map(|call| -> LocaltimeHook {
        Arc::new(move |seconds| {
            let time: c_long = seconds;
            // Some callbacks only supply the six fields SQLite uses.
            let mut tm: Tm = unsafe { std::mem::zeroed() };
            let invalid = || DbError::new(ResultCode::ERROR, "local time unavailable");
            if unsafe { call(ptr::from_ref(&time).cast(), ptr::from_mut(&mut tm).cast()) } != 0 {
                return Err(invalid());
            }
            let to_byte = |value| u8::try_from(value).map_err(|_| invalid());
            Ok(LocalTime {
                year: tm.year.checked_add(1900).ok_or_else(invalid)?,
                month: to_byte(tm.month.checked_add(1).ok_or_else(invalid)?)?,
                day: to_byte(tm.day)?,
                hour: to_byte(tm.hour)?,
                minute: to_byte(tm.minute)?,
                second: to_byte(tm.second)?,
            })
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{
        sqlite3_close, sqlite3_errcode, sqlite3_errmsg, sqlite3_open, sqlite3_set_errmsg,
    };

    #[test]
    fn unknown_vtab_config_records_misuse() {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(
                sqlite3_set_errmsg(db, SQLITE_ERROR, c"previous error".as_ptr()),
                SQLITE_OK
            );
            assert_eq!(sqlite3_vtab_config(db, 0), SQLITE_MISUSE);
            assert_eq!(sqlite3_errcode(db), SQLITE_MISUSE);
            assert_eq!(
                c_bytes(sqlite3_errmsg(db)),
                c_bytes(crate::library::sqlite3_errstr(SQLITE_MISUSE))
            );
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn db_config_fp_digits_returns_error_without_writing_output() {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let mut digits: c_int = -1;
            let result = crate::sqlite3::sqlite3_db_config(
                db,
                SQLITE_DBCONFIG_FP_DIGITS,
                17,
                ptr::from_mut(&mut digits),
            );
            assert_eq!(sqlite3_close(db), SQLITE_OK);
            assert_eq!(result, SQLITE_ERROR);
            assert_eq!(digits, -1);
        }
    }
}
