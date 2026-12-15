//! Public ABI of SQLite 3.55.0 (`generated/sqlite3.h`).
//!
//! The C header's include guards and linkage/annotation macros have no runtime
//! representation. These declarations describe the native Unix C ABI; the
//! implementations and storage for the exported functions and data live in
//! their respective adapters.

#![allow(non_camel_case_types, non_snake_case)]

use std::ffi::{c_char, c_double, c_int, c_longlong, c_uchar, c_uint, c_ulonglong, c_void};
use std::marker::{PhantomData, PhantomPinned};
use std::ptr;

#[path = "session_transform.rs"]
mod session_transform;

pub use super::sqlite3ext::{declarations::*, sqlite3_api_routines};
pub use core::sqlite_cfg::PACKAGE_VERSION as SQLITE_VERSION;
pub use session::sqlite3session::{
    SQLITE_CHANGEGROUP_CONFIG_PATCHSET, SQLITE_CHANGESETAPPLY_FKNOACTION,
    SQLITE_CHANGESETAPPLY_IGNORENOOP, SQLITE_CHANGESETAPPLY_INVERT,
    SQLITE_CHANGESETAPPLY_NOSAVEPOINT, SQLITE_CHANGESETAPPLY_NOUPDATELOOP,
    SQLITE_CHANGESETSTART_INVERT, SQLITE_CHANGESET_ABORT, SQLITE_CHANGESET_CONFLICT,
    SQLITE_CHANGESET_CONSTRAINT, SQLITE_CHANGESET_DATA, SQLITE_CHANGESET_FOREIGN_KEY,
    SQLITE_CHANGESET_NOTFOUND, SQLITE_CHANGESET_OMIT, SQLITE_CHANGESET_REPLACE,
    SQLITE_SESSION_CONFIG_STRMSIZE, SQLITE_SESSION_OBJCONFIG_ROWID, SQLITE_SESSION_OBJCONFIG_SIZE,
};

pub const SQLITE_VERSION_NUMBER: c_int = engine::main::part_01::sqlite3_libversion_number();
pub const SQLITE_SOURCE_ID: &str = engine::main::part_01::sqlite3_sourceid();
pub const SQLITE_SCM_BRANCH: &str = "trunk";
pub const SQLITE_SCM_TAGS: &str = "";
pub const SQLITE_SCM_DATETIME: &str = "2026-12-05T01:22:47.822Z";

const fn c_string_bytes<const N: usize>(text: &str) -> [c_char; N] {
    let bytes = text.as_bytes();
    assert!(N == bytes.len() + 1);
    let mut buffer = [0; N];
    let mut i = 0;
    while i < bytes.len() {
        assert!(bytes[i] != 0);
        buffer[i] = bytes[i] as c_char;
        i += 1;
    }
    buffer
}

#[unsafe(no_mangle)]
pub static sqlite3_version: [c_char; SQLITE_VERSION.len() + 1] = c_string_bytes(SQLITE_VERSION);

#[unsafe(no_mangle)]
pub static mut sqlite3_temp_directory: *mut c_char = ptr::null_mut();

// SQLite exposes this on all platforms, but the Unix VFS does not use it.
#[unsafe(no_mangle)]
pub static mut sqlite3_data_directory: *mut c_char = ptr::null_mut();

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_libversion() -> *const c_char {
    sqlite3_version.as_ptr()
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_libversion_number() -> c_int {
    SQLITE_VERSION_NUMBER
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_sourceid() -> *const c_char {
    static SOURCE_ID: [c_char; SQLITE_SOURCE_ID.len() + 1] = c_string_bytes(SQLITE_SOURCE_ID);
    SOURCE_ID.as_ptr()
}

macro_rules! int_constants {
    ($($name:ident = $value:expr;)*) => { $(pub const $name: c_int = $value;)* };
}

int_constants! {
    SQLITE_OK = 0;
    SQLITE_ERROR = 1;
    SQLITE_INTERNAL = 2;
    SQLITE_PERM = 3;
    SQLITE_ABORT = 4;
    SQLITE_BUSY = 5;
    SQLITE_LOCKED = 6;
    SQLITE_NOMEM = 7;
    SQLITE_READONLY = 8;
    SQLITE_INTERRUPT = 9;
    SQLITE_IOERR = 10;
    SQLITE_CORRUPT = 11;
    SQLITE_NOTFOUND = 12;
    SQLITE_FULL = 13;
    SQLITE_CANTOPEN = 14;
    SQLITE_PROTOCOL = 15;
    SQLITE_EMPTY = 16;
    SQLITE_SCHEMA = 17;
    SQLITE_TOOBIG = 18;
    SQLITE_CONSTRAINT = 19;
    SQLITE_MISMATCH = 20;
    SQLITE_MISUSE = 21;
    SQLITE_NOLFS = 22;
    SQLITE_AUTH = 23;
    SQLITE_FORMAT = 24;
    SQLITE_RANGE = 25;
    SQLITE_NOTADB = 26;
    SQLITE_NOTICE = 27;
    SQLITE_WARNING = 28;
    SQLITE_MOVED = 29;
    SQLITE_ROW = 100;
    SQLITE_DONE = 101;
}

macro_rules! extended_codes {
    ($primary:ident; $($name:ident = $value:expr;)*) => {
        int_constants! { $($name = $primary | ($value << 8);)* }
    };
}

extended_codes! { SQLITE_ERROR;
    SQLITE_ERROR_MISSING_COLLSEQ = 1;
    SQLITE_ERROR_RETRY = 2;
    SQLITE_ERROR_SNAPSHOT = 3;
    SQLITE_ERROR_RESERVESIZE = 4;
    SQLITE_ERROR_KEY = 5;
    SQLITE_ERROR_UNABLE = 6;
}

extended_codes! { SQLITE_IOERR;
    SQLITE_IOERR_READ = 1;
    SQLITE_IOERR_SHORT_READ = 2;
    SQLITE_IOERR_WRITE = 3;
    SQLITE_IOERR_FSYNC = 4;
    SQLITE_IOERR_DIR_FSYNC = 5;
    SQLITE_IOERR_TRUNCATE = 6;
    SQLITE_IOERR_FSTAT = 7;
    SQLITE_IOERR_UNLOCK = 8;
    SQLITE_IOERR_RDLOCK = 9;
    SQLITE_IOERR_DELETE = 10;
    SQLITE_IOERR_BLOCKED = 11;
    SQLITE_IOERR_NOMEM = 12;
    SQLITE_IOERR_ACCESS = 13;
    SQLITE_IOERR_CHECKRESERVEDLOCK = 14;
    SQLITE_IOERR_LOCK = 15;
    SQLITE_IOERR_CLOSE = 16;
    SQLITE_IOERR_DIR_CLOSE = 17;
    SQLITE_IOERR_SHMOPEN = 18;
    SQLITE_IOERR_SHMSIZE = 19;
    SQLITE_IOERR_SHMLOCK = 20;
    SQLITE_IOERR_SHMMAP = 21;
    SQLITE_IOERR_SEEK = 22;
    SQLITE_IOERR_DELETE_NOENT = 23;
    SQLITE_IOERR_MMAP = 24;
    SQLITE_IOERR_GETTEMPPATH = 25;
    SQLITE_IOERR_CONVPATH = 26;
    SQLITE_IOERR_VNODE = 27;
    SQLITE_IOERR_AUTH = 28;
    SQLITE_IOERR_BEGIN_ATOMIC = 29;
    SQLITE_IOERR_COMMIT_ATOMIC = 30;
    SQLITE_IOERR_ROLLBACK_ATOMIC = 31;
    SQLITE_IOERR_DATA = 32;
    SQLITE_IOERR_CORRUPTFS = 33;
    SQLITE_IOERR_IN_PAGE = 34;
    SQLITE_IOERR_BADKEY = 35;
    SQLITE_IOERR_CODEC = 36;
}

extended_codes! { SQLITE_LOCKED;
    SQLITE_LOCKED_SHAREDCACHE = 1;
    SQLITE_LOCKED_VTAB = 2;
}
extended_codes! { SQLITE_BUSY;
    SQLITE_BUSY_RECOVERY = 1;
    SQLITE_BUSY_SNAPSHOT = 2;
    SQLITE_BUSY_TIMEOUT = 3;
}
extended_codes! { SQLITE_CANTOPEN;
    SQLITE_CANTOPEN_NOTEMPDIR = 1;
    SQLITE_CANTOPEN_ISDIR = 2;
    SQLITE_CANTOPEN_FULLPATH = 3;
    SQLITE_CANTOPEN_CONVPATH = 4;
    SQLITE_CANTOPEN_DIRTYWAL = 5;
    SQLITE_CANTOPEN_SYMLINK = 6;
}
extended_codes! { SQLITE_CORRUPT;
    SQLITE_CORRUPT_VTAB = 1;
    SQLITE_CORRUPT_SEQUENCE = 2;
    SQLITE_CORRUPT_INDEX = 3;
}
extended_codes! { SQLITE_READONLY;
    SQLITE_READONLY_RECOVERY = 1;
    SQLITE_READONLY_CANTLOCK = 2;
    SQLITE_READONLY_ROLLBACK = 3;
    SQLITE_READONLY_DBMOVED = 4;
    SQLITE_READONLY_CANTINIT = 5;
    SQLITE_READONLY_DIRECTORY = 6;
}
extended_codes! { SQLITE_ABORT; SQLITE_ABORT_ROLLBACK = 2; }
extended_codes! { SQLITE_CONSTRAINT;
    SQLITE_CONSTRAINT_CHECK = 1;
    SQLITE_CONSTRAINT_COMMITHOOK = 2;
    SQLITE_CONSTRAINT_FOREIGNKEY = 3;
    SQLITE_CONSTRAINT_FUNCTION = 4;
    SQLITE_CONSTRAINT_NOTNULL = 5;
    SQLITE_CONSTRAINT_PRIMARYKEY = 6;
    SQLITE_CONSTRAINT_TRIGGER = 7;
    SQLITE_CONSTRAINT_UNIQUE = 8;
    SQLITE_CONSTRAINT_VTAB = 9;
    SQLITE_CONSTRAINT_ROWID = 10;
    SQLITE_CONSTRAINT_PINNED = 11;
    SQLITE_CONSTRAINT_DATATYPE = 12;
}
extended_codes! { SQLITE_NOTICE;
    SQLITE_NOTICE_RECOVER_WAL = 1;
    SQLITE_NOTICE_RECOVER_ROLLBACK = 2;
    SQLITE_NOTICE_RBU = 3;
}
extended_codes! { SQLITE_WARNING; SQLITE_WARNING_AUTOINDEX = 1; }
extended_codes! { SQLITE_AUTH; SQLITE_AUTH_USER = 1; }
extended_codes! { SQLITE_OK;
    SQLITE_OK_LOAD_PERMANENTLY = 1;
    SQLITE_OK_SYMLINK = 2;
}

int_constants! {
    SQLITE_OPEN_READONLY = 0x0000_0001;
    SQLITE_OPEN_READWRITE = 0x0000_0002;
    SQLITE_OPEN_CREATE = 0x0000_0004;
    SQLITE_OPEN_DELETEONCLOSE = 0x0000_0008;
    SQLITE_OPEN_EXCLUSIVE = 0x0000_0010;
    SQLITE_OPEN_AUTOPROXY = 0x0000_0020;
    SQLITE_OPEN_URI = 0x0000_0040;
    SQLITE_OPEN_MEMORY = 0x0000_0080;
    SQLITE_OPEN_MAIN_DB = 0x0000_0100;
    SQLITE_OPEN_TEMP_DB = 0x0000_0200;
    SQLITE_OPEN_TRANSIENT_DB = 0x0000_0400;
    SQLITE_OPEN_MAIN_JOURNAL = 0x0000_0800;
    SQLITE_OPEN_TEMP_JOURNAL = 0x0000_1000;
    SQLITE_OPEN_SUBJOURNAL = 0x0000_2000;
    SQLITE_OPEN_SUPER_JOURNAL = 0x0000_4000;
    SQLITE_OPEN_NOMUTEX = 0x0000_8000;
    SQLITE_OPEN_FULLMUTEX = 0x0001_0000;
    SQLITE_OPEN_SHAREDCACHE = 0x0002_0000;
    SQLITE_OPEN_PRIVATECACHE = 0x0004_0000;
    SQLITE_OPEN_WAL = 0x0008_0000;
    SQLITE_OPEN_NOFOLLOW = 0x0100_0000;
    SQLITE_OPEN_EXRESCODE = 0x0200_0000;
    SQLITE_OPEN_MASTER_JOURNAL = SQLITE_OPEN_SUPER_JOURNAL;

    SQLITE_IOCAP_ATOMIC = 0x0001;
    SQLITE_IOCAP_ATOMIC512 = 0x0002;
    SQLITE_IOCAP_ATOMIC1K = 0x0004;
    SQLITE_IOCAP_ATOMIC2K = 0x0008;
    SQLITE_IOCAP_ATOMIC4K = 0x0010;
    SQLITE_IOCAP_ATOMIC8K = 0x0020;
    SQLITE_IOCAP_ATOMIC16K = 0x0040;
    SQLITE_IOCAP_ATOMIC32K = 0x0080;
    SQLITE_IOCAP_ATOMIC64K = 0x0100;
    SQLITE_IOCAP_SAFE_APPEND = 0x0200;
    SQLITE_IOCAP_SEQUENTIAL = 0x0400;
    SQLITE_IOCAP_UNDELETABLE_WHEN_OPEN = 0x0800;
    SQLITE_IOCAP_POWERSAFE_OVERWRITE = 0x1000;
    SQLITE_IOCAP_IMMUTABLE = 0x2000;
    SQLITE_IOCAP_BATCH_ATOMIC = 0x4000;
    SQLITE_IOCAP_SUBPAGE_READ = 0x8000;

    SQLITE_LOCK_NONE = 0;
    SQLITE_LOCK_SHARED = 1;
    SQLITE_LOCK_RESERVED = 2;
    SQLITE_LOCK_PENDING = 3;
    SQLITE_LOCK_EXCLUSIVE = 4;

    SQLITE_SYNC_NORMAL = 0x02;
    SQLITE_SYNC_FULL = 0x03;
    SQLITE_SYNC_DATAONLY = 0x10;

    SQLITE_FCNTL_LOCKSTATE = 1;
    SQLITE_FCNTL_GET_LOCKPROXYFILE = 2;
    SQLITE_FCNTL_SET_LOCKPROXYFILE = 3;
    SQLITE_FCNTL_LAST_ERRNO = 4;
    SQLITE_FCNTL_SIZE_HINT = 5;
    SQLITE_FCNTL_CHUNK_SIZE = 6;
    SQLITE_FCNTL_FILE_POINTER = 7;
    SQLITE_FCNTL_SYNC_OMITTED = 8;
    SQLITE_FCNTL_WIN32_AV_RETRY = 9;
    SQLITE_FCNTL_PERSIST_WAL = 10;
    SQLITE_FCNTL_OVERWRITE = 11;
    SQLITE_FCNTL_VFSNAME = 12;
    SQLITE_FCNTL_POWERSAFE_OVERWRITE = 13;
    SQLITE_FCNTL_PRAGMA = 14;
    SQLITE_FCNTL_BUSYHANDLER = 15;
    SQLITE_FCNTL_TEMPFILENAME = 16;
    SQLITE_FCNTL_MMAP_SIZE = 18;
    SQLITE_FCNTL_TRACE = 19;
    SQLITE_FCNTL_HAS_MOVED = 20;
    SQLITE_FCNTL_SYNC = 21;
    SQLITE_FCNTL_COMMIT_PHASETWO = 22;
    SQLITE_FCNTL_WIN32_SET_HANDLE = 23;
    SQLITE_FCNTL_WAL_BLOCK = 24;
    SQLITE_FCNTL_ZIPVFS = 25;
    SQLITE_FCNTL_RBU = 26;
    SQLITE_FCNTL_VFS_POINTER = 27;
    SQLITE_FCNTL_JOURNAL_POINTER = 28;
    SQLITE_FCNTL_WIN32_GET_HANDLE = 29;
    SQLITE_FCNTL_PDB = 30;
    SQLITE_FCNTL_BEGIN_ATOMIC_WRITE = 31;
    SQLITE_FCNTL_COMMIT_ATOMIC_WRITE = 32;
    SQLITE_FCNTL_ROLLBACK_ATOMIC_WRITE = 33;
    SQLITE_FCNTL_LOCK_TIMEOUT = 34;
    SQLITE_FCNTL_DATA_VERSION = 35;
    SQLITE_FCNTL_SIZE_LIMIT = 36;
    SQLITE_FCNTL_CKPT_DONE = 37;
    SQLITE_FCNTL_RESERVE_BYTES = 38;
    SQLITE_FCNTL_CKPT_START = 39;
    SQLITE_FCNTL_EXTERNAL_READER = 40;
    SQLITE_FCNTL_CKSM_FILE = 41;
    SQLITE_FCNTL_RESET_CACHE = 42;
    SQLITE_FCNTL_NULL_IO = 43;
    SQLITE_FCNTL_BLOCK_ON_CONNECT = 44;
    SQLITE_FCNTL_FILESTAT = 45;
    SQLITE_GET_LOCKPROXYFILE = SQLITE_FCNTL_GET_LOCKPROXYFILE;
    SQLITE_SET_LOCKPROXYFILE = SQLITE_FCNTL_SET_LOCKPROXYFILE;
    SQLITE_LAST_ERRNO = SQLITE_FCNTL_LAST_ERRNO;

    SQLITE_ACCESS_EXISTS = 0;
    SQLITE_ACCESS_READWRITE = 1;
    SQLITE_ACCESS_READ = 2;

    SQLITE_SHM_UNLOCK = 1;
    SQLITE_SHM_LOCK = 2;
    SQLITE_SHM_SHARED = 4;
    SQLITE_SHM_EXCLUSIVE = 8;
    SQLITE_SHM_NLOCK = 8;

    SQLITE_CONFIG_SINGLETHREAD = 1;
    SQLITE_CONFIG_MULTITHREAD = 2;
    SQLITE_CONFIG_SERIALIZED = 3;
    SQLITE_CONFIG_MALLOC = 4;
    SQLITE_CONFIG_GETMALLOC = 5;
    SQLITE_CONFIG_SCRATCH = 6;
    SQLITE_CONFIG_PAGECACHE = 7;
    SQLITE_CONFIG_HEAP = 8;
    SQLITE_CONFIG_MEMSTATUS = 9;
    SQLITE_CONFIG_MUTEX = 10;
    SQLITE_CONFIG_GETMUTEX = 11;
    SQLITE_CONFIG_LOOKASIDE = 13;
    SQLITE_CONFIG_PCACHE = 14;
    SQLITE_CONFIG_GETPCACHE = 15;
    SQLITE_CONFIG_LOG = 16;
    SQLITE_CONFIG_URI = 17;
    SQLITE_CONFIG_PCACHE2 = 18;
    SQLITE_CONFIG_GETPCACHE2 = 19;
    SQLITE_CONFIG_COVERING_INDEX_SCAN = 20;
    SQLITE_CONFIG_SQLLOG = 21;
    SQLITE_CONFIG_MMAP_SIZE = 22;
    SQLITE_CONFIG_WIN32_HEAPSIZE = 23;
    SQLITE_CONFIG_PCACHE_HDRSZ = 24;
    SQLITE_CONFIG_PMASZ = 25;
    SQLITE_CONFIG_STMTJRNL_SPILL = 26;
    SQLITE_CONFIG_SMALL_MALLOC = 27;
    SQLITE_CONFIG_SORTERREF_SIZE = 28;
    SQLITE_CONFIG_MEMDB_MAXSIZE = 29;
    SQLITE_CONFIG_ROWID_IN_VIEW = 30;

    SQLITE_DBCONFIG_MAINDBNAME = 1000;
    SQLITE_DBCONFIG_LOOKASIDE = 1001;
    SQLITE_DBCONFIG_ENABLE_FKEY = 1002;
    SQLITE_DBCONFIG_ENABLE_TRIGGER = 1003;
    SQLITE_DBCONFIG_ENABLE_FTS3_TOKENIZER = 1004;
    SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION = 1005;
    SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE = 1006;
    SQLITE_DBCONFIG_ENABLE_QPSG = 1007;
    SQLITE_DBCONFIG_TRIGGER_EQP = 1008;
    SQLITE_DBCONFIG_RESET_DATABASE = 1009;
    SQLITE_DBCONFIG_DEFENSIVE = 1010;
    SQLITE_DBCONFIG_WRITABLE_SCHEMA = 1011;
    SQLITE_DBCONFIG_LEGACY_ALTER_TABLE = 1012;
    SQLITE_DBCONFIG_DQS_DML = 1013;
    SQLITE_DBCONFIG_DQS_DDL = 1014;
    SQLITE_DBCONFIG_ENABLE_VIEW = 1015;
    SQLITE_DBCONFIG_LEGACY_FILE_FORMAT = 1016;
    SQLITE_DBCONFIG_TRUSTED_SCHEMA = 1017;
    SQLITE_DBCONFIG_STMT_SCANSTATUS = 1018;
    SQLITE_DBCONFIG_REVERSE_SCANORDER = 1019;
    SQLITE_DBCONFIG_ENABLE_ATTACH_CREATE = 1020;
    SQLITE_DBCONFIG_ENABLE_ATTACH_WRITE = 1021;
    SQLITE_DBCONFIG_ENABLE_COMMENTS = 1022;
    SQLITE_DBCONFIG_FP_DIGITS = 1023;
    SQLITE_DBCONFIG_VDBE_TRACE = 1024;
    SQLITE_DBCONFIG_MAX = SQLITE_DBCONFIG_VDBE_TRACE;

    SQLITE_SETLK_BLOCK_ON_CONNECT = 0x01;

    SQLITE_DENY = 1;
    SQLITE_IGNORE = 2;
    SQLITE_CREATE_INDEX = 1;
    SQLITE_CREATE_TABLE = 2;
    SQLITE_CREATE_TEMP_INDEX = 3;
    SQLITE_CREATE_TEMP_TABLE = 4;
    SQLITE_CREATE_TEMP_TRIGGER = 5;
    SQLITE_CREATE_TEMP_VIEW = 6;
    SQLITE_CREATE_TRIGGER = 7;
    SQLITE_CREATE_VIEW = 8;
    SQLITE_DELETE = 9;
    SQLITE_DROP_INDEX = 10;
    SQLITE_DROP_TABLE = 11;
    SQLITE_DROP_TEMP_INDEX = 12;
    SQLITE_DROP_TEMP_TABLE = 13;
    SQLITE_DROP_TEMP_TRIGGER = 14;
    SQLITE_DROP_TEMP_VIEW = 15;
    SQLITE_DROP_TRIGGER = 16;
    SQLITE_DROP_VIEW = 17;
    SQLITE_INSERT = 18;
    SQLITE_PRAGMA = 19;
    SQLITE_READ = 20;
    SQLITE_SELECT = 21;
    SQLITE_TRANSACTION = 22;
    SQLITE_UPDATE = 23;
    SQLITE_ATTACH = 24;
    SQLITE_DETACH = 25;
    SQLITE_ALTER_TABLE = 26;
    SQLITE_REINDEX = 27;
    SQLITE_ANALYZE = 28;
    SQLITE_CREATE_VTABLE = 29;
    SQLITE_DROP_VTABLE = 30;
    SQLITE_FUNCTION = 31;
    SQLITE_SAVEPOINT = 32;
    SQLITE_RECURSIVE = 33;

    SQLITE_TRACE_STMT = 0x01;
    SQLITE_TRACE_PROFILE = 0x02;
    SQLITE_TRACE_ROW = 0x04;
    SQLITE_TRACE_CLOSE = 0x08;

    SQLITE_LIMIT_LENGTH = 0;
    SQLITE_LIMIT_SQL_LENGTH = 1;
    SQLITE_LIMIT_COLUMN = 2;
    SQLITE_LIMIT_EXPR_DEPTH = 3;
    SQLITE_LIMIT_COMPOUND_SELECT = 4;
    SQLITE_LIMIT_VDBE_OP = 5;
    SQLITE_LIMIT_FUNCTION_ARG = 6;
    SQLITE_LIMIT_ATTACHED = 7;
    SQLITE_LIMIT_LIKE_PATTERN_LENGTH = 8;
    SQLITE_LIMIT_VARIABLE_NUMBER = 9;
    SQLITE_LIMIT_TRIGGER_DEPTH = 10;
    SQLITE_LIMIT_WORKER_THREADS = 11;
    SQLITE_LIMIT_PARSER_DEPTH = 12;
    SQLITE_LIMIT_SCHEMA = 13;
    SQLITE_LIMIT_TRIGGER_STEPS = 14;
    SQLITE_LIMIT_CTES = 15;

    SQLITE_PREPARE_PERSISTENT = 0x01;
    SQLITE_PREPARE_NORMALIZE = 0x02;
    SQLITE_PREPARE_NO_VTAB = 0x04;
    SQLITE_PREPARE_DONT_LOG = 0x10;
    SQLITE_PREPARE_FROM_DDL = 0x20;

    SQLITE_INTEGER = 1;
    SQLITE_FLOAT = 2;
    SQLITE_TEXT = 3;
    SQLITE3_TEXT = SQLITE_TEXT;
    SQLITE_BLOB = 4;
    SQLITE_NULL = 5;

    SQLITE_UTF8 = 1;
    SQLITE_UTF16LE = 2;
    SQLITE_UTF16BE = 3;
    SQLITE_UTF16 = 4;
    SQLITE_ANY = 5;
    SQLITE_UTF16_ALIGNED = 8;
    SQLITE_UTF8_ZT = 16;
    SQLITE_DETERMINISTIC = 0x0000_0800;
    SQLITE_DIRECTONLY = 0x0008_0000;
    SQLITE_SUBTYPE = 0x0010_0000;
    SQLITE_INNOCUOUS = 0x0020_0000;
    SQLITE_RESULT_SUBTYPE = 0x0100_0000;
    SQLITE_SELFORDER1 = 0x0200_0000;

    SQLITE_WIN32_DATA_DIRECTORY_TYPE = 1;
    SQLITE_WIN32_TEMP_DIRECTORY_TYPE = 2;

    SQLITE_TXN_NONE = 0;
    SQLITE_TXN_READ = 1;
    SQLITE_TXN_WRITE = 2;

    SQLITE_INDEX_SCAN_UNIQUE = 0x01;
    SQLITE_INDEX_SCAN_HEX = 0x02;
    SQLITE_INDEX_CONSTRAINT_EQ = 2;
    SQLITE_INDEX_CONSTRAINT_GT = 4;
    SQLITE_INDEX_CONSTRAINT_LE = 8;
    SQLITE_INDEX_CONSTRAINT_LT = 16;
    SQLITE_INDEX_CONSTRAINT_GE = 32;
    SQLITE_INDEX_CONSTRAINT_MATCH = 64;
    SQLITE_INDEX_CONSTRAINT_LIKE = 65;
    SQLITE_INDEX_CONSTRAINT_GLOB = 66;
    SQLITE_INDEX_CONSTRAINT_REGEXP = 67;
    SQLITE_INDEX_CONSTRAINT_NE = 68;
    SQLITE_INDEX_CONSTRAINT_ISNOT = 69;
    SQLITE_INDEX_CONSTRAINT_ISNOTNULL = 70;
    SQLITE_INDEX_CONSTRAINT_ISNULL = 71;
    SQLITE_INDEX_CONSTRAINT_IS = 72;
    SQLITE_INDEX_CONSTRAINT_LIMIT = 73;
    SQLITE_INDEX_CONSTRAINT_OFFSET = 74;
    SQLITE_INDEX_CONSTRAINT_FUNCTION = 150;

    SQLITE_MUTEX_FAST = 0;
    SQLITE_MUTEX_RECURSIVE = 1;
    SQLITE_MUTEX_STATIC_MAIN = 2;
    SQLITE_MUTEX_STATIC_MEM = 3;
    SQLITE_MUTEX_STATIC_OPEN = 4;
    SQLITE_MUTEX_STATIC_PRNG = 5;
    SQLITE_MUTEX_STATIC_LRU = 6;
    SQLITE_MUTEX_STATIC_PMEM = 7;
    SQLITE_MUTEX_STATIC_APP1 = 8;
    SQLITE_MUTEX_STATIC_APP2 = 9;
    SQLITE_MUTEX_STATIC_APP3 = 10;
    SQLITE_MUTEX_STATIC_VFS1 = 11;
    SQLITE_MUTEX_STATIC_VFS2 = 12;
    SQLITE_MUTEX_STATIC_VFS3 = 13;
    SQLITE_MUTEX_STATIC_MASTER = SQLITE_MUTEX_STATIC_MAIN;
    SQLITE_MUTEX_STATIC_MEM2 = SQLITE_MUTEX_STATIC_OPEN;
    SQLITE_MUTEX_STATIC_LRU2 = SQLITE_MUTEX_STATIC_PMEM;

    SQLITE_TESTCTRL_PRNG_SAVE = 5;
    SQLITE_TESTCTRL_PRNG_RESTORE = 6;
    SQLITE_TESTCTRL_PRNG_RESET = 7;
    SQLITE_TESTCTRL_FK_NO_ACTION = 7;
    SQLITE_TESTCTRL_BITVEC_TEST = 8;
    SQLITE_TESTCTRL_FAULT_INSTALL = 9;
    SQLITE_TESTCTRL_BENIGN_MALLOC_HOOKS = 10;
    SQLITE_TESTCTRL_PENDING_BYTE = 11;
    SQLITE_TESTCTRL_ASSERT = 12;
    SQLITE_TESTCTRL_ALWAYS = 13;
    SQLITE_TESTCTRL_RESERVE = 14;
    SQLITE_TESTCTRL_JSON_SELFCHECK = 14;
    SQLITE_TESTCTRL_OPTIMIZATIONS = 15;
    SQLITE_TESTCTRL_ISKEYWORD = 16;
    SQLITE_TESTCTRL_GETOPT = 16;
    SQLITE_TESTCTRL_SCRATCHMALLOC = 17;
    SQLITE_TESTCTRL_INTERNAL_FUNCTIONS = 17;
    SQLITE_TESTCTRL_LOCALTIME_FAULT = 18;
    SQLITE_TESTCTRL_EXPLAIN_STMT = 19;
    SQLITE_TESTCTRL_ONCE_RESET_THRESHOLD = 19;
    SQLITE_TESTCTRL_NEVER_CORRUPT = 20;
    SQLITE_TESTCTRL_VDBE_COVERAGE = 21;
    SQLITE_TESTCTRL_BYTEORDER = 22;
    SQLITE_TESTCTRL_ISINIT = 23;
    SQLITE_TESTCTRL_SORTER_MMAP = 24;
    SQLITE_TESTCTRL_IMPOSTER = 25;
    SQLITE_TESTCTRL_PARSER_COVERAGE = 26;
    SQLITE_TESTCTRL_RESULT_INTREAL = 27;
    SQLITE_TESTCTRL_PRNG_SEED = 28;
    SQLITE_TESTCTRL_EXTRA_SCHEMA_CHECKS = 29;
    SQLITE_TESTCTRL_SEEK_COUNT = 30;
    SQLITE_TESTCTRL_TRACEFLAGS = 31;
    SQLITE_TESTCTRL_TUNE = 32;
    SQLITE_TESTCTRL_LOGEST = 33;
    SQLITE_TESTCTRL_USELONGDOUBLE = 34;
    SQLITE_TESTCTRL_ATOF = 34;
    SQLITE_TESTCTRL_EXPIRE_STMTS = 35;
    SQLITE_TESTCTRL_FP_DIGITS = 36;
    SQLITE_TESTCTRL_FIRST = SQLITE_TESTCTRL_PRNG_SAVE;
    SQLITE_TESTCTRL_LAST = SQLITE_TESTCTRL_FP_DIGITS;

    SQLITE_COPY = 0;
    SQLITE_XFER = 1;
    SQLITE_FINISH = 2;

    SQLITE_STATUS_MEMORY_USED = 0;
    SQLITE_STATUS_PAGECACHE_USED = 1;
    SQLITE_STATUS_PAGECACHE_OVERFLOW = 2;
    SQLITE_STATUS_SCRATCH_USED = 3;
    SQLITE_STATUS_SCRATCH_OVERFLOW = 4;
    SQLITE_STATUS_MALLOC_SIZE = 5;
    SQLITE_STATUS_PARSER_STACK = 6;
    SQLITE_STATUS_PAGECACHE_SIZE = 7;
    SQLITE_STATUS_SCRATCH_SIZE = 8;
    SQLITE_STATUS_MALLOC_COUNT = 9;

    SQLITE_DBSTATUS_LOOKASIDE_USED = 0;
    SQLITE_DBSTATUS_CACHE_USED = 1;
    SQLITE_DBSTATUS_SCHEMA_USED = 2;
    SQLITE_DBSTATUS_STMT_USED = 3;
    SQLITE_DBSTATUS_LOOKASIDE_HIT = 4;
    SQLITE_DBSTATUS_LOOKASIDE_MISS_SIZE = 5;
    SQLITE_DBSTATUS_LOOKASIDE_MISS_FULL = 6;
    SQLITE_DBSTATUS_CACHE_HIT = 7;
    SQLITE_DBSTATUS_CACHE_MISS = 8;
    SQLITE_DBSTATUS_CACHE_WRITE = 9;
    SQLITE_DBSTATUS_DEFERRED_FKS = 10;
    SQLITE_DBSTATUS_CACHE_USED_SHARED = 11;
    SQLITE_DBSTATUS_CACHE_SPILL = 12;
    SQLITE_DBSTATUS_TEMPBUF_SPILL = 13;
    SQLITE_DBSTATUS_MAX = SQLITE_DBSTATUS_TEMPBUF_SPILL;

    SQLITE_STMTSTATUS_FULLSCAN_STEP = 1;
    SQLITE_STMTSTATUS_SORT = 2;
    SQLITE_STMTSTATUS_AUTOINDEX = 3;
    SQLITE_STMTSTATUS_VM_STEP = 4;
    SQLITE_STMTSTATUS_REPREPARE = 5;
    SQLITE_STMTSTATUS_RUN = 6;
    SQLITE_STMTSTATUS_FILTER_MISS = 7;
    SQLITE_STMTSTATUS_FILTER_HIT = 8;
    SQLITE_STMTSTATUS_MEMUSED = 99;

    SQLITE_CHECKPOINT_NOOP = -1;
    SQLITE_CHECKPOINT_PASSIVE = 0;
    SQLITE_CHECKPOINT_FULL = 1;
    SQLITE_CHECKPOINT_RESTART = 2;
    SQLITE_CHECKPOINT_TRUNCATE = 3;

    SQLITE_VTAB_CONSTRAINT_SUPPORT = 1;
    SQLITE_VTAB_INNOCUOUS = 2;
    SQLITE_VTAB_DIRECTONLY = 3;
    SQLITE_VTAB_USES_ALL_SCHEMAS = 4;
    SQLITE_ROLLBACK = 1;
    SQLITE_FAIL = 3;
    SQLITE_REPLACE = 5;

    SQLITE_SCANSTAT_NLOOP = 0;
    SQLITE_SCANSTAT_NVISIT = 1;
    SQLITE_SCANSTAT_EST = 2;
    SQLITE_SCANSTAT_NAME = 3;
    SQLITE_SCANSTAT_EXPLAIN = 4;
    SQLITE_SCANSTAT_SELECTID = 5;
    SQLITE_SCANSTAT_PARENTID = 6;
    SQLITE_SCANSTAT_NCYCLE = 7;
    SQLITE_SCANSTAT_COMPLEX = 0x01;

    SQLITE_SERIALIZE_NOCOPY = 0x01;
    SQLITE_DESERIALIZE_FREEONCLOSE = 1;
    SQLITE_DESERIALIZE_RESIZEABLE = 2;
    SQLITE_DESERIALIZE_READONLY = 4;

    SQLITE_CARRAY_INT32 = 0;
    SQLITE_CARRAY_INT64 = 1;
    SQLITE_CARRAY_DOUBLE = 2;
    SQLITE_CARRAY_TEXT = 3;
    SQLITE_CARRAY_BLOB = 4;
    CARRAY_INT32 = SQLITE_CARRAY_INT32;
    CARRAY_INT64 = SQLITE_CARRAY_INT64;
    CARRAY_DOUBLE = SQLITE_CARRAY_DOUBLE;
    CARRAY_TEXT = SQLITE_CARRAY_TEXT;
    CARRAY_BLOB = SQLITE_CARRAY_BLOB;

    NOT_WITHIN = 0;
    PARTLY_WITHIN = 1;
    FULLY_WITHIN = 2;

    FTS5_TOKENIZE_QUERY = 0x01;
    FTS5_TOKENIZE_PREFIX = 0x02;
    FTS5_TOKENIZE_DOCUMENT = 0x04;
    FTS5_TOKENIZE_AUX = 0x08;
    FTS5_TOKEN_COLOCATED = 0x01;
}

macro_rules! opaque_handles {
    ($($handle:ident),* $(,)?) => {$(
        #[repr(C)]
        pub struct $handle {
            _private: [u8; 0],
            _marker: PhantomData<(*mut (), PhantomPinned)>,
        }
    )*};
}

opaque_handles!(
    sqlite3,
    sqlite3_stmt,
    sqlite3_value,
    sqlite3_context,
    sqlite3_mutex,
    sqlite3_blob,
    sqlite3_str,
    sqlite3_pcache,
    sqlite3_backup,
    sqlite3_session,
    sqlite3_changeset_iter,
    sqlite3_changegroup,
    sqlite3_rebaser,
    Fts5Context,
    Fts5Tokenizer,
);

pub type sqlite_int64 = c_longlong;
pub type sqlite_uint64 = c_ulonglong;
pub type sqlite3_int64 = sqlite_int64;
pub type sqlite3_uint64 = sqlite_uint64;
pub type sqlite3_filename = *const c_char;
pub type sqlite3_rtree_dbl = c_double;
pub type sqlite3_syscall_ptr = Option<unsafe extern "C" fn()>;
pub type sqlite3_callback =
    Option<unsafe extern "C" fn(*mut c_void, c_int, *mut *mut c_char, *mut *mut c_char) -> c_int>;

pub type DestructorCallback = unsafe extern "C" fn(*mut c_void);

/// A SQLite byte-buffer destructor argument. Unlike a nullable function
/// pointer, this can also represent the all-ones `SQLITE_TRANSIENT` sentinel.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct sqlite3_destructor_type(*const c_void);

pub const SQLITE_STATIC: sqlite3_destructor_type = sqlite3_destructor_type(ptr::null());
pub const SQLITE_TRANSIENT: sqlite3_destructor_type =
    sqlite3_destructor_type(ptr::without_provenance(usize::MAX));

#[derive(Clone, Copy)]
pub enum Destructor {
    Static,
    Transient,
    Callback(DestructorCallback),
}

impl sqlite3_destructor_type {
    pub fn from_callback(callback: DestructorCallback) -> Self {
        Self(callback as *const c_void)
    }

    /// Decode the destructor without calling it or assuming ownership.
    ///
    /// # Safety
    /// A foreign value other than `SQLITE_STATIC` or `SQLITE_TRANSIENT`
    /// must be a C function pointer with the signature of `DestructorCallback`.
    pub unsafe fn decode(self) -> Destructor {
        if self.0.is_null() {
            Destructor::Static
        } else if self.0.addr() == usize::MAX {
            Destructor::Transient
        } else {
            // SAFETY: Neither sentinel reaches the conversion; the caller
            // guarantees the remaining value is a compatible function pointer.
            Destructor::Callback(unsafe {
                std::mem::transmute::<*const c_void, DestructorCallback>(self.0)
            })
        }
    }
}

// va_list is an ordinary pointer on Darwin ARM64, an adjusted array on
// SysV x86-64, and a by-value record on Linux AArch64.
#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
pub type VaList = *mut c_char;

#[cfg(all(unix, target_arch = "x86_64"))]
#[repr(C)]
pub struct SysvVaList {
    pub gp_offset: c_uint,
    pub fp_offset: c_uint,
    pub overflow_arg_area: *mut c_void,
    pub reg_save_area: *mut c_void,
}

#[cfg(all(unix, target_arch = "x86_64"))]
pub type VaList = *mut SysvVaList;

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[repr(C)]
pub struct VaList {
    pub stack: *mut c_void,
    pub gr_top: *mut c_void,
    pub vr_top: *mut c_void,
    pub gr_offs: c_int,
    pub vr_offs: c_int,
}

const _: () = {
    use std::mem::{align_of, size_of};

    assert!(size_of::<sqlite3_int64>() == 8);
    assert!(size_of::<sqlite3_uint64>() == 8);
    assert!(size_of::<sqlite3_destructor_type>() == size_of::<DestructorCallback>());
    assert!(align_of::<sqlite3_destructor_type>() == align_of::<DestructorCallback>());
};

#[repr(C)]
pub struct sqlite3_file {
    pub pMethods: *const sqlite3_io_methods,
}

#[repr(C)]
pub struct sqlite3_io_methods {
    pub iVersion: c_int,
    pub xClose: Option<unsafe extern "C" fn(*mut sqlite3_file) -> c_int>,
    pub xRead:
        Option<unsafe extern "C" fn(*mut sqlite3_file, *mut c_void, c_int, sqlite3_int64) -> c_int>,
    pub xWrite: Option<
        unsafe extern "C" fn(*mut sqlite3_file, *const c_void, c_int, sqlite3_int64) -> c_int,
    >,
    pub xTruncate: Option<unsafe extern "C" fn(*mut sqlite3_file, sqlite3_int64) -> c_int>,
    pub xSync: Option<unsafe extern "C" fn(*mut sqlite3_file, c_int) -> c_int>,
    pub xFileSize: Option<unsafe extern "C" fn(*mut sqlite3_file, *mut sqlite3_int64) -> c_int>,
    pub xLock: Option<unsafe extern "C" fn(*mut sqlite3_file, c_int) -> c_int>,
    pub xUnlock: Option<unsafe extern "C" fn(*mut sqlite3_file, c_int) -> c_int>,
    pub xCheckReservedLock: Option<unsafe extern "C" fn(*mut sqlite3_file, *mut c_int) -> c_int>,
    pub xFileControl: Option<unsafe extern "C" fn(*mut sqlite3_file, c_int, *mut c_void) -> c_int>,
    pub xSectorSize: Option<unsafe extern "C" fn(*mut sqlite3_file) -> c_int>,
    pub xDeviceCharacteristics: Option<unsafe extern "C" fn(*mut sqlite3_file) -> c_int>,
    // The returned C region is volatile; the consumer chooses volatile accesses.
    pub xShmMap: Option<
        unsafe extern "C" fn(*mut sqlite3_file, c_int, c_int, c_int, *mut *mut c_void) -> c_int,
    >,
    pub xShmLock: Option<unsafe extern "C" fn(*mut sqlite3_file, c_int, c_int, c_int) -> c_int>,
    pub xShmBarrier: Option<unsafe extern "C" fn(*mut sqlite3_file)>,
    pub xShmUnmap: Option<unsafe extern "C" fn(*mut sqlite3_file, c_int) -> c_int>,
    pub xFetch: Option<
        unsafe extern "C" fn(*mut sqlite3_file, sqlite3_int64, c_int, *mut *mut c_void) -> c_int,
    >,
    pub xUnfetch:
        Option<unsafe extern "C" fn(*mut sqlite3_file, sqlite3_int64, *mut c_void) -> c_int>,
}

#[repr(C)]
pub struct sqlite3_vfs {
    pub iVersion: c_int,
    pub szOsFile: c_int,
    pub mxPathname: c_int,
    pub pNext: *mut sqlite3_vfs,
    pub zName: *const c_char,
    pub pAppData: *mut c_void,
    pub xOpen: Option<
        unsafe extern "C" fn(
            *mut sqlite3_vfs,
            sqlite3_filename,
            *mut sqlite3_file,
            c_int,
            *mut c_int,
        ) -> c_int,
    >,
    pub xDelete: Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char, c_int) -> c_int>,
    pub xAccess:
        Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char, c_int, *mut c_int) -> c_int>,
    pub xFullPathname:
        Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char, c_int, *mut c_char) -> c_int>,
    pub xDlOpen: Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char) -> *mut c_void>,
    pub xDlError: Option<unsafe extern "C" fn(*mut sqlite3_vfs, c_int, *mut c_char)>,
    pub xDlSym: Option<
        unsafe extern "C" fn(*mut sqlite3_vfs, *mut c_void, *const c_char) -> sqlite3_syscall_ptr,
    >,
    pub xDlClose: Option<unsafe extern "C" fn(*mut sqlite3_vfs, *mut c_void)>,
    pub xRandomness: Option<unsafe extern "C" fn(*mut sqlite3_vfs, c_int, *mut c_char) -> c_int>,
    pub xSleep: Option<unsafe extern "C" fn(*mut sqlite3_vfs, c_int) -> c_int>,
    pub xCurrentTime: Option<unsafe extern "C" fn(*mut sqlite3_vfs, *mut c_double) -> c_int>,
    pub xGetLastError: Option<unsafe extern "C" fn(*mut sqlite3_vfs, c_int, *mut c_char) -> c_int>,
    pub xCurrentTimeInt64:
        Option<unsafe extern "C" fn(*mut sqlite3_vfs, *mut sqlite3_int64) -> c_int>,
    pub xSetSystemCall:
        Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char, sqlite3_syscall_ptr) -> c_int>,
    pub xGetSystemCall:
        Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char) -> sqlite3_syscall_ptr>,
    pub xNextSystemCall:
        Option<unsafe extern "C" fn(*mut sqlite3_vfs, *const c_char) -> *const c_char>,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct sqlite3_mem_methods {
    pub xMalloc: Option<unsafe extern "C" fn(c_int) -> *mut c_void>,
    pub xFree: Option<DestructorCallback>,
    pub xRealloc: Option<unsafe extern "C" fn(*mut c_void, c_int) -> *mut c_void>,
    pub xSize: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    pub xRoundup: Option<unsafe extern "C" fn(c_int) -> c_int>,
    pub xInit: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    pub xShutdown: Option<DestructorCallback>,
    pub pAppData: *mut c_void,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct sqlite3_mutex_methods {
    pub xMutexInit: Option<unsafe extern "C" fn() -> c_int>,
    pub xMutexEnd: Option<unsafe extern "C" fn() -> c_int>,
    pub xMutexAlloc: Option<unsafe extern "C" fn(c_int) -> *mut sqlite3_mutex>,
    pub xMutexFree: Option<unsafe extern "C" fn(*mut sqlite3_mutex)>,
    pub xMutexEnter: Option<unsafe extern "C" fn(*mut sqlite3_mutex)>,
    pub xMutexTry: Option<unsafe extern "C" fn(*mut sqlite3_mutex) -> c_int>,
    pub xMutexLeave: Option<unsafe extern "C" fn(*mut sqlite3_mutex)>,
    pub xMutexHeld: Option<unsafe extern "C" fn(*mut sqlite3_mutex) -> c_int>,
    pub xMutexNotheld: Option<unsafe extern "C" fn(*mut sqlite3_mutex) -> c_int>,
}

#[repr(C)]
pub struct sqlite3_pcache_page {
    pub pBuf: *mut c_void,
    pub pExtra: *mut c_void,
}

#[repr(C)]
pub struct sqlite3_pcache_methods {
    pub pArg: *mut c_void,
    pub xInit: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    pub xShutdown: Option<DestructorCallback>,
    pub xCreate: Option<unsafe extern "C" fn(c_int, c_int) -> *mut sqlite3_pcache>,
    pub xCachesize: Option<unsafe extern "C" fn(*mut sqlite3_pcache, c_int)>,
    pub xPagecount: Option<unsafe extern "C" fn(*mut sqlite3_pcache) -> c_int>,
    pub xFetch: Option<unsafe extern "C" fn(*mut sqlite3_pcache, c_uint, c_int) -> *mut c_void>,
    pub xUnpin: Option<unsafe extern "C" fn(*mut sqlite3_pcache, *mut c_void, c_int)>,
    pub xRekey: Option<unsafe extern "C" fn(*mut sqlite3_pcache, *mut c_void, c_uint, c_uint)>,
    pub xTruncate: Option<unsafe extern "C" fn(*mut sqlite3_pcache, c_uint)>,
    pub xDestroy: Option<unsafe extern "C" fn(*mut sqlite3_pcache)>,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct sqlite3_pcache_methods2 {
    pub iVersion: c_int,
    pub pArg: *mut c_void,
    pub xInit: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    pub xShutdown: Option<DestructorCallback>,
    pub xCreate: Option<unsafe extern "C" fn(c_int, c_int, c_int) -> *mut sqlite3_pcache>,
    pub xCachesize: Option<unsafe extern "C" fn(*mut sqlite3_pcache, c_int)>,
    pub xPagecount: Option<unsafe extern "C" fn(*mut sqlite3_pcache) -> c_int>,
    pub xFetch: Option<
        unsafe extern "C" fn(*mut sqlite3_pcache, c_uint, c_int) -> *mut sqlite3_pcache_page,
    >,
    pub xUnpin: Option<unsafe extern "C" fn(*mut sqlite3_pcache, *mut sqlite3_pcache_page, c_int)>,
    pub xRekey:
        Option<unsafe extern "C" fn(*mut sqlite3_pcache, *mut sqlite3_pcache_page, c_uint, c_uint)>,
    pub xTruncate: Option<unsafe extern "C" fn(*mut sqlite3_pcache, c_uint)>,
    pub xDestroy: Option<unsafe extern "C" fn(*mut sqlite3_pcache)>,
    pub xShrink: Option<unsafe extern "C" fn(*mut sqlite3_pcache)>,
}

pub type SqlFunction =
    Option<unsafe extern "C" fn(*mut sqlite3_context, c_int, *mut *mut sqlite3_value)>;
pub type SqlFinal = Option<unsafe extern "C" fn(*mut sqlite3_context)>;

pub type VtabConnect = Option<
    unsafe extern "C" fn(
        *mut sqlite3,
        *mut c_void,
        c_int,
        *const *const c_char,
        *mut *mut sqlite3_vtab,
        *mut *mut c_char,
    ) -> c_int,
>;

#[repr(C)]
pub struct sqlite3_module {
    pub iVersion: c_int,
    pub xCreate: VtabConnect,
    pub xConnect: VtabConnect,
    pub xBestIndex:
        Option<unsafe extern "C" fn(*mut sqlite3_vtab, *mut sqlite3_index_info) -> c_int>,
    pub xDisconnect: Option<unsafe extern "C" fn(*mut sqlite3_vtab) -> c_int>,
    pub xDestroy: Option<unsafe extern "C" fn(*mut sqlite3_vtab) -> c_int>,
    pub xOpen:
        Option<unsafe extern "C" fn(*mut sqlite3_vtab, *mut *mut sqlite3_vtab_cursor) -> c_int>,
    pub xClose: Option<unsafe extern "C" fn(*mut sqlite3_vtab_cursor) -> c_int>,
    pub xFilter: Option<
        unsafe extern "C" fn(
            *mut sqlite3_vtab_cursor,
            c_int,
            *const c_char,
            c_int,
            *mut *mut sqlite3_value,
        ) -> c_int,
    >,
    pub xNext: Option<unsafe extern "C" fn(*mut sqlite3_vtab_cursor) -> c_int>,
    pub xEof: Option<unsafe extern "C" fn(*mut sqlite3_vtab_cursor) -> c_int>,
    pub xColumn: Option<
        unsafe extern "C" fn(*mut sqlite3_vtab_cursor, *mut sqlite3_context, c_int) -> c_int,
    >,
    pub xRowid: Option<unsafe extern "C" fn(*mut sqlite3_vtab_cursor, *mut sqlite3_int64) -> c_int>,
    pub xUpdate: Option<
        unsafe extern "C" fn(
            *mut sqlite3_vtab,
            c_int,
            *mut *mut sqlite3_value,
            *mut sqlite3_int64,
        ) -> c_int,
    >,
    pub xBegin: Option<unsafe extern "C" fn(*mut sqlite3_vtab) -> c_int>,
    pub xSync: Option<unsafe extern "C" fn(*mut sqlite3_vtab) -> c_int>,
    pub xCommit: Option<unsafe extern "C" fn(*mut sqlite3_vtab) -> c_int>,
    pub xRollback: Option<unsafe extern "C" fn(*mut sqlite3_vtab) -> c_int>,
    pub xFindFunction: Option<
        unsafe extern "C" fn(
            *mut sqlite3_vtab,
            c_int,
            *const c_char,
            *mut SqlFunction,
            *mut *mut c_void,
        ) -> c_int,
    >,
    pub xRename: Option<unsafe extern "C" fn(*mut sqlite3_vtab, *const c_char) -> c_int>,
    pub xSavepoint: Option<unsafe extern "C" fn(*mut sqlite3_vtab, c_int) -> c_int>,
    pub xRelease: Option<unsafe extern "C" fn(*mut sqlite3_vtab, c_int) -> c_int>,
    pub xRollbackTo: Option<unsafe extern "C" fn(*mut sqlite3_vtab, c_int) -> c_int>,
    pub xShadowName: Option<unsafe extern "C" fn(*const c_char) -> c_int>,
    pub xIntegrity: Option<
        unsafe extern "C" fn(
            *mut sqlite3_vtab,
            *const c_char,
            *const c_char,
            c_int,
            *mut *mut c_char,
        ) -> c_int,
    >,
}

#[repr(C)]
pub struct sqlite3_index_constraint {
    pub iColumn: c_int,
    pub op: c_uchar,
    pub usable: c_uchar,
    pub iTermOffset: c_int,
}

#[repr(C)]
pub struct sqlite3_index_orderby {
    pub iColumn: c_int,
    pub desc: c_uchar,
}

#[repr(C)]
pub struct sqlite3_index_constraint_usage {
    pub argvIndex: c_int,
    pub omit: c_uchar,
}

#[repr(C)]
pub struct sqlite3_index_info {
    pub nConstraint: c_int,
    pub aConstraint: *mut sqlite3_index_constraint,
    pub nOrderBy: c_int,
    pub aOrderBy: *mut sqlite3_index_orderby,
    pub aConstraintUsage: *mut sqlite3_index_constraint_usage,
    pub idxNum: c_int,
    pub idxStr: *mut c_char,
    pub needToFreeIdxStr: c_int,
    pub orderByConsumed: c_int,
    pub estimatedCost: c_double,
    pub estimatedRows: sqlite3_int64,
    pub idxFlags: c_int,
    pub colUsed: sqlite3_uint64,
}

#[repr(C)]
pub struct sqlite3_vtab {
    pub pModule: *const sqlite3_module,
    pub nRef: c_int,
    pub zErrMsg: *mut c_char,
}

#[repr(C)]
pub struct sqlite3_vtab_cursor {
    pub pVtab: *mut sqlite3_vtab,
}

#[repr(C)]
pub struct sqlite3_snapshot {
    pub hidden: [c_uchar; 48],
}

#[repr(C)]
pub struct sqlite3_rtree_geometry {
    pub pContext: *mut c_void,
    pub nParam: c_int,
    pub aParam: *mut sqlite3_rtree_dbl,
    pub pUser: *mut c_void,
    pub xDelUser: Option<DestructorCallback>,
}

#[repr(C)]
pub struct sqlite3_rtree_query_info {
    pub pContext: *mut c_void,
    pub nParam: c_int,
    pub aParam: *mut sqlite3_rtree_dbl,
    pub pUser: *mut c_void,
    pub xDelUser: Option<DestructorCallback>,
    pub aCoord: *mut sqlite3_rtree_dbl,
    pub anQueue: *mut c_uint,
    pub nCoord: c_int,
    pub iLevel: c_int,
    pub mxLevel: c_int,
    pub iRowid: sqlite3_int64,
    pub rParentScore: sqlite3_rtree_dbl,
    pub eParentWithin: c_int,
    pub eWithin: c_int,
    pub rScore: sqlite3_rtree_dbl,
    pub apSqlParam: *mut *mut sqlite3_value,
}

pub type RtreeGeometryCallback = Option<
    unsafe extern "C" fn(
        *mut sqlite3_rtree_geometry,
        c_int,
        *mut sqlite3_rtree_dbl,
        *mut c_int,
    ) -> c_int,
>;
pub type RtreeQueryCallback = Option<unsafe extern "C" fn(*mut sqlite3_rtree_query_info) -> c_int>;

pub type fts5_extension_function = Option<
    unsafe extern "C" fn(
        *const Fts5ExtensionApi,
        *mut Fts5Context,
        *mut sqlite3_context,
        c_int,
        *mut *mut sqlite3_value,
    ),
>;
pub type Fts5Token =
    Option<unsafe extern "C" fn(*mut c_void, c_int, *const c_char, c_int, c_int, c_int) -> c_int>;
pub type Fts5QueryPhrase =
    Option<unsafe extern "C" fn(*const Fts5ExtensionApi, *mut Fts5Context, *mut c_void) -> c_int>;
pub type Fts5TokenizerCreate = Option<
    unsafe extern "C" fn(*mut c_void, *mut *const c_char, c_int, *mut *mut Fts5Tokenizer) -> c_int,
>;

#[repr(C)]
pub struct Fts5PhraseIter {
    pub a: *const c_uchar,
    pub b: *const c_uchar,
}

#[repr(C)]
pub struct Fts5ExtensionApi {
    pub iVersion: c_int,
    pub xUserData: Option<unsafe extern "C" fn(*mut Fts5Context) -> *mut c_void>,
    pub xColumnCount: Option<unsafe extern "C" fn(*mut Fts5Context) -> c_int>,
    pub xRowCount: Option<unsafe extern "C" fn(*mut Fts5Context, *mut sqlite3_int64) -> c_int>,
    pub xColumnTotalSize:
        Option<unsafe extern "C" fn(*mut Fts5Context, c_int, *mut sqlite3_int64) -> c_int>,
    pub xTokenize: Option<
        unsafe extern "C" fn(
            *mut Fts5Context,
            *const c_char,
            c_int,
            *mut c_void,
            Fts5Token,
        ) -> c_int,
    >,
    pub xPhraseCount: Option<unsafe extern "C" fn(*mut Fts5Context) -> c_int>,
    pub xPhraseSize: Option<unsafe extern "C" fn(*mut Fts5Context, c_int) -> c_int>,
    pub xInstCount: Option<unsafe extern "C" fn(*mut Fts5Context, *mut c_int) -> c_int>,
    pub xInst: Option<
        unsafe extern "C" fn(*mut Fts5Context, c_int, *mut c_int, *mut c_int, *mut c_int) -> c_int,
    >,
    pub xRowid: Option<unsafe extern "C" fn(*mut Fts5Context) -> sqlite3_int64>,
    pub xColumnText: Option<
        unsafe extern "C" fn(*mut Fts5Context, c_int, *mut *const c_char, *mut c_int) -> c_int,
    >,
    pub xColumnSize: Option<unsafe extern "C" fn(*mut Fts5Context, c_int, *mut c_int) -> c_int>,
    pub xQueryPhrase: Option<
        unsafe extern "C" fn(*mut Fts5Context, c_int, *mut c_void, Fts5QueryPhrase) -> c_int,
    >,
    pub xSetAuxdata: Option<
        unsafe extern "C" fn(*mut Fts5Context, *mut c_void, Option<DestructorCallback>) -> c_int,
    >,
    pub xGetAuxdata: Option<unsafe extern "C" fn(*mut Fts5Context, c_int) -> *mut c_void>,
    pub xPhraseFirst: Option<
        unsafe extern "C" fn(
            *mut Fts5Context,
            c_int,
            *mut Fts5PhraseIter,
            *mut c_int,
            *mut c_int,
        ) -> c_int,
    >,
    pub xPhraseNext:
        Option<unsafe extern "C" fn(*mut Fts5Context, *mut Fts5PhraseIter, *mut c_int, *mut c_int)>,
    pub xPhraseFirstColumn: Option<
        unsafe extern "C" fn(*mut Fts5Context, c_int, *mut Fts5PhraseIter, *mut c_int) -> c_int,
    >,
    pub xPhraseNextColumn:
        Option<unsafe extern "C" fn(*mut Fts5Context, *mut Fts5PhraseIter, *mut c_int)>,
    pub xQueryToken: Option<
        unsafe extern "C" fn(
            *mut Fts5Context,
            c_int,
            c_int,
            *mut *const c_char,
            *mut c_int,
        ) -> c_int,
    >,
    pub xInstToken: Option<
        unsafe extern "C" fn(
            *mut Fts5Context,
            c_int,
            c_int,
            *mut *const c_char,
            *mut c_int,
        ) -> c_int,
    >,
    pub xColumnLocale: Option<
        unsafe extern "C" fn(*mut Fts5Context, c_int, *mut *const c_char, *mut c_int) -> c_int,
    >,
    pub xTokenize_v2: Option<
        unsafe extern "C" fn(
            *mut Fts5Context,
            *const c_char,
            c_int,
            *const c_char,
            c_int,
            *mut c_void,
            Fts5Token,
        ) -> c_int,
    >,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct fts5_tokenizer {
    pub xCreate: Fts5TokenizerCreate,
    pub xDelete: Option<unsafe extern "C" fn(*mut Fts5Tokenizer)>,
    pub xTokenize: Option<
        unsafe extern "C" fn(
            *mut Fts5Tokenizer,
            *mut c_void,
            c_int,
            *const c_char,
            c_int,
            Fts5Token,
        ) -> c_int,
    >,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct fts5_tokenizer_v2 {
    pub iVersion: c_int,
    pub xCreate: Fts5TokenizerCreate,
    pub xDelete: Option<unsafe extern "C" fn(*mut Fts5Tokenizer)>,
    pub xTokenize: Option<
        unsafe extern "C" fn(
            *mut Fts5Tokenizer,
            *mut c_void,
            c_int,
            *const c_char,
            c_int,
            *const c_char,
            c_int,
            Fts5Token,
        ) -> c_int,
    >,
}

#[repr(C)]
pub struct fts5_api {
    pub iVersion: c_int,
    pub xCreateTokenizer: Option<
        unsafe extern "C" fn(
            *mut fts5_api,
            *const c_char,
            *mut c_void,
            *mut fts5_tokenizer,
            Option<DestructorCallback>,
        ) -> c_int,
    >,
    pub xFindTokenizer: Option<
        unsafe extern "C" fn(
            *mut fts5_api,
            *const c_char,
            *mut *mut c_void,
            *mut fts5_tokenizer,
        ) -> c_int,
    >,
    pub xCreateFunction: Option<
        unsafe extern "C" fn(
            *mut fts5_api,
            *const c_char,
            *mut c_void,
            fts5_extension_function,
            Option<DestructorCallback>,
        ) -> c_int,
    >,
    pub xCreateTokenizer_v2: Option<
        unsafe extern "C" fn(
            *mut fts5_api,
            *const c_char,
            *mut c_void,
            *mut fts5_tokenizer_v2,
            Option<DestructorCallback>,
        ) -> c_int,
    >,
    pub xFindTokenizer_v2: Option<
        unsafe extern "C" fn(
            *mut fts5_api,
            *const c_char,
            *mut *mut c_void,
            *mut *mut fts5_tokenizer_v2,
        ) -> c_int,
    >,
}

pub type ChangesetInput =
    Option<unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_int) -> c_int>;
pub type ChangesetOutput = Option<unsafe extern "C" fn(*mut c_void, *const c_void, c_int) -> c_int>;
pub type ChangesetTableFilter = Option<unsafe extern "C" fn(*mut c_void, *const c_char) -> c_int>;
pub type ChangesetFilter =
    Option<unsafe extern "C" fn(*mut c_void, *mut sqlite3_changeset_iter) -> c_int>;
pub type ChangesetConflict =
    Option<unsafe extern "C" fn(*mut c_void, c_int, *mut sqlite3_changeset_iter) -> c_int>;
pub type PreupdateHook = Option<
    unsafe extern "C" fn(
        *mut c_void,
        *mut sqlite3,
        c_int,
        *const c_char,
        *const c_char,
        sqlite3_int64,
        sqlite3_int64,
    ),
>;

// Remaining functions also present in sqlite3ext.h are declared with their table slots.
unsafe extern "C" {
    pub fn sqlite3_initialize() -> c_int;
    pub fn sqlite3_shutdown() -> c_int;
    pub fn sqlite3_os_init() -> c_int;
    pub fn sqlite3_os_end() -> c_int;
    pub fn sqlite3_config(op: c_int, ...) -> c_int;
    pub fn sqlite3_enable_load_extension(db: *mut sqlite3, enabled: c_int) -> c_int;
    pub fn sqlite3_memory_alarm(
        alarm: Option<unsafe extern "C" fn(*mut c_void, sqlite3_int64, c_int)>,
        arg: *mut c_void,
        threshold: sqlite3_int64,
    ) -> c_int;
    pub fn sqlite3_preupdate_hook(
        db: *mut sqlite3,
        hook: PreupdateHook,
        arg: *mut c_void,
    ) -> *mut c_void;
    pub fn sqlite3_preupdate_old(
        db: *mut sqlite3,
        column: c_int,
        value: *mut *mut sqlite3_value,
    ) -> c_int;
    pub fn sqlite3_preupdate_count(db: *mut sqlite3) -> c_int;
    pub fn sqlite3_preupdate_depth(db: *mut sqlite3) -> c_int;
    pub fn sqlite3_preupdate_new(
        db: *mut sqlite3,
        column: c_int,
        value: *mut *mut sqlite3_value,
    ) -> c_int;
    pub fn sqlite3_preupdate_blobwrite(db: *mut sqlite3) -> c_int;

    pub fn sqlite3_rtree_geometry_callback(
        db: *mut sqlite3,
        name: *const c_char,
        callback: RtreeGeometryCallback,
        context: *mut c_void,
    ) -> c_int;
    pub fn sqlite3_rtree_query_callback(
        db: *mut sqlite3,
        name: *const c_char,
        callback: RtreeQueryCallback,
        context: *mut c_void,
        destroy: Option<DestructorCallback>,
    ) -> c_int;

    pub fn sqlite3session_create(
        db: *mut sqlite3,
        schema: *const c_char,
        session: *mut *mut sqlite3_session,
    ) -> c_int;
    pub fn sqlite3session_delete(session: *mut sqlite3_session);
    pub fn sqlite3session_object_config(
        session: *mut sqlite3_session,
        op: c_int,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3session_enable(session: *mut sqlite3_session, enabled: c_int) -> c_int;
    pub fn sqlite3session_indirect(session: *mut sqlite3_session, indirect: c_int) -> c_int;
    pub fn sqlite3session_attach(session: *mut sqlite3_session, table: *const c_char) -> c_int;
    pub fn sqlite3session_table_filter(
        session: *mut sqlite3_session,
        filter: ChangesetTableFilter,
        arg: *mut c_void,
    );
    pub fn sqlite3session_changeset(
        session: *mut sqlite3_session,
        size: *mut c_int,
        changeset: *mut *mut c_void,
    ) -> c_int;
    pub fn sqlite3session_changeset_size(session: *mut sqlite3_session) -> sqlite3_int64;
    pub fn sqlite3session_diff(
        session: *mut sqlite3_session,
        from: *const c_char,
        table: *const c_char,
        error: *mut *mut c_char,
    ) -> c_int;
    pub fn sqlite3session_patchset(
        session: *mut sqlite3_session,
        size: *mut c_int,
        patchset: *mut *mut c_void,
    ) -> c_int;
    pub fn sqlite3session_isempty(session: *mut sqlite3_session) -> c_int;
    pub fn sqlite3session_memory_used(session: *mut sqlite3_session) -> sqlite3_int64;
    pub fn sqlite3session_changeset_strm(
        session: *mut sqlite3_session,
        output: ChangesetOutput,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3session_patchset_strm(
        session: *mut sqlite3_session,
        output: ChangesetOutput,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3session_config(op: c_int, arg: *mut c_void) -> c_int;

    pub fn sqlite3changeset_start(
        iter: *mut *mut sqlite3_changeset_iter,
        size: c_int,
        changeset: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_start_v2(
        iter: *mut *mut sqlite3_changeset_iter,
        size: c_int,
        changeset: *mut c_void,
        flags: c_int,
    ) -> c_int;
    pub fn sqlite3changeset_start_strm(
        iter: *mut *mut sqlite3_changeset_iter,
        input: ChangesetInput,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_start_v2_strm(
        iter: *mut *mut sqlite3_changeset_iter,
        input: ChangesetInput,
        arg: *mut c_void,
        flags: c_int,
    ) -> c_int;
    pub fn sqlite3changeset_next(iter: *mut sqlite3_changeset_iter) -> c_int;
    pub fn sqlite3changeset_op(
        iter: *mut sqlite3_changeset_iter,
        table: *mut *const c_char,
        columns: *mut c_int,
        op: *mut c_int,
        indirect: *mut c_int,
    ) -> c_int;
    pub fn sqlite3changeset_pk(
        iter: *mut sqlite3_changeset_iter,
        primary_key: *mut *mut c_uchar,
        columns: *mut c_int,
    ) -> c_int;
    pub fn sqlite3changeset_old(
        iter: *mut sqlite3_changeset_iter,
        column: c_int,
        value: *mut *mut sqlite3_value,
    ) -> c_int;
    pub fn sqlite3changeset_new(
        iter: *mut sqlite3_changeset_iter,
        column: c_int,
        value: *mut *mut sqlite3_value,
    ) -> c_int;
    pub fn sqlite3changeset_conflict(
        iter: *mut sqlite3_changeset_iter,
        column: c_int,
        value: *mut *mut sqlite3_value,
    ) -> c_int;
    pub fn sqlite3changeset_fk_conflicts(
        iter: *mut sqlite3_changeset_iter,
        count: *mut c_int,
    ) -> c_int;
    pub fn sqlite3changeset_finalize(iter: *mut sqlite3_changeset_iter) -> c_int;
    pub fn sqlite3changeset_invert(
        size: c_int,
        input: *const c_void,
        out_size: *mut c_int,
        output: *mut *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_invert_strm(
        input: ChangesetInput,
        in_arg: *mut c_void,
        output: ChangesetOutput,
        out_arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_concat(
        a_size: c_int,
        a: *mut c_void,
        b_size: c_int,
        b: *mut c_void,
        out_size: *mut c_int,
        output: *mut *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_concat_strm(
        a: ChangesetInput,
        a_arg: *mut c_void,
        b: ChangesetInput,
        b_arg: *mut c_void,
        output: ChangesetOutput,
        out_arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_apply(
        db: *mut sqlite3,
        size: c_int,
        changeset: *mut c_void,
        filter: ChangesetTableFilter,
        conflict: ChangesetConflict,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_apply_v2(
        db: *mut sqlite3,
        size: c_int,
        changeset: *mut c_void,
        filter: ChangesetTableFilter,
        conflict: ChangesetConflict,
        arg: *mut c_void,
        rebase: *mut *mut c_void,
        rebase_size: *mut c_int,
        flags: c_int,
    ) -> c_int;
    pub fn sqlite3changeset_apply_v3(
        db: *mut sqlite3,
        size: c_int,
        changeset: *mut c_void,
        filter: ChangesetFilter,
        conflict: ChangesetConflict,
        arg: *mut c_void,
        rebase: *mut *mut c_void,
        rebase_size: *mut c_int,
        flags: c_int,
    ) -> c_int;
    pub fn sqlite3changeset_apply_strm(
        db: *mut sqlite3,
        input: ChangesetInput,
        in_arg: *mut c_void,
        filter: ChangesetTableFilter,
        conflict: ChangesetConflict,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changeset_apply_v2_strm(
        db: *mut sqlite3,
        input: ChangesetInput,
        in_arg: *mut c_void,
        filter: ChangesetTableFilter,
        conflict: ChangesetConflict,
        arg: *mut c_void,
        rebase: *mut *mut c_void,
        rebase_size: *mut c_int,
        flags: c_int,
    ) -> c_int;
    pub fn sqlite3changeset_apply_v3_strm(
        db: *mut sqlite3,
        input: ChangesetInput,
        in_arg: *mut c_void,
        filter: ChangesetFilter,
        conflict: ChangesetConflict,
        arg: *mut c_void,
        rebase: *mut *mut c_void,
        rebase_size: *mut c_int,
        flags: c_int,
    ) -> c_int;

    pub fn sqlite3changegroup_new(group: *mut *mut sqlite3_changegroup) -> c_int;
    pub fn sqlite3changegroup_schema(
        group: *mut sqlite3_changegroup,
        db: *mut sqlite3,
        schema: *const c_char,
    ) -> c_int;
    pub fn sqlite3changegroup_add(
        group: *mut sqlite3_changegroup,
        size: c_int,
        data: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changegroup_add_strm(
        group: *mut sqlite3_changegroup,
        input: ChangesetInput,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changegroup_add_change(
        group: *mut sqlite3_changegroup,
        iter: *mut sqlite3_changeset_iter,
    ) -> c_int;
    pub fn sqlite3changegroup_output(
        group: *mut sqlite3_changegroup,
        size: *mut c_int,
        data: *mut *mut c_void,
    ) -> c_int;
    pub fn sqlite3changegroup_output_strm(
        group: *mut sqlite3_changegroup,
        output: ChangesetOutput,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changegroup_delete(group: *mut sqlite3_changegroup);
    pub fn sqlite3changegroup_config(
        group: *mut sqlite3_changegroup,
        op: c_int,
        arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3changegroup_change_begin(
        group: *mut sqlite3_changegroup,
        op: c_int,
        table: *const c_char,
        indirect: c_int,
        error: *mut *mut c_char,
    ) -> c_int;
    pub fn sqlite3changegroup_change_int64(
        group: *mut sqlite3_changegroup,
        new: c_int,
        column: c_int,
        value: sqlite3_int64,
    ) -> c_int;
    pub fn sqlite3changegroup_change_null(
        group: *mut sqlite3_changegroup,
        new: c_int,
        column: c_int,
    ) -> c_int;
    pub fn sqlite3changegroup_change_double(
        group: *mut sqlite3_changegroup,
        new: c_int,
        column: c_int,
        value: c_double,
    ) -> c_int;
    pub fn sqlite3changegroup_change_text(
        group: *mut sqlite3_changegroup,
        new: c_int,
        column: c_int,
        text: *const c_char,
        size: c_int,
    ) -> c_int;
    pub fn sqlite3changegroup_change_blob(
        group: *mut sqlite3_changegroup,
        new: c_int,
        column: c_int,
        blob: *const c_void,
        size: c_int,
    ) -> c_int;
    pub fn sqlite3changegroup_change_finish(
        group: *mut sqlite3_changegroup,
        discard: c_int,
        error: *mut *mut c_char,
    ) -> c_int;

    pub fn sqlite3rebaser_create(rebaser: *mut *mut sqlite3_rebaser) -> c_int;
    pub fn sqlite3rebaser_configure(
        rebaser: *mut sqlite3_rebaser,
        size: c_int,
        data: *const c_void,
    ) -> c_int;
    pub fn sqlite3rebaser_rebase(
        rebaser: *mut sqlite3_rebaser,
        size: c_int,
        data: *const c_void,
        out_size: *mut c_int,
        output: *mut *mut c_void,
    ) -> c_int;
    pub fn sqlite3rebaser_rebase_strm(
        rebaser: *mut sqlite3_rebaser,
        input: ChangesetInput,
        in_arg: *mut c_void,
        output: ChangesetOutput,
        out_arg: *mut c_void,
    ) -> c_int;
    pub fn sqlite3rebaser_delete(rebaser: *mut sqlite3_rebaser);
}

#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;
    use std::mem::{align_of, offset_of, size_of};

    #[test]
    fn public_records_match_the_c_layout() {
        macro_rules! layout {
            ($($ty:ty => ($size:literal, $align:literal) { $($field:ident: $offset:literal),* };)*) => {
                $(
                    assert_eq!((size_of::<$ty>(), align_of::<$ty>()), ($size, $align), stringify!($ty));
                    $(assert_eq!(offset_of!($ty, $field), $offset, stringify!($ty.$field));)*
                )*
            };
        }
        layout! {
            sqlite3_file => (8, 8) { pMethods: 0 };
            sqlite3_io_methods => (152, 8) { xClose: 8, xShmMap: 104, xFetch: 136 };
            sqlite3_vfs => (168, 8) { pNext: 16, xOpen: 40, xCurrentTimeInt64: 136, xSetSystemCall: 144 };
            sqlite3_mem_methods => (64, 8) { pAppData: 56 };
            sqlite3_mutex_methods => (72, 8) { xMutexNotheld: 64 };
            sqlite3_pcache_page => (16, 8) { pExtra: 8 };
            sqlite3_pcache_methods => (88, 8) { xCreate: 24 };
            sqlite3_pcache_methods2 => (104, 8) { xCreate: 32, xShrink: 96 };
            sqlite3_module => (200, 8) { xSavepoint: 160, xShadowName: 184, xIntegrity: 192 };
            sqlite3_vtab => (24, 8) { nRef: 8, zErrMsg: 16 };
            sqlite3_vtab_cursor => (8, 8) { pVtab: 0 };
            sqlite3_index_constraint => (12, 4) { op: 4, usable: 5, iTermOffset: 8 };
            sqlite3_index_orderby => (8, 4) { desc: 4 };
            sqlite3_index_constraint_usage => (8, 4) { omit: 4 };
            sqlite3_index_info => (96, 8) { aConstraintUsage: 32, estimatedRows: 72, colUsed: 88 };
            sqlite3_snapshot => (48, 1) { hidden: 0 };
            sqlite3_rtree_geometry => (40, 8) { xDelUser: 32 };
            sqlite3_rtree_query_info => (112, 8) { xDelUser: 32, aCoord: 40, iRowid: 72, apSqlParam: 104 };
            Fts5PhraseIter => (16, 8) { b: 8 };
            Fts5ExtensionApi => (192, 8) { xPhraseFirst: 128, xQueryToken: 160, xTokenize_v2: 184 };
            fts5_tokenizer => (24, 8) { xCreate: 0, xTokenize: 16 };
            fts5_tokenizer_v2 => (32, 8) { xCreate: 8, xTokenize: 24 };
            fts5_api => (48, 8) { xCreateFunction: 24, xCreateTokenizer_v2: 32, xFindTokenizer_v2: 40 };
        }
    }

    #[test]
    fn destructor_sentinels_are_not_callable() {
        unsafe extern "C" fn record_call(arg: *mut c_void) {
            // SAFETY: The test passes a writable pointer to its live counter.
            unsafe { *arg.cast::<c_int>() += 1 };
        }

        let mut calls: c_int = 0;
        // SAFETY: All three arguments were constructed as valid ABI destructors.
        unsafe {
            assert!(matches!(SQLITE_STATIC.decode(), Destructor::Static));
            assert!(matches!(SQLITE_TRANSIENT.decode(), Destructor::Transient));
            let Destructor::Callback(callback) =
                sqlite3_destructor_type::from_callback(record_call).decode()
            else {
                panic!("a registered destructor must remain callable");
            };
            assert_eq!(calls, 0);
            callback(ptr::from_mut(&mut calls).cast());
        }
        assert_eq!(calls, 1);
    }
}
