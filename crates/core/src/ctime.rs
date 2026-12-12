//! Compile-time diagnostics for the default Unix/macOS build profile.

#![forbid(unsafe_code)]

// Preserve the spelling and order of the expanded SQLite options. The C compiler
// and pthread mutex backend are not part of the native Rust profile.
static COMPILE_OPTIONS: &[&str] = &[
    "ATOMIC_INTRINSICS=1",
    "DEFAULT_AUTOVACUUM",
    "DEFAULT_CACHE_SIZE=-2000",
    "DEFAULT_FILE_FORMAT=4",
    "DEFAULT_JOURNAL_SIZE_LIMIT=-1",
    "DEFAULT_MMAP_SIZE=0",
    "DEFAULT_PAGE_SIZE=4096",
    "DEFAULT_PCACHE_INITSZ=20",
    "DEFAULT_RECURSIVE_TRIGGERS",
    "DEFAULT_SECTOR_SIZE=4096",
    "DEFAULT_SYNCHRONOUS=2",
    "DEFAULT_WAL_AUTOCHECKPOINT=1000",
    "DEFAULT_WAL_SYNCHRONOUS=2",
    "DEFAULT_WORKER_THREADS=0",
    "DIRECT_OVERFLOW_READ",
    "ENABLE_FTS3",
    "ENABLE_FTS4",
    "ENABLE_FTS5",
    "ENABLE_MATH_FUNCTIONS",
    "ENABLE_PERCENTILE",
    "ENABLE_PREUPDATE_HOOK",
    "ENABLE_RTREE",
    "ENABLE_SESSION",
    "HAVE_ISNAN",
    "MALLOC_SOFT_LIMIT=1024",
    "MAX_ATTACHED=10",
    "MAX_COLUMN=2000",
    "MAX_COMPOUND_SELECT=500",
    "MAX_DEFAULT_PAGE_SIZE=8192",
    "MAX_EXPR_DEPTH=1000",
    "MAX_FUNCTION_ARG=1000",
    "MAX_LENGTH=1000000000",
    "MAX_LIKE_PATTERN_LENGTH=50000",
    "MAX_MMAP_SIZE=0x1000000000",
    "MAX_PAGE_COUNT=0xfffffffe",
    "MAX_PAGE_SIZE=65536",
    "MAX_SCHEMA=10000000",
    "MAX_SQL_LENGTH=1000000000",
    "MAX_TRIGGER_DEPTH=1000",
    "MAX_VARIABLE_NUMBER=32766",
    "MAX_VDBE_OP=250000000",
    "MAX_WORKER_THREADS=8",
    "SYSTEM_MALLOC",
    "TEMP_STORE=1",
    "THREADSAFE=1",
];

/// Returns the build's compile options in SQLite enumeration order.
///
/// The slice length is the option count. Entries omit the `SQLITE_` prefix
/// and remain valid for the lifetime of the process.
pub fn compile_options() -> &'static [&'static str] {
    COMPILE_OPTIONS
}

#[cfg(test)]
mod tests {
    use super::compile_options;

    #[test]
    fn enumerates_default_profile_features_in_order() {
        let options = compile_options();
        assert_eq!(options.first(), Some(&"ATOMIC_INTRINSICS=1"));
        assert_eq!(options.last(), Some(&"THREADSAFE=1"));
        assert!(options.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(options.iter().all(|option| !option.starts_with("SQLITE_")));
        assert!(options
            .iter()
            .copied()
            .filter(|option| option.starts_with("ENABLE_"))
            .eq([
                "ENABLE_FTS3",
                "ENABLE_FTS4",
                "ENABLE_FTS5",
                "ENABLE_MATH_FUNCTIONS",
                "ENABLE_PERCENTILE",
                "ENABLE_PREUPDATE_HOOK",
                "ENABLE_RTREE",
                "ENABLE_SESSION",
            ]));
    }

    #[test]
    fn preserves_value_spellings_and_omits_inactive_options() {
        let options = compile_options();
        assert!(options.contains(&"DEFAULT_CACHE_SIZE=-2000"));
        assert!(options.contains(&"MAX_PAGE_COUNT=0xfffffffe"));
        assert!(options.contains(&"DEFAULT_RECURSIVE_TRIGGERS"));
        for name in [
            "COMPILER",
            "DEFAULT_LOOKASIDE",
            "DEFAULT_MEMSTATUS",
            "MUTEX_PTHREADS",
            "POWERSAFE_OVERWRITE",
        ] {
            assert!(!options
                .iter()
                .any(|option| option.split('=').next() == Some(name)));
        }
    }
}
