//! Default SQLite OS selection. These flags do not register a VFS.

#![forbid(unsafe_code)]

/// Marker for the original include guard; Rust handles inclusion via modules.
pub const SQLITE_OS_SETUP_H: () = ();

pub const SQLITE_OS_WIN: bool = cfg!(windows);
pub const SQLITE_OS_UNIX: bool = !SQLITE_OS_WIN;
pub const SQLITE_OS_KV: bool = false;
pub const SQLITE_OS_OTHER: bool = false;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selects_only_the_default_os() {
        #[cfg(not(windows))]
        let expected = (true, false, false, false);
        #[cfg(windows)]
        let expected = (false, true, false, false);

        assert_eq!(
            (SQLITE_OS_UNIX, SQLITE_OS_WIN, SQLITE_OS_KV, SQLITE_OS_OTHER),
            expected
        );
    }
}
