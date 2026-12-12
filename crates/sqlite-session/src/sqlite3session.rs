//! Safe declarations for the SQLite session extension.
//!
//! The implementation of `sqlite3session.c` supplies the handles and implements
//! [`SessionApi`]. C ABI marshalling belongs to the binding crate.

#![forbid(unsafe_code)]

use core::sqliteint::{ChangeOp, DbResult, Value};

pub const __SQLITESESSION_H_: i32 = 1;

pub const SQLITE_SESSION_OBJCONFIG_SIZE: i32 = 1;
pub const SQLITE_SESSION_OBJCONFIG_ROWID: i32 = 2;
pub const SQLITE_SESSION_CONFIG_STRMSIZE: i32 = 1;
pub const SQLITE_CHANGEGROUP_CONFIG_PATCHSET: i32 = 1;

pub const SQLITE_CHANGESETSTART_INVERT: i32 = 0x0002;
pub const SQLITE_CHANGESETAPPLY_NOSAVEPOINT: i32 = 0x0001;
pub const SQLITE_CHANGESETAPPLY_INVERT: i32 = 0x0002;
pub const SQLITE_CHANGESETAPPLY_IGNORENOOP: i32 = 0x0004;
pub const SQLITE_CHANGESETAPPLY_FKNOACTION: i32 = 0x0008;
pub const SQLITE_CHANGESETAPPLY_NOUPDATELOOP: i32 = 0x0010;

pub const SQLITE_CHANGESET_DATA: i32 = 1;
pub const SQLITE_CHANGESET_NOTFOUND: i32 = 2;
pub const SQLITE_CHANGESET_CONFLICT: i32 = 3;
pub const SQLITE_CHANGESET_CONSTRAINT: i32 = 4;
pub const SQLITE_CHANGESET_FOREIGN_KEY: i32 = 5;

pub const SQLITE_CHANGESET_OMIT: i32 = 0;
pub const SQLITE_CHANGESET_REPLACE: i32 = 1;
pub const SQLITE_CHANGESET_ABORT: i32 = 2;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct ChangesetStartFlags(pub i32);

impl ChangesetStartFlags {
    pub const INVERT: Self = Self(SQLITE_CHANGESETSTART_INVERT);

    pub const fn contains(self, mask: Self) -> bool {
        self.0 & mask.0 == mask.0
    }
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct ChangesetApplyFlags(pub i32);

impl ChangesetApplyFlags {
    pub const NOSAVEPOINT: Self = Self(SQLITE_CHANGESETAPPLY_NOSAVEPOINT);
    pub const INVERT: Self = Self(SQLITE_CHANGESETAPPLY_INVERT);
    pub const IGNORENOOP: Self = Self(SQLITE_CHANGESETAPPLY_IGNORENOOP);
    pub const FKNOACTION: Self = Self(SQLITE_CHANGESETAPPLY_FKNOACTION);
    pub const NOUPDATELOOP: Self = Self(SQLITE_CHANGESETAPPLY_NOUPDATELOOP);

    pub const fn contains(self, mask: Self) -> bool {
        self.0 & mask.0 == mask.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum ConflictKind {
    Data = SQLITE_CHANGESET_DATA,
    NotFound = SQLITE_CHANGESET_NOTFOUND,
    Conflict = SQLITE_CHANGESET_CONFLICT,
    Constraint = SQLITE_CHANGESET_CONSTRAINT,
    ForeignKey = SQLITE_CHANGESET_FOREIGN_KEY,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConflictAction {
    Omit,
    Replace,
    Abort,
    /// An invalid C callback return. The apply implementation interprets it
    /// in context (foreign-key conflicts only distinguish OMIT from non-OMIT).
    Unrecognized(i32),
}

impl ConflictAction {
    pub const fn from_raw(value: i32) -> Self {
        match value {
            SQLITE_CHANGESET_OMIT => Self::Omit,
            SQLITE_CHANGESET_REPLACE => Self::Replace,
            SQLITE_CHANGESET_ABORT => Self::Abort,
            _ => Self::Unrecognized(value),
        }
    }

    pub const fn as_raw(self) -> i32 {
        match self {
            Self::Omit => SQLITE_CHANGESET_OMIT,
            Self::Replace => SQLITE_CHANGESET_REPLACE,
            Self::Abort => SQLITE_CHANGESET_ABORT,
            Self::Unrecognized(value) => value,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChangesetStep {
    Row,
    Done,
}

/// The unnormalized indirect byte stored in a changeset or patchset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct ChangesetIndirect(pub u8);

impl ChangesetIndirect {
    /// Encode a newly stored, unmerged change. Merges may test the original
    /// builder integer for nonzero before it is narrowed.
    pub const fn from_unmerged_builder_value(value: i32) -> Self {
        Self(value as u8)
    }

    /// The integer reported by `sqlite3changeset_op`.
    pub const fn as_raw(self) -> i32 {
        self.0 as i32
    }

    pub const fn is_indirect(self) -> bool {
        self.0 != 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChangesetOp<'a> {
    pub table: &'a [u8],
    pub columns: usize,
    pub operation: ChangeOp,
    pub indirect: ChangesetIndirect,
}

/// Rebase output from a successful buffered or streaming v2/v3 apply.
/// On error, neither output is written.
#[derive(Debug, PartialEq, Eq)]
pub enum RebaseOutcome {
    /// Leave both outputs unchanged: the input was a patchset or rebase
    /// output was not requested.
    Untouched,
    /// Write both outputs. An empty buffer means write NULL and zero,
    /// not leave the outputs unchanged.
    Written(Vec<u8>),
}

impl RebaseOutcome {
    /// Resolve the outputs using the iterator's final patchset state.
    /// `requested` is true only when both C output arguments are supplied.
    pub fn after_successful_apply(requested: bool, is_patchset: bool, records: Vec<u8>) -> Self {
        if requested && !is_patchset {
            Self::Written(records)
        } else {
            Self::Untouched
        }
    }
}

pub type Session<A> = <A as SessionApi>::Session;
pub type ChangesetIter<'input, A> = <A as SessionApi>::ChangesetIter<'input>;
pub type Changegroup<A> = <A as SessionApi>::Changegroup;
pub type Rebaser<A> = <A as SessionApi>::Rebaser;

pub use Changegroup as sqlite3_changegroup;
pub use ChangesetIter as sqlite3_changeset_iter;
pub use Rebaser as sqlite3_rebaser;
pub use Session as sqlite3_session;

/// Read up to the supplied buffer's length, returning zero at EOF.
pub type ChangesetInput<'a> = dyn FnMut(&mut [u8]) -> DbResult<usize> + 'a;
/// Receive a nonempty output chunk.
pub type ChangesetOutput<'a> = dyn FnMut(&[u8]) -> DbResult<()> + 'a;
pub type TableFilter<'a> = dyn FnMut(&[u8]) -> bool + 'a;
/// A session filter may be invoked again by a diff started from the filter itself.
pub type SessionTableFilter = dyn Fn(&[u8]) -> bool + Send + Sync;
pub type ChangesetFilter<'a, A> = dyn for<'input> FnMut(&ChangesetIter<'input, A>) -> bool + 'a;
pub type ConflictHandler<'a, A> =
    dyn for<'input> FnMut(ConflictKind, &ChangesetIter<'input, A>) -> ConflictAction + 'a;

/// Declarations corresponding to the out-of-line session extension functions.
/// The implementation type is a stateless selector; runtime state lives in
/// the host and handles, and iterator input may be borrowed.
pub trait SessionApi: Sized + 'static {
    /// The implementation's session host port, not a C connection handle.
    type Host: ?Sized;
    type Session;
    type ChangesetIter<'input>;
    type Changegroup;
    type Rebaser;

    fn sqlite3session_create(host: &Self::Host, database: &[u8]) -> DbResult<Self::Session>;
    fn sqlite3session_delete(session: Self::Session);
    fn sqlite3session_object_config(
        session: &mut Self::Session,
        op: i32,
        setting: &mut i32,
    ) -> DbResult<()>;
    /// A negative setting queries without modifying the current value.
    fn sqlite3session_enable(session: &mut Self::Session, setting: i32) -> i32;
    /// A negative setting queries without modifying the current value.
    fn sqlite3session_indirect(session: &mut Self::Session, setting: i32) -> i32;
    /// `None` attaches all eligible tables, including those created later.
    fn sqlite3session_attach(session: &mut Self::Session, table: Option<&[u8]>) -> DbResult<()>;
    fn sqlite3session_table_filter(
        session: &Self::Session,
        filter: Option<Box<SessionTableFilter>>,
    );
    fn sqlite3session_changeset(session: &mut Self::Session) -> DbResult<Vec<u8>>;
    fn sqlite3session_changeset_size(session: &Self::Session) -> i64;
    fn sqlite3session_diff(
        session: &Self::Session,
        from_database: &[u8],
        table: &[u8],
    ) -> DbResult<()>;
    fn sqlite3session_patchset(session: &mut Self::Session) -> DbResult<Vec<u8>>;
    fn sqlite3session_isempty(session: &Self::Session) -> bool;
    fn sqlite3session_memory_used(session: &Self::Session) -> i64;
    fn sqlite3session_changeset_strm(
        session: &mut Self::Session,
        output: &mut ChangesetOutput<'_>,
    ) -> DbResult<()>;
    fn sqlite3session_patchset_strm(
        session: &mut Self::Session,
        output: &mut ChangesetOutput<'_>,
    ) -> DbResult<()>;
    fn sqlite3session_config(op: i32, setting: &mut i32) -> DbResult<()>;

    fn sqlite3changeset_start(data: &[u8]) -> DbResult<Self::ChangesetIter<'_>>;
    fn sqlite3changeset_start_v2(
        data: &[u8],
        flags: ChangesetStartFlags,
    ) -> DbResult<Self::ChangesetIter<'_>>;
    /// The iterator owns the input callback and retains any read error through finalization.
    fn sqlite3changeset_start_strm<'input>(
        input: Box<ChangesetInput<'input>>,
    ) -> DbResult<Self::ChangesetIter<'input>>;
    fn sqlite3changeset_start_v2_strm<'input>(
        input: Box<ChangesetInput<'input>>,
        flags: ChangesetStartFlags,
    ) -> DbResult<Self::ChangesetIter<'input>>;
    fn sqlite3changeset_next(iter: &mut Self::ChangesetIter<'_>) -> DbResult<ChangesetStep>;
    fn sqlite3changeset_op<'row>(
        iter: &'row Self::ChangesetIter<'_>,
    ) -> DbResult<ChangesetOp<'row>>;
    /// Returns the original primary-key bytes, including composite key ordinals.
    fn sqlite3changeset_pk<'row>(iter: &'row Self::ChangesetIter<'_>) -> DbResult<&'row [u8]>;
    /// `None` denotes an omitted value, not SQL NULL.
    fn sqlite3changeset_old<'row>(
        iter: &'row Self::ChangesetIter<'_>,
        column: i32,
    ) -> DbResult<Option<&'row Value>>;
    /// `None` denotes an omitted value, not SQL NULL.
    fn sqlite3changeset_new<'row>(
        iter: &'row Self::ChangesetIter<'_>,
        column: i32,
    ) -> DbResult<Option<&'row Value>>;
    fn sqlite3changeset_conflict<'row>(
        iter: &'row Self::ChangesetIter<'_>,
        column: i32,
    ) -> DbResult<&'row Value>;
    fn sqlite3changeset_fk_conflicts(iter: &Self::ChangesetIter<'_>) -> DbResult<i32>;
    fn sqlite3changeset_finalize(iter: Self::ChangesetIter<'_>) -> DbResult<()>;
    fn sqlite3changeset_invert(data: &[u8]) -> DbResult<Vec<u8>>;
    fn sqlite3changeset_invert_strm(
        input: &mut ChangesetInput<'_>,
        output: &mut ChangesetOutput<'_>,
    ) -> DbResult<()>;
    fn sqlite3changeset_concat(first: &[u8], second: &[u8]) -> DbResult<Vec<u8>>;
    fn sqlite3changeset_concat_strm(
        first: &mut ChangesetInput<'_>,
        second: &mut ChangesetInput<'_>,
        output: &mut ChangesetOutput<'_>,
    ) -> DbResult<()>;

    fn sqlite3changegroup_new() -> DbResult<Self::Changegroup>;
    fn sqlite3changegroup_schema(
        group: &mut Self::Changegroup,
        host: &Self::Host,
        database: &[u8],
    ) -> DbResult<()>;
    fn sqlite3changegroup_add(group: &mut Self::Changegroup, data: &[u8]) -> DbResult<()>;
    fn sqlite3changegroup_add_change(
        group: &mut Self::Changegroup,
        iter: &Self::ChangesetIter<'_>,
    ) -> DbResult<()>;
    fn sqlite3changegroup_add_strm(
        group: &mut Self::Changegroup,
        input: &mut ChangesetInput<'_>,
    ) -> DbResult<()>;
    fn sqlite3changegroup_output(group: &mut Self::Changegroup) -> DbResult<Vec<u8>>;
    fn sqlite3changegroup_output_strm(
        group: &mut Self::Changegroup,
        output: &mut ChangesetOutput<'_>,
    ) -> DbResult<()>;
    fn sqlite3changegroup_delete(group: Self::Changegroup);
    fn sqlite3changegroup_config(
        group: &mut Self::Changegroup,
        op: i32,
        setting: &mut i32,
    ) -> DbResult<()>;
    /// Keep the full builder integer until the change is merged or stored.
    /// A newly stored entry uses [`ChangesetIndirect::from_unmerged_builder_value`].
    fn sqlite3changegroup_change_begin(
        group: &mut Self::Changegroup,
        operation: ChangeOp,
        table: &[u8],
        indirect: i32,
    ) -> DbResult<()>;
    fn sqlite3changegroup_change_int64(
        group: &mut Self::Changegroup,
        new: bool,
        column: i32,
        value: i64,
    ) -> DbResult<()>;
    fn sqlite3changegroup_change_null(
        group: &mut Self::Changegroup,
        new: bool,
        column: i32,
    ) -> DbResult<()>;
    fn sqlite3changegroup_change_double(
        group: &mut Self::Changegroup,
        new: bool,
        column: i32,
        value: f64,
    ) -> DbResult<()>;
    fn sqlite3changegroup_change_text(
        group: &mut Self::Changegroup,
        new: bool,
        column: i32,
        value: &[u8],
    ) -> DbResult<()>;
    fn sqlite3changegroup_change_blob(
        group: &mut Self::Changegroup,
        new: bool,
        column: i32,
        value: &[u8],
    ) -> DbResult<()>;
    fn sqlite3changegroup_change_finish(
        group: &mut Self::Changegroup,
        discard: bool,
    ) -> DbResult<()>;

    fn sqlite3changeset_apply(
        host: &mut Self::Host,
        data: &[u8],
        filter: Option<&mut TableFilter<'_>>,
        conflict: &mut ConflictHandler<'_, Self>,
    ) -> DbResult<()>;
    /// `rebase_requested` indicates that both rebase outputs were supplied.
    fn sqlite3changeset_apply_v2(
        host: &mut Self::Host,
        data: &[u8],
        filter: Option<&mut TableFilter<'_>>,
        conflict: &mut ConflictHandler<'_, Self>,
        rebase_requested: bool,
        flags: ChangesetApplyFlags,
    ) -> DbResult<RebaseOutcome>;
    /// Unlike v2, the filter examines each current change, not just its table name.
    fn sqlite3changeset_apply_v3(
        host: &mut Self::Host,
        data: &[u8],
        filter: Option<&mut ChangesetFilter<'_, Self>>,
        conflict: &mut ConflictHandler<'_, Self>,
        rebase_requested: bool,
        flags: ChangesetApplyFlags,
    ) -> DbResult<RebaseOutcome>;
    fn sqlite3changeset_apply_strm(
        host: &mut Self::Host,
        input: &mut ChangesetInput<'_>,
        filter: Option<&mut TableFilter<'_>>,
        conflict: &mut ConflictHandler<'_, Self>,
    ) -> DbResult<()>;
    fn sqlite3changeset_apply_v2_strm(
        host: &mut Self::Host,
        input: &mut ChangesetInput<'_>,
        filter: Option<&mut TableFilter<'_>>,
        conflict: &mut ConflictHandler<'_, Self>,
        rebase_requested: bool,
        flags: ChangesetApplyFlags,
    ) -> DbResult<RebaseOutcome>;
    fn sqlite3changeset_apply_v3_strm(
        host: &mut Self::Host,
        input: &mut ChangesetInput<'_>,
        filter: Option<&mut ChangesetFilter<'_, Self>>,
        conflict: &mut ConflictHandler<'_, Self>,
        rebase_requested: bool,
        flags: ChangesetApplyFlags,
    ) -> DbResult<RebaseOutcome>;

    fn sqlite3rebaser_create() -> DbResult<Self::Rebaser>;
    fn sqlite3rebaser_configure(rebaser: &mut Self::Rebaser, rebase: &[u8]) -> DbResult<()>;
    fn sqlite3rebaser_rebase(rebaser: &mut Self::Rebaser, data: &[u8]) -> DbResult<Vec<u8>>;
    fn sqlite3rebaser_rebase_strm(
        rebaser: &mut Self::Rebaser,
        input: &mut ChangesetInput<'_>,
        output: &mut ChangesetOutput<'_>,
    ) -> DbResult<()>;
    fn sqlite3rebaser_delete(rebaser: Self::Rebaser);
}

#[cfg(test)]
mod tests {
    use super::*;

    // Reference wire layout for INSERT INTO t VALUES (1), with bIndirect = 2.
    const INSERT: [u8; 16] = *b"T\x01\x01t\0\x12\x02\x01\0\0\0\0\0\0\0\x01";
    const INDIRECT_OFFSET: usize = 6;

    #[test]
    fn start_flags_ignore_unrelated_bits() {
        assert!(!ChangesetStartFlags::default().contains(ChangesetStartFlags::INVERT));
        assert!(!ChangesetStartFlags(i32::MIN | 0x0001).contains(ChangesetStartFlags::INVERT));
        assert!(ChangesetStartFlags(i32::MIN | 0x0002).contains(ChangesetStartFlags::INVERT));
    }

    #[test]
    fn apply_options_are_independent_when_combined() {
        let flags = ChangesetApplyFlags(i32::MIN | 0x0015);
        assert!(flags.contains(ChangesetApplyFlags::NOSAVEPOINT));
        assert!(flags.contains(ChangesetApplyFlags::IGNORENOOP));
        assert!(flags.contains(ChangesetApplyFlags::NOUPDATELOOP));
        assert!(!flags.contains(ChangesetApplyFlags::INVERT));
        assert!(!flags.contains(ChangesetApplyFlags::FKNOACTION));
        let flags = ChangesetApplyFlags(0x000a);
        assert!(flags.contains(ChangesetApplyFlags::INVERT));
        assert!(flags.contains(ChangesetApplyFlags::FKNOACTION));
        assert!(!flags.contains(ChangesetApplyFlags::NOSAVEPOINT));
    }

    #[test]
    fn conflict_actions_decode_abi_values_without_coercing_invalid_results() {
        for (code, action) in [
            (0, ConflictAction::Omit),
            (1, ConflictAction::Replace),
            (2, ConflictAction::Abort),
            (i32::MIN, ConflictAction::Unrecognized(i32::MIN)),
            (4, ConflictAction::Unrecognized(4)),
            (i32::MAX, ConflictAction::Unrecognized(i32::MAX)),
        ] {
            assert_eq!(ConflictAction::from_raw(code), action);
            assert_eq!(action.as_raw(), code);
        }
    }

    #[test]
    fn changegroup_indirect_byte_survives_iterator_readback() {
        for (builder_value, expected_byte) in [(2, 2), (-1, 255), (256, 0)] {
            let mut wire = INSERT;
            wire[INDIRECT_OFFSET] = ChangesetIndirect::from_unmerged_builder_value(builder_value).0;
            assert_eq!(wire[INDIRECT_OFFSET], expected_byte);

            let op = ChangesetOp {
                table: b"t",
                columns: 1,
                operation: ChangeOp::Insert,
                indirect: ChangesetIndirect(wire[INDIRECT_OFFSET]),
            };
            assert_eq!(op.indirect.as_raw(), i32::from(expected_byte));
            assert_eq!(op.indirect.is_indirect(), expected_byte != 0);
        }
    }

    #[test]
    fn rebase_outputs_distinguish_empty_writes_from_untouched_slots() {
        let sentinel = (Some(b"existing".as_slice()), 8);
        let check_outputs = |outcome, expected| {
            let mut outputs = sentinel;
            if let RebaseOutcome::Written(ref bytes) = outcome {
                outputs = ((!bytes.is_empty()).then_some(bytes.as_slice()), bytes.len());
            }
            assert_eq!(outputs, expected);
        };

        let mut patchset = INSERT;
        patchset[0] = b'P';
        for (buffer, expected) in [(INSERT, (None, 0)), (patchset, sentinel)] {
            let mut remaining = buffer.as_slice();
            let input: &mut ChangesetInput<'_> =
                &mut |out| Ok(std::io::Read::read(&mut remaining, out).unwrap());
            let mut streamed_header = [0];
            assert_eq!(input(&mut streamed_header).unwrap(), 1);

            for header in [buffer[0], streamed_header[0]] {
                check_outputs(
                    RebaseOutcome::after_successful_apply(true, header == b'P', Vec::new()),
                    expected,
                );
            }
        }

        check_outputs(
            RebaseOutcome::after_successful_apply(false, false, Vec::new()),
            sentinel,
        );
        let mut rebase_record = INSERT;
        rebase_record[INDIRECT_OFFSET] = SQLITE_CHANGESET_OMIT as u8;
        check_outputs(
            RebaseOutcome::after_successful_apply(true, false, rebase_record.to_vec()),
            (Some(rebase_record.as_slice()), rebase_record.len()),
        );
    }
}
pub mod part_01;
pub mod part_02;
pub mod part_03;
