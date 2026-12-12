//! Blob assignment and finalization for the changegroup builder.

#![forbid(unsafe_code)]

use super::part_01::SessionBuffer;
use super::part_02::{changegroup_change_bytes, Changegroup};
use core::sqliteint::{ChangeOp, DbError, DbResult, ResultCode};
use std::fmt;

pub fn sqlite3changegroup_change_blob(
    group: &mut Changegroup,
    new: bool,
    column: i32,
    value: &[u8],
) -> DbResult<()> {
    changegroup_change_bytes(group, new, column, 4, value)
}

pub fn sqlite3changegroup_change_finish(group: &mut Changegroup, discard: bool) -> DbResult<()> {
    let Some(change) = group.pending.take() else {
        return Ok(());
    };
    if discard {
        return Ok(());
    }

    let pk = &group.tables[change.table].pk;
    let columns = pk.len();
    let op = change.header.op;
    let (fields, new) = change.fields.split_at(columns);
    validate_fields(op, group.patchset, pk, fields, new)?;

    let mut record = SessionBuffer::default();
    // Patchset UPDATE keeps the old key and the new non-key values.
    for (i, &key) in pk.iter().enumerate() {
        let field = match (group.patchset, op, key == 0) {
            (true, ChangeOp::Delete, true) => continue,
            (true, ChangeOp::Update, true) => &new[i],
            _ => &fields[i],
        };
        append_field(&mut record, field)?;
    }
    if !group.patchset {
        for field in new {
            append_field(&mut record, field)?;
        }
    }

    group.merge_change(change.table, change.header, columns, &record.0, false)
}

fn append_field(record: &mut SessionBuffer, field: &SessionBuffer) -> DbResult<()> {
    if field.0.is_empty() {
        record.append_byte(0) // Undefined UPDATE field.
    } else {
        record.append_blob(&field.0)
    }
}

fn validate_fields(
    op: ChangeOp,
    patchset: bool,
    pk: &[u8],
    fields: &[SessionBuffer],
    new: &[SessionBuffer],
) -> DbResult<()> {
    for (i, (&key, field)) in pk.iter().zip(fields).enumerate() {
        let is_pk = key != 0;
        if op == ChangeOp::Update {
            let old_defined = !field.0.is_empty();
            let new_defined = !new[i].0.is_empty();
            if is_pk {
                if field.0.len() <= 1 {
                    let kind = if old_defined { "null" } else { "undefined" };
                    return Err(invalid_change(format_args!(
                        "invalid change: {kind} value in PK of old.* record"
                    )));
                }
                if new_defined {
                    return Err(invalid_change(format_args!(
                        "invalid change: defined value in PK of new.* record"
                    )));
                }
            } else if !patchset && old_defined != new_defined {
                let (old, new) = if new_defined {
                    ("undefined", "defined")
                } else {
                    ("defined", "undefined")
                };
                return Err(invalid_change(format_args!(
                    "invalid change: column {i} - old.* value is {old} but new.* is {new}"
                )));
            }
        } else {
            if (op == ChangeOp::Insert || !patchset || is_pk) && field.0.is_empty() {
                return Err(invalid_change(format_args!(
                    "invalid change: column {i} is undefined"
                )));
            }
            if is_pk && field.0.len() == 1 {
                return Err(invalid_change(format_args!(
                    "invalid change: null value in PK"
                )));
            }
        }
    }
    Ok(())
}

fn invalid_change(args: fmt::Arguments<'_>) -> DbError {
    let mut message = SessionBuffer::default();
    match message.append_printf(args) {
        Ok(()) => DbError::from_bytes(ResultCode::ERROR, message.0),
        // SQLite still returns SQLITE_ERROR if allocating its diagnostic fails.
        Err(_) => DbError::new(ResultCode::ERROR, ""),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sqlite3session::part_02::{
        sqlite3changegroup_add, sqlite3changegroup_change_begin, sqlite3changegroup_change_int64,
        sqlite3changegroup_change_null, sqlite3changegroup_new, sqlite3changegroup_output,
    };

    const HEADER: &[u8] = b"T\x03\0\x01\0t\0";
    const KEY: &[u8] = b"\x01\0\0\0\0\0\0\0\x01";

    fn empty_table(patchset: bool) -> Changegroup {
        let mut seed = HEADER.to_vec();
        if patchset {
            seed[0] = b'P';
        }
        seed.extend([18, 0, 5]);
        seed.extend(KEY);
        seed.push(5);
        seed.extend([9, 0]);
        if !patchset {
            seed.push(5);
        }
        seed.extend(KEY);
        if !patchset {
            seed.push(5);
        }
        let mut group = sqlite3changegroup_new().unwrap();
        sqlite3changegroup_add(&mut group, &seed).unwrap();
        group
    }

    #[test]
    fn blob_assignment_checks_side_and_range_and_preserves_exact_wire_bytes() {
        let mut group = sqlite3changegroup_new().unwrap();
        let blob = sqlite3changegroup_change_blob;
        assert_eq!(
            blob(&mut group, true, 0, b"").unwrap_err().code,
            ResultCode::MISUSE
        );
        for (length, varint) in [(127, b"\x7f".as_slice()), (128, b"\x81\0".as_slice())] {
            let mut group = empty_table(false);
            sqlite3changegroup_change_begin(&mut group, ChangeOp::Insert, b"t", 258).unwrap();
            for (new, column, code) in [
                (true, -1, ResultCode::RANGE),
                (true, 3, ResultCode::RANGE),
                (false, 0, ResultCode::ERROR),
            ] {
                assert_eq!(blob(&mut group, new, column, b"").unwrap_err().code, code);
            }
            let mut value = vec![0xff; length];
            value[1] = 0;
            sqlite3changegroup_change_null(&mut group, true, 0).unwrap();
            blob(&mut group, true, 0, &value).unwrap();
            blob(&mut group, true, 1, &value).unwrap();
            blob(&mut group, true, 1, b"").unwrap();
            sqlite3changegroup_change_null(&mut group, true, 2).unwrap();
            sqlite3changegroup_change_finish(&mut group, false).unwrap();
            assert_eq!(
                sqlite3changegroup_output(&mut group).unwrap(),
                [HEADER, b"\x12\x02\x04", varint, &value, b"\x04\0\x05"].concat()
            );
        }
    }

    #[test]
    fn update_and_patchset_delete_emit_the_correct_record_layouts() {
        for patchset in [false, true] {
            let mut group = empty_table(patchset);
            sqlite3changegroup_change_begin(&mut group, ChangeOp::Update, b"t", 2).unwrap();
            sqlite3changegroup_change_blob(&mut group, false, 0, b"old").unwrap();
            sqlite3changegroup_change_int64(&mut group, false, 1, 1).unwrap();
            sqlite3changegroup_change_null(&mut group, true, 0).unwrap();
            if patchset {
                sqlite3changegroup_change_blob(&mut group, false, 2, b"ignored").unwrap();
            }
            sqlite3changegroup_change_finish(&mut group, false).unwrap();
            let expected = if patchset {
                [b"P\x03\0\x01\0t\0\x17\x02\x05".as_slice(), KEY, b"\0"].concat()
            } else {
                [HEADER, b"\x17\x02\x04\x03old", KEY, b"\0\x05\0\0"].concat()
            };
            assert_eq!(sqlite3changegroup_output(&mut group).unwrap(), expected);
        }

        let mut group = empty_table(true);
        sqlite3changegroup_change_begin(&mut group, ChangeOp::Delete, b"t", 0).unwrap();
        sqlite3changegroup_change_blob(&mut group, false, 0, b"ignored").unwrap();
        sqlite3changegroup_change_int64(&mut group, false, 1, 1).unwrap();
        sqlite3changegroup_change_finish(&mut group, false).unwrap();
        assert_eq!(
            sqlite3changegroup_output(&mut group).unwrap(),
            [b"P\x03\0\x01\0t\0\x09\0".as_slice(), KEY].concat()
        );
    }

    #[test]
    fn invalid_changes_report_the_first_error_and_clear_the_builder() {
        let mut group = empty_table(false);
        let begin = sqlite3changegroup_change_begin;
        let finish = sqlite3changegroup_change_finish;
        let set_null = sqlite3changegroup_change_null;
        let set_key = |group: &mut Changegroup| {
            sqlite3changegroup_change_int64(group, false, 1, 1).unwrap();
        };
        let check = |group: &mut Changegroup, message: &str| {
            let error = finish(group, false).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), message.as_bytes());
            assert!(sqlite3changegroup_output(group).unwrap().is_empty());
            finish(group, false).unwrap();
        };

        begin(&mut group, ChangeOp::Update, b"t", 0).unwrap();
        set_key(&mut group);
        set_null(&mut group, true, 1).unwrap();
        check(
            &mut group,
            "invalid change: defined value in PK of new.* record",
        );

        begin(&mut group, ChangeOp::Update, b"t", 0).unwrap();
        check(
            &mut group,
            "invalid change: undefined value in PK of old.* record",
        );

        begin(&mut group, ChangeOp::Update, b"t", 0).unwrap();
        set_null(&mut group, false, 1).unwrap();
        check(
            &mut group,
            "invalid change: null value in PK of old.* record",
        );

        begin(&mut group, ChangeOp::Update, b"t", 0).unwrap();
        set_null(&mut group, false, 0).unwrap();
        check(
            &mut group,
            "invalid change: column 0 - old.* value is defined but new.* is undefined",
        );

        begin(&mut group, ChangeOp::Update, b"t", 0).unwrap();
        set_null(&mut group, true, 0).unwrap();
        check(
            &mut group,
            "invalid change: column 0 - old.* value is undefined but new.* is defined",
        );

        begin(&mut group, ChangeOp::Delete, b"t", 0).unwrap();
        set_key(&mut group);
        check(&mut group, "invalid change: column 0 is undefined");

        let mut group = empty_table(true);
        begin(&mut group, ChangeOp::Insert, b"t", 0).unwrap();
        check(&mut group, "invalid change: column 0 is undefined");
        begin(&mut group, ChangeOp::Delete, b"t", 0).unwrap();
        set_null(&mut group, false, 1).unwrap();
        check(&mut group, "invalid change: null value in PK");
    }

    #[test]
    fn discard_skips_validation_and_finishing_merges_using_full_indirect_flag() {
        let mut group = empty_table(false);
        let begin = sqlite3changegroup_change_begin;
        let finish = sqlite3changegroup_change_finish;
        let set_key = |group: &mut Changegroup, new| {
            sqlite3changegroup_change_int64(group, new, 1, 1).unwrap();
        };
        let blob = sqlite3changegroup_change_blob;
        let set_null = sqlite3changegroup_change_null;

        begin(&mut group, ChangeOp::Insert, b"t", 1).unwrap();
        set_key(&mut group, true);
        finish(&mut group, true).unwrap();
        assert!(sqlite3changegroup_output(&mut group).unwrap().is_empty());

        begin(&mut group, ChangeOp::Insert, b"t", 2).unwrap();
        blob(&mut group, true, 0, b"a").unwrap();
        set_key(&mut group, true);
        set_null(&mut group, true, 2).unwrap();
        finish(&mut group, false).unwrap();

        begin(&mut group, ChangeOp::Update, b"t", 256).unwrap();
        blob(&mut group, false, 0, b"a").unwrap();
        set_key(&mut group, false);
        blob(&mut group, true, 0, b"b").unwrap();
        finish(&mut group, false).unwrap();
        assert_eq!(
            sqlite3changegroup_output(&mut group).unwrap(),
            [HEADER, b"\x12\x01\x04\x01b", KEY, b"\x05"].concat()
        );
    }
}
