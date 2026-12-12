//! Keyword names in generated SQLite order, with their packed lookup tables.

use crate::parse::TokenKind::{self, *};
use crate::tokenize::char_map;
use core::sqliteint::{DbError, DbResult, ResultCode};

pub const SQLITE_N_KEYWORD: i32 = 147;
const TABLE_LEN: usize = SQLITE_N_KEYWORD as usize + 1;

const KW_TEXT: &[u8; 666] = b"\
    REINDEXEDESCAPEACHECKEYBEFOREIGNOREGEXPLAINSTEADDATABASELECT\
    ABLEFTHENDEFERRABLELSEXCLUDELETEMPORARYISNULLSAVEPOINTERSECT\
    IESNOTNULLIKEXCEPTRANSACTIONATURALTERAISEXCLUSIVEXISTS\
    CONSTRAINTOFFSETRIGGERANGENERATEDETACHAVINGLOBEGINNEREFERENCES\
    UNIQUERYWITHOUTERELEASEATTACHBETWEENOTHINGROUPSCASCADEFAULT\
    CASECOLLATECREATECURRENT_DATEIMMEDIATEJOINSERTMATCHPLANALYZE\
    PRAGMATERIALIZEDEFERREDISTINCTUPDATEVALUESVIRTUALWAYSWHENWHERE\
    CURSIVEABORTAFTERENAMEANDROPARTITIONAUTOINCREMENTCASTCOLUMN\
    COMMITCONFLICTCROSSCURRENT_TIMESTAMPRECEDINGFAILASTFILTER\
    EPLACEFIRSTFOLLOWINGFROMFULLIMITIFORDERESTRICTOTHERSOVER\
    ETURNINGRIGHTROLLBACKROWSUNBOUNDEDUNIONUSINGVACUUMVIEWINDOWBY\
    INITIALLYPRIMARY";

const KW_HASH: [u8; 127] = [
    84, 92, 134, 82, 105, 29, 0, 0, 94, 0, 85, 72, 0, 53, 35, 86, 15, 0, 42, 97, 54, 89, 135, 19,
    0, 0, 140, 0, 40, 129, 0, 22, 107, 0, 9, 0, 0, 123, 80, 0, 78, 6, 0, 65, 103, 147, 0, 136, 115,
    0, 0, 48, 0, 90, 24, 0, 17, 0, 27, 70, 23, 26, 5, 60, 142, 110, 122, 0, 73, 91, 71, 145, 61,
    120, 74, 0, 49, 0, 11, 41, 0, 113, 0, 0, 0, 109, 10, 111, 116, 125, 14, 50, 124, 0, 100, 0, 18,
    121, 144, 56, 130, 139, 88, 83, 37, 30, 126, 0, 0, 108, 51, 131, 128, 0, 34, 0, 0, 132, 0, 98,
    38, 39, 0, 20, 45, 117, 93,
];

const KW_NEXT: [u8; TABLE_LEN] = [
    0, 0, 0, 0, 0, 4, 0, 43, 0, 0, 106, 114, 0, 0, 0, 2, 0, 0, 143, 0, 0, 0, 13, 0, 0, 0, 0, 141,
    0, 0, 119, 52, 0, 0, 137, 12, 0, 0, 62, 0, 138, 0, 133, 0, 0, 36, 0, 0, 28, 77, 0, 0, 0, 0, 59,
    0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69, 0, 0, 0, 0, 0, 146, 3, 0, 58, 0, 1, 75, 0, 0, 0, 31,
    0, 0, 0, 0, 0, 127, 0, 104, 0, 64, 66, 63, 0, 0, 0, 0, 0, 46, 0, 16, 8, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 81, 101, 0, 112, 21, 7, 67, 0, 79, 96, 118, 0, 0, 68, 0, 0, 99, 44, 0, 55, 0, 76, 0, 95,
    32, 33, 57, 25, 0, 102, 0, 0, 87,
];

const KW_LEN: [u8; TABLE_LEN] = [
    0, 7, 7, 5, 4, 6, 4, 5, 3, 6, 7, 3, 6, 6, 7, 7, 3, 8, 2, 6, 5, 4, 4, 3, 10, 4, 7, 6, 9, 4, 2,
    6, 5, 9, 9, 4, 7, 3, 2, 4, 4, 6, 11, 6, 2, 7, 5, 5, 9, 6, 10, 4, 6, 2, 3, 7, 5, 9, 6, 6, 4, 5,
    5, 10, 6, 5, 7, 4, 5, 7, 6, 7, 7, 6, 5, 7, 3, 7, 4, 7, 6, 12, 9, 4, 6, 5, 4, 7, 6, 12, 8, 8, 2,
    6, 6, 7, 6, 4, 5, 9, 5, 5, 6, 3, 4, 9, 13, 2, 2, 4, 6, 6, 8, 5, 17, 12, 7, 9, 4, 4, 6, 7, 5, 9,
    4, 4, 5, 2, 5, 8, 6, 4, 9, 5, 8, 4, 3, 9, 5, 5, 6, 4, 6, 2, 2, 9, 3, 7,
];

const KW_OFFSET: [u16; TABLE_LEN] = [
    0, 0, 2, 2, 8, 9, 14, 16, 20, 23, 25, 25, 29, 33, 36, 41, 46, 48, 53, 54, 59, 62, 65, 67, 69,
    78, 81, 86, 90, 90, 94, 99, 101, 105, 111, 119, 123, 123, 123, 126, 129, 132, 137, 142, 146,
    147, 152, 156, 160, 168, 174, 181, 184, 184, 187, 189, 195, 198, 206, 211, 216, 219, 222, 226,
    236, 239, 244, 244, 248, 252, 259, 265, 271, 277, 277, 283, 284, 288, 295, 299, 306, 312, 324,
    333, 335, 341, 346, 348, 355, 359, 370, 377, 378, 385, 391, 397, 402, 408, 412, 415, 424, 429,
    433, 439, 441, 444, 453, 455, 457, 466, 470, 476, 482, 490, 495, 495, 495, 511, 520, 523, 527,
    532, 539, 544, 553, 557, 560, 565, 567, 571, 579, 585, 588, 597, 602, 610, 610, 614, 623, 628,
    633, 639, 642, 645, 648, 650, 655, 659,
];

#[rustfmt::skip]
const KW_CODE: [TokenKind; TABLE_LEN] = [
    Id,
    Reindex, Indexed, Index, Desc, Escape,
    Each, Check, Key, Before, Foreign,
    For, Ignore, LikeKw, Explain, Instead,
    Add, Database, As, Select, Table,
    JoinKw, Then, End, Deferrable, Else,
    Exclude, Delete, Temp, Temp, Or,
    IsNull, Nulls, Savepoint, Intersect, Ties,
    NotNull, Not, No, Null, LikeKw,
    Except, Transaction, Action, On, JoinKw,
    Alter, Raise, Exclusive, Exists, Constraint,
    Into, Offset, Of, Set, Trigger,
    Range, Generated, Detach, Having, LikeKw,
    Begin, JoinKw, References, Unique, Query,
    Without, With, JoinKw, Release, Attach,
    Between, Nothing, Groups, Group, Cascade,
    Asc, Default, Case, Collate, Create,
    CtimeKw, Immediate, Join, Insert, Match,
    Plan, Analyze, Pragma, Materialized, Deferred,
    Distinct, Is, Update, Values, Virtual,
    Always, When, Where, Recursive, Abort,
    After, Rename, And, Drop, Partition,
    Autoincr, To, In, Cast, ColumnKw,
    Commit, Conflict, JoinKw, CtimeKw, CtimeKw,
    Current, Preceding, Fail, Last, Filter,
    Replace, First, Following, From, JoinKw,
    Limit, If, Order, Restrict, Others,
    Over, Returning, JoinKw, Rollback, Rows,
    Row, Unbounded, Union, Using, Vacuum,
    View, Window, Do, By, Initially,
    All, Primary,
];

fn name(slot: usize) -> &'static [u8] {
    let start = usize::from(KW_OFFSET[slot]);
    &KW_TEXT[start..start + usize::from(KW_LEN[slot])]
}

fn keyword_code(bytes: &[u8]) -> Option<TokenKind> {
    if bytes.len() < 2 {
        return None;
    }
    let first = usize::from(char_map(bytes[0]));
    let last = usize::from(char_map(bytes[bytes.len() - 1]));
    let bucket = ((first * 4) ^ (last * 3) ^ bytes.len()) % KW_HASH.len();
    let mut slot = usize::from(KW_HASH[bucket]);
    while slot != 0 {
        if usize::from(KW_LEN[slot]) == bytes.len()
            && bytes
                .iter()
                .zip(name(slot))
                .all(|(&byte, &keyword)| byte & !0x20 == keyword)
        {
            return Some(KW_CODE[slot]);
        }
        slot = usize::from(KW_NEXT[slot]);
    }
    None
}

/// Return the grammar token for an entire byte string, or `Id` for a non-keyword.
pub fn sqlite3_keyword_code(bytes: &[u8]) -> TokenKind {
    keyword_code(bytes).unwrap_or(Id)
}

pub const fn sqlite3_keyword_count() -> i32 {
    SQLITE_N_KEYWORD
}

/// Return the indexed keyword without a trailing NUL.
pub fn sqlite3_keyword_name(index: i32) -> DbResult<&'static [u8]> {
    if (0..SQLITE_N_KEYWORD).contains(&index) {
        Ok(name(index as usize + 1))
    } else {
        Err(DbError::new(ResultCode::ERROR, "SQL logic error"))
    }
}

pub fn sqlite3_keyword_check(bytes: &[u8]) -> bool {
    keyword_code(bytes).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn public_keyword_indices_and_lookup_agree_for_the_entire_table() {
        let mut names = BTreeSet::new();
        let mut byte_count = 0;
        for i in 0..sqlite3_keyword_count() {
            let name = sqlite3_keyword_name(i).unwrap();
            assert!(names.insert(name), "{name:?}");
            byte_count += name.len();
            assert!(sqlite3_keyword_check(name), "{name:?}");
            let mixed: Vec<_> = name
                .iter()
                .enumerate()
                .map(|(i, b)| {
                    if i % 2 == 0 {
                        b.to_ascii_lowercase()
                    } else {
                        *b
                    }
                })
                .collect();
            assert_eq!(sqlite3_keyword_code(&mixed), sqlite3_keyword_code(name));
        }
        assert_eq!((names.len(), byte_count), (147, 860));
        assert_eq!(sqlite3_keyword_name(0).unwrap(), b"REINDEX");
        assert_eq!(sqlite3_keyword_name(1).unwrap(), b"INDEXED");
        assert_eq!(sqlite3_keyword_name(146).unwrap(), b"PRIMARY");
        for index in [i32::MIN, -1, 147, i32::MAX] {
            assert_eq!(
                sqlite3_keyword_name(index).unwrap_err().code,
                ResultCode::ERROR
            );
        }
    }

    #[test]
    fn collisions_aliases_and_explicit_byte_lengths() {
        for (text, kind) in [
            (&b"LiKe"[..], LikeKw),
            (b"UNION", Union),
            (b"VIRTUAL", Virtual),
            (b"REFERENCES", References),
            (b"REGEXP", LikeKw),
            (b"TEMPORARY", Temp),
            (b"FULL", JoinKw),
            (b"current_timestamp", CtimeKw),
            // The generated matcher clears the case bit even on nonletters.
            (b"current\x7ftimestamp", CtimeKw),
            (b"COLUMN", ColumnKw),
            (b"FiLtEr", Filter),
        ] {
            assert_eq!(sqlite3_keyword_code(text), kind, "{text:?}");
        }
        for text in [
            &b""[..],
            b"x",
            b"select\0",
            b"select2",
            b"SELECT ",
            b"\xffSELECT",
        ] {
            assert!(!sqlite3_keyword_check(text), "{text:?}");
            assert_eq!(sqlite3_keyword_code(text), Id);
        }
    }
}
