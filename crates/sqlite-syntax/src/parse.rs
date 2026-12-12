//! Token IDs from SQLite's `generated/parse.h`.

macro_rules! token_kinds {
    ($($kind:ident => $name:ident = $code:literal,)+) => {
        /// A generated SQLite token kind, including grammar-internal symbols.
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        #[repr(u8)]
        pub enum TokenKind {
            $($kind = $code,)+
        }

        impl TokenKind {
            /// Returns the generated token ID.
            pub const fn code(self) -> u8 {
                self as u8
            }

            /// Returns the token for a generated ID. Zero is not a `TK_*` ID.
            pub const fn from_code(code: u8) -> Option<Self> {
                match code {
                    $($code => Some(Self::$kind),)+
                    _ => None,
                }
            }
        }

        $(pub const $name: u8 = TokenKind::$kind.code();)+
    };
}

token_kinds! {
    Semi => TK_SEMI = 1,
    Explain => TK_EXPLAIN = 2,
    Query => TK_QUERY = 3,
    Plan => TK_PLAN = 4,
    Begin => TK_BEGIN = 5,
    Transaction => TK_TRANSACTION = 6,
    Deferred => TK_DEFERRED = 7,
    Immediate => TK_IMMEDIATE = 8,
    Exclusive => TK_EXCLUSIVE = 9,
    Commit => TK_COMMIT = 10,
    End => TK_END = 11,
    Rollback => TK_ROLLBACK = 12,
    Savepoint => TK_SAVEPOINT = 13,
    Release => TK_RELEASE = 14,
    To => TK_TO = 15,
    Table => TK_TABLE = 16,
    Create => TK_CREATE = 17,
    If => TK_IF = 18,
    Not => TK_NOT = 19,
    Exists => TK_EXISTS = 20,
    Temp => TK_TEMP = 21,
    Lp => TK_LP = 22,
    Rp => TK_RP = 23,
    As => TK_AS = 24,
    Comma => TK_COMMA = 25,
    Without => TK_WITHOUT = 26,
    Abort => TK_ABORT = 27,
    Action => TK_ACTION = 28,
    After => TK_AFTER = 29,
    Analyze => TK_ANALYZE = 30,
    Asc => TK_ASC = 31,
    Attach => TK_ATTACH = 32,
    Before => TK_BEFORE = 33,
    By => TK_BY = 34,
    Cascade => TK_CASCADE = 35,
    Cast => TK_CAST = 36,
    Conflict => TK_CONFLICT = 37,
    Database => TK_DATABASE = 38,
    Desc => TK_DESC = 39,
    Detach => TK_DETACH = 40,
    Each => TK_EACH = 41,
    Fail => TK_FAIL = 42,
    Or => TK_OR = 43,
    And => TK_AND = 44,
    Is => TK_IS = 45,
    IsNot => TK_ISNOT = 46,
    Match => TK_MATCH = 47,
    LikeKw => TK_LIKE_KW = 48,
    Between => TK_BETWEEN = 49,
    In => TK_IN = 50,
    IsNull => TK_ISNULL = 51,
    NotNull => TK_NOTNULL = 52,
    Ne => TK_NE = 53,
    Eq => TK_EQ = 54,
    Gt => TK_GT = 55,
    Le => TK_LE = 56,
    Lt => TK_LT = 57,
    Ge => TK_GE = 58,
    Escape => TK_ESCAPE = 59,
    Id => TK_ID = 60,
    ColumnKw => TK_COLUMNKW = 61,
    Do => TK_DO = 62,
    For => TK_FOR = 63,
    Ignore => TK_IGNORE = 64,
    Initially => TK_INITIALLY = 65,
    Instead => TK_INSTEAD = 66,
    No => TK_NO = 67,
    Key => TK_KEY = 68,
    Of => TK_OF = 69,
    Offset => TK_OFFSET = 70,
    Pragma => TK_PRAGMA = 71,
    Raise => TK_RAISE = 72,
    Recursive => TK_RECURSIVE = 73,
    Replace => TK_REPLACE = 74,
    Restrict => TK_RESTRICT = 75,
    Row => TK_ROW = 76,
    Rows => TK_ROWS = 77,
    Trigger => TK_TRIGGER = 78,
    Vacuum => TK_VACUUM = 79,
    View => TK_VIEW = 80,
    Virtual => TK_VIRTUAL = 81,
    With => TK_WITH = 82,
    Nulls => TK_NULLS = 83,
    First => TK_FIRST = 84,
    Last => TK_LAST = 85,
    Current => TK_CURRENT = 86,
    Following => TK_FOLLOWING = 87,
    Partition => TK_PARTITION = 88,
    Preceding => TK_PRECEDING = 89,
    Range => TK_RANGE = 90,
    Unbounded => TK_UNBOUNDED = 91,
    Exclude => TK_EXCLUDE = 92,
    Groups => TK_GROUPS = 93,
    Others => TK_OTHERS = 94,
    Ties => TK_TIES = 95,
    Generated => TK_GENERATED = 96,
    Always => TK_ALWAYS = 97,
    Materialized => TK_MATERIALIZED = 98,
    Reindex => TK_REINDEX = 99,
    Rename => TK_RENAME = 100,
    CtimeKw => TK_CTIME_KW = 101,
    Any => TK_ANY = 102,
    BitAnd => TK_BITAND = 103,
    BitOr => TK_BITOR = 104,
    LShift => TK_LSHIFT = 105,
    RShift => TK_RSHIFT = 106,
    Plus => TK_PLUS = 107,
    Minus => TK_MINUS = 108,
    Star => TK_STAR = 109,
    Slash => TK_SLASH = 110,
    Rem => TK_REM = 111,
    Concat => TK_CONCAT = 112,
    Ptr => TK_PTR = 113,
    Collate => TK_COLLATE = 114,
    BitNot => TK_BITNOT = 115,
    On => TK_ON = 116,
    Indexed => TK_INDEXED = 117,
    String => TK_STRING = 118,
    JoinKw => TK_JOIN_KW = 119,
    Constraint => TK_CONSTRAINT = 120,
    Default => TK_DEFAULT = 121,
    Null => TK_NULL = 122,
    Primary => TK_PRIMARY = 123,
    Unique => TK_UNIQUE = 124,
    Check => TK_CHECK = 125,
    References => TK_REFERENCES = 126,
    Autoincr => TK_AUTOINCR = 127,
    Insert => TK_INSERT = 128,
    Delete => TK_DELETE = 129,
    Update => TK_UPDATE = 130,
    Set => TK_SET = 131,
    Deferrable => TK_DEFERRABLE = 132,
    Foreign => TK_FOREIGN = 133,
    Drop => TK_DROP = 134,
    Union => TK_UNION = 135,
    All => TK_ALL = 136,
    Except => TK_EXCEPT = 137,
    Intersect => TK_INTERSECT = 138,
    Select => TK_SELECT = 139,
    Values => TK_VALUES = 140,
    Distinct => TK_DISTINCT = 141,
    Dot => TK_DOT = 142,
    From => TK_FROM = 143,
    Join => TK_JOIN = 144,
    Using => TK_USING = 145,
    Order => TK_ORDER = 146,
    Group => TK_GROUP = 147,
    Having => TK_HAVING = 148,
    Limit => TK_LIMIT = 149,
    Where => TK_WHERE = 150,
    Returning => TK_RETURNING = 151,
    Into => TK_INTO = 152,
    Nothing => TK_NOTHING = 153,
    Float => TK_FLOAT = 154,
    Blob => TK_BLOB = 155,
    Integer => TK_INTEGER = 156,
    Variable => TK_VARIABLE = 157,
    Case => TK_CASE = 158,
    When => TK_WHEN = 159,
    Then => TK_THEN = 160,
    Else => TK_ELSE = 161,
    Index => TK_INDEX = 162,
    Alter => TK_ALTER = 163,
    Add => TK_ADD = 164,
    Window => TK_WINDOW = 165,
    Over => TK_OVER = 166,
    Filter => TK_FILTER = 167,
    Column => TK_COLUMN = 168,
    AggFunction => TK_AGG_FUNCTION = 169,
    AggColumn => TK_AGG_COLUMN = 170,
    TrueFalse => TK_TRUEFALSE = 171,
    Function => TK_FUNCTION = 172,
    UPlus => TK_UPLUS = 173,
    UMinus => TK_UMINUS = 174,
    Truth => TK_TRUTH = 175,
    Register => TK_REGISTER = 176,
    Vector => TK_VECTOR = 177,
    SelectColumn => TK_SELECT_COLUMN = 178,
    IfNullRow => TK_IF_NULL_ROW = 179,
    Asterisk => TK_ASTERISK = 180,
    Span => TK_SPAN = 181,
    Error => TK_ERROR = 182,
    QNumber => TK_QNUMBER = 183,
    Space => TK_SPACE = 184,
    Comment => TK_COMMENT = 185,
    Illegal => TK_ILLEGAL = 186,
}

pub mod part_01;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn token_ids_round_trip_only_in_the_generated_range() {
        for code in u8::MIN..=u8::MAX {
            let expected = (1..=186).contains(&code).then_some(code);
            assert_eq!(TokenKind::from_code(code).map(TokenKind::code), expected);
        }
    }

    #[test]
    fn generated_ids_distinguish_lexer_and_grammar_symbols() {
        for (code, kind, expected) in [
            (TK_SEMI, TokenKind::Semi, 1),
            (TK_COLUMNKW, TokenKind::ColumnKw, 61),
            (TK_STAR, TokenKind::Star, 109),
            (TK_SELECT, TokenKind::Select, 139),
            (TK_COLUMN, TokenKind::Column, 168),
            (TK_ASTERISK, TokenKind::Asterisk, 180),
            (TK_ERROR, TokenKind::Error, 182),
            (TK_QNUMBER, TokenKind::QNumber, 183),
            (TK_SPACE, TokenKind::Space, 184),
            (TK_COMMENT, TokenKind::Comment, 185),
            (TK_ILLEGAL, TokenKind::Illegal, 186),
        ] {
            assert_eq!(code, expected);
            assert_eq!(TokenKind::from_code(code), Some(kind));
        }
    }

    #[test]
    fn token_ids_match_legacy_opcode_aliases() {
        // Numeric aliases documented in generated/opcodes.h, not a VM dependency.
        for (token, opcode) in [
            (TK_NOT, 19),
            (TK_OR, 43),
            (TK_AND, 44),
            (TK_ISNULL, 51),
            (TK_NOTNULL, 52),
            (TK_NE, 53),
            (TK_EQ, 54),
            (TK_GT, 55),
            (TK_LE, 56),
            (TK_LT, 57),
            (TK_GE, 58),
            (TK_ESCAPE, 59),
            (TK_BITAND, 103),
            (TK_BITOR, 104),
            (TK_LSHIFT, 105),
            (TK_RSHIFT, 106),
            (TK_PLUS, 107),
            (TK_MINUS, 108),
            (TK_STAR, 109),
            (TK_SLASH, 110),
            (TK_REM, 111),
            (TK_CONCAT, 112),
            (TK_BITNOT, 115),
            (TK_STRING, 118),
            (TK_FLOAT, 154),
        ] {
            assert_eq!(token, opcode);
        }
    }
}
pub mod part_02;
