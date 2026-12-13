/// VM operand and profiling flags from the generated opcode table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OpcodeProperties(u8);

impl OpcodeProperties {
    pub const JUMP: Self = Self(0x01);
    pub const IN1: Self = Self(0x02);
    pub const IN2: Self = Self(0x04);
    pub const IN3: Self = Self(0x08);
    pub const OUT2: Self = Self(0x10);
    pub const OUT3: Self = Self(0x20);
    pub const NCYCLE: Self = Self(0x40);
    pub const JUMP0: Self = Self(0x80);

    pub const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }

    pub const fn bits(self) -> u8 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Family {
    Registers, // vdbe.c:1111-2999
    Records,   // vdbe.c:3000-4926
    Cursors,   // vdbe.c:4927-7161
    Control,   // vdbe.c:7162-8607
    Callbacks, // vdbe.c:8608-9575
}

macro_rules! opcodes {
    ($($op:ident = $id:literal, $flags:literal, $family:ident, $synopsis:literal;)*) => {
        /// Numeric opcode IDs from SQLite's generated opcode headers.
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        #[repr(u8)]
        pub enum Opcode {
            $($op = $id,)*
        }

        impl Opcode {
            pub const ALL: &'static [Self] = &[$(Self::$op,)*];

            /// Resolve a signed opcode number without narrowing or wrapping it.
            pub const fn from_number(number: i32) -> Option<Self> {
                if number < 0 || number > u8::MAX as i32 {
                    None
                } else {
                    Self::from_id(number as u8)
                }
            }

            pub const fn from_id(id: u8) -> Option<Self> {
                match id {
                    $($id => Some(Self::$op),)*
                    _ => None,
                }
            }

            pub const fn id(self) -> u8 {
                self as u8
            }

            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$op => stringify!($op),)*
                }
            }

            pub const fn synopsis(self) -> &'static str {
                match self {
                    $(Self::$op => $synopsis,)*
                }
            }

            pub const fn properties(self) -> OpcodeProperties {
                OpcodeProperties::TABLE[self.id() as usize]
            }

            pub(crate) const fn family(self) -> Family {
                match self {
                    $(Self::$op => Family::$family,)*
                }
            }
        }

        impl OpcodeProperties {
            /// Packed flags in opcode-ID order, equivalent to OPFLG_INITIALIZER.
            pub const TABLE: &'static [Self] = &[$(Self($flags),)*];
        }
    };
}

opcodes! {
    Savepoint = 0, 0x00, Records, "";
    AutoCommit = 1, 0x00, Records, "";
    Transaction = 2, 0x00, Records, "";
    Checkpoint = 3, 0x00, Control, "";
    JournalMode = 4, 0x10, Control, "";
    Vacuum = 5, 0x00, Control, "";
    VFilter = 6, 0x41, Callbacks, "iplan=r[P3] zplan='P4'";
    VUpdate = 7, 0x00, Callbacks, "data=r[P3@P2]";
    Init = 8, 0x81, Callbacks, "Start at P2";
    Goto = 9, 0x01, Registers, "";
    Gosub = 10, 0x01, Registers, "";
    InitCoroutine = 11, 0x81, Registers, "";
    Yield = 12, 0x83, Registers, "";
    MustBeInt = 13, 0x83, Registers, "";
    Jump = 14, 0x01, Registers, "";
    Once = 15, 0x01, Registers, "";
    If = 16, 0x03, Registers, "";
    IfNot = 17, 0x03, Registers, "";
    IsType = 18, 0x01, Registers, "if typeof(P1.P3) in P5 goto P2";
    Not = 19, 0x12, Registers, "r[P2]= !r[P1]";
    IfNullRow = 20, 0x01, Registers, "if P1.nullRow then r[P3]=NULL, goto P2";
    SeekLT = 21, 0xc9, Cursors, "key=r[P3@P4]";
    SeekLE = 22, 0xc9, Cursors, "key=r[P3@P4]";
    SeekGE = 23, 0xc9, Cursors, "key=r[P3@P4]";
    SeekGT = 24, 0xc9, Cursors, "key=r[P3@P4]";
    IfNoHope = 25, 0x49, Cursors, "key=r[P3@P4]";
    NoConflict = 26, 0x49, Cursors, "key=r[P3@P4]";
    NotFound = 27, 0x49, Cursors, "key=r[P3@P4]";
    Found = 28, 0x49, Cursors, "key=r[P3@P4]";
    SeekRowid = 29, 0xc9, Cursors, "intkey=r[P3]";
    NotExists = 30, 0x49, Cursors, "intkey=r[P3]";
    Last = 31, 0xc1, Cursors, "";
    IfSizeBetween = 32, 0x01, Cursors, "";
    SorterSort = 33, 0x41, Cursors, "";
    Sort = 34, 0x41, Cursors, "";
    Rewind = 35, 0xc1, Cursors, "";
    IfEmpty = 36, 0x01, Cursors, "if( empty(P1) ) goto P2";
    SorterNext = 37, 0x01, Cursors, "";
    Prev = 38, 0x41, Cursors, "";
    Next = 39, 0x41, Cursors, "";
    IdxLE = 40, 0x41, Cursors, "key=r[P3@P4]";
    IdxGT = 41, 0x41, Cursors, "key=r[P3@P4]";
    IdxLT = 42, 0x41, Cursors, "key=r[P3@P4]";
    Or = 43, 0x26, Registers, "r[P3]=(r[P1] || r[P2])";
    And = 44, 0x26, Registers, "r[P3]=(r[P1] && r[P2])";
    IdxGE = 45, 0x41, Cursors, "key=r[P3@P4]";
    IFindKey = 46, 0x09, Control, "";
    RowSetRead = 47, 0x23, Control, "r[P3]=rowset(P1)";
    RowSetTest = 48, 0x0b, Control, "if r[P3] in rowset(P1) goto P2";
    Program = 49, 0x81, Control, "";
    FkIfZero = 50, 0x01, Control, "if fkctr[P1]==0 goto P2";
    IsNull = 51, 0x03, Registers, "if r[P1]==NULL goto P2";
    NotNull = 52, 0x03, Registers, "if r[P1]!=NULL goto P2";
    Ne = 53, 0x0b, Registers, "IF r[P3]!=r[P1]";
    Eq = 54, 0x0b, Registers, "IF r[P3]==r[P1]";
    Gt = 55, 0x0b, Registers, "IF r[P3]>r[P1]";
    Le = 56, 0x0b, Registers, "IF r[P3]<=r[P1]";
    Lt = 57, 0x0b, Registers, "IF r[P3]<r[P1]";
    Ge = 58, 0x0b, Registers, "IF r[P3]>=r[P1]";
    ElseEq = 59, 0x01, Registers, "";
    IfPos = 60, 0x03, Control, "if r[P1]>0 then r[P1]-=P3, goto P2";
    IfNotZero = 61, 0x03, Control, "if r[P1]!=0 then r[P1]--, goto P2";
    DecrJumpZero = 62, 0x03, Control, "if (--r[P1])==0 goto P2";
    IncrVacuum = 63, 0x01, Control, "";
    VNext = 64, 0x41, Callbacks, "";
    Filter = 65, 0x01, Callbacks, "if key(P3@P4) not in filter(P1) goto P2";
    PureFunc = 66, 0x00, Callbacks, "r[P3]=func(r[P2@NP])";
    Function = 67, 0x00, Callbacks, "r[P3]=func(r[P2@NP])";
    Return = 68, 0x02, Registers, "";
    EndCoroutine = 69, 0x02, Registers, "";
    HaltIfNull = 70, 0x08, Registers, "if r[P3]=null halt";
    Halt = 71, 0x00, Registers, "";
    Integer = 72, 0x10, Registers, "r[P2]=P1";
    Int64 = 73, 0x10, Registers, "r[P2]=PINT13";
    String = 74, 0x10, Registers, "r[P2]='P4' (len=P1)";
    BeginSubrtn = 75, 0x00, Registers, "r[P2]=NULL";
    Null = 76, 0x10, Registers, "r[P2..P3]=NULL";
    SoftNull = 77, 0x00, Registers, "r[P1]=NULL";
    Blob = 78, 0x10, Registers, "r[P2]=P4 (len=P1)";
    Variable = 79, 0x10, Registers, "r[P2]=parameter(P1)";
    Move = 80, 0x00, Registers, "r[P2@P3]=r[P1@P3]";
    Copy = 81, 0x00, Registers, "r[P2@P3+1]=r[P1@P3+1]";
    SCopy = 82, 0x10, Registers, "r[P2]=r[P1]";
    IntCopy = 83, 0x10, Registers, "r[P2]=r[P1]";
    FkCheck = 84, 0x00, Registers, "";
    ResultRow = 85, 0x00, Registers, "output=r[P1@P2]";
    CollSeq = 86, 0x00, Registers, "";
    AddImm = 87, 0x02, Registers, "r[P1]=r[P1]+P2";
    RealAffinity = 88, 0x02, Registers, "";
    Cast = 89, 0x02, Registers, "affinity(r[P1])";
    Permutation = 90, 0x00, Registers, "";
    Compare = 91, 0x00, Registers, "r[P1@P3] <-> r[P2@P3]";
    IsTrue = 92, 0x12, Registers, "r[P2] = coalesce(r[P1]==TRUE,P3) ^ P4";
    ZeroOrNull = 93, 0x1e, Registers, "r[P2] = 0 OR NULL";
    Offset = 94, 0x20, Records, "r[P3] = sqlite_offset(P1)";
    Column = 95, 0x40, Records, "r[P3]=PX cursor P1 column P2";
    TypeCheck = 96, 0x00, Records, "typecheck(r[P1@P2])";
    Affinity = 97, 0x00, Records, "affinity(r[P1@P2])";
    MakeRecord = 98, 0x00, Records, "r[P3]=mkrec(r[P1@P2])";
    Count = 99, 0x10, Records, "r[P2]=count()";
    ReadCookie = 100, 0x10, Records, "";
    SetCookie = 101, 0x00, Records, "";
    ReopenIdx = 102, 0x40, Records, "root=P2 iDb=P3";
    BitAnd = 103, 0x26, Registers, "r[P3]=r[P1]&r[P2]";
    BitOr = 104, 0x26, Registers, "r[P3]=r[P1]|r[P2]";
    ShiftLeft = 105, 0x26, Registers, "r[P3]=r[P2]<<r[P1]";
    ShiftRight = 106, 0x26, Registers, "r[P3]=r[P2]>>r[P1]";
    Add = 107, 0x26, Registers, "r[P3]=r[P1]+r[P2]";
    Subtract = 108, 0x26, Registers, "r[P3]=r[P2]-r[P1]";
    Multiply = 109, 0x26, Registers, "r[P3]=r[P1]*r[P2]";
    Divide = 110, 0x26, Registers, "r[P3]=r[P2]/r[P1]";
    Remainder = 111, 0x26, Registers, "r[P3]=r[P2]%r[P1]";
    Concat = 112, 0x26, Registers, "r[P3]=r[P2]+r[P1]";
    OpenRead = 113, 0x40, Records, "root=P2 iDb=P3";
    OpenWrite = 114, 0x00, Records, "root=P2 iDb=P3";
    BitNot = 115, 0x12, Registers, "r[P2]= ~r[P1]";
    OpenDup = 116, 0x40, Records, "";
    OpenAutoindex = 117, 0x40, Records, "nColumn=P2";
    String8 = 118, 0x10, Registers, "r[P2]='P4'";
    OpenEphemeral = 119, 0x40, Records, "nColumn=P2";
    SorterOpen = 120, 0x00, Records, "";
    SequenceTest = 121, 0x00, Records, "if( cursor[P1].ctr++ ) pc = P2";
    OpenPseudo = 122, 0x00, Records, "P3 columns in r[P2]";
    Close = 123, 0x40, Records, "";
    ColumnsUsed = 124, 0x00, Records, "Cursor P1 uses columns PHEX23";
    SeekScan = 125, 0x40, Cursors, "Scan-ahead up to P1 rows";
    SeekHit = 126, 0x40, Cursors, "set P2<=seekHit<=P3";
    Sequence = 127, 0x10, Cursors, "r[P2]=cursor[P1].ctr++";
    NewRowid = 128, 0x10, Cursors, "r[P2]=rowid";
    Insert = 129, 0x00, Cursors, "intkey=r[P3] data=r[P2]";
    RowCell = 130, 0x00, Cursors, "";
    Delete = 131, 0x00, Cursors, "";
    ResetCount = 132, 0x00, Cursors, "";
    SorterCompare = 133, 0x00, Cursors, "if key(P1)!=trim(r[P3],P4) goto P2";
    SorterData = 134, 0x40, Cursors, "r[P2]=data";
    RowData = 135, 0x00, Cursors, "r[P2]=data";
    Rowid = 136, 0x50, Cursors, "r[P2]=PX rowid of P1";
    Stale = 137, 0x00, Cursors, "";
    NullRow = 138, 0x00, Cursors, "";
    SeekEnd = 139, 0x40, Cursors, "";
    IdxInsert = 140, 0x04, Cursors, "key=r[P2]";
    SorterInsert = 141, 0x04, Cursors, "key=r[P2]";
    IdxDelete = 142, 0x00, Cursors, "key=r[P2@P5]";
    DeferredSeek = 143, 0x40, Cursors, "Move P3 to P1.rowid if needed";
    IdxRowid = 144, 0x50, Cursors, "r[P2]=rowid";
    FinishSeek = 145, 0x40, Cursors, "";
    Destroy = 146, 0x10, Control, "";
    DbLock = 147, 0x00, Control, "";
    NoWriter = 148, 0x00, Control, "";
    Clear = 149, 0x00, Control, "";
    ResetSorter = 150, 0x00, Control, "";
    CreateBtree = 151, 0x10, Control, "r[P2]=root iDb=P1 flags=P3";
    SqlExec = 152, 0x00, Control, "";
    ParseSchema = 153, 0x00, Control, "";
    Real = 154, 0x10, Registers, "r[P2]=PDBL13";
    LoadAnalysis = 155, 0x00, Control, "";
    DropTable = 156, 0x00, Control, "";
    DropIndex = 157, 0x00, Control, "";
    DropTrigger = 158, 0x00, Control, "";
    IntegrityCk = 159, 0x00, Control, "";
    RowSetAdd = 160, 0x06, Control, "rowset(P1)=r[P2]";
    Param = 161, 0x10, Control, "";
    FkCounter = 162, 0x00, Control, "fkctr[P1]+=P2";
    MemMax = 163, 0x04, Control, "r[P1]=max(r[P1],r[P2])";
    OffsetLimit = 164, 0x1a, Control, "if r[P1]>0 then r[P2]=r[P1]+max(0,r[P3]) else r[P2]=(-1)";
    AggInverse = 165, 0x00, Control, "accum=r[P3] inverse(r[P2@P5])";
    AggStep = 166, 0x00, Control, "accum=r[P3] step(r[P2@P5])";
    AggStep1 = 167, 0x00, Control, "accum=r[P3] step(r[P2@P5])";
    AggValue = 168, 0x00, Control, "r[P3]=value N=P2";
    AggFinal = 169, 0x00, Control, "accum=r[P1] N=P2";
    Expire = 170, 0x00, Control, "";
    CursorLock = 171, 0x00, Control, "";
    CursorUnlock = 172, 0x00, Control, "";
    TableLock = 173, 0x00, Control, "iDb=P1 root=P2 write=P3";
    VBegin = 174, 0x00, Callbacks, "";
    VCreate = 175, 0x00, Callbacks, "";
    VDestroy = 176, 0x00, Callbacks, "";
    VOpen = 177, 0x40, Callbacks, "";
    VCheck = 178, 0x10, Callbacks, "";
    VInitIn = 179, 0x50, Callbacks, "r[P2]=ValueList(P1,P3)";
    VColumn = 180, 0x40, Callbacks, "r[P3]=vcolumn(P2)";
    VRename = 181, 0x00, Callbacks, "";
    Pagecount = 182, 0x10, Callbacks, "";
    MaxPgcnt = 183, 0x10, Callbacks, "";
    ClrSubtype = 184, 0x02, Callbacks, "r[P1].subtype = 0";
    GetSubtype = 185, 0x12, Callbacks, "r[P2] = r[P1].subtype";
    SetSubtype = 186, 0x12, Callbacks, "r[P2].subtype = r[P1]";
    FilterAdd = 187, 0x00, Callbacks, "filter(P1) += key(P3@P4)";
    Trace = 188, 0x00, Callbacks, "";
    CursorHint = 189, 0x00, Callbacks, "";
    ReleaseReg = 190, 0x00, Callbacks, "release r[P1@P2] mask P3";
    Noop = 191, 0x00, Callbacks, "";
    Explain = 192, 0x00, Callbacks, "";
    Abortable = 193, 0x00, Callbacks, "";
}

pub const MAX_JUMP_OPCODE: u8 = Opcode::Filter.id();

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opcode_lookup_rejects_out_of_range_numbers_without_aliasing() {
        assert_eq!(Opcode::from_number(0), Some(Opcode::Savepoint));
        assert_eq!(Opcode::from_number(193), Some(Opcode::Abortable));
        for invalid in [i32::MIN, -1, 194, 255, 256, 449, i32::MAX] {
            assert_eq!(Opcode::from_number(invalid), None);
        }
    }

    #[test]
    fn opcode_metadata_preserves_jump_boundary_and_token_aliases() {
        let last_jump = Opcode::ALL
            .iter()
            .rfind(|op| op.properties().contains(OpcodeProperties::JUMP));
        assert_eq!(last_jump.map(|op| op.id()), Some(MAX_JUMP_OPCODE));
        assert_eq!(OpcodeProperties::TABLE[21].bits(), 0xc9);
        assert_eq!(Opcode::SeekLT.synopsis(), "key=r[P3@P4]");

        // Legacy aliases from generated/parse.h, without a syntax-crate dependency.
        for (opcode, token) in [
            (Opcode::Not, 19),
            (Opcode::Or, 43),
            (Opcode::And, 44),
            (Opcode::IsNull, 51),
            (Opcode::NotNull, 52),
            (Opcode::Ne, 53),
            (Opcode::Eq, 54),
            (Opcode::Gt, 55),
            (Opcode::Le, 56),
            (Opcode::Lt, 57),
            (Opcode::Ge, 58),
            (Opcode::ElseEq, 59),
            (Opcode::BitAnd, 103),
            (Opcode::BitOr, 104),
            (Opcode::ShiftLeft, 105),
            (Opcode::ShiftRight, 106),
            (Opcode::Add, 107),
            (Opcode::Subtract, 108),
            (Opcode::Multiply, 109),
            (Opcode::Divide, 110),
            (Opcode::Remainder, 111),
            (Opcode::Concat, 112),
            (Opcode::BitNot, 115),
            (Opcode::String8, 118),
            (Opcode::Real, 154),
        ] {
            assert_eq!(Opcode::from_number(token), Some(opcode));
        }
    }
}
