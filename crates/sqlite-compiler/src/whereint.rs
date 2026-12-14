//! Private query-planner vocabulary shared by WHERE analysis, planning and code generation.

use std::{
    cell::{Cell, OnceCell},
    rc::Rc,
};

use core::sqliteint::{
    Affinity, Bitmask, Column, CursorId, DbError, DbMask, DbResult, DistinctMode, Encoding, Expr,
    ExprList, FunctionValue, Index, IndexId, LogEst, OnePass, Pc, Register, ResultCode, SchemaId,
    SchemaRoot, Select, SrcList, TableFlags, WhereFlags, BMS,
};
use core::vdbemem::Mem;
use syntax::parse::{TK_AND, TK_EQ, TK_GE, TK_GT, TK_LE, TK_LT};
use vm::{Opcode, Operand};

use crate::host::{CompileHost, VtabDistinct, VtabPlan, VtabPlanRequest};
use crate::spine::CompileContext;

/// Catalog data needed for loop enumeration, owned across reentrant callbacks.
#[derive(Debug)]
pub(crate) struct PlanningTable {
    pub name: Box<[u8]>,
    pub columns: Vec<Column>,
    pub indexes: Vec<IndexId>,
    pub root: SchemaRoot,
    pub schema: SchemaId,
    pub flags: TableFlags,
    pub integer_primary_key_column: Option<u16>,
    pub non_virtual_columns: u16,
    pub row_estimate: LogEst,
    pub row_size_estimate: LogEst,
    pub is_view: bool,
    pub is_virtual: bool,
}

impl PlanningTable {
    pub const fn has_rowid(&self) -> bool {
        !self.flags.intersects(TableFlags::WITHOUT_ROWID)
    }
}

/// Identity of the collation selected for a comparison by the compile host.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComparisonCollation<'a> {
    pub name: &'a [u8],
    pub encoding: Encoding,
    pub is_builtin_binary: bool,
}

type LoadCollation<'a> = dyn Fn(usize, &mut dyn CompileHost) -> DbResult<Box<[u8]>> + 'a;

#[derive(Default)]
struct ConstraintMetadata {
    rhs: OnceCell<Box<Mem<'static>>>,
    collation: OnceCell<Box<[u8]>>,
}

/// One xBestIndex invocation. RHS cells and collation names are loaded on
/// demand and cannot outlive the attempt. The module's IN choices start clear.
pub struct VtabPlanAttempt<'a> {
    request: VtabPlanRequest<'a>,
    load_rhs: &'a dyn Fn(usize) -> DbResult<Option<Mem<'static>>>,
    load_collation: &'a LoadCollation<'a>,
    metadata: Vec<ConstraintMetadata>,
    handle_in: Cell<u32>,
    all_schemas: Cell<bool>,
}

impl<'a> VtabPlanAttempt<'a> {
    pub(crate) fn new(
        request: VtabPlanRequest<'a>,
        load_rhs: &'a dyn Fn(usize) -> DbResult<Option<Mem<'static>>>,
        load_collation: &'a LoadCollation<'a>,
    ) -> DbResult<Self> {
        let mut metadata = Vec::new();
        metadata.try_reserve_exact(request.constraints.len())?;
        metadata.resize_with(request.constraints.len(), ConstraintMetadata::default);
        Ok(Self {
            request,
            load_rhs,
            load_collation,
            metadata,
            handle_in: Cell::new(0),
            all_schemas: Cell::new(false),
        })
    }

    pub fn request(&self) -> &VtabPlanRequest<'a> {
        &self.request
    }

    /// `Ok(None)` means no constant RHS is available, not an SQL NULL.
    pub fn rhs_value(&self, constraint: usize) -> DbResult<Option<FunctionValue<'_>>> {
        let entry = self.request.constraints.get(constraint).ok_or_else(|| {
            DbError::new(ResultCode::MISUSE, "xBestIndex constraint is out of range")
        })?;
        if let Some(value) = entry.rhs {
            return Ok(Some(value));
        }
        let slot = &self.metadata[constraint].rhs;
        let cell = if let Some(cell) = slot.get() {
            cell
        } else if let Some(cell) = (self.load_rhs)(constraint)? {
            slot.get_or_init(|| Box::new(cell))
        } else {
            return Ok(None);
        };
        Ok(Some(cell.callback_value()))
    }

    /// Resolve the comparison's collation via the host running this callback.
    /// `Ok(None)` means the constraint ordinal is out of range.
    pub fn collation(
        &self,
        constraint: usize,
        host: &mut dyn CompileHost,
    ) -> DbResult<Option<&[u8]>> {
        let Some(metadata) = self.metadata.get(constraint) else {
            return Ok(None);
        };
        let slot = &metadata.collation;
        let name = if let Some(name) = slot.get() {
            name
        } else {
            let name = (self.load_collation)(constraint, host)?;
            slot.get_or_init(|| name)
        };
        Ok(Some(name))
    }

    pub fn distinct(&self) -> VtabDistinct {
        self.request.distinct
    }

    /// Query (`None`), enable (`Some(true)`) or disable (`Some(false)`)
    /// all-at-once IN handling, using SQLite's first-32-constraints limit.
    pub fn in_constraint(&self, constraint: usize, handle: Option<bool>) -> bool {
        if constraint >= u32::BITS as usize
            || !self
                .request
                .constraints
                .get(constraint)
                .is_some_and(|entry| entry.supports_in)
        {
            return false;
        }
        let bit = 1 << constraint;
        match handle {
            Some(true) => self.handle_in.set(self.handle_in.get() | bit),
            Some(false) => self.handle_in.set(self.handle_in.get() & !bit),
            None => {}
        }
        true
    }

    /// The host sets this for modules configured to access any attached schema.
    pub fn require_all_schemas(&self) {
        self.all_schemas.set(true);
    }

    pub(crate) fn uses_all_schemas(&self) -> bool {
        self.all_schemas.get()
    }

    pub(crate) fn apply_in_choices(&self, plan: &mut VtabPlan) {
        let handle_in = self.handle_in.get();
        for (index, usage) in plan.usage.iter_mut().enumerate() {
            usage.all_in = index < u32::BITS as usize
                && handle_in & (1 << index) != 0
                && usage.argument.is_some_and(|arg| arg.get() <= u32::BITS);
        }
    }
}

pub const TERM_DYNAMIC: u16 = 0x0001;
pub const TERM_VIRTUAL: u16 = 0x0002;
pub const TERM_CODED: u16 = 0x0004;
pub const TERM_COPIED: u16 = 0x0008;
pub const TERM_ORINFO: u16 = 0x0010;
pub const TERM_ANDINFO: u16 = 0x0020;
pub const TERM_OK: u16 = 0x0040;
pub const TERM_VNULL: u16 = 0x0080;
pub const TERM_LIKEOPT: u16 = 0x0100;
pub const TERM_LIKECOND: u16 = 0x0200;
pub const TERM_LIKE: u16 = 0x0400;
pub const TERM_IS: u16 = 0x0800;
pub const TERM_VARSELECT: u16 = 0x1000;
pub const TERM_HEURTRUTH: u16 = 0x2000;
pub const TERM_SLICE: u16 = 0x8000;

pub const WO_IN: u16 = 0x0001;
pub const WO_EQ: u16 = 0x0002;
pub const WO_LT: u16 = WO_EQ << (TK_LT - TK_EQ);
pub const WO_LE: u16 = WO_EQ << (TK_LE - TK_EQ);
pub const WO_GT: u16 = WO_EQ << (TK_GT - TK_EQ);
pub const WO_GE: u16 = WO_EQ << (TK_GE - TK_EQ);
pub const WO_AUX: u16 = 0x0040;
pub const WO_IS: u16 = 0x0080;
pub const WO_ISNULL: u16 = 0x0100;
pub const WO_OR: u16 = 0x0200;
pub const WO_AND: u16 = 0x0400;
pub const WO_EQUIV: u16 = 0x0800;
pub const WO_ROWVAL: u16 = 0x2000;
pub const WO_ALL: u16 = 0x3fff;
pub const WO_SINGLE: u16 = 0x01ff;

pub const WHERE_COLUMN_EQ: u32 = 0x00000001;
pub const WHERE_COLUMN_RANGE: u32 = 0x00000002;
pub const WHERE_COLUMN_IN: u32 = 0x00000004;
pub const WHERE_COLUMN_NULL: u32 = 0x00000008;
pub const WHERE_CONSTRAINT: u32 = 0x0000000f;
pub const WHERE_TOP_LIMIT: u32 = 0x00000010;
pub const WHERE_BTM_LIMIT: u32 = 0x00000020;
pub const WHERE_BOTH_LIMIT: u32 = 0x00000030;
pub const WHERE_IDX_ONLY: u32 = 0x00000040;
pub const WHERE_IPK: u32 = 0x00000100;
pub const WHERE_INDEXED: u32 = 0x00000200;
pub const WHERE_VIRTUALTABLE: u32 = 0x00000400;
pub const WHERE_IN_ABLE: u32 = 0x00000800;
pub const WHERE_ONEROW: u32 = 0x00001000;
pub const WHERE_MULTI_OR: u32 = 0x00002000;
pub const WHERE_AUTO_INDEX: u32 = 0x00004000;
pub const WHERE_SKIPSCAN: u32 = 0x00008000;
pub const WHERE_UNQ_WANTED: u32 = 0x00010000;
pub const WHERE_PARTIALIDX: u32 = 0x00020000;
pub const WHERE_IN_EARLYOUT: u32 = 0x00040000;
pub const WHERE_BIGNULL_SORT: u32 = 0x00080000;
pub const WHERE_IN_SEEKSCAN: u32 = 0x00100000;
pub const WHERE_TRANSCONS: u32 = 0x00200000;
pub const WHERE_BLOOMFILTER: u32 = 0x00400000;
pub const WHERE_SELFCULL: u32 = 0x00800000;
pub const WHERE_COROUTINE: u32 = 0x02000000;
pub const WHERE_EXPRIDX: u32 = 0x04000000;

pub const SQLITE_BLDF1_INDEXED: u8 = 0x01;
pub const SQLITE_BLDF1_UNIQUE: u8 = 0x02;
pub const SQLITE_QUERY_PLANNER_LIMIT: u32 = 20_000;
pub const SQLITE_QUERY_PLANNER_LIMIT_INCR: u32 = 1_000;
pub const N_OR_COST: usize = 3;

/// Index of a term in its owning clause. Appending terms does not invalidate it.
pub type WhereTermId = usize;

/// Identity of one original predicate, not a clause slot or an expression hash.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct WherePredicateId(pub(crate) u64);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WhereTermRef {
    /// Zero for the loop's clause, one for its first outer conjunction, etc.
    pub outer_depth: usize,
    pub term: WhereTermId,
}

/// Index of a loop in `WhereInfo::loops`.
pub type WhereLoopId = usize;

#[derive(Debug)]
pub struct WhereTerm {
    pub expr: Rc<Expr>,
    /// Preserved for a rewritten original; absent for synthesized terms.
    pub predicate_id: Option<WherePredicateId>,
    pub truth_prob: LogEst,
    pub flags: u16,
    pub operator: u16,
    pub children: u8,
    pub match_op: u8,
    pub parent: Option<WhereTermId>,
    pub left_cursor: Option<CursorId>,
    pub detail: WhereTermDetail,
    pub prereq_right: Bitmask,
    pub prereq_all: Bitmask,
}

#[derive(Debug)]
pub enum WhereTermDetail {
    Column { column: i16, field: u16 },
    Or(Box<WhereOrInfo>),
    And(Box<WhereAndInfo>),
}

impl WhereTerm {
    pub fn left_column(&self) -> Option<i16> {
        match self.detail {
            WhereTermDetail::Column { column, .. } => Some(column),
            _ => None,
        }
    }

    pub fn vector_field(&self) -> u16 {
        match self.detail {
            WhereTermDetail::Column { field, .. } => field,
            _ => 0,
        }
    }
}

#[derive(Debug)]
pub struct WhereClause {
    pub op: u8,
    pub has_or: bool,
    /// An AND arm of an OR term can also use the enclosing conjunction.
    /// Its outer clause is supplied by the scan caller instead of a self-reference.
    pub uses_outer: bool,
    pub base_terms: usize,
    pub terms: Vec<WhereTerm>,
}

impl Default for WhereClause {
    fn default() -> Self {
        Self {
            op: TK_AND,
            has_or: false,
            uses_outer: false,
            base_terms: 0,
            terms: Vec::new(),
        }
    }
}

#[derive(Debug)]
pub struct WhereOrInfo {
    pub clause: WhereClause,
    pub indexable: Bitmask,
}

#[derive(Debug)]
pub struct WhereAndInfo {
    pub clause: WhereClause,
}

#[derive(Debug)]
pub struct WhereMaskSet {
    cursors: [CursorId; BMS as usize],
    len: usize,
    pub var_select: bool,
}

impl Default for WhereMaskSet {
    fn default() -> Self {
        Self {
            cursors: [CursorId(0); BMS as usize],
            len: 0,
            var_select: false,
        }
    }
}

impl WhereMaskSet {
    pub fn from_sources(source: &SrcList) -> DbResult<Self> {
        let mut mask = Self::default();
        for item in &source.0 {
            mask.insert(item.cursor.ok_or_else(|| {
                DbError::new(ResultCode::INTERNAL, "WHERE source is missing its cursor")
            })?)?;
        }
        Ok(mask)
    }

    pub fn cursors(&self) -> &[CursorId] {
        &self.cursors[..self.len]
    }

    pub fn insert(&mut self, cursor: CursorId) -> DbResult<()> {
        if self.len == self.cursors.len() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "at most 64 tables in a join",
            ));
        }
        if self.cursors().contains(&cursor) {
            return Err(DbError::new(ResultCode::INTERNAL, "duplicate WHERE cursor"));
        }
        self.cursors[self.len] = cursor;
        self.len += 1;
        Ok(())
    }

    pub fn bit_for(&self, cursor: CursorId) -> Bitmask {
        self.cursors()
            .iter()
            .position(|&item| item == cursor)
            .map_or(0, |position| 1 << position)
    }
}

#[derive(Debug)]
pub struct WhereScan<'a, 'outer> {
    pub original: &'a WhereClause,
    pub current: Option<&'a WhereClause>,
    pub outer: &'outer [&'a WhereClause],
    pub collation: Option<&'a [u8]>,
    pub index_expr: Option<&'a Expr>,
    pub next_term: usize,
    pub operators: u32,
    pub index_affinity: Affinity,
    pub equiv_index: u8,
    pub equiv_len: u8,
    pub equiv: [(CursorId, i16); 11],
}

#[derive(Debug)]
pub struct InLoop {
    pub cursor: CursorId,
    pub top: Pc,
    pub key_base: Register,
    pub key_prefix: usize,
    pub null_jump: Operand,
    pub end_op: Opcode,
}

#[derive(Debug, Default)]
pub enum WhereLevelDetail {
    #[default]
    None,
    In(Vec<InLoop>),
    CoveringIndex(IndexId),
}

#[derive(Debug)]
pub struct WhereRightJoin {
    pub match_cursor: CursorId,
    pub bloom: Register,
    pub return_register: Register,
    pub subroutine: Pc,
    pub end_subroutine: Pc,
}

#[derive(Debug, Default)]
pub struct WhereLevel {
    pub left_join: Option<Register>,
    pub table_cursor: Option<CursorId>,
    pub index_cursor: Option<CursorId>,
    pub break_target: Option<Operand>,
    pub halt_target: Option<Operand>,
    pub next_in: Option<Operand>,
    pub skip: Option<Operand>,
    pub continue_target: Option<Operand>,
    pub delete_continue: Option<Operand>,
    pub first: Option<Pc>,
    pub body: Option<Pc>,
    pub big_null_register: Option<Register>,
    pub big_null_target: Option<Operand>,
    pub like_repeat_counter: u32,
    pub like_repeat: Option<Pc>,
    pub filter: Option<Register>,
    pub right_join: Option<Box<WhereRightJoin>>,
    pub from: u8,
    pub end: Option<WhereLoopEnd>,
    pub detail: WhereLevelDetail,
    pub selected_loop: Option<WhereLoopId>,
    pub not_ready: Bitmask,
}

#[derive(Debug)]
pub struct WhereLoopEnd {
    pub op: Opcode,
    pub p1: Operand,
    pub p2: Operand,
    pub p3: u8,
    pub p5: u8,
}

#[derive(Debug, Default)]
pub struct WhereBtreeLoop {
    pub equalities: u16,
    pub bottom_width: u16,
    pub top_width: u16,
    pub distinct_columns: u16,
    pub index: Option<IndexId>,
    pub order_by: Option<ExprList>,
}

#[derive(Debug, Default)]
pub struct WhereVtabLoop {
    pub index_number: i32,
    pub omit_offset: bool,
    pub hex_index_number: bool,
    pub ordered: i8,
    pub omit_mask: u16,
    pub index_string: Option<Box<[u8]>>,
    pub handle_in: u32,
}

#[derive(Debug)]
pub enum WhereLoopDetail {
    Btree(WhereBtreeLoop),
    Virtual(WhereVtabLoop),
}

impl Default for WhereLoopDetail {
    fn default() -> Self {
        Self::Btree(WhereBtreeLoop::default())
    }
}

/// The source's WHERE_LOOP_XFER_SZ prefix is a typed move in Rust, not a byte copy.
#[derive(Debug, Default)]
pub struct WhereLoopPlan {
    pub prereq: Bitmask,
    pub mask_self: Bitmask,
    pub table: u8,
    pub sort_index: u8,
    pub setup_cost: LogEst,
    pub run_cost: LogEst,
    pub output_rows: LogEst,
    pub detail: WhereLoopDetail,
    pub flags: u32,
    pub skipped: u16,
}

#[derive(Debug, Default)]
pub(crate) struct WhereLoop {
    pub plan: WhereLoopPlan,
    pub terms: Vec<Option<WhereTermRef>>,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct WhereOrCost {
    pub prereq: Bitmask,
    pub run_cost: LogEst,
    pub output_rows: LogEst,
}

#[derive(Debug, Default)]
pub struct WhereOrSet {
    pub len: usize,
    pub entries: [WhereOrCost; N_OR_COST],
}

#[derive(Debug)]
pub struct WherePath {
    pub loop_mask: Bitmask,
    pub reverse_mask: Bitmask,
    pub rows: LogEst,
    pub cost: LogEst,
    pub unsorted_cost: LogEst,
    pub ordered: i8,
    pub loops: Vec<WhereLoopId>,
}

pub struct WhereInputs<'a> {
    pub source: &'a SrcList,
    pub order_by: Option<&'a ExprList>,
    pub result: Option<&'a ExprList>,
    pub select: Option<&'a Select>,
}

/// Input ASTs and Parse are borrowed separately when planning or emitting;
/// this is the owned state that survives between WHERE begin and end.
#[derive(Debug)]
pub(crate) struct WhereInfo {
    pub one_pass_cursors: [Option<CursorId>; 2],
    pub continue_target: Operand,
    pub break_target: Operand,
    pub saved_query_loop: LogEst,
    pub control: WhereFlags,
    pub limit: Option<LogEst>,
    pub order_satisfied: i8,
    pub one_pass: OnePass,
    pub distinct: DistinctMode,
    pub deferred_seek: bool,
    pub untested_terms: bool,
    pub ordered_inner_loop: bool,
    pub sorted: bool,
    pub star_done: bool,
    pub star_used: bool,
    pub output_rows: LogEst,
    pub top: Pc,
    pub end_where: Option<Pc>,
    pub loops: Vec<WhereLoop>,
    pub reverse_mask: Bitmask,
    pub clause: WhereClause,
    pub masks: WhereMaskSet,
    pub levels: Vec<WhereLevel>,
}

/// Replaces SZ_WHEREINFO's flexible-array allocation with a checked Vec reservation.
pub(crate) fn reserve_where_levels(info: &mut WhereInfo, levels: usize) -> DbResult<()> {
    info.levels
        .try_reserve_exact(levels.saturating_sub(info.levels.len()))?;
    Ok(())
}

/// Declarations for the separately owned where.c implementations.
pub(crate) trait WherePlanner {
    /// `outer` lists enclosing conjunctions from nearest to farthest.
    fn where_find_term<'a>(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        clauses: (&'a WhereClause, &[&'a WhereClause]),
        column: (CursorId, i16),
        not_ready: Bitmask,
        operators: u32,
        index: Option<&Index>,
    ) -> DbResult<Option<&'a WhereTerm>>;
    fn where_might_rerun_after_write(select: Option<&Select>, top_level_write_mask: DbMask)
        -> bool;
}

/// Declarations for the separately owned wherecode.c implementations.
pub(crate) trait WhereCode {
    fn where_explain_one_scan(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
    ) -> DbResult<Option<Pc>>;
    fn where_explain_bloom_filter(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
    ) -> DbResult<Option<Pc>>;
    fn where_add_explain_text(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        addr: Pc,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
    ) -> DbResult<()>;
    fn where_code_one_loop_start(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
        not_ready: Bitmask,
    ) -> DbResult<Bitmask>;
    fn where_right_join_loop(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
    ) -> DbResult<()>;
}

/// SQLITE_ENABLE_STMT_SCANSTATUS is disabled, but its address argument is evaluated.
pub fn where_add_scan_status(_address: Option<Pc>) {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_cursor_masks_use_all_64_join_positions() {
        let mut set = WhereMaskSet::default();
        assert_eq!(set.bit_for(CursorId(0)), 0);
        for i in 0..BMS {
            set.insert(CursorId(1_000 - 3 * i)).unwrap();
        }
        assert_eq!(set.bit_for(CursorId(1_000)), 1);
        assert_eq!(set.bit_for(CursorId(1_000 - 3 * (BMS - 1))), 1 << 63);
        assert_eq!(set.bit_for(CursorId(999)), 0);
        let error = set.insert(CursorId(999)).unwrap_err();
        assert_eq!(error.message_bytes(), b"at most 64 tables in a join");
        assert_eq!(set.cursors().len(), 64);
    }
}
