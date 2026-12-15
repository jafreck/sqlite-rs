//! Shared B-tree state and checked helpers for the database page format.

#![forbid(unsafe_code)]

use crate::bitvec::Bitvec;
use crate::btmutex::{BtreeId, BtreeMutex, ConnectionId};
use crate::pager::{super_journal_page, DbPage, Pager, PagerFilenames, Pgno};
use core::sqliteint::{BusyHandler, DbError, DbResult, KeyInfo, ResultCode, Schema};
use core::sqlitelimit::SQLITE_MAX_PAGE_SIZE;
use std::num::NonZeroU32;
use std::ops::{Deref, DerefMut, Range};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, Weak};
use std::thread::{self, ThreadId};

pub use core::util::{get_4byte, put_4byte};

pub const SQLITE_FILE_HEADER: &[u8; 16] = b"SQLite format 3\0";
pub const PTF_INTKEY: u8 = 0x01;
pub const PTF_ZERODATA: u8 = 0x02;
pub const PTF_LEAFDATA: u8 = 0x04;
pub const PTF_LEAF: u8 = 0x08;

pub const BTS_READ_ONLY: u16 = 0x0001;
pub const BTS_PAGESIZE_FIXED: u16 = 0x0002;
pub const BTS_SECURE_DELETE: u16 = 0x0004;
pub const BTS_OVERWRITE: u16 = 0x0008;
pub const BTS_FAST_SECURE: u16 = BTS_SECURE_DELETE | BTS_OVERWRITE;
pub const BTS_INITIALLY_EMPTY: u16 = 0x0010;
pub const BTS_NO_WAL: u16 = 0x0020;
pub const BTS_EXCLUSIVE: u16 = 0x0040;
pub const BTS_PENDING: u16 = 0x0080;

pub const BT_MAX_LOCAL: u16 = 65501;
pub const BTCURSOR_MAX_DEPTH: usize = 20;
pub const BTCF_WRITE_FLAG: u8 = 0x01;
pub const BTCF_VALID_NKEY: u8 = 0x02;
pub const BTCF_VALID_OVFL: u8 = 0x04;
pub const BTCF_AT_LAST: u8 = 0x08;
pub const BTCF_INCRBLOB: u8 = 0x10;
pub const BTCF_MULTIPLE: u8 = 0x20;
pub const BTCF_PINNED: u8 = 0x40;

pub const TRANS_NONE: u8 = 0;
pub const TRANS_READ: u8 = 1;
pub const TRANS_WRITE: u8 = 2;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum TransactionState {
    #[default]
    None = TRANS_NONE,
    Read = TRANS_READ,
    Write = TRANS_WRITE,
}

pub const CURSOR_VALID: u8 = 0;
pub const CURSOR_INVALID: u8 = 1;
pub const CURSOR_SKIPNEXT: u8 = 2;
pub const CURSOR_REQUIRESEEK: u8 = 3;
pub const CURSOR_FAULT: u8 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepDirection {
    Previous,
    Next,
}

#[derive(Debug, Default)]
pub enum CursorState {
    Valid,
    #[default]
    Invalid,
    SkipNext(StepDirection),
    RequireSeek {
        skip: Option<StepDirection>,
    },
    Fault(DbError),
}

impl CursorState {
    pub const fn code(&self) -> u8 {
        match self {
            Self::Valid => CURSOR_VALID,
            Self::Invalid => CURSOR_INVALID,
            Self::SkipNext(_) => CURSOR_SKIPNEXT,
            Self::RequireSeek { .. } => CURSOR_REQUIRESEEK,
            Self::Fault(_) => CURSOR_FAULT,
        }
    }
}

pub const READ_LOCK: u8 = 1;
pub const WRITE_LOCK: u8 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum TableLockKind {
    Read = READ_LOCK,
    Write = WRITE_LOCK,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BtLock {
    pub connection: ConnectionId,
    pub table: Pgno,
    pub kind: TableLockKind,
}

pub const PTRMAP_ROOTPAGE: u8 = 1;
pub const PTRMAP_FREEPAGE: u8 = 2;
pub const PTRMAP_OVERFLOW1: u8 = 3;
pub const PTRMAP_OVERFLOW2: u8 = 4;
pub const PTRMAP_BTREE: u8 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PointerMapKind {
    Root = PTRMAP_ROOTPAGE,
    Free = PTRMAP_FREEPAGE,
    FirstOverflow = PTRMAP_OVERFLOW1,
    NextOverflow = PTRMAP_OVERFLOW2,
    Btree = PTRMAP_BTREE,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageGeometry {
    page_size: NonZeroU32,
    usable_size: u32,
}

impl PageGeometry {
    pub fn new(page_size: u32, reserved: u8) -> DbResult<Self> {
        if !(512..=SQLITE_MAX_PAGE_SIZE).contains(&page_size)
            || !page_size.is_power_of_two()
            || page_size - u32::from(reserved) < 480
        {
            return Err(DbError::new(
                ResultCode::NOTADB,
                "invalid B-tree page geometry",
            ));
        }
        Ok(Self {
            page_size: NonZeroU32::new(page_size).expect("validated page size"),
            usable_size: page_size - u32::from(reserved),
        })
    }

    pub const fn page_size(self) -> NonZeroU32 {
        self.page_size
    }

    pub const fn usable_size(self) -> u32 {
        self.usable_size
    }

    pub const fn max_cell_size(self) -> u32 {
        self.page_size.get() - 8
    }

    pub const fn max_cells(self) -> u32 {
        self.max_cell_size() / 6
    }

    pub fn pending_byte_page(self) -> Pgno {
        super_journal_page(self.page_size)
    }

    pub fn pointer_map_page(self, pgno: Pgno) -> Pgno {
        if pgno < 2 {
            return 0;
        }
        let stride = self.usable_size / 5 + 1;
        let map = ((pgno - 2) / stride) * stride + 2;
        map + u32::from(map == self.pending_byte_page())
    }

    pub fn is_pointer_map_page(self, pgno: Pgno) -> bool {
        pgno == self.pointer_map_page(pgno)
    }
}

pub fn pointer_map_offset(map: Pgno, page: Pgno) -> DbResult<usize> {
    let offset = page
        .checked_sub(map)
        .and_then(|distance| distance.checked_sub(1))
        .and_then(|index| index.checked_mul(5))
        .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "invalid pointer-map entry offset"))?;
    Ok(offset as usize)
}

pub fn get_2byte(bytes: &[u8]) -> DbResult<u16> {
    let bytes: [u8; 2] = bytes
        .first_chunk()
        .copied()
        .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "truncated 16-bit B-tree field"))?;
    Ok(u16::from_be_bytes(bytes))
}

pub fn put_2byte(bytes: &mut [u8], value: u16) -> DbResult<()> {
    let field: &mut [u8; 2] = bytes
        .first_chunk_mut()
        .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "truncated 16-bit B-tree field"))?;
    *field = value.to_be_bytes();
    Ok(())
}

// Slice access does not require the C aligned-load specialization.
pub use get_2byte as get_2byte_aligned;

#[derive(Clone, Copy, Debug)]
pub struct CellInfo {
    pub key: i64,
    pub payload_offset: usize,
    pub payload_size: u32,
    pub local_size: u16,
    pub cell_size: u16,
}

impl CellInfo {
    pub fn local_payload_range(&self) -> DbResult<Range<usize>> {
        if u32::from(self.local_size) > self.payload_size {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "invalid local B-tree payload length",
            ));
        }
        let end = self
            .payload_offset
            .checked_add(usize::from(self.local_size))
            .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "invalid B-tree payload offset"))?;
        Ok(self.payload_offset..end)
    }
}

pub type CellSizer = fn(&MemPage, &[u8]) -> DbResult<u16>;
pub type CellParser = fn(&MemPage, &[u8]) -> DbResult<CellInfo>;

pub struct OverflowCell {
    pub before: u16,
    pub body: Vec<u8>,
}

/// Parsed metadata; all byte positions are relative to this pin's page.
pub struct MemPage {
    pub initialized: bool,
    pub integer_key: bool,
    pub integer_key_leaf: bool,
    pub leaf: bool,
    pub header_offset: u8,
    pub child_pointer_size: u8,
    pub max_one_byte_payload: u8,
    pub max_local: u16,
    pub min_local: u16,
    pub cell_offset: u16,
    pub free_bytes: Option<u16>,
    pub cell_count: u16,
    pub page_mask: u16,
    pub overflow: [Option<OverflowCell>; 4],
    pub(crate) page: DbPage,
    pub(crate) image_generation: u64,
    pub cell_size: CellSizer,
    pub parse_cell: CellParser,
}

impl MemPage {
    pub fn page_number(&self) -> Pgno {
        self.page.page_number()
    }

    #[cfg(test)]
    pub(crate) fn with_local_payload<T>(
        &self,
        cell: &CellInfo,
        read: impl FnOnce(&[u8]) -> T,
    ) -> DbResult<T> {
        let range = cell.local_payload_range()?;
        self.page.with_bytes(|page, _| {
            page.get(range)
                .map(read)
                .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "B-tree payload exceeds page"))
        })
    }
}

pub struct CursorPage {
    pub page: MemPage,
    pub index: u16,
}

#[derive(Default)]
pub struct CursorPath(Vec<CursorPage>);

impl CursorPath {
    pub fn push(&mut self, page: CursorPage) -> DbResult<()> {
        if self.0.len() == BTCURSOR_MAX_DEPTH {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "B-tree cursor exceeds maximum depth",
            ));
        }
        self.0
            .try_reserve(1)
            .map_err(|_| DbError::new(ResultCode::NOMEM, "cannot allocate B-tree cursor path"))?;
        self.0.push(page);
        Ok(())
    }

    pub fn pop(&mut self) -> Option<CursorPage> {
        self.0.pop()
    }

    pub fn pages(&self) -> &[CursorPage] {
        &self.0
    }

    pub fn pages_mut(&mut self) -> &mut [CursorPage] {
        &mut self.0
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }
}

pub enum SavedKey {
    RowId(i64),
    Index(Vec<u8>),
}

#[derive(Default)]
pub struct CursorData {
    pub state: CursorState,
    pub flags: u8,
    pub pager_flags: u8,
    pub hints: u8,
    pub overflow: Vec<Pgno>,
    pub saved_key: Option<SavedKey>,
    pub cell: Option<CellInfo>,
    pub root: Pgno,
    pub integer_key: bool,
    pub key_info: Option<Arc<KeyInfo>>,
    pub path: CursorPath,
}

#[derive(Default)]
pub struct BtreeState {
    pub transaction: TransactionState,
    pub has_incrblob_cursor: bool,
    pub backups: usize,
    pub data_version_offset: u32,
    pub debug_seek_count: u64,
}

pub struct BtSharedState {
    pub(crate) pager: Box<dyn Pager>,
    pub(super) cursors: Vec<Weak<Mutex<CursorData>>>,
    pub page_one: Option<MemPage>,
    pub open_flags: u8,
    pub auto_vacuum: bool,
    pub incremental_vacuum: bool,
    pub truncate_on_commit: bool,
    pub transaction: TransactionState,
    pub max_one_byte_payload: u8,
    pub reserve_wanted: u8,
    pub flags: u16,
    pub(super) read_only_status: Option<Arc<AtomicBool>>,
    pub max_local: u16,
    pub min_local: u16,
    pub max_leaf: u16,
    pub min_leaf: u16,
    pub geometry: PageGeometry,
    pub transactions: usize,
    pub page_count: Pgno,
    pub schema: Option<Schema>,
    pub has_content: Option<Bitvec>,
    pub locks: Vec<BtLock>,
    pub writer: Option<ConnectionId>,
    pub temp_space: Vec<u8>,
    pub preformat_size: Option<u16>,
}

impl BtSharedState {
    pub(super) fn set_read_only(&mut self, read_only: bool) {
        self.flags = (self.flags & !BTS_READ_ONLY) | if read_only { BTS_READ_ONLY } else { 0 };
        if let Some(status) = &self.read_only_status {
            status.store(read_only, Ordering::Relaxed);
        }
    }

    pub(super) fn register_cursor(&mut self, cursor: Weak<Mutex<CursorData>>) -> DbResult<()> {
        self.cursors.retain(|entry| entry.strong_count() != 0);
        self.cursors
            .try_reserve(1)
            .map_err(|_| DbError::new(ResultCode::NOMEM, "cannot register B-tree cursor"))?;
        self.cursors.push(cursor);
        Ok(())
    }

    pub fn check_transaction(&self, local: TransactionState) {
        debug_assert!(self.transaction != TransactionState::None || self.transactions == 0);
        debug_assert!(self.transaction >= local);
    }
}

/// Shared cache identity and its data. A connection must enter the logical
/// B-tree mutex before borrowing the enclosed state.
pub struct BtShared {
    pub(super) gate: Arc<BtreeMutex>,
    pub(super) state: BtreeData,
    pub(super) sharable: bool,
    pub(super) filenames: Option<Arc<PagerFilenames>>,
    pub(super) busy: Arc<Mutex<BusyHandler>>,
    read_only: Arc<AtomicBool>,
}

pub(super) struct BtreeData {
    slot: Mutex<DataSlot>,
    returned: Condvar,
}

struct DataSlot {
    state: Option<BtSharedState>,
    owner: Option<ThreadId>,
}

pub(super) struct BtreeDataGuard<'a>(MutexGuard<'a, DataSlot>);

impl Deref for BtreeDataGuard<'_> {
    type Target = BtSharedState;

    fn deref(&self) -> &Self::Target {
        self.0.state.as_ref().expect("resident B-tree state")
    }
}

impl DerefMut for BtreeDataGuard<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0.state.as_mut().expect("resident B-tree state")
    }
}

impl BtreeData {
    pub(super) fn lock(&self) -> DbResult<BtreeDataGuard<'_>> {
        let slot = self.slot.lock().expect("B-tree data lock");
        let current = thread::current().id();
        if slot.owner == Some(current) {
            return Err(DbError::new(
                ResultCode::LOCKED,
                "B-tree is executing a pager operation on this thread",
            ));
        }
        let slot = self
            .returned
            .wait_while(slot, |slot| slot.owner.is_some())
            .expect("B-tree data lock");
        Ok(BtreeDataGuard(slot))
    }

    #[cfg(test)]
    pub(super) fn try_lock(&self) -> DbResult<BtreeDataGuard<'_>> {
        self.slot
            .try_lock()
            .ok()
            .filter(|slot| slot.state.is_some())
            .map(BtreeDataGuard)
            .ok_or_else(|| DbError::new(ResultCode::LOCKED, "B-tree data is in use"))
    }

    #[cfg(test)]
    pub(super) fn checked_out_here(&self) -> bool {
        self.slot
            .try_lock()
            .is_ok_and(|slot| slot.owner == Some(thread::current().id()))
    }

    pub(super) fn into_inner(self) -> BtSharedState {
        self.slot
            .into_inner()
            .expect("B-tree data lock")
            .state
            .expect("resident B-tree state")
    }

    /// The caller retains B-tree admission. Own the state across synchronous
    /// pager I/O so a busy handler can run at the lock attempt without a data
    /// guard. The handler cannot reenter the same admitted B-tree operation.
    pub(super) fn with_checked_out<T>(
        &self,
        operation: impl FnOnce(&mut BtSharedState) -> DbResult<T>,
    ) -> DbResult<T> {
        let mut guard = self.lock()?;
        let mut checkout = DataCheckout {
            data: self,
            state: guard.0.state.take(),
        };
        guard.0.owner = Some(thread::current().id());
        drop(guard);
        operation(checkout.state.as_mut().expect("checked-out B-tree state"))
    }
}

struct DataCheckout<'a> {
    data: &'a BtreeData,
    state: Option<BtSharedState>,
}

impl Drop for DataCheckout<'_> {
    fn drop(&mut self) {
        let mut slot = self.data.slot.lock().expect("B-tree data lock");
        slot.state = self.state.take();
        slot.owner = None;
        self.data.returned.notify_all();
    }
}

impl BtShared {
    pub fn new(mut state: BtSharedState, sharable: bool) -> Self {
        // Metadata remains accessible during synchronous pager callbacks.
        let read_only = Arc::new(AtomicBool::new(state.flags & BTS_READ_ONLY != 0));
        state.read_only_status = Some(Arc::clone(&read_only));
        // Register once with the VFS. Each admitted operation supplies its
        // own connection's handler, even when the pager is shared.
        let busy = Arc::new(Mutex::new(BusyHandler::new(None)));
        let forward = Arc::clone(&busy);
        state
            .pager
            .set_busy_handler(BusyHandler::new(Some(Box::new(move |_| {
                forward.lock().expect("connection busy handler").invoke()
            }))));
        Self {
            gate: Arc::new(BtreeMutex::default()),
            filenames: state.pager.filename_handle(),
            state: BtreeData {
                slot: Mutex::new(DataSlot {
                    state: Some(state),
                    owner: None,
                }),
                returned: Condvar::new(),
            },
            sharable,
            busy,
            read_only,
        }
    }

    pub(super) fn is_read_only(&self) -> bool {
        self.read_only.load(Ordering::Relaxed)
    }

    pub fn id(&self) -> BtreeId {
        self.gate.id()
    }
}

pub struct IntegrityCk<'a> {
    pub shared: &'a mut BtSharedState,
    pub page_references: Vec<u8>,
    pub checked_pages: Pgno,
    pub remaining_errors: i32,
    pub errors: i32,
    pub result: ResultCode,
    pub steps: u32,
    pub depth: u8,
    pub prefix: &'static str,
    pub root_page: Pgno,
    pub current_page: Pgno,
    pub cell_index: i32,
    pub message: Vec<u8>,
    pub coverage_heap: Vec<u32>,
    pub rows: i64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_map_accounts_for_reserved_bytes_and_skips_pending_byte_page() {
        let geometry = PageGeometry::new(512, 7).unwrap();
        assert_eq!(geometry.pointer_map_page(1), 0);
        assert!(geometry.is_pointer_map_page(2));
        assert_eq!(geometry.pointer_map_page(103), 2);
        assert_eq!(pointer_map_offset(2, 103).unwrap(), 500);
        assert_eq!(geometry.pointer_map_page(104), 104);

        let geometry = PageGeometry::new(1024, 0).unwrap();
        let pending = geometry.pending_byte_page();
        assert_eq!(geometry.pointer_map_page(pending), pending + 1);
        assert!(geometry.is_pointer_map_page(pending + 1));
        assert_eq!(pointer_map_offset(pending + 1, pending + 2).unwrap(), 0);
        assert_eq!(
            pointer_map_offset(pending + 1, pending).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn endian_fields_allow_unaligned_access_but_reject_short_buffers() {
        let mut bytes = [0u8; 7];
        put_2byte(&mut bytes[1..], 0xf123).unwrap();
        put_4byte(&mut bytes[3..], 0xfedc_ba98).unwrap();
        assert_eq!(bytes, [0, 0xf1, 0x23, 0xfe, 0xdc, 0xba, 0x98]);
        assert_eq!(get_2byte_aligned(&bytes[1..]).unwrap(), 0xf123);
        assert_eq!(get_4byte(&bytes[3..]).unwrap(), 0xfedc_ba98);
        assert_eq!(
            get_2byte(&bytes[..1]).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert!(put_2byte(&mut bytes[..1], 0x1234).is_err());
        assert_eq!(bytes[0], 0);
    }

    #[test]
    fn local_payload_rejects_out_of_page_and_inconsistent_lengths() {
        let cache = crate::pcache::PCache::with_config(
            512,
            8,
            false,
            Arc::new(crate::pcache1::PCacheGlobal::local_bulk(0)),
        )
        .unwrap();
        let pin = cache.fetch(2, true).unwrap().unwrap().pin;
        pin.with_bytes_mut(|bytes, _| bytes[510..].copy_from_slice(&[0xfe, 0x80]));
        let mut cell = CellInfo {
            key: i64::MIN,
            payload_offset: 510,
            payload_size: 4,
            local_size: 2,
            cell_size: 4,
        };
        let page = MemPage {
            initialized: true,
            integer_key: true,
            integer_key_leaf: true,
            leaf: true,
            header_offset: 0,
            child_pointer_size: 0,
            max_one_byte_payload: 127,
            max_local: 477,
            min_local: 39,
            cell_offset: 8,
            free_bytes: None,
            cell_count: 1,
            page_mask: 511,
            overflow: std::array::from_fn(|_| None),
            page: pin,
            image_generation: 0,
            cell_size: |_, bytes| get_2byte(bytes),
            parse_cell: |_, _| Err(DbError::new(ResultCode::CORRUPT, "unexpected cell parse")),
        };
        page.with_local_payload(&cell, |payload| assert_eq!(payload, [0xfe, 0x80]))
            .unwrap();
        cell.payload_offset = 511;
        assert_eq!(
            page.with_local_payload(&cell, |_| ()).unwrap_err().code,
            ResultCode::CORRUPT
        );
        cell.payload_offset = 0;
        cell.local_size = 5;
        assert_eq!(
            page.with_local_payload(&cell, |_| ()).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }
}
