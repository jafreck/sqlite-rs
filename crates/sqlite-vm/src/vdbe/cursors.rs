use std::{cmp::Ordering, sync::Arc};

use core::sqliteint::{DbResult, KeyInfo};

use crate::program::invalid;
use crate::CursorId;

use super::{BtreeExecution, VmCursor};

/// A frame-owned cursor and its execution metadata, shared by opcode families.
pub struct CursorSlot {
    pub cursor: VmCursor,
    pub null_row: bool,
    pub sequence: i64,
    pub execution: CursorExecution,
}

pub struct CursorExecution {
    pub key: Option<Arc<KeyInfo>>,
    pub seek_result: Ordering,
    pub cache_generation: Option<u32>,
    /// Header state is reusable only when `cache_generation` matches the VM's.
    pub column_cache: ColumnCache,
    pub deferred: Option<DeferredSeek>,
    pub btree: BtreeExecution,
}

#[derive(Default)]
pub struct ColumnCache {
    pub payload_size: u32,
    pub header_size: u32,
    pub header_offset: u32,
    pub data_offset: u32,
    pub columns: Vec<CachedColumn>,
}

pub struct CachedColumn {
    pub serial_type: u32,
    pub offset: u32,
}

impl CursorExecution {
    pub(crate) fn invalidate_column_cache(&mut self) {
        self.cache_generation = None;
    }

    pub(crate) fn record_deferred_seek(&mut self, seek: DeferredSeek) {
        self.btree.note_moveto_target(seek.rowid);
        self.invalidate_column_cache();
        self.deferred = Some(seek);
    }
}

impl Default for CursorExecution {
    fn default() -> Self {
        Self {
            key: None,
            seek_result: Ordering::Equal,
            cache_generation: None,
            column_cache: ColumnCache::default(),
            deferred: None,
            btree: BtreeExecution::default(),
        }
    }
}

pub struct DeferredSeek {
    pub rowid: i64,
    pub index: CursorId,
    pub map: Option<Arc<[u32]>>,
}

impl DeferredSeek {
    pub(crate) fn validate(&self, table: CursorId, key_columns: usize) -> DbResult<()> {
        if self.index == table {
            return Err(invalid("DeferredSeek requires distinct cursors"));
        }
        if let Some(map) = &self.map {
            if !map.split_first().is_some_and(|(len, columns)| {
                *len as usize == columns.len()
                    && columns.iter().all(|&column| column as usize <= key_columns)
            }) {
                return Err(invalid("invalid covering-column map"));
            }
        }
        Ok(())
    }
}
