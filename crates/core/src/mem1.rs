//! Default low-level allocator for the safe Rust heap.

use crate::malloc::{configure_heap_backend, HeapBackend};
use crate::sqliteint::{round_8, DbError, DbResult, ResultCode};
use crate::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;

pub struct NativeHeap;

fn check_size(bytes: usize) -> DbResult<()> {
    // The accounting layer validates the request before rounding it.
    const MAX_ROUNDED: usize = (SQLITE_MAX_ALLOCATION_SIZE + 7) & !7;
    if bytes == 0 || bytes > MAX_ROUNDED {
        return Err(DbError::new(ResultCode::NOMEM, "invalid allocation size"));
    }
    Ok(())
}

impl HeapBackend for NativeHeap {
    fn init(&self) -> DbResult<()> {
        // The Rust system allocator does not require a separately managed zone.
        Ok(())
    }

    fn end(&self) {}

    fn roundup(&self, bytes: usize) -> usize {
        round_8(bytes).unwrap_or(0)
    }

    fn allocate(&self, bytes: usize) -> DbResult<Vec<u8>> {
        check_size(bytes)?;
        let mut data = Vec::new();
        data.try_reserve_exact(bytes)?;
        data.resize(bytes, 0);
        Ok(data)
    }

    fn resize(&self, data: &mut Vec<u8>, bytes: usize) -> DbResult<()> {
        check_size(bytes)?;
        if bytes < data.len() {
            let mut shrunk = self.allocate(bytes)?;
            shrunk.copy_from_slice(&data[..bytes]);
            *data = shrunk;
        } else {
            data.try_reserve_exact(bytes - data.len())?;
            data.resize(bytes, 0);
        }
        Ok(())
    }

    fn free(&self, data: Vec<u8>) {
        drop(data);
    }
}

/// Install the system heap methods before the allocator is initialized.
pub fn sqlite3_mem_set_default() -> DbResult<()> {
    configure_heap_backend(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::Heap;
    use crate::status::{SQLITE_STATUS_MALLOC_COUNT, SQLITE_STATUS_MEMORY_USED};

    #[test]
    fn resize_preserves_the_prefix_and_failure_preserves_the_block() {
        let heap = NativeHeap;
        assert_eq!(heap.roundup(1), 8);
        assert_eq!(heap.roundup(8), 8);
        assert_eq!(heap.roundup(9), 16);
        assert_eq!(heap.roundup(usize::MAX), 0);
        assert_eq!(heap.allocate(0).unwrap_err().code, ResultCode::NOMEM);

        let mut block = heap.allocate(8).unwrap();
        block[..3].copy_from_slice(b"abc");
        heap.resize(&mut block, 16).unwrap();
        assert_eq!(&block[..3], b"abc");
        assert_eq!(block.len(), 16);
        assert_eq!(
            heap.resize(&mut block, usize::MAX).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(&block[..3], b"abc");
        assert_eq!(block.len(), 16);
        heap.resize(&mut block, 8).unwrap();
        assert_eq!(&block[..3], b"abc");
        heap.free(block);
    }

    #[test]
    fn default_backend_reports_the_allocation_to_heap_accounting() {
        let heap = Heap::new(true);
        let block = heap.allocate(9).unwrap();
        assert_eq!(block.size(), 16);
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 16);
        drop(block);
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 0);
        assert_eq!(heap.status().value(SQLITE_STATUS_MALLOC_COUNT), 0);
    }
}
