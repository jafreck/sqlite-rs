//! WAL sync flags, savepoint format, and the write-ahead log contract.

#![forbid(unsafe_code)]

use crate::pager::Pgno;
use core::sqliteint::{
    BusyHandler, CheckpointMode, CheckpointOutcome, DbResult, FileName, InterruptFlag,
};
use std::num::NonZeroU32;
use std::sync::{Arc, Mutex};
use vfs::os::{OsFile, SyncFlags, Vfs};

pub mod part_01;

pub const WAL_SAVEPOINT_NDATA: usize = 4;

pub const fn wal_sync_flags(flags: u8) -> SyncFlags {
    SyncFlags::from_bits((flags & 0x03) as u32)
}

pub const fn checkpoint_sync_flags(flags: u8) -> SyncFlags {
    SyncFlags::from_bits(((flags >> 2) & 0x03) as u32)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WalSavepoint {
    pub frame: u32,
    pub checksum: [u32; 2],
    pub checkpoint_sequence: u32,
}

impl WalSavepoint {
    pub const fn from_words(
        [frame, a, b, checkpoint_sequence]: [u32; WAL_SAVEPOINT_NDATA],
    ) -> Self {
        Self {
            frame,
            checksum: [a, b],
            checkpoint_sequence,
        }
    }

    pub const fn words(self) -> [u32; WAL_SAVEPOINT_NDATA] {
        [
            self.frame,
            self.checksum[0],
            self.checksum[1],
            self.checkpoint_sequence,
        ]
    }
}

pub struct WalFrame<'a> {
    pub page: Pgno,
    pub data: &'a [u8],
}

pub type WalUndoReader<'a> = dyn FnMut(&mut [u8]) -> DbResult<bool> + 'a;
pub type WalUndoPage<'a> = dyn FnMut(Pgno, &mut WalUndoReader<'_>) -> DbResult<()> + 'a;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExclusiveMode {
    CanEnter,
    Enter,
    Leave,
}

pub enum WalCloseMode<'a> {
    NoCheckpoint,
    Checkpoint(&'a mut [u8]),
}

impl WalCloseMode<'_> {
    /// Only a connection that obtains the exclusive database-file lock may
    /// checkpoint and decide whether to truncate or delete the WAL on close.
    /// The caller still releases WAL resources regardless of this outcome.
    pub fn checkpoint_if_last<T>(
        self,
        lock_exclusive: impl FnOnce() -> DbResult<()>,
        checkpoint: impl FnOnce(&mut [u8]) -> DbResult<T>,
    ) -> DbResult<Option<T>> {
        match self {
            Self::NoCheckpoint => Ok(None),
            Self::Checkpoint(scratch) => {
                lock_exclusive()?;
                checkpoint(scratch).map(Some)
            }
        }
    }
}

/// Operations whose bodies are owned by the WAL implementation.
pub trait Wal: Send {
    fn open(
        vfs: Arc<dyn Vfs>,
        db: Arc<Mutex<OsFile>>,
        filename: &FileName,
        no_shm: bool,
        journal_size_limit: i64,
    ) -> DbResult<Self>
    where
        Self: Sized;
    /// Always close the WAL and its index. Only an enabled, successful
    /// last-connection checkpoint may delete or truncate either file.
    fn close(
        self: Box<Self>,
        interrupt: &InterruptFlag,
        sync: SyncFlags,
        mode: WalCloseMode<'_>,
    ) -> DbResult<()>;
    fn limit(&mut self, bytes: i64);
    fn begin_read(&mut self) -> DbResult<bool>;
    fn end_read(&mut self);
    fn find_frame(&mut self, page: Pgno) -> DbResult<Option<NonZeroU32>>;
    fn read_frame(&mut self, frame: NonZeroU32, buffer: &mut [u8]) -> DbResult<()>;
    fn read_page(&mut self, page: Pgno, buffer: &mut [u8]) -> DbResult<bool> {
        let Some(frame) = self.find_frame(page)? else {
            return Ok(false);
        };
        self.read_frame(frame, buffer)?;
        Ok(true)
    }
    fn database_size(&self) -> Pgno;
    fn begin_write(&mut self) -> DbResult<()>;
    fn end_write(&mut self) -> DbResult<()>;
    fn undo(&mut self, undo_page: &mut dyn FnMut(Pgno) -> DbResult<()>) -> DbResult<()> {
        self.undo_with_reader(&mut |page, _| undo_page(page))
    }
    /// Visit each discarded frame with a reader for that page in the restored
    /// snapshot. The reader returns false if the page must come from the DB file.
    fn undo_with_reader(&mut self, undo_page: &mut WalUndoPage<'_>) -> DbResult<()>;
    fn savepoint(&self) -> WalSavepoint;
    fn undo_savepoint(&mut self, savepoint: &mut WalSavepoint) -> DbResult<()>;
    fn write_frames(
        &mut self,
        page_size: NonZeroU32,
        frames: &mut dyn Iterator<Item = WalFrame<'_>>,
        truncate_to: Pgno,
        is_commit: bool,
        sync_flags: u8,
    ) -> DbResult<()>;
    fn checkpoint(
        &mut self,
        mode: CheckpointMode,
        busy: Option<&mut BusyHandler>,
        interrupt: &InterruptFlag,
        sync_flags: u8,
        scratch: &mut [u8],
    ) -> DbResult<CheckpointOutcome>;
    fn callback(&mut self) -> u32;
    fn exclusive_mode(&mut self, mode: ExclusiveMode) -> bool;
    fn uses_heap_memory(&self) -> bool;
    fn file(&mut self) -> &mut OsFile;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pager::ClosePolicy;
    use core::sqliteint::{DbError, ResultCode};
    use std::cell::Cell;

    #[test]
    fn close_only_checkpoints_an_unmoved_database_when_enabled_and_last() {
        let mut scratch = [0; 512];
        let attempts = Cell::new(0);
        let lock = || {
            attempts.set(attempts.get() + 1);
            Ok(())
        };
        let checkpoint = |bytes: &mut [u8]| {
            bytes[0] = 42;
            Ok(true)
        };
        let mode = ClosePolicy::NoCheckpoint.wal_mode(&mut scratch, || {
            panic!("disabled close must not check database identity")
        });
        assert_eq!(mode.checkpoint_if_last(lock, checkpoint).unwrap(), None);
        let mode = ClosePolicy::Checkpoint.wal_mode(&mut scratch, || {
            Err(DbError::new(ResultCode::READONLY, "database moved"))
        });
        assert_eq!(mode.checkpoint_if_last(lock, checkpoint).unwrap(), None);
        assert_eq!(attempts.get(), 0);

        let mode = ClosePolicy::Checkpoint.wal_mode(&mut scratch, || Ok(()));
        assert_eq!(
            mode.checkpoint_if_last(
                || Err(DbError::new(ResultCode::BUSY, "another connection is open")),
                checkpoint,
            )
            .unwrap_err()
            .code,
            ResultCode::BUSY
        );
        assert_eq!(scratch[0], 0);

        let mode = ClosePolicy::Checkpoint.wal_mode(&mut scratch, || Ok(()));
        assert_eq!(
            mode.checkpoint_if_last(lock, checkpoint).unwrap(),
            Some(true)
        );
        assert_eq!(attempts.get(), 1);
        assert_eq!(scratch[0], 42);
    }

    #[test]
    fn sync_fields_do_not_leak_into_one_another() {
        let packed = 0b1110_1110;
        assert_eq!(wal_sync_flags(packed), SyncFlags::NORMAL);
        assert_eq!(checkpoint_sync_flags(packed), SyncFlags::FULL);
        assert_eq!(wal_sync_flags(0xf0).bits(), 0);
        assert_eq!(checkpoint_sync_flags(0xf0).bits(), 0);
    }

    #[test]
    fn savepoint_preserves_the_complete_frame_checksum() {
        let words = [0, 0x8000_0000, u32::MAX, 42];
        let savepoint = WalSavepoint::from_words(words);
        assert_eq!(savepoint.checksum, [0x8000_0000, u32::MAX]);
        assert_eq!(savepoint.words(), words);
    }
}
