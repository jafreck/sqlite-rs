//! Rollback journals buffered in memory, on disk, or spilled on demand.

#![forbid(unsafe_code)]

use core::malloc::{sqlite3_malloc64, Allocation};
use core::sqliteint::{DbError, DbResult, FileName, ResultCode};
use std::sync::Arc;
use crate::pager::PagerFilenames;
use vfs::os::{os_open, os_open_with_pager_names, OpenFlags, OsFile, PagerFileKind, SyncFlags, Vfs, IOERR_SHORT_READ, IOERR_WRITE};

const MEMJOURNAL_DFLT_FILECHUNKSIZE: usize = 1024;
const CHUNK_LINK_SIZE: usize = size_of::<usize>();

struct Spill {
    vfs: Arc<dyn Vfs>,
    name: JournalName,
    flags: OpenFlags,
}

enum JournalName {
    Standalone(Option<FileName>),
    Pager(Arc<PagerFilenames>),
}

impl Spill {
    fn open(&self) -> DbResult<OsFile> {
        match &self.name {
            JournalName::Standalone(name) => os_open(self.vfs.as_ref(), name.as_ref(), self.flags),
            JournalName::Pager(names) => os_open_with_pager_names(
                self.vfs.as_ref(),
                names.for_open(PagerFileKind::Journal).expect("named rollback journal"),
                self.flags,
            ),
        }.map(|(file, _)| file)
    }
}

struct MemJournal {
    chunks: Vec<Allocation>,
    len: u64,
    chunk_size: usize,
    spill: Option<Spill>,
}

impl MemJournal {
    fn new(chunk_size: usize, spill: Option<Spill>) -> Self {
        Self {
            chunks: Vec::new(),
            len: 0,
            chunk_size,
            spill,
        }
    }

    fn read(&self, mut offset: u64, mut output: &mut [u8]) -> DbResult<()> {
        // Unlike a disk xRead, a memory journal leaves the output untouched on EOF.
        if offset
            .checked_add(output.len() as u64)
            .is_none_or(|end| end > self.len)
        {
            return Err(DbError::new(IOERR_SHORT_READ, "short memory journal read"));
        }
        while !output.is_empty() {
            let chunk = &self.chunks[(offset / self.chunk_size as u64) as usize];
            let start = (offset % self.chunk_size as u64) as usize;
            let count = output.len().min(self.chunk_size - start);
            let (part, rest) = output.split_at_mut(count);
            part.copy_from_slice(&chunk.as_ref()[start..start + count]);
            offset += count as u64;
            output = rest;
        }
        Ok(())
    }

    fn create_file(&self, spill: &Spill) -> DbResult<OsFile> {
        let mut file = spill.open()?;
        let mut offset = 0;
        for chunk in &self.chunks {
            let count = (self.len - offset).min(self.chunk_size as u64);
            file.write(offset, &chunk.as_ref()[..count as usize])?;
            offset += count;
        }
        Ok(file)
    }

    fn write(&mut self, offset: u64, mut input: &[u8]) -> DbResult<()> {
        if offset > self.len {
            return Err(DbError::new(IOERR_WRITE, "write past memory journal end"));
        }
        if offset == 0 && !self.chunks.is_empty() {
            // Header rewrites do not change the length or discard later chunks.
            if input.len() > self.chunk_size {
                return Err(DbError::new(
                    IOERR_WRITE,
                    "memory journal header exceeds first chunk",
                ));
            }
            self.chunks[0].as_mut()[..input.len()].copy_from_slice(input);
            return Ok(());
        }
        self.truncate(offset);
        while !input.is_empty() {
            let start = (self.len % self.chunk_size as u64) as usize;
            if start == 0 {
                self.chunks.try_reserve(1).map_err(|_| chunk_oom())?;
                let bytes = (self.chunk_size + CHUNK_LINK_SIZE) as u64;
                let chunk = sqlite3_malloc64(bytes)
                    .map_err(|mut error| {
                        if error.code == ResultCode::NOMEM {
                            error.code = ResultCode::IOERR_NOMEM;
                        }
                        error
                    })?
                    .ok_or_else(chunk_oom)?;
                self.chunks.push(chunk);
            }
            let chunk = self.chunks.last_mut().expect("written chunk exists");
            let count = input.len().min(self.chunk_size - start);
            chunk.as_mut()[start..start + count].copy_from_slice(&input[..count]);
            input = &input[count..];
            self.len += count as u64;
        }
        Ok(())
    }

    fn truncate(&mut self, size: u64) {
        if size < self.len {
            if size == 0 {
                self.chunks = Vec::new();
            } else {
                self.chunks
                    .truncate(size.div_ceil(self.chunk_size as u64) as usize);
            }
            self.len = size;
        }
    }
}

fn chunk_oom() -> DbError {
    DbError::new(
        ResultCode::IOERR_NOMEM,
        "cannot allocate memory journal chunk",
    )
}

enum Backing {
    Memory(MemJournal),
    Disk(OsFile),
}

/// An open journal. Its file identity may change on a write that crosses the spill threshold.
pub struct JournalFile(Backing);

impl JournalFile {
    pub(crate) fn pager_io(&mut self) -> crate::pager::PagerIo<'_> {
        match self.0 {
            Backing::Disk(ref mut file) => crate::pager::PagerIo::Disk(file),
            Backing::Memory(_) => crate::pager::PagerIo::MemoryJournal(self),
        }
    }

    pub fn is_in_memory(&self) -> bool {
        matches!(self.0, Backing::Memory(_))
    }

    pub fn close(self) {
        drop(self);
    }

    pub fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
        match &mut self.0 {
            Backing::Memory(journal) => journal.read(offset, output),
            Backing::Disk(file) => file.read(offset, output),
        }
    }

    pub fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
        if let Backing::Memory(journal) = &mut self.0 {
            let end = offset
                .checked_add(input.len() as u64)
                .ok_or_else(|| DbError::new(IOERR_WRITE, "memory journal write offset overflow"))?;
            let Some(spill) = journal
                .spill
                .as_ref()
                .filter(|_| end > journal.chunk_size as u64)
            else {
                return journal.write(offset, input);
            };
            // Keep the rollback data until opening and copying both succeed.
            self.0 = Backing::Disk(journal.create_file(spill)?);
        }
        let Backing::Disk(file) = &mut self.0 else {
            unreachable!("journal already switched to disk");
        };
        file.write(offset, input)
    }

    pub fn truncate(&mut self, size: u64) -> DbResult<()> {
        match &mut self.0 {
            Backing::Memory(journal) => {
                journal.truncate(size);
                Ok(())
            }
            Backing::Disk(file) => file.truncate(size),
        }
    }

    pub fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
        match &mut self.0 {
            Backing::Memory(_) => Ok(()),
            Backing::Disk(file) => file.sync(flags),
        }
    }

    pub fn file_size(&mut self) -> DbResult<u64> {
        match &mut self.0 {
            Backing::Memory(journal) => Ok(journal.len),
            Backing::Disk(file) => file.file_size(),
        }
    }
}

/// Open on disk for zero, in memory for negative, or spill once a write exceeds a positive limit.
pub fn journal_open(
    vfs: Arc<dyn Vfs>,
    name: Option<FileName>,
    flags: OpenFlags,
    spill: i32,
) -> DbResult<JournalFile> {
    open_journal(Spill { vfs, name: JournalName::Standalone(name), flags }, spill)
}

pub(crate) fn pager_journal_open(
    vfs: Arc<dyn Vfs>,
    names: Arc<PagerFilenames>,
    flags: OpenFlags,
    spill: i32,
) -> DbResult<JournalFile> {
    open_journal(Spill { vfs, name: JournalName::Pager(names), flags }, spill)
}

fn open_journal(options: Spill, spill: i32) -> DbResult<JournalFile> {
    if spill < 0 {
        return Ok(mem_journal_open());
    }
    if spill == 0 {
        return options.open().map(|file| JournalFile(Backing::Disk(file)));
    }
    if matches!(options.name, JournalName::Standalone(None)) && !options.flags.contains(OpenFlags::EXCLUSIVE) {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "unnamed journal must open exclusively",
        ));
    }
    Ok(JournalFile(Backing::Memory(MemJournal::new(
        spill as usize,
        Some(options),
    ))))
}

pub fn mem_journal_open() -> JournalFile {
    JournalFile(Backing::Memory(MemJournal::new(
        MEMJOURNAL_DFLT_FILECHUNKSIZE - CHUNK_LINK_SIZE,
        None,
    )))
}

/// Size of a journal slot; VFS backends own their file allocations separately.
pub const fn journal_size() -> usize {
    size_of::<JournalFile>()
}

#[cfg(test)]
mod tests {
    use super::*;
    use vfs::os::os_unix::UnixVfs;
    use vfs::os_common::{FaultState, Faults};

    fn open_temporary(spill: i32, faults: &Arc<Faults>) -> JournalFile {
        let vfs = Arc::new(UnixVfs::default().with_faults(faults.clone()));
        let flags = OpenFlags::SUBJOURNAL
            | OpenFlags::CREATE
            | OpenFlags::EXCLUSIVE
            | OpenFlags::READ_WRITE
            | OpenFlags::DELETE_ON_CLOSE;
        journal_open(vfs, None, flags, spill).unwrap()
    }

    #[test]
    fn memory_reads_cross_chunks_and_truncate_discards_the_suffix() {
        let mut journal = mem_journal_open();
        let chunk = (MEMJOURNAL_DFLT_FILECHUNKSIZE - CHUNK_LINK_SIZE) as u64;
        let initial = vec![b'a'; chunk as usize - 2];
        journal.write(0, &initial).unwrap();
        journal.write(chunk - 2, b"bcdef").unwrap();
        journal.read(chunk - 2, &mut [0; 2]).unwrap();
        let mut output = [0; 4];
        journal.read(chunk, &mut output[..3]).unwrap();
        assert_eq!(&output[..3], b"def");
        journal.read(chunk - 1, &mut output).unwrap();
        assert_eq!(&output, b"cdef");

        journal.truncate(chunk + 20).unwrap();
        assert_eq!(journal.file_size().unwrap(), chunk + 3);
        journal.truncate(chunk).unwrap();
        journal.write(chunk, b"XY").unwrap();
        journal.write(chunk - 1, b"Z").unwrap();
        assert_eq!(journal.file_size().unwrap(), chunk);
        let mut output = [99; 2];
        assert_eq!(
            journal.read(chunk - 1, &mut output).unwrap_err().code,
            IOERR_SHORT_READ
        );
        assert_eq!(output, [99; 2]);
        journal.truncate(0).unwrap();
        journal.write(0, b"new").unwrap();
        journal.read(0, &mut output).unwrap();
        assert_eq!(&output, b"ne");
        journal.sync(SyncFlags::FULL).unwrap();
    }

    #[test]
    fn spill_is_strict_and_copies_only_the_logical_prefix() {
        let faults = Arc::new(Faults::default());
        let mut journal = open_temporary(8, &faults);
        journal.write(0, b"abcdefgh").unwrap();
        journal.write(0, b"AB").unwrap();
        assert!(journal.is_in_memory());
        assert_eq!(journal.file_size().unwrap(), 8);
        assert_eq!(faults.snapshot().open_files, 0);
        journal.truncate(4).unwrap();
        journal.write(4, b"EFGHI").unwrap();
        assert!(!journal.is_in_memory());
        let mut contents = [0; 9];
        journal.read(0, &mut contents).unwrap();
        assert_eq!(&contents, b"ABcdEFGHI");
        journal.sync(SyncFlags::NORMAL).unwrap();
        journal.close();
        assert_eq!(faults.snapshot().open_files, 0);

        let disk = open_temporary(0, &faults);
        assert!(!disk.is_in_memory());
        assert_eq!(faults.snapshot().open_files, 1);
    }

    #[test]
    fn failed_open_or_copy_retains_memory_but_failed_append_stays_on_disk() {
        for malloc_pending in [1, 2, 3] {
            let faults = Arc::new(Faults::new(FaultState {
                malloc_pending,
                ..FaultState::default()
            }));
            let mut journal = open_temporary(8, &faults);
            journal.write(0, b"before").unwrap();
            assert_eq!(
                journal.write(6, b"now").unwrap_err().code,
                ResultCode::IOERR_NOMEM
            );
            assert_eq!(journal.is_in_memory(), malloc_pending != 3);
            assert_eq!(
                faults.snapshot().open_files,
                usize::from(malloc_pending == 3)
            );
            assert_eq!(journal.file_size().unwrap(), 6);
            let mut data = [0; 6];
            journal.read(0, &mut data).unwrap();
            assert_eq!(&data, b"before");
            journal.write(6, b"now").unwrap();
            assert!(!journal.is_in_memory());
            assert_eq!(journal.file_size().unwrap(), 9);
        }
    }
}
