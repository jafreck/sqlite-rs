//! Instance-scoped VFS fault injection. The default profile installs no hooks.

#![forbid(unsafe_code)]

use core::sqliteint::{DbError, DbResult, ResultCode};
use std::sync::Mutex;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FaultState {
    pub io_pending: i32,
    pub io_persist: bool,
    pub io_benign: bool,
    pub io_hits: u64,
    pub io_hard_hits: u64,
    pub disk_full_pending: u32,
    pub disk_full: bool,
    pub malloc_pending: u32,
    pub open_files: usize,
}

#[derive(Default)]
pub struct Faults(Mutex<FaultState>);

impl Faults {
    pub fn new(state: FaultState) -> Self {
        Self(Mutex::new(state))
    }

    pub fn snapshot(&self) -> FaultState {
        *self.0.lock().expect("VFS fault state")
    }

    pub fn set_benign(&self, benign: bool) {
        self.0.lock().expect("VFS fault state").io_benign = benign;
    }

    pub fn io(&self, code: ResultCode) -> DbResult<()> {
        let mut state = self.0.lock().expect("VFS fault state");
        let hit = if state.io_persist && state.io_hits != 0 {
            true
        } else {
            let hit = state.io_pending == 1;
            state.io_pending = state.io_pending.saturating_sub(1);
            hit
        };
        if hit {
            Self::record_io(&mut state);
            return Err(DbError::new(code, "simulated VFS I/O error"));
        }
        Ok(())
    }

    pub fn disk_full(&self) -> DbResult<()> {
        let mut state = self.0.lock().expect("VFS fault state");
        if state.disk_full_pending == 1 {
            Self::record_io(&mut state);
            state.disk_full = true;
            state.io_hits = 1;
            return Err(DbError::new(ResultCode::FULL, "simulated disk full"));
        }
        state.disk_full_pending = state.disk_full_pending.saturating_sub(1);
        Ok(())
    }

    pub(crate) fn malloc(&self, code: ResultCode) -> DbResult<()> {
        let mut state = self.0.lock().expect("VFS fault state");
        let hit = state.malloc_pending == 1;
        state.malloc_pending = state.malloc_pending.saturating_sub(1);
        if hit {
            return Err(DbError::new(code, "simulated VFS allocation failure"));
        }
        Ok(())
    }

    pub(crate) fn opened(&self) {
        self.0.lock().expect("VFS fault state").open_files += 1;
    }

    pub(crate) fn closed(&self) {
        self.0.lock().expect("VFS fault state").open_files -= 1;
    }

    fn record_io(state: &mut FaultState) {
        state.io_hits += 1;
        if !state.io_benign {
            state.io_hard_hits += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn persistent_io_does_not_count_down_and_benign_is_not_hard() {
        let faults = Faults::new(FaultState {
            io_pending: 2,
            io_persist: true,
            ..FaultState::default()
        });
        faults.io(ResultCode::IOERR).unwrap();
        faults.set_benign(true);
        assert_eq!(
            faults.io(ResultCode::IOERR).unwrap_err().code,
            ResultCode::IOERR
        );
        faults.set_benign(false);
        faults.io(ResultCode::IOERR).unwrap_err();
        let state = faults.snapshot();
        assert_eq!(
            (state.io_hits, state.io_hard_hits, state.io_pending),
            (2, 1, 0)
        );
    }

    #[test]
    fn disk_full_stays_armed_and_resets_the_io_hit_count_to_one() {
        let faults = Faults::new(FaultState {
            disk_full_pending: 2,
            io_hits: 3,
            ..FaultState::default()
        });
        faults.disk_full().unwrap();
        for _ in 0..2 {
            assert_eq!(faults.disk_full().unwrap_err().code, ResultCode::FULL);
        }
        let state = faults.snapshot();
        assert!(state.disk_full);
        assert_eq!(
            (state.io_hits, state.io_hard_hits, state.disk_full_pending),
            (1, 2, 1)
        );
    }
}
