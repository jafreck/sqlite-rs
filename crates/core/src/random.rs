//! SQLite's process PRNG. The VFS supplies the initial entropy.

use crate::malloc::malloc_init;
use crate::mutex::{mutex_alloc, MutexHandle, SQLITE_MUTEX_STATIC_PRNG};
use crate::sqliteint::{DbResult, PrngStateControl};
use std::sync::Mutex;

pub trait EntropySource {
    /// Leave unwritten bytes unchanged. The PRNG uses bytes already written
    /// even if the operation reports an error, matching SQLite's VFS contract.
    fn fill_entropy(&self, bytes: &mut [u8]) -> DbResult<()>;
}

#[derive(Clone, Copy)]
struct PrngState {
    words: [u32; 16],
    output: [u8; 64],
    remaining: usize,
}

pub struct Prng {
    state: PrngState,
    saved: PrngState,
}

fn quarter_round(x: &mut [u32; 16], [a, b, c, d]: [usize; 4]) {
    x[a] = x[a].wrapping_add(x[b]);
    x[d] = (x[d] ^ x[a]).rotate_left(16);
    x[c] = x[c].wrapping_add(x[d]);
    x[b] = (x[b] ^ x[c]).rotate_left(12);
    x[a] = x[a].wrapping_add(x[b]);
    x[d] = (x[d] ^ x[a]).rotate_left(8);
    x[c] = x[c].wrapping_add(x[d]);
    x[b] = (x[b] ^ x[c]).rotate_left(7);
}

fn chacha_block(input: &[u32; 16]) -> [u32; 16] {
    let mut x = *input;
    for _ in 0..10 {
        for indices in [
            [0, 4, 8, 12],
            [1, 5, 9, 13],
            [2, 6, 10, 14],
            [3, 7, 11, 15],
            [0, 5, 10, 15],
            [1, 6, 11, 12],
            [2, 7, 8, 13],
            [3, 4, 9, 14],
        ] {
            quarter_round(&mut x, indices);
        }
    }
    for (word, input) in x.iter_mut().zip(input) {
        *word = word.wrapping_add(*input);
    }
    x
}

impl Default for Prng {
    fn default() -> Self {
        Self::new()
    }
}

impl Prng {
    pub const fn new() -> Self {
        let empty = PrngState {
            words: [0; 16],
            output: [0; 64],
            remaining: 0,
        };
        Self {
            saved: empty,
            state: empty,
        }
    }

    /// An absent or empty output invalidates the seed without discarding the saved state.
    /// An absent provider represents SQLite's no-default-VFS branch.
    pub fn randomness(
        &mut self,
        provider: Option<&dyn EntropySource>,
        output: Option<&mut [u8]>,
    ) -> DbResult<()> {
        let Some(mut output) = output.filter(|out| !out.is_empty()) else {
            self.state.words[0] = 0;
            return Ok(());
        };
        let state = &mut self.state;
        if state.words[0] == 0 {
            let mut seed = [0; 44];
            if let Some(provider) = provider {
                for (bytes, word) in seed
                    .as_chunks_mut::<4>()
                    .0
                    .iter_mut()
                    .zip(&state.words[4..15])
                {
                    *bytes = word.to_ne_bytes();
                }
                let _ = provider.fill_entropy(&mut seed);
            }
            state.words[..4].copy_from_slice(&[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]);
            for (word, bytes) in state.words[4..15].iter_mut().zip(seed.as_chunks::<4>().0) {
                *word = u32::from_ne_bytes(*bytes);
            }
            state.words[15] = state.words[12];
            state.words[12] = 0;
            state.remaining = 0;
        }
        while !output.is_empty() {
            if state.remaining == 0 {
                state.words[12] = state.words[12].wrapping_add(1);
                for (bytes, word) in state
                    .output
                    .as_chunks_mut::<4>()
                    .0
                    .iter_mut()
                    .zip(chacha_block(&state.words))
                {
                    *bytes = word.to_ne_bytes();
                }
                state.remaining = state.output.len();
            }
            // SQLite takes each request from the tail of the remaining block.
            let count = output.len().min(state.remaining);
            let start = state.remaining - count;
            output[..count].copy_from_slice(&state.output[start..state.remaining]);
            state.remaining = start;
            output = &mut output[count..];
        }
        Ok(())
    }
}

impl PrngStateControl for Prng {
    fn prng_save_state(&mut self) {
        self.saved = self.state;
    }

    fn prng_restore_state(&mut self) {
        self.state = self.saved;
    }
}

static PRNG: Mutex<Prng> = Mutex::new(Prng::new());

pub fn sqlite3_randomness(
    provider: Option<&dyn EntropySource>,
    output: Option<&mut [u8]>,
) -> DbResult<()> {
    malloc_init()?;
    let mutex = mutex_alloc(SQLITE_MUTEX_STATIC_PRNG)?;
    let _guard = mutex.as_ref().map(MutexHandle::lock);
    PRNG.lock().expect("PRNG lock").randomness(provider, output)
}

pub fn prng_save_state() {
    PRNG.lock().expect("PRNG lock").prng_save_state();
}

pub fn prng_restore_state() {
    PRNG.lock().expect("PRNG lock").prng_restore_state();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sqliteint::{DbError, ResultCode};
    use std::cell::Cell;

    #[test]
    fn chacha_matches_rfc_8439_block() {
        let state = [
            0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908,
            0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 1, 0x09000000, 0x4a000000,
            0,
        ];
        assert_eq!(
            chacha_block(&state),
            [
                0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3, 0xc7f4d1c7, 0x0368c033, 0x9aaa2204,
                0x4e6cd4c3, 0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9, 0xd19c12b5, 0xb94e16de,
                0xe883d0cb, 0x4e3c50a2,
            ]
        );
    }

    #[test]
    fn split_reads_and_restore_preserve_the_remaining_block() {
        let mut block = [0; 64];
        Prng::new().randomness(None, Some(&mut block)).unwrap();
        let mut prng = Prng::new();
        let mut tail = [0; 5];
        prng.randomness(None, Some(&mut tail)).unwrap();
        assert_eq!(tail, block[59..]);
        prng.prng_save_state();
        let mut rest = [0; 60];
        prng.randomness(None, Some(&mut rest)).unwrap();
        assert_eq!(rest[..59], block[..59]);
        prng.randomness(None, Some(&mut [])).unwrap();
        prng.prng_restore_state();
        let mut replay = [0; 60];
        prng.randomness(None, Some(&mut replay)).unwrap();
        assert_eq!(rest, replay);
    }

    #[test]
    fn entropy_failure_seeds_from_partial_write_without_retry_until_reset() {
        struct Seed(Cell<u8>);
        impl EntropySource for Seed {
            fn fill_entropy(&self, bytes: &mut [u8]) -> DbResult<()> {
                let calls = self.0.get() + 1;
                self.0.set(calls);
                bytes[..3].fill(calls);
                Err(DbError::new(ResultCode::IOERR, "entropy unavailable"))
            }
        }
        struct ShortWrite;
        impl EntropySource for ShortWrite {
            fn fill_entropy(&self, bytes: &mut [u8]) -> DbResult<()> {
                bytes[..3].fill(1);
                Ok(())
            }
        }
        let seed = Seed(Cell::new(0));
        let mut prng = Prng::new();
        let mut reference = Prng::new();
        let (mut out, mut expected) = ([0; 80], [0; 80]);
        prng.randomness(Some(&seed), Some(&mut out)).unwrap();
        reference
            .randomness(Some(&ShortWrite), Some(&mut expected))
            .unwrap();
        assert_eq!(out, expected);
        prng.randomness(Some(&seed), Some(&mut out)).unwrap();
        reference.randomness(None, Some(&mut expected)).unwrap();
        assert_eq!(out, expected);
        assert_eq!(seed.0.get(), 1);
        prng.randomness(Some(&seed), None).unwrap();
        prng.randomness(Some(&seed), Some(&mut out)).unwrap();
        assert_eq!(seed.0.get(), 2);
        assert_ne!(out, expected);
    }

    #[test]
    fn short_reseed_preserves_the_unwritten_seed_and_prior_counter() {
        struct Seed<'a>(&'a [u8]);
        impl EntropySource for Seed<'_> {
            fn fill_entropy(&self, bytes: &mut [u8]) -> DbResult<()> {
                bytes[..self.0.len()].copy_from_slice(self.0);
                Ok(())
            }
        }

        let mut prng = Prng::new();
        let mut actual = [0; 64];
        prng.randomness(Some(&Seed(&[0x5a; 44])), Some(&mut actual))
            .unwrap();
        prng.randomness(None, None).unwrap();
        prng.randomness(Some(&Seed(b"abc")), Some(&mut actual))
            .unwrap();

        let mut effective_seed = [0x5a; 44];
        effective_seed[..3].copy_from_slice(b"abc");
        effective_seed[32..36].copy_from_slice(&1u32.to_ne_bytes());
        let mut expected = [0; 64];
        Prng::new()
            .randomness(Some(&Seed(&effective_seed)), Some(&mut expected))
            .unwrap();
        assert_eq!(actual, expected);

        prng.randomness(None, None).unwrap();
        prng.randomness(None, Some(&mut actual)).unwrap();
        Prng::new().randomness(None, Some(&mut expected)).unwrap();
        assert_eq!(actual, expected);
    }
}
