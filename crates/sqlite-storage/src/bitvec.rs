//! One-based page bitmaps for rollback and savepoints.

#![forbid(unsafe_code)]

use core::random::{sqlite3_randomness, EntropySource};
use core::sqliteint::{Bitvec as Bitmap, BitvecFactory, DbError, DbResult, ResultCode};
use std::num::NonZeroUsize;
use vfs::os::{vfs_find, VfsEntropy};

const BITVEC_SZ: usize = 512;
const BITVEC_USIZE: usize =
    (BITVEC_SZ - 3 * size_of::<u32>()) / size_of::<usize>() * size_of::<usize>();
const BITVEC_NELEM: usize = BITVEC_USIZE;
const BITVEC_SZELEM: usize = u8::BITS as usize;
const BITVEC_NBIT: u32 = (BITVEC_NELEM * BITVEC_SZELEM) as u32;
const BITVEC_NINT: usize = BITVEC_USIZE / size_of::<u32>();
const BITVEC_MXHASH: usize = BITVEC_NINT / 2;
const BITVEC_NPTR: usize = BITVEC_USIZE / size_of::<usize>();

fn bit_mask(index: usize) -> u8 {
    1 << (index % BITVEC_SZELEM)
}

fn test_bit(bytes: &[u8], index: usize) -> bool {
    bytes[index / BITVEC_SZELEM] & bit_mask(index) != 0
}

fn set_bit(bytes: &mut [u8], index: usize) {
    bytes[index / BITVEC_SZELEM] |= bit_mask(index);
}

fn clear_bit(bytes: &mut [u8], index: usize) {
    bytes[index / BITVEC_SZELEM] &= !bit_mask(index);
}

fn hash(index: u32) -> usize {
    index as usize % BITVEC_NINT
}

fn find_slot(slots: &[u32; BITVEC_NINT], index: u32) -> usize {
    let mut slot = hash(index);
    while slots[slot] != 0 && slots[slot] != index + 1 {
        slot = (slot + 1) % BITVEC_NINT;
    }
    slot
}

enum Node {
    Dense([u8; BITVEC_NELEM]),
    Sparse {
        slots: [u32; BITVEC_NINT],
        count: usize,
    },
    Branch {
        divisor: u32,
        children: [Option<NonZeroUsize>; BITVEC_NPTR],
    },
}

impl Node {
    fn empty(size: u32) -> Self {
        if size <= BITVEC_NBIT {
            Self::Dense([0; BITVEC_NELEM])
        } else {
            Self::Sparse {
                slots: [0; BITVEC_NINT],
                count: 0,
            }
        }
    }
}

fn allocation_error() -> DbError {
    DbError::new(ResultCode::NOMEM, "cannot allocate bitmap storage")
}

/// A fixed-size bitmap whose backing nodes are allocated only as needed.
pub struct Bitvec {
    size: u32,
    nodes: Vec<Node>,
}

impl Bitvec {
    pub fn new(size: u32) -> DbResult<Self> {
        let mut nodes = Vec::new();
        nodes.try_reserve_exact(1).map_err(|_| allocation_error())?;
        nodes.push(Node::empty(size));
        Ok(Self { size, nodes })
    }

    fn leaf(&self, bit: u32) -> Option<(usize, u32)> {
        let mut index = bit.checked_sub(1).filter(|&index| index < self.size)?;
        let mut node = 0;
        while let Node::Branch { divisor, children } = &self.nodes[node] {
            node = children[(index / divisor) as usize]?.get();
            index %= divisor;
        }
        Some((node, index))
    }

    fn set_in(&mut self, mut node: usize, mut size: u32, mut index: u32) -> DbResult<()> {
        loop {
            match &mut self.nodes[node] {
                Node::Dense(bytes) => {
                    set_bit(bytes, index as usize);
                    return Ok(());
                }
                Node::Sparse { slots, count } => {
                    let slot = find_slot(slots, index);
                    if slots[slot] != 0 {
                        return Ok(());
                    }
                    if *count < BITVEC_MXHASH || (slot == hash(index) && *count < BITVEC_NINT - 1) {
                        slots[slot] = index + 1;
                        *count += 1;
                        return Ok(());
                    }

                    let previous = *slots;
                    self.nodes[node] = Node::Branch {
                        divisor: size.div_ceil(BITVEC_NPTR as u32).max(BITVEC_NBIT),
                        children: [None; BITVEC_NPTR],
                    };
                    let mut result = self.set_in(node, size, index);
                    // Like SQLite, try all reinserts even if one child allocation fails.
                    for bit in previous.into_iter().filter(|&bit| bit != 0) {
                        result = result.and(self.set_in(node, size, bit - 1));
                    }
                    return result;
                }
                Node::Branch { divisor, children } => {
                    size = *divisor;
                    let bin = (index / size) as usize;
                    index %= size;
                    node = if let Some(child) = children[bin] {
                        child.get()
                    } else {
                        self.nodes.try_reserve(1).map_err(|_| allocation_error())?;
                        let child = self.nodes.len();
                        self.nodes.push(Node::empty(size));
                        let Node::Branch { children, .. } = &mut self.nodes[node] else {
                            unreachable!("parent node remains a branch");
                        };
                        children[bin] = NonZeroUsize::new(child);
                        child
                    };
                }
            }
        }
    }
}

impl Bitmap for Bitvec {
    fn size(&self) -> u32 {
        self.size
    }

    fn test(&self, bit: u32) -> bool {
        let Some((node, index)) = self.leaf(bit) else {
            return false;
        };
        match &self.nodes[node] {
            Node::Dense(bytes) => test_bit(bytes, index as usize),
            Node::Sparse { slots, .. } => slots[find_slot(slots, index)] != 0,
            Node::Branch { .. } => unreachable!("lookup ends at a leaf"),
        }
    }

    fn set(&mut self, bit: u32) -> DbResult<()> {
        let index = bit
            .checked_sub(1)
            .filter(|&index| index < self.size)
            .ok_or_else(|| DbError::new(ResultCode::RANGE, "bitmap index out of bounds"))?;
        self.set_in(0, self.size, index)
    }

    fn clear(&mut self, bit: u32) {
        let Some((node, index)) = self.leaf(bit) else {
            return;
        };
        match &mut self.nodes[node] {
            Node::Dense(bytes) => clear_bit(bytes, index as usize),
            Node::Sparse { slots, count } => {
                let previous = *slots;
                slots.fill(0);
                *count = 0;
                for key in previous
                    .into_iter()
                    .filter(|&key| key != 0 && key != index + 1)
                {
                    slots[find_slot(slots, key - 1)] = key;
                    *count += 1;
                }
            }
            Node::Branch { .. } => unreachable!("lookup ends at a leaf"),
        }
    }
}

pub struct StorageBitvecFactory;

impl BitvecFactory for StorageBitvecFactory {
    type Bitmap = Bitvec;

    fn create(&self, size: u32) -> DbResult<Bitvec> {
        Bitvec::new(size)
    }

    fn builtin_test(&self, size: i32, program: &[i32]) -> DbResult<i32> {
        bitvec_builtin_test(size, program)
    }
}

/// Return zero on agreement, a discrepancy (preferring the first mismatching
/// bit), or -1 on allocation failure.
pub fn bitvec_builtin_test(size: i32, program: &[i32]) -> DbResult<i32> {
    execute_builtin_test(size, BuiltinProgram::ReadOnly(program))
}

/// Like [`bitvec_builtin_test`], but decrement the count and advance the start
/// (for sequenced operations) in place before each bitmap operation.
pub fn bitvec_builtin_test_mut(size: i32, program: &mut [i32]) -> DbResult<i32> {
    execute_builtin_test(size, BuiltinProgram::Writable(program))
}

enum BuiltinProgram<'a> {
    ReadOnly(&'a [i32]),
    Writable(&'a mut [i32]),
}

impl BuiltinProgram<'_> {
    fn as_slice(&self) -> &[i32] {
        match self {
            Self::ReadOnly(program) => program,
            Self::Writable(program) => program,
        }
    }
}

fn execute_builtin_test(size: i32, program: BuiltinProgram<'_>) -> DbResult<i32> {
    match run_builtin_test(size, program, Bitvec::new) {
        Err(error) if error.code == ResultCode::NOMEM => Ok(-1),
        result => result,
    }
}

fn run_builtin_test<B: Bitmap>(
    size: i32,
    mut program: BuiltinProgram<'_>,
    create: impl FnOnce(u32) -> DbResult<B>,
) -> DbResult<i32> {
    let span = size.unsigned_abs();
    let mut bitmap = create(if size < 0 { span.wrapping_mul(2) } else { span })?;
    let mut reference = if size > 0 {
        // Use the source's one-based reference layout, independent of dense addressing.
        let len = (span as usize).div_ceil(8) + 1;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(len)
            .map_err(|_| allocation_error())?;
        bytes.resize(len, 0);
        Some(bytes)
    } else {
        None
    };

    let malformed = || DbError::new(ResultCode::MISUSE, "invalid bitmap test program");
    let mut pc = 0;
    loop {
        let (&op, operands) = program.as_slice()[pc..]
            .split_first()
            .ok_or_else(malformed)?;
        match op {
            0 => break,
            // Diagnostic opcodes only print in the upstream SQLITE_DEBUG profile.
            6.. => {
                pc += 1;
                continue;
            }
            _ => {}
        }
        let (&count, operands) = operands.split_first().ok_or_else(malformed)?;
        let sequence = matches!(op, 1 | 2 | 5);
        let (mut start, stride, instruction_len) = if sequence {
            let &[start, stride] = operands.first_chunk().ok_or_else(malformed)?;
            (start, stride, 4)
        } else {
            (0, 0, 2)
        };
        if bitmap.size() == 0 {
            return Err(malformed());
        }
        let vfs = if sequence { None } else { vfs_find(None)? };
        let entropy = vfs.as_deref().map(VfsEntropy);
        let entropy = entropy.as_ref().map(|source| source as &dyn EntropySource);

        for iteration in 1..=count.max(1) {
            let raw_index = if sequence {
                let raw_index = start.wrapping_sub(1);
                start = start.wrapping_add(stride);
                raw_index
            } else {
                let mut bytes = [0; size_of::<i32>()];
                sqlite3_randomness(entropy, Some(&mut bytes))?;
                i32::from_ne_bytes(bytes)
            };
            if let BuiltinProgram::Writable(program) = &mut program {
                if sequence {
                    program[pc + 2] = start;
                }
                program[pc + 1] = count.wrapping_sub(iteration);
            }
            let bit = (raw_index as u32 & i32::MAX as u32) % span + 1;
            let set = op & 1 != 0;
            if let Some(bytes) = &mut reference {
                let byte = &mut bytes[(bit >> 3) as usize];
                let mask = 1 << (bit & 7);
                if set {
                    *byte |= mask;
                } else {
                    *byte &= !mask;
                }
            }
            if set {
                if op != 5 {
                    bitmap.set(bit)?;
                }
            } else {
                bitmap.clear(bit);
            }
        }
        pc += instruction_len;
    }

    if let Some(bytes) = reference {
        let shape_discrepancy = bitmap
            .size()
            .wrapping_sub(span)
            .wrapping_add(u32::from(bitmap.test(0)))
            .wrapping_add(u32::from(bitmap.test(span + 1)));
        for bit in 1..=span {
            let expected = (bytes[(bit >> 3) as usize] >> (bit & 7)) & 1 != 0;
            if expected != bitmap.test(bit) {
                return Ok(bit as i32);
            }
        }
        return Ok(shape_discrepancy as i32);
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitmap_is_one_based_and_enforces_its_size() {
        let mut empty = Bitvec::new(0).unwrap();
        assert!(!empty.test(1));
        assert_eq!(empty.set(1).unwrap_err().code, ResultCode::RANGE);

        let mut bits = StorageBitvecFactory.create(BITVEC_NBIT).unwrap();
        for bit in [1, 8, 9, bits.size()] {
            bits.set(bit).unwrap();
            assert!(bits.test(bit));
        }
        bits.clear(8);
        assert!(!bits.test(8));
        assert!(bits.test(9));
        for bit in [0, bits.size() + 1] {
            assert!(!bits.test(bit));
            assert_eq!(bits.set(bit).unwrap_err().code, ResultCode::RANGE);
        }
    }

    #[test]
    fn clearing_from_a_wrapped_probe_chain_preserves_remaining_keys() {
        let mut bits = Bitvec::new(u32::MAX).unwrap();
        let stride = BITVEC_NINT as u32;
        for bit in [stride, 2 * stride, 3 * stride, u32::MAX] {
            bits.set(bit).unwrap();
        }
        bits.clear(stride);
        assert!(!bits.test(stride));
        assert!(bits.test(2 * stride));
        assert!(bits.test(3 * stride));
        assert!(bits.test(u32::MAX));
    }

    #[test]
    fn collision_and_capacity_splits_rehash_and_keep_lazy_children() {
        let stride = BITVEC_NINT as u32;
        let mut bits = Bitvec::new(u32::MAX).unwrap();
        for bit in 1..stride {
            bits.set(bit).unwrap();
        }
        assert!(matches!(bits.nodes[0], Node::Sparse { .. }));
        bits.set(stride).unwrap();
        let Node::Branch { children, .. } = &bits.nodes[0] else {
            panic!("a full table must split");
        };
        assert_eq!(children.iter().flatten().count(), 1);
        for bin in 1..=BITVEC_MXHASH as u32 {
            bits.set(bin * stride + 1).unwrap();
        }
        bits.set(u32::MAX).unwrap();
        bits.set(u32::MAX).unwrap();
        bits.clear(1);
        assert!(!bits.test(1));
        assert!(!bits.test(u32::MAX - 1));
        assert!(bits.test(u32::MAX));
        for bit in (2..=stride).chain((1..=BITVEC_MXHASH as u32).map(|bin| bin * stride + 1)) {
            assert!(bits.test(bit), "lost bit {bit}");
        }
    }

    #[test]
    fn builtin_program_reports_the_first_mismatch_and_handles_large_sparse_mode() {
        let factory = StorageBitvecFactory;
        let program = [1, 4, 2, 2, 2, 1, 4, 0, 3, 12, 4, 12, 6, 0];
        assert_eq!(factory.builtin_test(100, &program).unwrap(), 0);
        assert_eq!(factory.builtin_test(20, &[5, 0, 22, 0, 0]).unwrap(), 2);
        assert_eq!(
            factory
                .builtin_test(-i32::MAX, &[1, 3, i32::MAX, -123, 5, 1, 1, 0, 0])
                .unwrap(),
            0
        );
        assert_eq!(
            factory.builtin_test(20, &[1, 2, 1]).unwrap_err().code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn builtin_test_mut_reuses_updated_operands_on_the_next_run() {
        let mut program = [5, 1, 3, 1, 0];
        assert_eq!(bitvec_builtin_test_mut(8, &mut program).unwrap(), 3);
        assert_eq!(program, [5, 0, 4, 1, 0]);
        assert_eq!(bitvec_builtin_test_mut(8, &mut program).unwrap(), 4);
        assert_eq!(program, [5, -1, 5, 1, 0]);
    }

    #[test]
    fn builtin_test_mut_keeps_updates_through_a_failing_operation() {
        let mut program = [1, 4, 3, 1, 5, 1, 7, 1, 0];
        let result = run_builtin_test(8, BuiltinProgram::Writable(&mut program), |_| {
            Bitvec::new(4)
        });
        assert_eq!(result.unwrap_err().code, ResultCode::RANGE);
        assert_eq!(program, [1, 1, 6, 1, 5, 1, 7, 1, 0]);
    }

    struct FaultyDenseBitmap {
        bitmap: Bitvec,
        reported_size: u32,
        alias_to_one: Option<u32>,
    }

    impl FaultyDenseBitmap {
        fn map_bit(&self, bit: u32) -> u32 {
            if self.alias_to_one == Some(bit) {
                1
            } else {
                bit
            }
        }
    }

    impl Bitmap for FaultyDenseBitmap {
        fn size(&self) -> u32 {
            self.reported_size
        }

        fn test(&self, bit: u32) -> bool {
            self.bitmap.test(self.map_bit(bit))
        }

        fn set(&mut self, bit: u32) -> DbResult<()> {
            self.bitmap.set(self.map_bit(bit))
        }

        fn clear(&mut self, bit: u32) {
            self.bitmap.clear(self.map_bit(bit));
        }
    }

    #[test]
    fn builtin_test_detects_dense_bit_aliasing() {
        let program = [1, 1, 1, 0, 0];
        assert_eq!(bitvec_builtin_test(8, &program).unwrap(), 0);
        let result = run_builtin_test(8, BuiltinProgram::ReadOnly(&program), |size| {
            Ok(FaultyDenseBitmap {
                bitmap: Bitvec::new(size)?,
                reported_size: size,
                alias_to_one: Some(8),
            })
        });
        assert_eq!(result.unwrap(), 8);
    }

    #[test]
    fn builtin_test_checks_size_and_both_out_of_range_bits() {
        let program = [1, 1, 1, 0, 0];
        for (reported_size, alias_to_one) in [(9, None), (8, Some(0)), (8, Some(9))] {
            let result = run_builtin_test(8, BuiltinProgram::ReadOnly(&program), |size| {
                Ok(FaultyDenseBitmap {
                    bitmap: Bitvec::new(size)?,
                    reported_size,
                    alias_to_one,
                })
            });
            assert_eq!(
                result.unwrap(),
                1,
                "size {reported_size}, alias {alias_to_one:?}"
            );
        }
    }
}
