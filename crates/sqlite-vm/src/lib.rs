//! Bytecode construction and VDBE execution

#![forbid(unsafe_code)]
#![deny(dead_code)]

mod opcodes;
mod program;
pub mod vdbe;

pub use core::sqliteint::{CursorId, Pc, Register};
pub use core::vdbemem::{set_array_int64, Mem};
pub use opcodes::{Opcode, OpcodeProperties, MAX_JUMP_OPCODE};
pub use program::{
    Instruction, Label, Operand, OperandSlot, Program, ProgramBuilder, ProgramLayout,
    ProgramMetadata, ScanStatus, SubProgram, SubroutineSignature, P4,
};
pub use vdbe::{Step, VmHost, VmState};
pub mod exec;
pub mod vdbeapi;
pub mod vdbeaux;
pub mod vdbeint;
pub mod vdbesort;
pub mod vdbetrace;
