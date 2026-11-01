-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.IR

/-- The scheduler has structured child tasks. A worker can unwind its stack.
    These are control operations of the respective machines. -/
inductive Control where
  | tasks
  | unwind
  deriving BEq, DecidableEq

/-- Resolved successors, including both outcomes when they target one block. -/
inductive Instruction (Op Cut : Type) : Control → Type where
  | step {control} (op : Op) (yes no : Nat) : Instruction Op Cut control
  | jump {control} (target : Nat) : Instruction Op Cut control
  | branch (yes no : Nat) : Instruction Op Cut .tasks
  | ret {control} (success : Bool) : Instruction Op Cut control
  | call (cut : Cut) (callee yes no : Nat) : Instruction Op Cut .tasks
  | tail (callee : Nat) : Instruction Op Cut .tasks
  | fork (cut : Cut) (leftProc rightProc yes no : Nat) : Instruction Op Cut .tasks
  | fault : Instruction Op Cut .unwind
  deriving Repr

instance {control : Control} [Inhabited Op] : Inhabited (Instruction Op Cut control) := ⟨.step default 0 0⟩

/-- Label each local successor, keeping success before failure even when both target the same PC. -/
@[inline, simp] def Instruction.mapEdges (i : Instruction Op Cut .unwind) (unchanged : α) (step : Bool → Op → α) : List (Nat × α) :=
  match i with
  | .jump dst => [(dst, unchanged)]
  | .step op yes no => [(yes, step true op), (no, step false op)]
  | .ret _ | .fault => []

/-- Relabel successors without changing callee identities or operation operands. -/
def Instruction.retarget {control : Control} (target : Nat → Nat) : Instruction Op Cut control → Instruction Op Cut control
  | .step op yes no => .step op (target yes) (target no)
  | .jump dst => .jump (target dst)
  | .branch yes no => .branch (target yes) (target no)
  | .call cut id yes no => .call cut id (target yes) (target no)
  | .fork cut l r yes no => .fork cut l r (target yes) (target no)
  | instr => instr

end Vive.IR
