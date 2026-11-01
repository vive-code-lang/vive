-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.IR

/-- A partitioned call lends part of the caller's frame to its callee or to
    each child of a fork. A local call transfers explicit operands and can
    unwind the caller's remaining live slots. -/
inductive Frame where
  | partitioned
  | localSlots
  deriving BEq, DecidableEq

/-- Resolved control flow. The frame convention restricts which transfers
    can be constructed. Both continuations of an operation keep their PC,
    even when they lead to the same block. -/
inductive Instruction (Op Cut : Type) : Frame → Type where
  | step {frame} (op : Op) (yes no : Nat) : Instruction Op Cut frame
  | jump {frame} (target : Nat) : Instruction Op Cut frame
  | branch (yes no : Nat) : Instruction Op Cut .partitioned
  | ret {frame} (success : Bool) : Instruction Op Cut frame
  | call (cut : Cut) (callee yes no : Nat) : Instruction Op Cut .partitioned
  | tail (callee : Nat) : Instruction Op Cut .partitioned
  | fork (cut : Cut) (leftProc rightProc yes no : Nat) : Instruction Op Cut .partitioned
  | fault : Instruction Op Cut .localSlots
  deriving Repr

instance [Inhabited Op] : Inhabited (Instruction Op Cut frame) := ⟨.step default 0 0⟩

/-- Label each local successor, keeping success before failure even when both target the same PC. -/
@[inline, simp] def Instruction.mapEdges (i : Instruction Op Cut .localSlots) (unchanged : α) (step : Bool → Op → α) : List (Nat × α) :=
  match i with
  | .jump dst => [(dst, unchanged)]
  | .step op yes no => [(yes, step true op), (no, step false op)]
  | .ret _ | .fault => []

/-- Relabel successors without changing callee identities or operation operands. -/
def Instruction.retarget (target : Nat → Nat) : Instruction Op Cut frame → Instruction Op Cut frame
  | .step op yes no => .step op (target yes) (target no)
  | .jump dst => .jump (target dst)
  | .branch yes no => .branch (target yes) (target no)
  | .call cut id yes no => .call cut id (target yes) (target no)
  | .fork cut l r yes no => .fork cut l r (target yes) (target no)
  | instr => instr

end Vive.IR
