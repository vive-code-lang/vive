-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.IR

/-- A resolved Core instruction. Calls and protocol operations use the same
    success and refusal edges as the other checked operations. -/
inductive Instruction (Op : Type) where
  | step (op : Op) (yes no : Nat)
  | jump (target : Nat)
  | ret (success : Bool)
  | fault
  deriving Repr

instance [Inhabited Op] : Inhabited (Instruction Op) := ⟨.step default 0 0⟩

/-- Relocate a block without changing its operation or exit. -/
def Instruction.retarget (i : Instruction Op) (target : Nat → Nat) : Instruction Op :=
  match i with
  | .step op yes no => .step op (target yes) (target no)
  | .jump dst => .jump (target dst)
  | .ret ok => .ret ok
  | .fault => .fault

/-- Label each local successor, keeping success before failure even when both target the same PC. -/
@[inline, simp] def Instruction.mapEdges (i : Instruction Op) (unchanged : α) (step : Bool → Op → α) : List (Nat × α) :=
  match i with
  | .jump dst => [(dst, unchanged)]
  | .step op yes no => [(yes, step true op), (no, step false op)]
  | .ret _ | .fault => []

end Vive.Core.IR
