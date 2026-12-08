-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands

/-! The allocator can select a different home for a value read. Keep
    places, writes, call actuals and literal arguments in their original
    form. Slot and word reads have distinct lookup functions. -/

namespace Vive.Core

theorem Operation.mapOperands_comp (op : Operation S A)
    (slot : IR.Role → S → T) (word : A → B) (next : IR.Role → T → U) (arg : B → C) :
    (op.mapOperands slot word).mapOperands next arg =
      op.mapOperands (fun role i => next role (slot role i)) (arg ∘ word) := by
  cases op <;> try rfl
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr => cases expr <;> rfl
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  all_goals simp [Id.run, Operation.mapOperands, Operation.traverse, List.mapM_id, Function.comp_def]

theorem Operation.mapOperands_identity (op : Operation S A) : op.mapOperands (fun _ => id) id = op := by
  cases op <;> try rfl
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr => cases expr <;> rfl
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  all_goals simp [Id.run,Operation.mapOperands,Operation.traverse,List.mapM_id]

structure ReadMap where
  slot : Nat → Nat
  word : Nat → Nat

namespace ReadMap

def operand (r : ReadMap) (role : IR.Role) (i : Nat) :=
  match role with
  | .read => r.slot i
  | _ => i

def argument (r : ReadMap) : Arg → Arg
  | .lit v => .lit v
  | .reg i => .reg (r.word i)

def operation (r : ReadMap) (op : Op) := op.mapOperands r.operand r.argument

def instruction (r : ReadMap) : Instr → Instr
  | .step op y n => .step (r.operation op) y n
  | ins => ins

end ReadMap
end Vive.Core
