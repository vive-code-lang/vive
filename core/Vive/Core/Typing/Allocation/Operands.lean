-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Shape
import Vive.Core.IR.Traversal

/-! Bounds and register domains under read coalescence. -/
namespace Vive.Core.Typing.Allocation

private abbrev Uses := List (IR.Role × Nat) × List Nat
private def path (r : ReadMap) (p : IR.Role × Nat) := (p.1,r.operand p.1 p.2)
private def rename (r : ReadMap) (xs : Uses) : Uses := (xs.1.map (path r),xs.2.map r.word)

private theorem uses (r : ReadMap) (op : Op) : operands (r.operation op) = rename r (operands op) := by
  unfold operands ReadMap.operation
  rw [Operation.foldOperands_map]
  apply Operation.foldOperands_rel op (fun a b => a = rename r b)
  · rfl
  · rintro role i _ _ rfl
    rfl
  · rintro a _ _ rfl
    cases a <;> rfl

private def integer : Op → Bool
  | .scalar _ (.integer ..) => true
  | _ => false

private theorem same_integer (r : ReadMap) (op : Op) : integer (r.operation op) = integer op := by
  cases op <;> try rfl
  case scalar _ expr => cases expr <;> rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl

end Vive.Core.Typing.Allocation

namespace Vive.Core.Typing
open Allocation

theorem HasOperands.remap {r : ReadMap} (h : HasOperands g op) (typed : r.Typed g.slots) :
    HasOperands g (r.operation op) := by
  refine ⟨shape typed h.1,?_,?_⟩
  · rw [uses]
    intro pair member
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp member
    exact ((typed.operand u.1).width _).mpr (h.2.1 u m)
  · rw [uses]
    intro i member
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp member
    obtain ⟨in_,kind⟩ := h.2.2 j m
    refine ⟨(typed.words.width j).mpr in_,?_⟩
    change integer (r.operation op) ∨ g.ty (r.word j) = .word
    rw [same_integer,view typed.words]
    exact kind

end Vive.Core.Typing
