-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Shape
import Vive.Core.Typing.Aliases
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

private theorem allowed_roles (m : ReadMap) (op : Op) :
    (∀ v ∈ (operands (m.operation op)).1, v.2 = i → (v.1 matches .read | .address | .actual)) ↔
    (∀ v ∈ (operands op).1, v.2 = i → (v.1 matches .read | .address | .actual)) := by
  rw [uses]
  constructor
  · rintro h ⟨role,slot⟩ mem at_
    have use := h _ (List.mem_map_of_mem (f := path m) mem)
    cases role <;> first | rfl | exact use at_
  · intro h v mem at_
    obtain ⟨⟨role,slot⟩,old,rfl⟩ := List.mem_map.mp mem
    cases role <;> first | rfl | exact h _ old at_

private theorem cleanup (m : ReadMap) (op : Op) :
    (m.operation op matches .bank .cleanup) = (op matches .bank .cleanup) := by
  cases op <;> try rfl
  case destination a | object a | host a | protocol a | bank a => cases a <;> rfl

/-- Read allocation preserves writes to positions, including the
    auxiliary bank of a byte view. -/
theorem keeps_iff (m : ReadMap) (ins : Instr) :
    Keeps d i ty (m.instruction ins) ↔ Keeps d i ty ins := by
  cases ins <;> try rfl
  rename_i op yes no
  simp only [ReadMap.instruction,Keeps]
  split
  · cases op <;> try rfl
    case destination a | object a | host a | protocol a | bank a => cases a <;> rfl
  refine and_congr ?_ (allowed_roles m op)
  exact imp_congr (Bool.eq_iff_iff.mp (cleanup m op)) Iff.rfl

theorem forwards_eq (m : ReadMap) (ins : Instr) :
    forwards i (m.instruction ins) = forwards i ins := by
  cases ins <;> try rfl
  rename_i op yes no
  cases op <;> try rfl
  case destination a | object a | host a | protocol a | bank a => cases a <;> rfl
  case call => rw [ReadMap.instruction,m.call]; rfl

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
