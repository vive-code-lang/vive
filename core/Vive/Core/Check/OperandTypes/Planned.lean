-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands.Plan

/-! Every synthesized operation transfers exactly the fields of an
    opened partition from the plan. -/
namespace Vive.Core.Check.PlaceOperands

def Planned (plan : Plan) (op : Op) :=
  ∃ p ∈ plan.products, op = .pack p.parent p.fields ∨ op = .unpack p.parent p.fields

theorem generated {plan : Plan} {i : Nat} {pack : Bool} (mem : op ∈ parts plan i pack) : Planned plan op := by
  rw [parts] at mem
  split at mem
  · contradiction
  rename_i p found
  have selected := List.find?_some found
  have same : p.parent = i := eq_of_beq selected
  have member := List.mem_of_find?_eq_some found
  have nested (h : op ∈ p.fields.attach.flatMap (fun child => parts plan child.val pack)) : Planned plan op := by
    obtain ⟨child,_,slot⟩ := List.mem_flatMap.mp h
    exact generated slot
  dsimp only at mem
  split at mem
  · obtain left | parent := List.mem_append.mp mem
    · exact nested left
    exact ⟨p,member,Or.inl (by rw [same]; exact List.mem_singleton.mp parent)⟩
  obtain parent | right := List.mem_cons.mp mem
  · exact ⟨p,member,Or.inr (by rw [same]; exact parent)⟩
  exact nested right
termination_by plan.remaining i
decreasing_by exact Plan.child_lt (by assumption) child.property

def Batch (plan : Plan) (ops : List Op) := ∀ op ∈ ops, Planned plan op

theorem Batch.selected (xs : List α) (take : α → Bool) (root : α → Nat) (pack : Bool) :
    Batch plan (xs.flatMap fun x => if take x then parts plan (root x) pack else []) := by
  intro op mem
  obtain ⟨x,_,hit⟩ := List.mem_flatMap.mp mem
  split at hit
  · exact generated hit
  contradiction

end Vive.Core.Check.PlaceOperands
