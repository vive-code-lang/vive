-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Members

/-! For any represented resource, the shape's program clears
every owner descriptor and selects exactly its original owner
buffers in reverse declaration or array order. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

private def cleared (xs : List Entry) := (xs.map Entry.item).map Payload.cleared

private theorem fields (xs : List Entry) (h : ∀ e ∈ xs, Performs e.ty e.item) (pre : List Payload) :
    ((Shapes.ofList (xs.map Entry.ty)).plan pre.length).run (.pack (pre ++ xs.map Entry.item)) =
      some (.pack (pre ++ cleared xs),collect (xs.map Entry.item)) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    have a : ((Shapes.ofList (xs.map Entry.ty)).plan (pre.length+1)).run (.pack (pre ++ x.item :: xs.map Entry.item)) =
        some (.pack (pre ++ x.item :: cleared xs),collect (xs.map Entry.item)) := by
      simpa [List.append_assoc] using ih rest (pre ++ [x.item])
    exact followed a (field pre (cleared xs) head)

private theorem elements (xs : List Entry) (h : ∀ e ∈ xs, Performs elem e.item) :
    reverse elem.plan.run (xs.map Entry.item) = some (cleared xs,collect (xs.map Entry.item)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    unfold Performs at head
    simp [reverse,head,ih rest,cleared,collect]

theorem Represents.performs (rep : Represents shape x val) : Performs shape x := by
  induction rep with
  | word | owner => rfl
  | product xs _ ih => simpa [Performs,Shape.plan,cleared] using fields xs ih []
  | @array elem xs same _ ih =>
    have all : ∀ e ∈ xs, Performs elem e.item := fun e hit => (same e hit) ▸ ih e hit
    simpa [Performs,Shape.plan,cleared] using ViveProofs.ABI.Resources.array (elements xs all)

end ViveProofs.ABI.Resources
