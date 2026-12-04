-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Scope
import ViveProofs.CoreSyntax.StorageOp.Selection
import Vive.Core.Check.PlaceOperands

/-! An opened product contributes one slot for each declared
    field. Nested exposures preserve complete dotted paths. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check.PlaceOperands
open Result (bind_ok)

abbrev Frame (b : Builder) := Inventory b.slots.toList

theorem expose (fields : FieldsNamed rs) (start : Frame b)
    (ok : b.expose rs d root = .ok (out,indices)) : Frame out := by
  simp only [Builder.expose,pure_bind] at ok
  split at ok
  · cases ok; exact start
  split at ok <;> try contradiction
  rename_i n ts named
  split at ok <;> try contradiction
  rename_i r found
  split at ok <;> try contradiction
  rename_i opened
  have bound : root < b.slots.size := (fieldAfter (count := 1) named) _ (by simp)
  have parent : Spelling b.slots[root]!.name := by
    rw [getElem!_pos b.slots root bound]
    exact start _ (Array.mem_toList.mpr (Array.getElem_mem bound))
  simp only [Bool.and_eq_true,List.isEmpty_iff] at opened
  have plain : r.cases = [] := opened.2
  cases Except.ok.inj ok
  simp only [Frame,Array.toList_append,List.toList_toArray]
  apply Inventory.append start
  intro slot mem
  obtain ⟨⟨f,j⟩,part,rfl⟩ := List.mem_map.mp mem
  exact parent.child (fields.selected r (List.mem_of_find?_eq_some found) plain part)

theorem path (env : FieldsNamed rs) (start : Frame b)
    (ok : b.place rs d root keys = .ok (out,i)) : Frame out := by
  induction keys generalizing b root with
  | nil => cases Except.ok.inj ok; exact start
  | cons n fs ih =>
    rw [Builder.place,List.foldlM_cons] at ok
    obtain ⟨⟨next,k⟩,done,rest⟩ := bind_ok ok
    obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
    obtain ⟨⟨worker,idx⟩,added,done⟩ := bind_ok done
    cases Except.ok.inj done
    exact ih (expose env start added) rest

end ViveProofs.CoreSyntax.StorageOp.Prepared
