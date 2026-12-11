-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs.Origin
import Vive.Core.Check.Inputs
import Vive.Core.Result.Lists
import ViveProofs.CoreSyntax.Policy.Binding.Relation
import ViveProofs.Diagnostics.SourceRows.Origin

/-! Staging replaces a leading directive by output moves at
    successful exits. By-value bindings prepend input copies.
    Both transformations preserve every direct source call. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core

theorem staged (ok : StagedResults.expand d = .ok out) : Kept d out := by
  cases StagedResults.origin ok with
  | unchanged => exact Kept.refl _
  | staged _ _ first =>
    refine ⟨rfl,fun row mem plain => ⟨row,?_,rfl⟩⟩
    apply Array.mem_toArray.mpr
    have tail : row ∈ d.body.toList.drop 1 := by
      have hit := Array.mem_toList.mpr mem
      rw [←Array.getElem?_toList] at first
      cases ls : d.body.toList with
      | nil => simp [ls] at hit
      | cons hd rest =>
        rw [ls] at hit first
        rcases List.mem_cons.mp hit with rfl|later
        · have eq := plain.head
          have words : row.words = ["stage","results"] := Option.some.inj first
          rw [words] at eq
          simp at eq
        · exact later
    exact List.mem_flatMap.mpr ⟨row,tail,by unfold StagedResults.publish; split <;> simp⟩

theorem copies (ok : ValueInputs.copyInputs d names = .ok out) : Kept d out := by
  obtain ⟨_,_,_,rfl⟩ := ValueInputs.copy_origin ok
  exact ⟨rfl,fun row mem _ => ⟨row,Array.mem_append.mpr (.inr mem),rfl⟩⟩

theorem generated (ok : ValueInputs.addGenerated d names = .ok out) : Kept d out := by
  have kept := copies ok
  exact ⟨kept.header,kept.calls⟩

theorem values (ok : ValueInputs.expand d = .ok out) : Kept d out := by
  obtain ⟨_,stage,more⟩ := ValueInputs.expansion ok
  have first := staged stage
  rcases more with ⟨_,rfl⟩|⟨_,copy⟩
  · exact first
  · exact first.then_ (copies copy)

theorem expanded (ok : Admission.expandInput false d = .ok out) (applicable : d.byteMap = none) : Kept d out := by
  simp only [Admission.expandInput,Admission.initialFrame,Bool.false_eq_true,if_false,applicable] at ok
  have kept := values (Result.of_mapError ok)
  exact ⟨kept.header,kept.calls⟩

end ViveProofs.CoreSyntax.Policy.Binding
