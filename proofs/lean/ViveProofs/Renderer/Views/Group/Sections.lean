-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Join
import ViveProofs.Exports.Source
import Vive.C.Views.Worker.Dispatch

/-! Each complete function read from a family of specialized workers
    occurs verbatim in the issued translation unit. -/
namespace ViveProofs.Renderer.Views.Group
open Vive.C.Views.Program
open Exports (Occurs)

private theorem joined (used : text ∈ items) : Occurs text (String.intercalate sep items) := by
  induction items with
  | nil => contradiction
  | cons first rest ih =>
    by_cases e : rest = []
    · subst rest; cases List.mem_singleton.mp used; exact ⟨"","",by simp [String.intercalate,String.intercalate.go]⟩
    rw [Text.intercalate_cons _ _ _ e]
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨"",sep ++ String.intercalate sep rest,by simp [String.append_assoc]⟩
    · obtain ⟨pre,post,h⟩ := ih later
      exact ⟨first++sep++pre,post,by rw [h]; simp [String.append_assoc]⟩

private theorem complete (lines : List String) (s : String) :
    collect s lines ≠ [] ∧ String.intercalate "\n" (collect s lines) = String.intercalate "\n" (s::lines) := by
  induction lines generalizing s with
  | nil => exact ⟨by simp [collect],rfl⟩
  | cons x xs ih =>
    rw [collect]
    split
    · refine ⟨by simp,?_⟩
      rw [Text.intercalate_cons _ s _ (ih x).1,(ih x).2,Text.intercalate_cons _ s _ (by simp)]
    · exact ih _

private theorem part (h : text ∈ parts parent) : Occurs text parent := by
  simp only [parts,Id.run,pure] at h
  split at h
  · split at h
    · rename_i x xs eq
      split at h
      · change text ∈ collect x xs at h
        have out := joined (sep := "\n") h
        rw [(complete xs x).2,←eq] at out
        have reconstruct : String.intercalate "\n" (parent.splitOn "\n") = parent := Text.split_join parent '\n'
        rwa [reconstruct] at out
      · contradiction
    · contradiction
  · cases List.mem_singleton.mp h
    exact ⟨"","",by simp⟩

theorem inUnit (unit : Vive.C.TranslationUnit) (h : text ∈ sections unit.definitions) : Occurs text unit.render := by
  obtain ⟨parent,hit,content⟩ := List.mem_flatMap.mp h
  obtain ⟨a,b,eq⟩ := Exports.inUnit unit hit
  obtain ⟨c,d,rfl⟩ := part content
  exact ⟨a++c,d++b,by simpa [String.append_assoc] using eq⟩

end ViveProofs.Renderer.Views.Group
