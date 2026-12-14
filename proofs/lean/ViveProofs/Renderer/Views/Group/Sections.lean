-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Prefix
import ViveProofs.Exports.Source
import Vive.C.Views.Worker.Dispatch

/-! Each complete function read from a family of specialized workers
    occurs verbatim in the issued translation unit. -/
namespace ViveProofs.Renderer.Views.Group
open Vive.C.Views.Program
open Exports (Occurs)

open Vive.Source in
private theorem collected {step : String.Pos × List String → Rows.Row → String.Pos × List String}
    (h : text ∈ (Rows.foldl s step c a).2)
    (add : ∀ a row, text ∈ (step a row).2 → text ∈ a.2 ∨ Occurs text s) :
    text ∈ a.2 ∨ Occurs text s := by
  fun_induction Rows.foldl s step c a with
  | case1 c a ok row ih =>
    rw [Rows.foldl,dif_pos ok] at h
    exact (ih h).elim (add a row) Or.inr
  | case2 c a done =>
    rw [Rows.foldl,dif_neg done] at h
    exact .inl h

private theorem part (h : text ∈ parts parent) : Occurs text parent := by
  simp only [parts,Id.run,pure,bind] at h
  split at h
  · cases List.mem_singleton.mp h
    exact ⟨"","",by simp⟩
  split at h
  · rcases List.mem_cons.mp (List.mem_reverse.mp h) with rfl | previous
    · exact Text.extract_context _ _ _
    · refine (collected previous ?_).resolve_left (by simp)
      intro a row member
      split at member
      · rcases List.mem_cons.mp member with rfl | earlier
        · exact .inr (Text.extract_context _ _ _)
        · exact .inl earlier
      · exact .inl member
  · contradiction

theorem inUnit (unit : Vive.C.TranslationUnit) (h : text ∈ sections unit.definitions) : Occurs text unit.render := by
  obtain ⟨parent,hit,content⟩ := List.mem_flatMap.mp h
  obtain ⟨a,b,eq⟩ := Exports.inUnit unit hit
  obtain ⟨c,d,rfl⟩ := part content
  exact ⟨a++c,d++b,by simpa [String.append_assoc] using eq⟩

end ViveProofs.Renderer.Views.Group
