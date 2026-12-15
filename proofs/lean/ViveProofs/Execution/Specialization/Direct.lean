-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Clone
import ViveProofs.Diagnostics.KeySources.Origin

/-! The direct key workers contain only ground instructions. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics

def PreparedKeys (d : Proc) := Grounded d ∧ Working.Registered d

private theorem groundedWorker (src : KeySources.Direct name d) : Grounded d := by
  intro row mem
  obtain ⟨pc,hit⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨ws,ok,rfl⟩ := src.atPC pc row hit
  have plain : ∀ h ∈ KeySources.vocabulary, h ∉ heads := by decide
  rcases Bool.or_eq_true_iff.mp ok with op | order
  · exact Ground.plain (plain _ (List.contains_iff_mem.mp op))
  unfold KeySources.wordOrder at order
  split at order
  · exact Ground.order (List.contains_iff_mem.mp order)
  · contradiction

theorem generated (h : Keys.generate records req name = .ok workers) (mem : d ∈ workers) : PreparedKeys d := by
  obtain ⟨_,_,made⟩ := (KeySources.generated h).member mem
  exact ⟨groundedWorker made.source, by cases made <;> exact List.nil_subset _⟩

end ViveProofs.Execution.Specialization
