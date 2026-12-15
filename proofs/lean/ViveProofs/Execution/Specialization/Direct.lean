-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Clone
import ViveProofs.Diagnostics.KeySources.Direct

/-! The direct key workers contain only ground instructions. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics

/-- The permitted spelling test inspects only the left operand of a word comparison. -/
def accepted (name : String → Bool) (ws : List String) :=
  !heads.contains (ws.headD "") || match ws with
    | "value.cmp" :: _ :: a :: _ :: _ => name a
    | _ => false

theorem accepted_iff : accepted fn ws ↔ Ground (fun n => fn n = true) ws := by
  unfold accepted
  rw [Bool.or_eq_true_iff]
  by_cases special : ws.headD "" ∈ heads
  · simp only [List.contains_iff_mem.mpr special,Bool.not_true,Bool.false_eq_true,false_or]
    constructor
    · intro h
      split at h <;> first | contradiction | exact Ground.order h
    intro ready
    obtain ⟨_,_,_,_,rfl,w⟩ := ready special
    exact w
  exact iff_of_true (.inl (by simpa using special)) (Ground.plain special)

instance {pred : String → Prop} [DecidablePred pred] : Decidable (Ground pred ws) :=
  decidable_of_iff (accepted (fun n => decide (pred n)) ws = true) (by rw [accepted_iff]; simp)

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

theorem owned (k read ty name) : PreparedKeys (Keys.owned k read ty name) :=
  ⟨groundedWorker (KeySources.owned ..), List.nil_subset _⟩

theorem pipeline (ty name) : PreparedKeys (Keys.pipeline ty name) :=
  ⟨groundedWorker (KeySources.pipeline ..), List.nil_subset _⟩

theorem integer_worker (k ty name) : PreparedKeys (Keys.integerTraversal k ty name) :=
  ⟨groundedWorker (KeySources.integer ..), List.nil_subset _⟩

theorem record_worker (k r ts name) : PreparedKeys (Keys.recordTraversal k r ts name) :=
  ⟨groundedWorker (KeySources.record ..), List.nil_subset _⟩

end ViveProofs.Execution.Specialization
