-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Behavior

/-! Masking of every visited acquisition or worker phase, including
    a prefix that suspends before the worker returns. -/
namespace ViveProofs.Protocols.Native

open Vive.Core.Native.Mask

private theorem subsequence (ops rest : List Statement) (h : Host) (s : State) :
    (run h s ops).visits.Sublist (run h s (ops ++ rest)).visits := by
  induction ops generalizing s with
  | nil => exact List.nil_sublist _
  | cons cmd ops ih =>
    simp only [run,List.cons_append]
    split
    · exact .refl _
    cases cmd <;> dsimp
    all_goals first
      | exact .refl _
      | exact ih _
      | exact (ih _).cons₂ _
      | (split <;> first | exact .refl _ | exact ih _ | exact (ih _).cons₂ _)

def Masked (points : Visits) := ∀ p ∈ points, p.2 = false

private theorem visits_masked (r : Region) (accepted : Bool) : Masked (visits r accepted) := by
  unfold visits
  split <;> cases accepted <;> simp [Masked,stages]

theorem parent_masked (h : Host) (prior pending : Bool) (body : Region) :
    Masked (run h (initial prior pending) (parent declined result body)).visits := by
  rw [parent_spec]
  dsimp only
  split
  · simp [finish,Masked]
  split
  · unfold restored; split <;> simpa [Report.record] using visits_masked body h.acquire
  · simp [finish,Masked]

theorem child_masked (h : Host) (prior pending : Bool) (body : Region) :
    Masked (run h (initial prior pending) (child body)).visits := by
  rw [child_spec]
  dsimp only
  split
  · simp [finish,Masked]
  split
  · exact visits_masked body h.acquire
  · simp [finish,Masked]

theorem Masked.prefix (h : Masked (run host start all).visits) (pre : ops <+: all) :
    Masked (run host start ops).visits := by
  obtain ⟨rest,rfl⟩ := pre
  exact fun point member => h point ((subsequence ops rest host start).subset member)

theorem masked_prefix (pre : ops <+: parent declined result body ∨ ops <+: child body) :
    Masked (run host (initial prior pending) ops).visits := by
  cases pre with
  | inl p => exact (parent_masked host prior pending body).prefix p
  | inr p => exact (child_masked host prior pending body).prefix p

end ViveProofs.Protocols.Native
