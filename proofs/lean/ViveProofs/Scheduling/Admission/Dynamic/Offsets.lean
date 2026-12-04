-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Script

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

/-- Number of admission decisions consumed before turn i. -/
def offset (ask : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if ask i then offset ask i + 1 else offset ask i

private theorem monotone {f : Nat → Nat} (step : ∀ i, f i ≤ f (i+1)) (before : i ≤ j) : f i ≤ f j := by
  induction j with
  | zero => cases before; exact Nat.le_refl _
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (step _)

theorem injective {f : Nat → Nat} {need : Nat → Bool}
    (always : ∀ i, f i ≤ f (i+1)) (selected : ∀ i, need i → f i < f (i+1))
    {i j} (hi : need i) (hj : need j) (eq : f i = f j) : i = j := by
  rcases Nat.lt_trichotomy i j with le | rfl | ge
  · have a := monotone always (show i+1 ≤ j from le)
    have b := selected i hi
    omega
  · rfl
  · have a := monotone always (show j+1 ≤ i from ge)
    have b := selected j hj
    omega

theorem assign {slot : Nat → Nat} {need : Nat → Bool}
    (unique : ∀ {i j}, need i → need j → slot i = slot j → i = j) (answer : Bits) :
    ∃ b : Bits, ∀ i, need i → b (slot i) = answer i := by
  classical
  refine ⟨fun k => decide (∃ j, need j ∧ slot j = k ∧ answer j),fun i hi => Bool.eq_iff_iff.mpr ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,eq,h⟩
    rwa [unique hj hi eq] at h
  · exact fun h => ⟨i,hi,rfl,h⟩

/-- Reindex an unbounded history by request count. The unused
    decisions after a final request can be arbitrary. -/
theorem Bits.schedule (ask answer : Bits) :
    ∃ stream : Nat → Bits, ∀ i, (ask i → stream i 0 = answer i) ∧ stream (i+1) = (stream i).next (ask i) := by
  have inc : ∀ i, offset ask i ≤ offset ask (i+1) := by intro i; rw [offset]; split <;> omega
  have strict : ∀ i, ask i → offset ask i < offset ask (i+1) := by intro i h; simp [offset,h]
  obtain ⟨b,same⟩ := assign (injective inc strict) answer
  refine ⟨fun i k => b (offset ask i+k),fun i => ⟨same i,?_⟩⟩
  funext k
  cases h : ask i <;> simp only [offset,h,next,Bool.false_eq_true,↓reduceIte,tail]
  congr 1
  omega

end ViveProofs.Scheduling.Admission.Dynamic
