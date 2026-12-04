-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Plan

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

namespace total

theorem congr (same : ∀ i, i < n → f i = g i) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih (fun i h => same i (by omega)),same n (by omega)]

theorem mono (f : Nat → Nat) (h : i ≤ n) : total f i ≤ total f n := by
  induction n with
  | zero => simp [show i = 0 by omega]
  | succ n ih =>
    by_cases here : i = n+1
    · simp [here]
    have := ih (by omega)
    rw [total]
    omega

private theorem change_at (inside : a < n) (same : ∀ i, i < n → i ≠ a → f i = g i) :
    total f n + g a = total g n + f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [total]
    by_cases last : a = n
    · subst a
      have := congr (n:=n) (fun i low => same i (by omega) (by omega))
      omega
    have := ih (by omega) (fun i low => same i (by omega))
    have := same n (by omega) (by omega)
    omega

end total

/-- Exchange the last image with the last index before dropping that index. -/
private theorem Plan.trim (p : Plan (n+1) src) : Plan n (exchange (src n) n ∘ src) := by
  constructor
  · intro i h
    have pivot := p.bound n (by omega)
    have old := p.bound i (by omega)
    have other : src i ≠ src n := fun eq => by
      have := p.unique i n (by omega) (by omega) eq
      omega
    simp only [Function.comp,exchange,if_neg other]
    split <;> omega
  · intro i j a b eq
    have original := congrArg (exchange (src n) n) eq
    simp only [Function.comp,exchange_twice] at original
    exact p.unique _ _ (by omega) (by omega) original

theorem Plan.sum (p : Plan n src) (f : Nat → Nat) : total (f ∘ src) n = total f n := by
  induction n generalizing src f with
  | zero => rfl
  | succ n ih =>
    let g := f ∘ exchange (src n) n
    have step := ih p.trim g
    have id_ : g ∘ exchange (src n) n ∘ src = f ∘ src := by
      funext i
      simp only [Function.comp,g,exchange_twice]
    rw [id_] at step
    change total (f ∘ src) n + f (src n) = total f n + f n
    rw [step]
    have outside (i : Nat) (h : i < n) (ne : i ≠ src n) : g i = f i := by
      simp [g,ne,show i ≠ n by omega]
    by_cases fixed : src n = n
    · rw [total.congr (fun i low => outside i low (by omega)),fixed]
    have bound := p.bound n (by omega)
    simpa [g] using total.change_at (show src n < n by omega) outside

theorem Plan.covers (p : Plan n src) (low : j < n) : ∃ i, i < n ∧ src i = j := by
  induction n generalizing src j with
  | zero => omega
  | succ n ih =>
    by_cases last : j = src n
    · exact ⟨n,by omega,last.symm⟩
    have pivot := p.bound n (by omega)
    have cut : exchange (src n) n j < n := by
      simp only [exchange,if_neg last]
      split <;> omega
    obtain ⟨i,h,hi⟩ := ih p.trim cut
    exact ⟨i,by omega,by simpa using congrArg (exchange (src n) n) hi⟩

end ViveProofs.Libraries.Resident.Stable
