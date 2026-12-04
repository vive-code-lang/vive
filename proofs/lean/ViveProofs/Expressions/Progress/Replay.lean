-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Choices

/-! An infinite run has one fixed schedule of its observed choices.
    Silent transitions reuse the current schedule index. The same
    argument covers finitely or infinitely many provider requests. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Vive.Analysis (Infinite)

def bump (n : Nat) (v : Option α) := if v.isSome then n+1 else n

def count (log : Tape α) : Nat → Nat
  | 0 => 0
  | n+1 => bump (count log n) (log n)

private theorem ordered (log : Tape α) (h : i ≤ j) : count log i ≤ count log j := by
  induction j with
  | zero => cases h; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i = n+1
    · subst i; exact Nat.le_refl _
    · have prev := ih (by omega)
      simp only [count,bump]; split <;> omega

private theorem different {log : Tape α} (v : (log i).isSome) (first : i < j) : count log i < count log j := by
  have p := ordered log (show i+1 ≤ j from first)
  simp [count,bump,v] at p
  omega

private theorem same {log : Tape α} (v : (log i).isSome) (w : (log j).isSome) (eq : count log i = count log j) : i = j := by
  by_cases lt : i < j
  · have h := different v lt; omega
  by_cases gt : j < i
  · have h := different w gt; omega
  omega

def Allowed (plan : Tape α) (i : Nat) (v : Option α) := v.isSome → plan i = v

private theorem feasible (log : Tape α) : ∃ plan, ∀ i, Allowed plan (count log i) (log i) := by
  classical
  let possible := fun k => ∃ i, count log i = k ∧ (log i).isSome
  let plan := fun k => if h : possible k then log h.choose else none
  refine ⟨plan,?_⟩
  intro i v
  have h : possible (count log i) := ⟨i,rfl,v⟩
  simp only [plan,dif_pos h]
  rw [same h.choose_spec.2 v h.choose_spec.1]

abbrev Relation (α : Type u) := α → α → Prop

def Reissue (step : Tape δ → Relation β) (encode : α → Nat → β) (x y : α) :=
  ∃ item, ∀ plan n, Allowed plan n item → step plan (encode x n) (encode y (bump n item))

theorem record {original : Relation α} {play : Tape δ → Relation β} {encode : α → Nat → β}
    (each : ∀ {x y}, original x y → Reissue play encode x y) (h : Infinite original x) :
    ∃ plan, Infinite (play plan) (encode x 0) := by
  obtain ⟨trace,rfl,next⟩ := h
  let observed : Tape δ := fun i => (each (next i)).choose
  obtain ⟨plan,good⟩ := feasible observed
  refine ⟨plan,fun i => encode (trace i) (count observed i),rfl,?_⟩
  intro i
  exact (each (next i)).choose_spec plan (count observed i) (good i)

theorem project {original : Relation α} {replay : Relation β} {drop : β → α}
    (each : ∀ {x y}, replay x y → original (drop x) (drop y)) (h : Infinite replay x) :
    Infinite original (drop x) := by
  obtain ⟨trace,rfl,next⟩ := h
  exact ⟨drop ∘ trace,rfl,fun i => each (next i)⟩

end ViveProofs.Expressions.Progress
