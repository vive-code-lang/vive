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

structure Records (log plan : Tape α) : Prop where
  placed : ∀ i, Allowed plan (count log i) (log i)
  used : ∀ n, (plan n).isSome → ∃ i, n < count log i

theorem select_log (log : Tape α) : ∃ plan, Records log plan := by
  classical
  let possible := fun k => ∃ i, count log i = k ∧ (log i).isSome
  let plan := fun k => if h : possible k then log h.choose else none
  refine ⟨plan,?_,?_⟩
  · intro i v
    have h : possible (count log i) := ⟨i,rfl,v⟩
    simp only [plan,dif_pos h]
    rw [same h.choose_spec.2 v h.choose_spec.1]
  · intro n hit
    by_cases found : possible n
    · obtain ⟨i,rfl,yes⟩ := found
      exact ⟨i+1,different yes (by omega)⟩
    simp [plan,found] at hit

private theorem crossing (log : Tape α) (h : k < count log i) : ∃ j, count log j = k ∧ (log j).isSome := by
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases done : k < count log i
    · exact ih done
    by_cases emitted : (log i).isSome
    · refine ⟨i,?_,emitted⟩
      simp [count,bump,emitted] at h; omega
    simp [count,bump,emitted] at h; contradiction

theorem Records.receipt_iff (h : Records log plan) :
    plan i = some e ↔ ∃ n, count log n = i ∧ log n = some e := by
  constructor
  · intro yes
    obtain ⟨n,lt⟩ := h.used i (by simp [yes])
    obtain ⟨j,rfl,has⟩ := crossing log lt
    exact ⟨j,rfl,(h.placed j has).symm.trans yes⟩
  · rintro ⟨j,rfl,yes⟩
    exact (h.placed j (by simp [yes])).trans yes

theorem Records.contiguous (h : Records log plan) (le : i ≤ j) (yes : (plan j).isSome) : (plan i).isSome := by
  obtain ⟨n,high⟩ := h.used j yes
  obtain ⟨k,rfl,hit⟩ := crossing log (Nat.lt_of_le_of_lt le high)
  rw [h.placed k hit]
  exact hit

theorem Records.unique (a : Records log t) (b : Records log u) : t = u := by
  funext i
  cases first : t i with
  | some e => exact (b.receipt_iff.mpr (a.receipt_iff.mp first)).symm
  | none =>
    cases last : u i with
    | none => rfl
    | some e => have := a.receipt_iff.mpr (b.receipt_iff.mp last); simp [first] at this

abbrev Relation (α : Type u) := α → α → Prop

def Reissue (step : Tape δ → Relation β) (encode : α → Nat → β) (x y : α) :=
  ∃ item, ∀ plan n, Allowed plan n item → step plan (encode x n) (encode y (bump n item))

theorem record {original : Relation α} {play : Tape δ → Relation β} {encode : α → Nat → β}
    (each : ∀ {x y}, original x y → Reissue play encode x y) (h : Infinite original x) :
    ∃ plan, Infinite (play plan) (encode x 0) := by
  obtain ⟨trace,rfl,next⟩ := h
  let observed : Tape δ := fun i => (each (next i)).choose
  obtain ⟨plan,good⟩ := select_log observed
  refine ⟨plan,fun i => encode (trace i) (count observed i),rfl,?_⟩
  intro i
  exact (each (next i)).choose_spec plan (count observed i) (good.placed i)

theorem project {original : Relation α} {replay : Relation β} {drop : β → α}
    (each : ∀ {x y}, replay x y → original (drop x) (drop y)) (h : Infinite replay x) :
    Infinite original (drop x) := by
  obtain ⟨trace,rfl,next⟩ := h
  exact ⟨drop ∘ trace,rfl,fun i => each (next i)⟩

end ViveProofs.Expressions.Progress

