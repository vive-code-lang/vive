-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Operations
import ViveProofs.Libraries.IndexedSort.Workers.Sort

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

/-- An unreadable object is identified by its position. The sort never
    exchanges such an object. Only an empty or singleton view can complete
    a sort without testing each position against a different one. -/
inductive Cell where
  | missing (i : Nat)
  | live (value : Value)

def element (i : Nat) : Option Value → Cell
  | none => .missing i
  | some v => .live v

def Cell.result : Cell → Option Value
  | .missing _ => none
  | .live v => some v

@[simp] theorem element_result (i : Nat) (v) : (element i v).result = v := by cases v <;> rfl

def Cell.le (ord : Order Value) : Cell → Cell → Prop
  | .live x, .live y => ord.le x y
  | .missing x, .missing y => x = y
  | _, _ => False

def Cell.order (ord : Order Value) : Order Cell where
  le := Cell.le ord
  refl x := by cases x <;> first | exact ord.refl _ | rfl
  trans {x y z} a b := by
    cases x <;> cases y <;> cases z <;> first | contradiction | exact Eq.trans a b | exact ord.trans a b

theorem Cell.present (cmp : (Cell.order o).le (element i x) (element j y)) (ne : i ≠ j) :
    x ≠ none ∧ y ≠ none := by
  cases x <;> cases y <;> first | contradiction | exact (ne cmp).elim | simp

variable (w : Window)

def Contents (w : Window) (m : Memory) (i : Nat) := element i (w.get m i)

def Admissible (w : Window) (m : Memory) := w.n ≤ 1 ∨ ∀ i, i < w.n → w.get m i ≠ none

def Ordered (w : Window) (o : Order Value) (m : Memory) := ∀ i j, i ≤ j → j < w.n →
  ∀ x y, w.get m i = some x → w.get m j = some y → o.le x y

def model (w : Window) (o : Order Value) (initial : Memory) (fits : w.n < UInt64.size) : View Cell where
  handle := w.view
  base := 0
  n := w.n
  limit := fits
  order := Cell.order o
  read := Contents w
  ready t := w.confined initial t ∧ ∀ i, w.get t i = none ↔ w.get initial i = none
  mayRefuse := ∃ i, i < w.n ∧ w.get initial i = none

private theorem present (h : Sorted (Cell.order o) (Contents w t) w.n) (large : 1 < w.n) :
    ∀ i, i < w.n → w.get t i ≠ none := by
  intro i hit
  cases i with
  | zero => exact (Cell.present (h 0 1 (by omega) large) (by omega)).1
  | succ j => exact (Cell.present (h 0 (j+1) (by omega) hit) (by omega)).2

private theorem ordered (h : Sorted (Cell.order o) (Contents w t) w.n) : Ordered w o t := by
  intro i j before hi x y a b
  have cmp := h i j before hi
  unfold Contents at cmp
  rw [a,b] at cmp
  exact cmp

private theorem permute (h : Permutation n (Contents w a) (Contents w b)) : Permutation n (w.get a) (w.get b) := by
  obtain ⟨f,g,fg,gf,inside,outside,same⟩ := h
  refine ⟨f,g,fg,gf,inside,outside,fun i => ?_⟩
  simpa only [Contents,element_result] using congrArg Cell.result (same i)

/-- Outcome of an indexed sort with a total comparator. The success
    condition depends only on the original encodings and view length. -/
structure Outcome (w : Window) (ord : Order Value) (before : Memory) (ok : Bool) (after : Memory) : Prop where
  confined : w.confined before after
  permutation : Permutation w.n (w.get before) (w.get after)
  unreadable : ∀ i, w.get after i = none ↔ w.get before i = none
  success : ok = true ↔ Admissible w before
  ordered : ok = true → Ordered w ord after

theorem outcome (ready : (model w order m fit).ready t) (allow : ok = false → (model w order m fit).mayRefuse)
    (proof : Complete (Cell.order order) w.n (Contents w m) ok (Contents w t)) : Outcome w order m ok t := by
  refine ⟨ready.1,permute w proof.permutation,ready.2,?_,fun tag => ordered w (proof.ordered tag)⟩
  constructor
  · intro tag
    by_cases few : w.n ≤ 1
    · exact .inl few
    exact .inr fun i hi bad => present w (proof.ordered tag) (by omega) i hi ((ready.2 i).mpr bad)
  · rintro (small|all)
    · exact proof.small small
    cases ok with
    | true => rfl
    | false =>
      obtain ⟨i,inside,bad⟩ := allow rfl
      exact (all i inside bad).elim

theorem changed (readX : w.get m i = some x) (readY : w.get m j = some y)
    (same : ∀ k, w.get t k = w.get m (exchange i j k)) :
    Contents w t = swap (Contents w m) i j ∧ ∀ k, w.get t k = none ↔ w.get m k = none := by
  constructor
  · funext k
    simp only [swap,Function.comp_apply,Contents,same]
    by_cases left : k = i
    · subst k; simp [readY,element]
    by_cases right : k = j
    · subst k; simp [readX,element]
    simp [exchange_same left right]
  · intro k
    rw [same]
    by_cases left : k = i
    · subst k; simp [readX,readY]
    by_cases right : k = j
    · subst k; simp [readX,readY]
    simp [exchange_same left right]

end ViveProofs.Libraries.IndexedSort
