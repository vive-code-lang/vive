-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace ViveProofs.Libraries.IndexedSort

/-- The physical sequence is observed through its indexed elements. -/
abbrev Sequence (α : Type) := Nat → α

structure Order (α : Type) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

def Sorted (ord : Order α) (xs : Sequence α) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → ord.le (xs i) (xs j)

def exchange (a b i : Nat) := if i = a then b else if i = b then a else i

def swap (xs : Sequence α) (i j : Nat) := xs ∘ exchange i j

@[simp] theorem exchange_left : exchange a b a = b := by simp [exchange]

@[simp] theorem exchange_right : exchange a b b = a := by simp [exchange]

@[simp] theorem exchange_same (left : i ≠ a) (right : i ≠ b) : exchange a b i = i := by
  simp [exchange,left,right]

@[simp] theorem exchange_twice : exchange a b (exchange a b i) = i := by
  by_cases left : i = a
  · simp [left]
  by_cases right : i = b <;> simp [left,right]

theorem exchange_inside (lo : a < n) (hi : b < n) (here : i < n) : exchange a b i < n := by
  unfold exchange
  split <;> first | assumption | split <;> assumption

theorem exchange_outside (lo : a < n) (hi : b < n) (out : n ≤ i) : exchange a b i = i :=
  exchange_same (by omega) (by omega)

@[simp] theorem swap_left {xs : Sequence α} : swap xs i j i = xs j := by simp [swap]

@[simp] theorem swap_right {xs : Sequence α} : swap xs i j j = xs i := by simp [swap]

theorem swap_away {xs : Sequence α} (lo : k ≠ i) (hi : k ≠ j) : swap xs i j k = xs k := by simp [swap,lo,hi]

/-- A finite series of exchanges wholly within the active prefix. -/
inductive Moves {α : Type} (n : Nat) : Sequence α → Sequence α → Prop
  | same : Moves n xs xs
  | next (left : i < n) (right : j < n) (tail : Moves n (swap xs i j) ys) : Moves n xs ys

theorem Moves.trans (p : Moves n xs ys) (q : Moves n ys zs) : Moves n xs zs := by
  induction p with
  | same => exact q
  | next a b _ ih => exact .next a b (ih q)

theorem Moves.extend (p : Moves n xs ys) (larger : n ≤ m) : Moves m xs ys := by
  induction p with
  | same => exact .same
  | next a b _ ih => exact .next (by omega) (by omega) ih

/-- Exact slot permutation, with inverse and an unchanged exterior. -/
def Permutation (n : Nat) (xs ys : Sequence α) :=
  ∃ f g : Nat → Nat, (∀ i, f (g i) = i) ∧ (∀ i, g (f i) = i) ∧
    (∀ i, i < n → f i < n) ∧ (∀ i, n ≤ i → f i = i) ∧ ∀ i, ys i = xs (f i)

theorem Moves.permutation (p : Moves n xs ys) : Permutation n xs ys := by
  induction p with
  | same => exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ h => h,fun _ _ => rfl,fun _ => rfl⟩
  | @next a b _ _ lo hi _ ih =>
    obtain ⟨f,g,fg,gf,l,r,h⟩ := ih
    refine ⟨exchange a b ∘ f,g ∘ exchange a b,?_,?_,?_,?_,h⟩
    · intro i; simp [Function.comp_def,fg]
    · intro i; simp [Function.comp_def,gf]
    · exact fun i bound => exchange_inside lo hi (l i bound)
    · intro i bound
      simp only [Function.comp_apply,r i bound]
      exact exchange_outside lo hi bound

theorem Moves.outside (p : Moves n xs ys) (out : n ≤ i) : ys i = xs i := by
  obtain ⟨_,_,_,_,_,fix_,same⟩ := p.permutation
  rw [same,fix_ _ out]

/-- Sequence relative to the first position of a subrange. -/
def shift (xs : Sequence α) (lo : Nat) (i : Nat) := xs (i+lo)

theorem shift_swap (xs : Sequence α) (lo i j : Nat) :
    shift (swap xs (i+lo) (j+lo)) lo = swap (shift xs lo) i j := by
  funext k
  by_cases left : k = i
  · subst k; simp [shift]
  by_cases right : k = j
  · subst k; simp [shift]
  rw [swap_away left right]
  unfold shift
  exact swap_away (by omega) (by omega)

def Within (lo hi i : Nat) := lo ≤ i ∧ i < hi

def Before (xs ys : Sequence α) (lo : Nat) := ∀ i, i < lo → xs i = ys i

theorem Before.refl : Before xs xs lo := fun _ _ => rfl

theorem Before.eq (h : Before xs ys lo) (same : shift xs lo = shift ys lo) : xs = ys := by
  funext i
  by_cases low : i < lo
  · exact h i low
  simpa [shift,show i-lo+lo = i by omega] using congrFun same (i-lo)

theorem Before.swap {xs ys : Sequence α} (h : Before xs ys lo) (a : lo ≤ i) (b : lo ≤ j) :
    Before (swap xs i j) ys lo := by
  intro k small
  rw [swap_away (by omega) (by omega),h k small]

/-- Whole-object exchanges in a half-open subrange, with absolute indices. -/
inductive Edits {α : Type} (lo hi : Nat) : Sequence α → Sequence α → Prop
  | same : Edits lo hi xs xs
  | next (a : Within lo hi i) (b : Within lo hi j) (rest : Edits lo hi (swap xs i j) ys) : Edits lo hi xs ys

theorem Edits.trans (a : Edits lo hi xs ys) (b : Edits lo hi ys zs) : Edits lo hi xs zs := by
  induction a with
  | same => exact b
  | next x y _ ih => exact .next x y (ih b)

theorem Edits.one (a : Within lo hi i) (b : Within lo hi j) : Edits lo hi xs (swap xs i j) := .next a b .same

theorem Edits.moves (e : Edits lo hi xs ys) : Moves hi xs ys := by
  induction e with
  | same => exact .same
  | next x y _ ih => exact .next x.2 y.2 ih

theorem Edits.extend (e : Edits lo hi xs ys) (low : a ≤ lo) (high : hi ≤ b) : Edits a b xs ys := by
  induction e with
  | same => exact .same
  | next x y _ ih =>
    unfold Within at *
    exact .next ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ih

theorem Edits.outside (e : Edits lo hi xs ys) (out : ¬Within lo hi k) : ys k = xs k := by
  induction e with
  | same => rfl
  | next x y _ ih => exact ih.trans (swap_away (fun eq => out (eq ▸ x)) (fun eq => out (eq ▸ y)))

theorem Edits.every {xs ys : Sequence α} (e : Edits lo hi xs ys) (p : α → Prop) (h : ∀ i, Within lo hi i → p (xs i)) :
    ∀ i, Within lo hi i → p (ys i) := by
  induction e with
  | same => exact h
  | next x y _ ih =>
    apply ih
    intro k range
    apply h
    unfold exchange
    split <;> first | assumption | split <;> assumption

theorem Edits.lift (changed : Moves n (shift xs lo) (shift ys lo)) (prefix_ : Before xs ys lo) :
    Edits lo (n+lo) xs ys := by
  generalize from_ : shift xs lo = left at changed
  generalize to_ : shift ys lo = right at changed
  induction changed generalizing xs with
  | same => rw [prefix_.eq (from_.trans to_.symm)]; exact .same
  | @next i j _ _ a b rest ih =>
    refine .next (i := i+lo) (j := j+lo) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ?_
    exact ih (prefix_.swap (by omega) (by omega)) (by rw [shift_swap,from_]) to_

def OrderedRange (ord : Order α) (lo hi : Nat) (xs : Sequence α) :=
  ∀ i j, lo ≤ i → i ≤ j → j < hi → ord.le (xs i) (xs j)

theorem OrderedRange.of_shift (sorted : Sorted o (shift xs lo) n) : OrderedRange o lo (n+lo) xs := by
  intro i j hit le below
  simpa only [shift,show i-lo+lo = i by omega,show j-lo+lo = j by omega] using
    sorted (i-lo) (j-lo) (by omega) (by omega)

theorem OrderedRange.small (few : hi ≤ lo+1) : OrderedRange o lo hi xs := by
  intro i j hit le below
  have : i = j := by omega
  subst j
  exact o.refl _

theorem OrderedRange.all (h : OrderedRange o 0 n xs) : Sorted o xs n :=
  fun i j le bound => h i j (Nat.zero_le _) le bound

structure ResultRange (ord : Order α) (lo hi : Nat) (xs : Sequence α) (ok : Bool) (ys : Sequence α) : Prop where
  edits : Edits lo hi xs ys
  sorted : ok = true → OrderedRange ord lo hi ys

theorem ResultRange.refused (edits : Edits lo hi xs ys) : ResultRange o lo hi xs false ys :=
  ⟨edits,by simp⟩

theorem ResultRange.small (low : hi ≤ lo+1) : ResultRange o lo hi xs true xs :=
  ⟨.same,fun _ => .small low⟩

theorem ResultRange.before (h : ResultRange o lo hi ys ok zs) (edits : Edits lo hi xs ys) :
    ResultRange o lo hi xs ok zs := ⟨edits.trans h.edits,h.sorted⟩

end ViveProofs.Libraries.IndexedSort
