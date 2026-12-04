-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Permutation

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Stable

def count (d : Nat → Nat) (i b : Nat) := total (fun k => if d k = b then 1 else 0) i

def below (d : Nat → Nat) (n b : Nat) := total (fun k => if d k < b then 1 else 0) n

@[simp] theorem count_zero : count d 0 b = 0 := rfl

theorem count_step : count d (i+1) b = count d i b + if d i = b then 1 else 0 := rfl

theorem count_le (d : Nat → Nat) (n b : Nat) : count d n b ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [count_step]; split <;> omega

theorem below_le (d : Nat → Nat) (n b : Nat) : below d n b ≤ n := by
  unfold below
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total]; split <;> omega

@[simp] theorem below_zero : below d n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change below d n 0 + _ = _
    simp [ih]

theorem below_step : below d n (b+1) = below d n b + count d n b := by
  unfold below count
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih]
    split <;> split <;> split <;> omega

theorem below_mono (d : Nat → Nat) (n : Nat) (bound : a ≤ b) : below d n a ≤ below d n b := by
  unfold below
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    split <;> split <;> omega

/-- Next location to fill for digit b after scanning i source indices. -/
def cursor (d : Nat → Nat) (n : Nat) (src : IndexMap) (i b : Nat) :=
  below d n b + count (d ∘ src) i b

theorem cursor_step : cursor d n src (i+1) b = cursor d n src i b + if d (src i) = b then 1 else 0 := by
  simp only [cursor,count_step,Function.comp_apply,Nat.add_assoc]

theorem cursor_mono (d : Nat → Nat) (n : Nat) (src : IndexMap) (b : Nat) (bound : i ≤ j) :
    cursor d n src i b ≤ cursor d n src j b := Nat.add_le_add_left (total.mono _ bound) _

theorem cursor_end (p : Plan n src) : cursor d n src n b = below d n (b+1) := by
  have counts := p.sum (fun k => if d k = b then 1 else 0)
  change count (d ∘ src) n b = count d n b at counts
  rw [cursor,counts,below_step]

def destination (d : Nat → Nat) (n : Nat) (src : IndexMap) (i : Nat) := cursor d n src i (d (src i))

theorem interval (p : Plan n src) (low : i < n) :
    below d n (d (src i)) ≤ destination d n src i ∧ destination d n src i < below d n (d (src i)+1) := by
  refine ⟨Nat.le_add_right ..,?_⟩
  have next := cursor_mono d n src (d (src i)) (show i+1 ≤ n from low)
  rw [cursor_step,if_pos rfl,cursor_end p] at next
  exact next

theorem first_digit (p : Plan n src) (a : i < n) (b : j < n) (less : d (src i) < d (src j)) :
    destination d n src i < destination d n src j :=
  Nat.lt_of_lt_of_le (interval p a).2 (Nat.le_trans (below_mono _ _ less) (interval p b).1)

theorem same_digit (lt : i < j) (same : d (src i) = d (src j)) :
    destination d n src i < destination d n src j := by
  unfold destination
  rw [←same]
  have next := cursor_mono d n src (d (src i)) (show i+1 ≤ j from lt)
  rw [cursor_step,if_pos rfl] at next
  exact next

theorem location_iff (p : Plan n src) (a : i < n) (b : j < n) :
    destination d n src i ≤ destination d n src j ↔
      d (src i) < d (src j) ∨ (d (src i) = d (src j) ∧ i ≤ j) := by
  rcases Nat.lt_trichotomy (d (src i)) (d (src j)) with lo | eq | hi
  · have := first_digit p a b lo; omega
  · rcases Nat.lt_trichotomy i j with lt | same | gt
    · have := same_digit (n:=n) lt eq; omega
    · subst j; simp
    · have := same_digit (n:=n) gt eq.symm; omega
  · have := first_digit p b a hi; omega

theorem destinations (p : Plan n src) : Plan n (destination d n src) := by
  constructor
  · intro i h
    exact Nat.lt_of_lt_of_le (interval p h).2 (below_le ..)
  · intro i j a b eq
    have := (location_iff p a b).1 (Nat.le_of_eq eq)
    have := (location_iff p b a).1 (Nat.le_of_eq eq.symm)
    omega

end ViveProofs.Libraries.Resident.Cached.Radix
