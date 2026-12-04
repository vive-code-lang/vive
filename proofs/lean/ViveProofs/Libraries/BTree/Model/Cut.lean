-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Arena

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

structure Query (v : Arena) where
  needle : Value
  valid : v.projection.Ready needle
  exclusive : UInt64
  reverse : UInt64

namespace Query

variable {v : Arena} (q : Query v)

/-- Crossing from a lower to an upper bound changes the side to
    which an equal key belongs. Any nonzero flag selects its mode. -/
abbrev equalLeft := (q.exclusive ≠ 0 ∧ q.reverse = 0) ∨ (q.exclusive = 0 ∧ q.reverse ≠ 0)

def left (i : Nat) := if q.equalLeft then v.order.le (v.key i) q.needle else ¬v.order.le q.needle (v.key i)

theorem lower (le : i ≤ j) (bound : j < v.n) (h : q.left j) : q.left i := by
  have sorted := v.toStore.sorted le bound
  by_cases eq : q.equalLeft <;> simp only [left,eq,↓reduceIte] at h ⊢
  · exact v.order.trans sorted h
  · exact fun bad => h (v.order.trans bad sorted)

def Cut (k : Nat) := k ≤ v.n ∧ ∀ i, i < v.n → (i < k ↔ q.left i)

private theorem splitAt (n : Nat) (len : n ≤ v.n) : ∃ k, k ≤ n ∧ ∀ i, i < n → (i < k ↔ q.left i) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by omega⟩
  | succ n ih =>
    by_cases done : q.left n
    · exact ⟨n+1,Nat.le_refl _,fun i lt => ⟨fun _ => q.lower (by omega) len done,fun _ => lt⟩⟩
    obtain ⟨k,h,prior⟩ := ih (by omega)
    refine ⟨k,by omega,fun i low => ?_⟩
    by_cases last : i = n
    · subst i; simp [done,Nat.not_lt.mpr h]
    · exact prior i (by omega)

theorem exists_cut : ∃ k, q.Cut k := splitAt q v.n (Nat.le_refl _)

variable {q}

theorem Cut.unique (x : q.Cut k) (y : q.Cut l) : k = l := by
  rcases Nat.lt_trichotomy k l with lt | eq | gt
  · have h := Nat.lt_of_lt_of_le lt y.1
    have := (x.2 k h).mpr ((y.2 k h).mp lt)
    omega
  · exact eq
  · have h := Nat.lt_of_lt_of_le gt x.1
    have := (y.2 l h).mpr ((x.2 l h).mp gt)
    omega

private theorem low (le : v.order.le (v.key i) q.needle) (no : ¬v.order.le q.needle (v.key i)) : q.left i := by
  unfold left
  split <;> assumption

private theorem high (le : v.order.le q.needle (v.key i)) (no : ¬v.order.le (v.key i) q.needle) : ¬q.left i := by
  unfold left
  split
  · exact no
  · exact fun bad => bad le

theorem Cut.lt (h : q.Cut k) (inside : i < v.n) (tag : Rank v.order (v.key i) q.needle 0) : i < k :=
  (h.2 _ inside).mpr (low (tag.left.mp (by decide)) (fun le => tag.right.mpr le rfl))

theorem Cut.gt (h : q.Cut k) (inside : i < v.n) (tag : Rank v.order (v.key i) q.needle 2) : k ≤ i :=
  Nat.le_of_not_gt (fun bad => high (tag.right.mp (by decide)) (fun le => tag.left.mpr le rfl) ((h.2 _ inside).mp bad))

theorem Cut.tie (h : q.Cut k) (inside : i < v.n) (equal : v.Tied q.needle i) :
    k = if q.equalLeft then i+1 else i := by
  have start : i ≤ k := by
    apply Nat.le_of_not_gt
    intro less
    obtain ⟨a,b⟩ := v.ordered _ _ less inside
    have := (h.2 k (by omega)).mpr (low (v.order.trans a equal.1) (fun bad => b (v.order.trans equal.1 bad)))
    omega
  have stop : k ≤ i+1 := by
    apply Nat.le_of_not_gt
    intro less
    have pos := Nat.lt_of_lt_of_le less h.1
    obtain ⟨a,b⟩ := v.ordered i (i+1) (by omega) pos
    exact high (v.order.trans equal.2 a) (fun bad => b (v.order.trans bad equal.2)) ((h.2 _ pos).mp less)
  have side := h.2 i inside
  unfold left at side
  split <;> rename_i eq
  · rw [if_pos eq] at side
    have := side.mpr equal.1
    omega
  · rw [if_neg eq] at side
    have no := Nat.le_of_not_gt (fun lt => side.mp lt equal.2)
    omega

end Query

end ViveProofs.Libraries.BTree
