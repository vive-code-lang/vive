-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Dense
import ViveProofs.Libraries.BTree.Relations.Model

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

/-- An output consumes one key or a tied pair. In a tie, the
    right binding wins and the whole displaced left pair is released. -/
inductive Emit (t : Trees) (i j : Nat) : Nat → Nat → Value → Value → Option Value → Prop where
  | left (live : i < t.a.n) (first : j < t.b.n → Before t.a.projection (t.a.key i) (t.b.key j)) :
      Emit t i j (i+1) j (t.a.key i) (t.a.value i) none
  | right (live : j < t.b.n) (first : i < t.a.n → Before t.a.projection (t.b.key j) (t.a.key i)) :
      Emit t i j i (j+1) (t.b.key j) (t.b.value j) none
  | tied (a : i < t.a.n) (b : j < t.b.n) (same : t.tied i j) :
      Emit t i j (i+1) (j+1) (t.b.key j) (t.b.value j) (some (t.a.pair i))

def disposed (item : Option Value) (m : Memory) := match item with
  | none => m
  | some x => release x m

structure Ahead (t : Trees) (i j : Nat) (key : Value) : Prop where
  left : ∀ k, i ≤ k → k < t.a.n → Before t.a.projection key (t.a.key k)
  right : ∀ k, j ≤ k → k < t.b.n → Before t.a.projection key (t.b.key k)

theorem Ahead.move (h : Ahead t i j k) (a : i ≤ l) (b : j ≤ r) : Ahead t l r k :=
  ⟨fun n le low => h.left n (Nat.le_trans a le) low,fun n le low => h.right n (Nat.le_trans b le) low⟩

namespace Emit

variable {t : Trees} (e : Emit t i j l r key val old)
include e

theorem grow (a : i ≤ t.a.n) (b : j ≤ t.b.n) : i ≤ l ∧ l ≤ t.a.n ∧ j ≤ r ∧ r ≤ t.b.n ∧ i+j < l+r := by
  cases e <;> omega

theorem valid : t.a.projection.Ready key := by
  cases e with
  | left live _ => exact t.a.valid i live
  | right live _ | tied _ live _ => rw [t.order]; exact t.b.valid j live

theorem prior (h : Ahead t i j x) : Before t.a.projection x key := by
  cases e with
  | left live _ => exact h.left i (Nat.le_refl i) live
  | right live _ | tied _ live _ => exact h.right j (Nat.le_refl j) live

theorem ahead : Ahead t l r key := by
  have left : ∀ k, i+1 ≤ k → k < t.a.n → Before t.a.projection (t.a.key i) (t.a.key k) := t.a.ordered i
  have right : ∀ k, j+1 ≤ k → k < t.b.n → Before t.a.projection (t.b.key j) (t.b.key k) := by
    rw [t.order];exact t.b.ordered j
  cases e with
  | left _ first =>
    refine ⟨left,fun k le live => ?_⟩
    have low := first (Nat.lt_of_le_of_lt le live)
    by_cases eq : k=j
    · subst k; exact low
    exact low.trans (right k (by omega) live)
  | right _ first =>
    refine ⟨fun k le live => ?_,right⟩
    have low := first (Nat.lt_of_le_of_lt le live)
    by_cases eq : k=i
    · subst k; exact low
    exact low.trans (left k (by omega) live)
  | tied _ _ same =>
    refine ⟨fun k le live => ?_,right⟩
    have low := left k le live
    exact ⟨t.a.order.trans same.2 low.1,fun h => low.2 (t.a.order.trans h same.2)⟩

end Emit

end ViveProofs.Libraries.BTree.Append
