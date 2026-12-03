-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Plan

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- Compare original positions by their projected keys and break ties
    by their order in the source. -/
def original (ord : Order α) (xs : Sequence α) : Order Nat where
  le i j := ord.le (xs i) (xs j) ∧ (ord.le (xs j) (xs i) → i ≤ j)
  refl i := ⟨ord.refl _,fun _ => Nat.le_refl i⟩
  trans h g := ⟨ord.trans h.1 g.1,fun rev => Nat.le_trans (h.2 (ord.trans g.1 rev)) (g.2 (ord.trans rev h.1))⟩

structure Ordered (ord : Order α) (xs ys : Sequence α) (src : IndexMap) (n : Nat) : Prop where
  plan : Plan n src
  residents : ∀ i, i < n → ys i = xs (src i)
  sorted : Sorted ord ys n
  ties : ∀ i j, i < j → j < n → ord.le (ys j) (ys i) → src i < src j

theorem Ordered.of_indices (plan : Plan n src) (order : Sorted (original ord xs) src n)
    (residents : ∀ i, i < n → ys i = xs (src i)) : Ordered ord xs ys src n := by
  refine ⟨plan,residents,?_,?_⟩
  · intro i j h g
    rw [residents i (by omega),residents j g]
    exact (order i j h g).1
  · intro i j h g rev
    rw [residents i (by omega),residents j g] at rev
    have le := (order i j (by omega) g).2 rev
    have diff : src i ≠ src j := by
      intro same
      have := plan.unique i j (by omega) g same
      omega
    omega

def SortedStable (ord : Order α) (xs ys : Sequence α) (n : Nat) := ∃ src, Ordered ord xs ys src n

end ViveProofs.Libraries.Resident.Stable
