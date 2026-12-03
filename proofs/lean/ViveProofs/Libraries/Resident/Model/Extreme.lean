-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Model.Selection
import ViveProofs.Libraries.Resident.Window

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

inductive Side where
  | minimum
  | maximum
  deriving DecidableEq

def Side.wanted : Side → UInt64
  | .minimum => 0
  | .maximum => 2

def Side.limit (n : Nat) : Side → Nat
  | .minimum => 0
  | .maximum => n-1

def Side.order (o : Order α) : Side → Order α
  | .minimum => o
  | .maximum => ⟨fun a b => o.le b a,o.refl,fun a b => o.trans b a⟩

def Side.preferred (which : Side) (tag : UInt64) (new old : Nat) := if tag = which.wanted then new else old

structure Extreme (which : Side) (o : Order α) (xs : Sequence α) (end_ index : Nat) : Prop where
  inside : index < end_
  best : ∀ i < end_, (which.order o).le (xs index) (xs i)

namespace Extreme
variable {which : Side} {o : Order α} {xs : Sequence α}

theorem start : Extreme which o xs 1 0 := by
  refine ⟨by omega,fun i hi => ?_⟩
  have eq : i = 0 := by omega
  subst i
  exact (which.order o).refl _

private theorem better (cmp : Three o x y tag) (choice : tag = which.wanted) : (which.order o).le x y := by
  cases which with
  | minimum => exact cmp.left (by rw [choice]; decide)
  | maximum => exact cmp.right (by rw [choice]; decide)

private theorem worse (cmp : Three o x y tag) (choice : tag ≠ which.wanted) : (which.order o).le y x := by
  cases which with
  | minimum => exact cmp.right choice
  | maximum => exact cmp.left choice

theorem step (h : Extreme which o xs n k) (cmp : Three o (xs n) (xs k) tag) :
    Extreme which o xs (n+1) (which.preferred tag n k) := by
  unfold Side.preferred
  split
  · rename_i eq
    refine ⟨by omega,fun i hi => ?_⟩
    by_cases inside : i < n
    · exact (which.order o).trans (better cmp eq) (h.best i inside)
    · have eq : i = n := by omega
      subst i
      exact (which.order o).refl _
  · rename_i ne
    refine ⟨Nat.lt_succ_of_lt h.inside,fun i hi => ?_⟩
    by_cases inside : i < n
    · exact h.best i inside
    · have eq : i = n := by omega
      subst i
      exact worse cmp ne

theorem selected (h : Extreme which o xs n k) :
    let r := which.limit n
    Selection o xs 0 r n true (swap xs r k) := by
  let r := which.limit n
  have key := h.inside
  have rank : r < n := by cases which <;> simp [r,Side.limit] <;> omega
  have best (i) (bound : i < n) : (which.order o).le (swap xs r k r) (swap xs r k i) := by
    rw [swap_left]
    exact h.best _ (exchange_inside rank key bound)
  refine ⟨.one ⟨by omega,rank⟩ ⟨by omega,key⟩,fun _ => ⟨⟨by omega,rank⟩,?_,?_⟩⟩
  · intro i _ lo
    cases which with
    | minimum => exact (Nat.not_lt_zero _ lo).elim
    | maximum => exact best i (Nat.lt_trans lo rank)
  · intro i lo hi
    cases which with
    | minimum => exact best i hi
    | maximum => change n-1 < i at lo; omega

end Extreme

end ViveProofs.Libraries.Resident
