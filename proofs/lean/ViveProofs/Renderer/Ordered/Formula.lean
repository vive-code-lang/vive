-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Formula
import ViveProofs.Renderer.Ordered.Count

/-! Division computes the last admitted lap. Its successor must fit
the capacity of the induction variable. This is precisely the final
mathematical position check in Core's trip computation. -/
namespace ViveProofs.Renderer.Ordered.Forward
open Vive.C.Scalar.Ordered
open Vive.C.Scalar.Ordered.Forward
open Vive.Core

private def eligible (n : Int) := 0 ≤ n && n < (UInt64.size : Int)

private def crossing (gap step : Int) :=
  if 0 < step then some ((gap.toNat-1)/step.toNat+1) else none

private def first (inclusive : Bool) (start limit step : Int) :=
  if inclusive then
    if ¬start ≤ limit then some 0 else crossing (limit-start+1) step
  else
    if ¬start < limit then some 0 else crossing (limit-start) step

private theorem unpack (inclusive : Bool) (start limit step : Nat) (stride : UInt64)
    (same : step = stride.toNat) :
    (ascent (cmp inclusive) stride).count? start limit = (do
      guard ((step : Int) != 0 && start < UInt64.size && limit < UInt64.size && eligible (↑start+0))
      let k ← first inclusive (↑start+0) limit step
      guard (eligible (↑start+0+k*step) && eligible ((↑start : Int)+k*step))
      return k) := by
  subst step
  cases inclusive <;> rfl

variable {start limit step : UInt64}

private theorem positive (h : step ≠ 0) : 0 < step.toNat := by
  have nonzero : step.toNat ≠ 0 := by intro hz; apply h; exact UInt64.toNat_inj.mp hz
  omega

private theorem difference {x y : UInt64} (le : y.toNat ≤ x.toNat) :
    (x-y).toNat = x.toNat-y.toNat := by
  have := x.toNat_lt
  rw [UInt64.toNat_sub]
  omega

private theorem first_exact (inclusive : Bool) (h : step ≠ 0) :
    first inclusive start.toNat limit.toNat step.toNat =
      some (if (cmp inclusive).eval start limit then (index inclusive start limit step).toNat+1 else 0) := by
  have nz : 0 < (step.toNat : Int) := by have := positive h; omega
  cases inclusive <;>
    simp [first,crossing,cmp,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,nz,index,UInt64.toNat_div]
  all_goals split <;> simp_all
  all_goals try (split <;> omega)
  all_goals apply congrArg (fun n : Nat => n / step.toNat)
  all_goals have le : start.toNat ≤ limit.toNat := by omega
  case false.isFalse =>
    have one : (1:UInt64).toNat ≤ (limit-start).toNat := by rw [difference le]; change 1 ≤ _; omega
    rw [difference one,difference le]
    rfl
  case true.isFalse => rw [difference le]; omega

private theorem size : UInt64.size = 2^64 := rfl
private theorem size_max : maximum.toNat = 2^64-1 := rfl

private theorem fits (n : Nat) (nz : step ≠ 0) :
    eligible ((start.toNat : Int) + n * step.toNat) = decide (n ≤ (capacity start step).toNat) := by
  have hi := start.toNat_lt
  have le : start.toNat ≤ maximum.toNat := by change _ ≤ 2^64-1; omega
  apply Bool.eq_iff_iff.mpr
  simp only [eligible, Bool.and_eq_true,decide_eq_true_eq,capacity,UInt64.toNat_div,difference le,
    Nat.le_div_iff_mul_le (positive nz), ←Int.natCast_mul]
  rw [size,size_max]
  omega

private theorem eligible_word (w : UInt64) : eligible w.toNat = true := by
  have := w.toNat_lt
  simp only [eligible,size,Bool.and_eq_true,decide_eq_true_eq]
  omega

private theorem finish (active : Bool) (a b : UInt64) :
    (do
      let k : Nat := if active then a.toNat+1 else 0
      guard (decide (k ≤ b.toNat))
      some k) = (if active then (if a < b then some (a+1) else none) else some 0).map UInt64.toNat := by
  have less (n m : Nat) : n+1 ≤ m ↔ n < m := by omega
  cases active <;> simp [guard,bind,Option.bind,UInt64.lt_iff_toNat_lt,less]
  by_cases h : a.toNat < b.toNat
  · have fits : a.toNat+1 < 2^64 := by have := b.toNat_lt; omega
    simp [h,Nat.mod_eq_of_lt fits]
  · simp [h]

theorem count_exact (inclusive : Bool) (nz : step ≠ 0) :
    (ascent (cmp inclusive) step).count? start.toNat limit.toNat =
      (count? inclusive start limit step).map UInt64.toNat := by
  have st : (step.toNat : Int) ≠ 0 := by have := positive nz; omega
  rw [unpack inclusive _ _ _ step rfl]
  have bound : start.toNat < UInt64.size ∧ limit.toNat < UInt64.size := ⟨start.toNat_lt,limit.toNat_lt⟩
  have nn : ((step.toNat : Int) != 0) = true := bne_iff_ne.mpr st
  simp only [Int.add_zero,eligible_word,bound.1,bound.2,nn,decide_true,Bool.and_true,
    first_exact inclusive nz,Bool.and_self, fits _ nz]
  exact finish ((cmp inclusive).eval start limit) (index inclusive start limit step) (capacity start step)

end ViveProofs.Renderer.Ordered.Forward
