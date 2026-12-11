-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.Overlap

/-! The clang shortcut in vv_byte_ranges_overlap. The low-bit tests
    mean the two bases are multiples of the same power-of-two extent.
    For such intervals overlap is equivalent to pointer equality. -/
namespace Vive.C.Views.Runtime
open Core.ByteRanges

def aligned (a b : View) :=
  a.size == b.size && (a.size &&& (a.size-1)) == 0 && ((a.base ||| b.base) &&& (a.size-1)) == 0

private theorem power (n : Nat) (pos : n > 0) (bits : n &&& (n-1) = 0) : ∃ k, n = 2^k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have high : (n/2) &&& ((n-1)/2) = 0 := by rw [←Nat.and_div_two,bits]
    by_cases odd : n % 2 = 1
    · rw [show (n-1)/2 = n/2 by omega,Nat.and_self] at high
      exact ⟨0,by omega⟩
    · rw [show (n-1)/2 = n/2-1 by omega] at high
      obtain ⟨k,e⟩ := ih (n/2) (by omega) (by omega) high
      exact ⟨k+1,by rw [Nat.pow_succ,←e]; omega⟩

private theorem multiple (x w : Nat) (pow : ∃ k, w = 2^k) (clear : x &&& (w-1) = 0) : x = w*(x/w) := by
  obtain ⟨k,rfl⟩ := pow
  rw [Nat.and_two_pow_sub_one_eq_mod] at clear
  simpa [clear] using (Nat.mod_add_div x (2^k)).symm

private theorem both (x y mask : Nat) (clear : (x ||| y) &&& mask = 0) : x &&& mask = 0 ∧ y &&& mask = 0 := by
  rw [Nat.and_comm,Nat.and_or_distrib_left,Nat.and_comm mask x,Nat.and_comm mask y] at clear
  have left := Nat.left_le_or (n := x &&& mask) (m := y &&& mask)
  have right := Nat.right_le_or (n := x &&& mask) (m := y &&& mask)
  omega

theorem aligned_eq (a b : View) (va : valid a) (vb : valid b) (active : a.size ≠ 0) (peers : aligned a b) :
    (a.base == b.base) = overlapOffset a b := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq] at peers
  obtain ⟨⟨eq,pow⟩,bases⟩ := peers
  have pos : 0 < a.size.toNat := by
    have n : a.size.toNat ≠ 0 := by simpa [←UInt64.toNat_inj] using active
    omega
  have one : 1 ≤ a.size := UInt64.le_iff_toNat_le.mpr pos
  have mask : (a.size-1).toNat = a.size.toNat-1 := by rw [UInt64.toNat_sub_of_le _ _ one]; rfl
  have sizes : ∃ k, a.size.toNat = 2^k := power _ pos (by
    simpa only [UInt64.toNat_and,mask,UInt64.toNat_zero] using congrArg UInt64.toNat pow)
  obtain ⟨x,y⟩ := both a.base.toNat b.base.toNat (a.size.toNat-1) (by
    simpa only [UInt64.toNat_and,UInt64.toNat_or,mask,UInt64.toNat_zero] using congrArg UInt64.toNat bases)
  have test := overlapOffset_aligned a b va vb _ _ _ pos rfl (congrArg UInt64.toNat eq.symm)
    (multiple _ _ sizes x) (multiple _ _ sizes y)
  apply Bool.eq_iff_iff.mpr
  simpa using (not_congr test).symm

end Vive.C.Views.Runtime
