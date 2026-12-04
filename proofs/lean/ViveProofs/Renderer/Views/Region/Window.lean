-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Window

/-!
For a consecutive stream, the exact extent test accounts for the last byte of every iteration, with an empty interval requiring no bytes.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive.C.Views.Region

private theorem offset {width last : UInt64} (positive : 0 < width.toNat) :
    last ≤ (-1) / width ↔ last.toNat * width.toNat < 2^64 := by
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_div,Nat.le_div_iff_mul_le positive]
  change (_ ≤ 18446744073709551615) ↔ _
  omega

private theorem enough {index length width : UInt64} :
    (!(index > length || length - index < width)) = true ↔ index.toNat + width.toNat ≤ length.toNat := by
  by_cases h : index ≤ length
  · have ge := UInt64.le_iff_toNat_le.mp h
    simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le length index h]
    omega
  · simp [UInt64.le_iff_toNat_le] at h
    simp [UInt64.lt_iff_toNat_lt,h]
    omega

theorem allows_iff (positive : 0 < width.toNat) (earlier : preceding.toNat ≤ last.toNat) :
    (Window.linear width).allows preceding last length = true ↔
      last.toNat * width.toNat + width.toNat ≤ length.toNat := by
  unfold Window.linear Window.allows
  simp only [Bool.and_eq_true,enough]
  have len := UInt64.toNat_lt length
  by_cases h : last ≤ (-1) / width
  · have exact_ := (offset positive).mp h
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,UInt64.lt_iff_toNat_lt,
      UInt64.toNat_div,UInt64.toNat_mul,Nat.mod_eq_of_lt exact_,Nat.mul_div_cancel _ positive,UInt64.toNat_one,Nat.div_one]
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_div] at h
    omega
  · have over : ¬ last.toNat * width.toNat < 2^64 := mt (offset positive).mpr h
    simp [UInt64.le_iff_toNat_le] at h
    simp [UInt64.lt_iff_toNat_lt,h]
    omega

theorem check_iff (positive : 0 < width.toNat) :
    (Window.linear width).check start limit length = true ↔
      limit.toNat ≤ start.toNat ∨ limit.toNat * width.toNat ≤ length.toNat := by
  unfold Window.check
  split
  · rename_i enter
    have h := UInt64.lt_iff_toNat_lt.mp enter
    have le : start ≤ limit := UInt64.le_iff_toNat_le.mpr (by omega)
    have one : (1:UInt64) ≤ limit := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    have left : (1:UInt64) ≤ limit - start := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le limit start le]; simp; omega)
    have prior : (limit - start - 1).toNat ≤ (limit - 1).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ left,UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_sub_of_le _ _ one]
      omega
    rw [allows_iff positive prior,← Nat.succ_mul]
    have n : (limit - 1).toNat.succ = limit.toNat := by rw [UInt64.toNat_sub_of_le _ _ one]; simp; omega
    rw [n]
    omega
  · rename_i empty
    rw [UInt64.lt_iff_toNat_lt] at empty
    exact iff_of_true rfl (.inl (by omega))

theorem iteration {index : UInt64} (positive : 0 < width.toNat) (admit : (Window.linear width).check start limit length)
    (entered : start.toNat ≤ index.toNat) (pending : index.toNat < limit.toNat) :
    (index * width).toNat = index.toNat * width.toNat ∧
      index.toNat * width.toNat + width.toNat ≤ length.toNat ∧
      (index+1).toNat = index.toNat+1 := by
  rcases (check_iff positive).mp admit with empty | extent
  · omega
  have below := Nat.mul_le_mul_right width.toNat pending
  rw [Nat.succ_mul] at below
  have len := UInt64.toNat_lt length
  have lim := UInt64.toNat_lt limit
  rw [UInt64.toNat_mul,UInt64.toNat_add,UInt64.toNat_one]
  refine ⟨Nat.mod_eq_of_lt (by omega),Nat.le_trans below extent,Nat.mod_eq_of_lt (by omega)⟩

end ViveProofs.Renderer.Views.Region
