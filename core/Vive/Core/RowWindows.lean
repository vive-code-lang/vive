-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.ByteRanges.RowWindows

/-- Both endpoint windows of a signed-pitch grid fit in the backing view.
    Distances use natural products, including for the most negative pitch. -/
abbrev Fits (extent origin width pitch rows : UInt64) : Prop :=
  width = 0 ∨ rows = 0 ∨
  (origin.toNat + width.toNat ≤ extent.toNat ∧
    if pitch.toNat < 2^63 then
      origin.toNat + (rows.toNat - 1) * pitch.toNat + width.toNat ≤ extent.toNat
    else (rows.toNat - 1) * (-pitch).toNat ≤ origin.toNat)

/-- Select a member of a checked grid. Empty rows use the backing pointer
    without any offset arithmetic. -/
def offset? (extent origin width pitch rows index : UInt64) : Option UInt64 :=
  if index < rows ∧ Fits extent origin width pitch rows then
    some (if width = 0 then 0 else origin + index * pitch)
  else none

private theorem product_le_iff (x y room : UInt64) :
    (IR.Bin.mulHi.eval x y = 0 ∧ x*y ≤ room) ↔ x.toNat*y.toNat ≤ room.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have bound := Nat.mul_le_mul (show x.toNat ≤ 2^64-1 by omega) (show y.toNat ≤ 2^64-1 by omega)
  have small := room.toNat_lt
  simp only [IR.Bin.eval, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
    UInt64.toNat_mul, UInt64.toNat_zero]
  omega

private theorem nonnegative_iff (pitch : UInt64) :
    (pitch >>> 63 = 0) ↔ pitch.toNat < 2^63 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change pitch.toNat / 2^63 = 0 ↔ pitch.toNat < 2^63
  omega

/-- The native preflight compares the two-word product to the available
    distance from the initial row. It accepts exactly the mathematical grid. -/
theorem guard_agrees (extent origin width pitch rows : UInt64) :
    (width = 0 ∨ rows = 0 ∨
      (width ≤ extent ∧ origin ≤ extent-width ∧
        let step := if pitch >>> 63 = 0 then pitch else -pitch
        let room := if pitch >>> 63 = 0 then extent-width-origin else origin
        IR.Bin.mulHi.eval (rows-1) step = 0 ∧ (rows-1)*step ≤ room)) ↔
      Fits extent origin width pitch rows := by
  by_cases noRows : rows = 0
  · simp [Fits,noRows]
  by_cases noCols : width = 0
  · simp [Fits,noCols]
  have h : rows.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using noRows
  have pos : (1 : UInt64) ≤ rows := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ rows.toNat; omega)
  simp only [Fits, noRows, noCols, false_or, nonnegative_iff, product_le_iff,
    UInt64.toNat_sub_of_le _ _ pos,UInt64.toNat_one]
  have := extent.toNat_lt
  have := origin.toNat_lt
  have := width.toNat_lt
  by_cases forward : pitch.toNat < 2^63 <;>
    simp only [forward,if_true,if_false,UInt64.le_iff_toNat_le,UInt64.toNat_sub] <;> omega

/-- The native wrapping multiply-add gives the exact physical offset of
    each member, and the complete row fits there. -/
theorem member_exact {extent origin width pitch rows index : UInt64}
    (nonempty : width ≠ 0) (fits : Fits extent origin width pitch rows) (member : index < rows) :
    let atByte := (origin + index * pitch).toNat
    atByte + width.toNat ≤ extent.toNat ∧
      if pitch.toNat < 2^63 then atByte = origin.toNat + index.toNat * pitch.toNat
      else atByte + index.toNat * (-pitch).toNat = origin.toNat := by
  rcases fits with empty | empty | ⟨first,last⟩
  · contradiction
  · simp [empty] at member
  have inside := UInt64.lt_iff_toNat_lt.mp member
  have lap : index.toNat ≤ rows.toNat - 1 := by omega
  have limit := extent.toNat_lt
  dsimp only
  by_cases forward : pitch.toNat < 2^63
  · rw [if_pos forward] at last ⊢
    have travel := Nat.mul_le_mul_right pitch.toNat lap
    have prod : index.toNat * pitch.toNat < 2^64 := by omega
    have sum : origin.toNat + index.toNat * pitch.toNat < 2^64 := by omega
    rw [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt prod,Nat.mod_eq_of_lt sum]
    omega
  · rw [if_neg forward] at last ⊢
    have travel := Nat.mul_le_mul_right (-pitch).toNat lap
    have prod : index.toNat * (-pitch).toNat < 2^64 := by omega
    have exactProd : (index * (-pitch)).toNat = index.toNat * (-pitch).toNat := by
      rw [UInt64.toNat_mul,Nat.mod_eq_of_lt prod]
    have bounded : index * (-pitch) ≤ origin := UInt64.le_iff_toNat_le.mpr (by omega)
    have back : origin + index * pitch = origin - index * (-pitch) := by
      rw [UInt64.sub_eq_add_neg,UInt64.mul_neg,UInt64.neg_neg]
    rw [back,UInt64.toNat_sub_of_le _ _ bounded,exactProd]
    omega

theorem offset_within {extent origin width pitch rows index atByte : UInt64}
    (selected : offset? extent origin width pitch rows index = some atByte) :
    atByte.toNat + width.toNat ≤ extent.toNat := by
  unfold offset? at selected
  split at selected
  next valid =>
    cases selected
    split
    next empty => simp [empty]
    next nonempty => exact (member_exact nonempty valid.2 valid.1).1
  next => contradiction

end Vive.Core.ByteRanges.RowWindows
