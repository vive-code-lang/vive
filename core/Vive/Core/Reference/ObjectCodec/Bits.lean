-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object

namespace Vive.Core.Reference.ObjectCodec
/-- Byte positions are in increasing significance order. -/
def lane (v : UInt64) (i : Nat) := (v >>> (8 * i).toUInt64).toUInt8

def place (x : UInt8) (i : Nat) := x.toUInt64 <<< (8 * i).toUInt64

def word (byte : Nat → UInt8) (n : Nat) :=
  (List.range n).foldl (fun v i => v ||| place (byte i) i) 0

def low (v : UInt64) (n : Nat) := UInt64.ofBitVec ((v.toBitVec.setWidth (8 * n)).setWidth 64)

theorem low_nat (v : UInt64) (n : Nat) : (low v n).toNat = v.toNat % 2 ^ (8 * n) := by
  change ((v.toBitVec.setWidth (8 * n)).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) (UInt64.toNat_lt _))

private theorem amount {i : Nat} (h : i < 8) : ((8 * i).toUInt64.toBitVec % 64).toNat = 8 * i := by
  rw [BitVec.toNat_umod, UInt64.toNat_toBitVec]
  change (8 * i % 2 ^ 64) % 64 = _
  omega

private theorem piece {v : UInt64} (pos : i < 8) (bit : j < 64) :
    (place (lane v i) i).toBitVec.getLsbD j =
      (decide (8 * i ≤ j ∧ j < 8 * i + 8) && v.toBitVec.getLsbD j) := by
  simp only [place, lane, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
    amount pos, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases lo : 8 * i ≤ j
  · have diff : j - 8 * i < 64 := by omega
    have sum : 8 * i + (j - 8 * i) = j := by omega
    have len : (j - 8 * i < 8) = (j < 8 * i + 8) := propext (by omega)
    simp [lo, Nat.not_lt.mpr lo, bit, diff, sum, len]
  · simp [lo, show j < 8 * i by omega]

private theorem bitwise (v : UInt64) (n : Nat) (count : n ≤ 8) (bit : j < 64) :
    (word (lane v) n).toBitVec.getLsbD j = (decide (j < 8 * n) && v.toBitVec.getLsbD j) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have more : word (lane v) (n+1) = word (lane v) n ||| place (lane v n) n := by simp [word, List.range_succ]
    rw [more, UInt64.toBitVec_or, BitVec.getLsbD_or, ih (by omega), piece (by omega) bit]
    by_cases lo : j < 8 * n
    · simp [lo, show ¬8*n ≤ j by omega, show j < 8*(n+1) by omega]
    · simp [lo, show 8*n ≤ j by omega, Nat.mul_add]

/-- Unpacking any prefix of a word and gathering it again produces
    exactly the low bits carried by those bytes. -/
theorem joined (v : UInt64) (n : Nat) (count : n ≤ 8) : word (lane v) n = low v n := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro bit h
  rw [bitwise v n count h]
  simp [low, BitVec.getLsbD_setWidth, h]

private theorem lane_or (a b : UInt64) (i : Nat) : lane (a ||| b) i = lane a i ||| lane b i := by
  apply UInt8.toBitVec_inj.mp
  simp only [lane, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt8.toBitVec_or]
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  simp [BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, h, ← BitVec.getLsbD_eq_getElem]

private theorem one (x : UInt8) (hi : i < 8) (hj : j < 8) : lane (place x i) j = if i = j then x else 0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k bit
  simp only [place, lane, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', amount hi, amount hj,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have end_ : 8 * j + k < 64 := by omega
  by_cases eq : i = j
  · subst i
    simp [bit, end_, Nat.add_sub_cancel_left, show k < 64 by omega]
  · by_cases lt : j < i
    · simp [eq, show 8*j+k < 8*i by omega]
    · have far : x.toBitVec.getLsbD (8*j+k - 8*i) = false := by simp [show 8 ≤ 8*j+k-8*i by omega]
      simp [eq, far]

theorem unpack (byte : Nat → UInt8) (n : Nat) (count : n ≤ 8) (idx : i < 8) :
    lane (word byte n) i = if i < n then byte i else 0 := by
  induction n with
  | zero => simp [lane, word]
  | succ n ih =>
    have more : word byte (n+1) = word byte n ||| place (byte n) n := by simp [word, List.range_succ]
    rw [more, lane_or, one _ (by omega) idx, ih (by omega)]
    by_cases equal : n = i
    · subst n; simp
    · have eq : (i < n + 1) = (i < n) := propext (by omega)
      simp [eq, equal]

theorem lane_low (v : UInt64) (small : n ≤ 8) (index : i < n) : lane (low v n) i = lane v i := by
  rw [← joined _ _ small, unpack _ _ small (by omega), if_pos index]

end Vive.Core.Reference.ObjectCodec
