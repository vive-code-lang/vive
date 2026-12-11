-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout

/-! A packed field occupies one to eight octets of a 64-bit word. -/
namespace Vive.Core.ByteLayout

theorem width (l : ByteLayout) : 0 < l.bytes ∧ l.bytes ≤ 8 := by cases l <;> decide

theorem maxValue_bits (l : ByteLayout) : l.maxValue.toNat + 1 = 2^(8*l.bytes) := by
  cases l <;> decide

theorem maxValue_octets (l : ByteLayout) : l.maxValue.toNat + 1 = 256^l.bytes := by
  rw [maxValue_bits, Nat.pow_mul]

theorem shift_inside (l : ByteLayout) (inside : i < l.bytes) : l.shiftAt i + 8 ≤ 8*l.bytes := by
  unfold shiftAt
  split <;> omega

theorem valid_shift (l : ByteLayout) (inside : i < l.bytes) : l.shiftAt i < 64 := by
  have := l.shift_inside inside
  have := l.width
  omega

/-- Inserting a byte in its lane preserves the bound on a partially read field. -/
theorem insert_fits (l : ByteLayout) (byte : UInt8) (i : Nat) (inside : i < l.bytes)
    (ok : x ≤ l.maxValue) : (x ||| (byte.toUInt64 <<< (l.shiftAt i).toUInt64)) ≤ l.maxValue := by
  have room := l.shift_inside inside
  have count := l.valid_shift inside
  have shifted : (byte.toUInt64 <<< (l.shiftAt i).toUInt64).toNat < 2^(8*l.bytes) := by
    rw [UInt64.toNat_shiftLeft]
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    simp only [UInt8.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [show l.shiftAt i % 2^64 % 64 = l.shiftAt i by omega]
    calc
      _ < 2^8 * 2^(l.shiftAt i) := Nat.mul_lt_mul_of_pos_right byte.toNat_lt (Nat.two_pow_pos _)
      _ = 2^(8 + l.shiftAt i) := (Nat.pow_add ..).symm
      _ ≤ 2^(8*l.bytes) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt64.le_iff_toNat_le] at ok ⊢
  rw [UInt64.toNat_or]
  have size := l.maxValue_bits
  have := Nat.or_lt_two_pow (x := x.toNat) (by omega) shifted
  omega

end Vive.Core.ByteLayout
