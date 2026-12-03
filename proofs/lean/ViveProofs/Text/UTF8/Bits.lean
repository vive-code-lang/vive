-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Encoding

/-! Arithmetic interpretation of the bit tests and payload extraction in
    String.utf8DecodeChar?. A continuation contributes a base-64 digit. -/
namespace ViveProofs.Text.UTF8

theorem headers (b : UInt8) :
    (b &&& 0x80 = 0 ↔ b.toNat < 128) ∧
    (b &&& 0xe0 = 0xc0 ↔ 192 ≤ b.toNat ∧ b.toNat < 224) ∧
    (b &&& 0xf0 = 0xe0 ↔ 224 ≤ b.toNat ∧ b.toNat < 240) ∧
    (b &&& 0xf8 = 0xf0 ↔ 240 ≤ b.toNat ∧ b.toNat < 248) ∧
    (b &&& 0xc0 = 0x80 ↔ 128 ≤ b.toNat ∧ b.toNat < 192) := by
  rw [←UInt8.ofFin_toFin b]
  generalize b.toFin = i
  revert i
  decide +kernel

private theorem bits (b : UInt8) :
    (b &&& 0x3f).toNat = b.toNat % 64 ∧ (b &&& 0x1f).toNat = b.toNat % 32 ∧
    (b &&& 0x0f).toNat = b.toNat % 16 ∧ (b &&& 0x07).toNat = b.toNat % 8 := by
  simp only [UInt8.toNat_and]
  exact ⟨Nat.and_two_pow_sub_one_eq_mod _ 6, Nat.and_two_pow_sub_one_eq_mod _ 5,
    Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 3⟩

private theorem shift (hi : UInt8) (lo n : UInt32) (small : n.toNat ≤ 18) (fits : lo.toNat < 2 ^ n.toNat) :
    ((hi.toUInt32 <<< n) ||| lo).toNat = hi.toNat * 2 ^ n.toNat + lo.toNat := by
  have bound : hi.toNat * 2 ^ n.toNat < 2^32 := by
    have h := Nat.mul_le_mul (Nat.le_of_lt hi.toNat_lt) (Nat.pow_le_pow_right (n := 2) (by decide) small)
    omega
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n.toNat < 32 by omega), Nat.mod_eq_of_lt bound, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt fits]

private theorem pair (a b : UInt8) :
    (a.toUInt32 <<< 6 ||| (b &&& 63).toUInt32).toNat = a.toNat * 64 + b.toNat % 64 := by
  rw [shift _ _ _ (by decide) (by rw [UInt8.toNat_toUInt32, (bits b).1]; change _ < 64; omega), UInt8.toNat_toUInt32, (bits b).1]
  rfl

theorem payload_two (a b : UInt8) :
    ((a &&& 31).toUInt32 <<< 6 ||| (b &&& 63).toUInt32).toNat =
      a.toNat % 32 * 64 + b.toNat % 64 := by simp only [pair, bits]

private theorem triple (a b c : UInt8) :
    (a.toUInt32 <<< 12 ||| (b &&& 63).toUInt32 <<< 6 ||| (c &&& 63).toUInt32).toNat =
      a.toNat * 4096 + b.toNat % 64 * 64 + c.toNat % 64 := by
  rw [UInt32.or_assoc, shift _ _ _ (by decide) (by rw [pair, (bits b).1]; change _ < 4096; omega), pair, (bits b).1]
  exact (Nat.add_assoc ..).symm

theorem payload_three (a b c : UInt8) :
    ((a &&& 15).toUInt32 <<< 12 ||| (b &&& 63).toUInt32 <<< 6 ||| (c &&& 63).toUInt32).toNat =
      a.toNat % 16 * 4096 + b.toNat % 64 * 64 + c.toNat % 64 := by simp only [triple, bits]

theorem payload_four (a b c d : UInt8) :
    ((a &&& 7).toUInt32 <<< 18 ||| (b &&& 63).toUInt32 <<< 12 |||
      (c &&& 63).toUInt32 <<< 6 ||| (d &&& 63).toUInt32).toNat =
      a.toNat % 8 * 262144 + b.toNat % 64 * 4096 + c.toNat % 64 * 64 + d.toNat % 64 := by
  rw [UInt32.or_assoc ((a &&& 7).toUInt32 <<< 18), UInt32.or_assoc ((a &&& 7).toUInt32 <<< 18),
    shift _ _ _ (by decide) (by rw [triple, (bits b).1]; change _ < 262144; omega), triple]
  simp only [bits, Nat.add_assoc]; rfl

end ViveProofs.Text.UTF8
