-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.FieldSlice

/-- A physical octet sequence, least significant octet first. -/
def packLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * packLE bs

theorem pack_lt (bs : List UInt8) : packLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have octet : b.toNat < 256 := b.toNat_lt_size
    simp only [packLE, List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ bs.length) 256]
    omega

theorem pack_append (left right : List UInt8) :
    packLE (left ++ right) = packLE left + 256 ^ left.length * packLE right := by
  induction left with
  | nil => simp [packLE]
  | cons b bs ih =>
    simp only [List.cons_append, packLE, List.length_cons, Nat.pow_succ, ih, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ bs.length) 256, Nat.mul_assoc, Nat.add_assoc]

private theorem split (xs : List UInt8) (h : k ≤ xs.length) :
    packLE xs = packLE (xs.take k) + 256^k * packLE (xs.drop k) := by
  have e := pack_append (xs.take k) (xs.drop k)
  simpa [List.length_take_of_le h] using e

private theorem take_lt (xs : List UInt8) (h : k ≤ xs.length) :
    packLE (xs.take k) < 256^k := by
  simpa [List.length_take_of_le h] using pack_lt (xs.take k)

theorem pack_drop (xs : List UInt8) (h : k ≤ xs.length) :
    packLE xs / 256^k = packLE (xs.drop k) := by
  rw [split xs h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (take_lt xs h), Nat.zero_add]

theorem pack_take (xs : List UInt8) (h : k ≤ xs.length) :
    packLE xs % 256^k = packLE (xs.take k) := by
  rw [split xs h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (take_lt xs h)]

end Vive.Core.FieldSlice
