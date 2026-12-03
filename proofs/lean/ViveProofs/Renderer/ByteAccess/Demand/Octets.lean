-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Order

/-! The relation between demanded bits of an unsigned word and
    its eight little-endian significance lanes. -/
namespace ViveProofs.Renderer.ByteAccess.Demand
open Vive.Core

def octet (w : UInt64) (i : Nat) : UInt8 := (w >>> (8*i).toUInt64).toUInt8

private theorem small (h : i < 8) : (8*i).toUInt64.toNat % 64 = 8*i := by
  rw [UInt64.toNat_ofNat_of_lt' (by change 8*i < 2^64; omega),Nat.mod_eq_of_lt (by omega)]

theorem octet_nat (word : UInt64) (h : i < 8) : (octet word i).toNat = word.toNat / 256^i % 256 := by
  unfold octet
  rw [UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,small h,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem octet_and (a b : UInt64) (i : Nat) : octet (a &&& b) i = (octet a i &&& octet b i) := by
  rw [octet,UInt64.shiftRight_and,UInt64.toUInt8_and]
  rfl

private theorem unpack (word : UInt64) (h : i < 8) :
    (ByteIO.digits 8 word.toNat)[i]'(by simpa) = octet word i := by
  apply UInt8.toNat_inj.mp
  simp only [ByteIO.digits,List.getElem_ofFn,Nat.toUInt8,UInt8.toNat_ofNat',octet_nat word h]

theorem eq_of_octets (h : ∀ i < 8, octet a i = octet b i) : a = b := by
  have same : ByteIO.digits 8 a.toNat = ByteIO.digits 8 b.toNat := by
    apply List.ext_getElem (by simp)
    intro i left _
    have ok : i < 8 := by simpa using left
    rw [unpack a ok,unpack b ok,h i ok]
  change ByteIO.encode false 8 a.toNat = ByteIO.encode false 8 b.toNat at same
  have eq := congrArg (ByteIO.decode false) same
  rw [ByteIO.decode_encode,ByteIO.decode_encode] at eq
  change a.toNat % 2^64 = b.toNat % 2^64 at eq
  exact UInt64.toNat_inj.mp (by simpa [Nat.mod_eq_of_lt a.toNat_lt,Nat.mod_eq_of_lt b.toNat_lt] using eq)

private theorem bytePow (positive : n > 0) : 256 ∣ 256^n := by
  simpa using Nat.pow_dvd_pow 256 (m := 1) (n := n) positive

private theorem trim (value : Nat) (hi : i < 8) :
    (value % 256^8) / 256^i % 256 = value / 256^i % 256 := by
  have limit : 256^8 = 256^i * 256^(8-i) := by rw [←Nat.pow_add,show i+(8-i)=8 by omega]
  rw [limit,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (bytePow (by omega))]

/-- After shifting by a byte-aligned count, lower positions are zero
    and each higher surviving lane comes from its original index. -/
theorem shifted (word : UInt64) (lo : low < 8) (hi : i < 8) :
    octet (word <<< (8*low).toUInt64) i = if i < low then 0 else octet word (i-low) := by
  apply UInt8.toNat_inj.mp
  rw [octet_nat _ hi,UInt64.toNat_shiftLeft,small lo,Nat.shiftLeft_eq,Nat.pow_mul]
  change (word.toNat * 256^low % 256^8) / 256^i % 256 = _
  rw [trim _ hi]
  split
  · rename_i lt
    rw [←Nat.pow_sub_mul_pow 256 (Nat.le_of_lt lt),←Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (bytePow (by omega)) _)
  · rename_i ge
    rw [octet_nat _ (by omega),←Nat.pow_sub_mul_pow 256 (show low ≤ i by omega),
      Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]

theorem high (w : UInt64) (h : i < 8) (past : w.toNat < 256^i) : octet w i = 0 := by
  apply UInt8.toNat_inj.mp
  rw [octet_nat w h,Nat.div_eq_of_lt past]
  rfl

private theorem low (word : UInt64) : (word &&& 255) = word.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,UInt8.toNat_toUInt64,UInt64.toNat_toUInt8]
  exact Nat.and_two_pow_sub_one_eq_mod word.toNat 8

theorem needed (mask : UInt64) (i : Nat) :
    ((mask >>> (i*8).toUInt64) &&& 255 != 0) = true ↔ octet mask i ≠ 0 := by
  rw [Nat.mul_comm i,low,bne_iff_ne]
  change (octet mask i).toUInt64 ≠ (0 : UInt8).toUInt64 ↔ _
  simp only [ne_eq,UInt8.toUInt64_inj]

end ViveProofs.Renderer.ByteAccess.Demand
