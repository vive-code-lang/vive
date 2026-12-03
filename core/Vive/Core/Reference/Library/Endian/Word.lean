-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Order

/-! The reference shifts, byte mask and bitwise union implement
    division, remainder and concatenation of base-256 digits.
    Bounded reads satisfy the emitted checked-shift guards. -/
namespace Vive.Core.Reference.Library.Endian

def maxWord : UInt64 := 18446744073709551615
def quotient (v : UInt64) (i : Nat) := v.toNat / radix i
def remaining (v : UInt64) (i : Nat) := (quotient v i).toUInt64
def byte (v : UInt64) (i : Nat) := digit v.toNat i
def assembled (s : Format) (f : Octets) (i : Nat) := (decode s f i).toUInt64

theorem quotient_fit (x : UInt64) (i) : quotient x i < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.toNat_lt
@[simp] theorem rem_nat (x : UInt64) (i) : (remaining x i).toNat = quotient x i := UInt64.toNat_ofNat_of_lt' (quotient_fit ..)
@[simp] theorem initial (x : UInt64) : remaining x 0 = x := by simp [remaining,quotient,radix]
theorem count (h : i<8) : bits i < 64 := by unfold bits; omega
theorem shifting (h : n<64) (x : UInt64) :
    (x >>> n.toUInt64).toNat = x.toNat / (2^n) := by
  rw [UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' (show n<2^64 by omega),Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow]

theorem high (x : UInt64) (h : i<8) : x >>> (bits i).toUInt64 = remaining x i := by
  apply UInt64.toNat_inj.mp; rw [shifting (count h),rem_nat,←power]; rfl
theorem zero (x : UInt64) (i) : remaining x i = 0 ↔ x.toNat < radix i := by
  rw [←UInt64.toNat_inj,rem_nat]
  change x.toNat/radix i = 0 ↔ _
  have e := Nat.div_lt_iff_lt_mul (x := x.toNat) (y := 1) (positive i)
  rw [Nat.one_mul] at e
  have k (n : Nat) : n=0 ↔ n<1 := by omega
  exact (k _).trans e
theorem shift (x : UInt64) (i) : remaining x i >>> 8 = remaining x (i+1) := by
  apply UInt64.toNat_inj.mp
  change ((remaining x i) >>> (8 : Nat).toUInt64).toNat = _
  rw [shifting (by decide),rem_nat,rem_nat,quotient,quotient,step,Nat.div_div_eq_div_mul]
theorem mask (x : UInt64) (i) : remaining x i &&& 255 = (byte x i).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,rem_nat,UInt8.toNat_toUInt64]
  change quotient x i &&& (2^8-1) = (quotient x i)%2^8
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem safe (x : UInt64) (h : n < 64) (fit : 2^n*x.toNat < 2^64) : x ≤ maxWord >>> n.toUInt64 := by
  rw [UInt64.le_iff_toNat_le,shifting h]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  change x.toNat*2^n ≤ 2^64-1
  rw [Nat.mul_comm]; omega

private theorem join (x y : UInt64) (h : n < 64) (bound : y.toNat < 2^n) (fit : 2^n*x.toNat+y.toNat < 2^64) :
    (x <<< n.toUInt64) ||| y = (2^n*x.toNat+y.toNat).toUInt64 := by
  have high_ : 2^n*x.toNat < 2^64 := by omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat_of_lt' (show n<2^64 by omega),
    Nat.mod_eq_of_lt h,Nat.shiftLeft_eq,Nat.mul_comm x.toNat,Nat.mod_eq_of_lt high_,UInt64.toNat_ofNat_of_lt' fit]
  exact (Nat.two_pow_add_eq_or_of_lt bound _).symm

theorem assembled_fit (s : Format) (f : Octets) (h : i ≤ 8) :
    (assembled s f i).toNat = decode s f i := UInt64.toNat_ofNat_of_lt' (wordFit s f h)

theorem big_ok (f : Octets) (h : i < 8) : assembled .big f i ≤ maxWord >>> 8 := by
  apply safe _ (show 8 < 64 by decide)
  rw [assembled_fit _ _ (by omega)]
  have a := wordFit .big f (show i+1≤8 by omega)
  rw [big] at a
  omega
theorem little_ok (f : Octets) (h : i < 8) : (f i).toUInt64 ≤ maxWord >>> (bits i).toUInt64 := by
  apply safe _ (count h)
  rw [←power,UInt8.toNat_toUInt64]
  have a := wordFit .little f (show i+1≤8 by omega)
  rw [little] at a; omega

theorem big_add (f : Octets) (h : i<8) :
    (assembled .big f i <<< 8) ||| (f i).toUInt64 = assembled .big f (i+1) := by
  let x := assembled .big f i
  have form : 2^8*x.toNat+(f i).toUInt64.toNat = decode .big f (i+1) := by
    rw [big,assembled_fit _ _ (by omega),UInt8.toNat_toUInt64]
  have fit : 2^8*x.toNat+(f i).toUInt64.toNat < 2^64 := by rw [form]; exact wordFit _ _ h
  have lo : (f i).toUInt64.toNat < 2^8 := by rw [UInt8.toNat_toUInt64]; exact (f i).toNat_lt
  exact (join _ _ (by decide) lo fit).trans (congrArg Nat.toUInt64 form)

theorem little_add (f : Octets) (h : i<8) :
    assembled .little f i ||| ((f i).toUInt64 <<< (bits i).toUInt64) = assembled .little f (i+1) := by
  let y := assembled .little f i
  have form : 2^(bits i)*(f i).toUInt64.toNat+y.toNat = decode .little f (i+1) := by
    rw [little,assembled_fit _ _ (by omega),←power,UInt8.toNat_toUInt64]
  have fit : 2^(bits i)*(f i).toUInt64.toNat+y.toNat < 2^64 := by rw [form]; exact wordFit _ _ h
  have lo : y.toNat < 2^(bits i) := by rw [assembled_fit _ _ (by omega),←power]; exact fits ..
  rw [UInt64.or_comm]
  exact (join _ _ (count h) lo fit).trans (congrArg Nat.toUInt64 form)

end Vive.Core.Reference.Library.Endian
