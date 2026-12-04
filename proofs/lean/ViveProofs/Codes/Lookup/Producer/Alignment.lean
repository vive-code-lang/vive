-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Offsets

/-! Rounding the previous byte end to a word boundary with the
    worker's mask recovers the producer's mathematical ceiling. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

private theorem clear (h : n < 2^64) : (n &&& (2^64-8)) = 8*(n/8) := by
  have lower : (n &&& (2^64-8)) % 8 = 0 := by
    change (n &&& (2^64-8)) % 2^3 = 0
    rw [Nat.and_mod_two_pow]
    simp
  have higher : (n &&& (2^64-8)) / 8 = n / 8 := by
    change (n &&& (2^64-8)) / 2^3 = n / 8
    rw [Nat.and_div_two_pow,show (2^64-8)/2^3 = 2^61-1 by decide]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  omega

def align (n : Nat) := (n.toUInt64 + 7) &&& 0xfffffffffffffff8

theorem align_value (h : n+7 < 2^64) : (align n).toNat = 8*ceiling n := by
  have val : (n.toUInt64 + 7).toNat = n+7 := by
    rw [UInt64.toNat_add]
    change (n % 2^64 + 7) % 2^64 = n+7
    omega
  unfold align
  rw [UInt64.toNat_and,val]
  exact clear h

theorem align_word (h : n+7 < 2^64) : align n >>> 3 = (ceiling n).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,align_value h]
  change (8*ceiling n) >>> 3 = ceiling n % 2^64
  rw [Nat.shiftRight_eq_div_pow]
  unfold ceiling
  omega

theorem difference (h : n+7 < 2^64) (bound : stop_ < 2^64) (value : stop_ = 8*ceiling n + size_) :
    (stop_.toUInt64 - align n).toNat = size_ := by
  rw [UInt64.toNat_sub,align_value h]
  change (2^64 - 8*ceiling n + stop_%2^64) % 2^64 = _
  omega

end ViveProofs.Codes.Lookup.Producer
