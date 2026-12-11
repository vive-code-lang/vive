-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive

/-- A finite set of positions. Low bits use machine shifts even in a
    mask whose higher bits extend beyond a machine word. -/
abbrev BitMask := Nat

namespace BitMask

abbrev bit (i : Nat) : BitMask := 1 <<< i
abbrev contains (mask : BitMask) (i : Nat) : Bool := mask.testBit i

@[inline] private def bitWord (i : Nat) :=
  if i < 64 then (1 <<< i.toUInt64 : UInt64).toNat else 1 <<< i

@[inline] private def testWord (mask i : Nat) :=
  if i < 64 then ((mask.toUInt64 >>> i.toUInt64) &&& 1) != 0 else mask.testBit i

@[csimp] private theorem bit_eq : bit = bitWord := by
  funext i
  unfold bitWord
  split
  · rename_i h
    have fits : i < 2 ^ 64 := by omega
    have pow : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) h
    simp [bit,UInt64.toNat_shiftLeft,Nat.one_shiftLeft,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt pow]
  · rfl

@[csimp] private theorem contains_eq : contains = testWord := by
  funext mask i
  unfold testWord
  split
  · rename_i h
    have fits : i < 2 ^ 64 := by omega
    have low : (mask % 2^64).testBit i = mask.testBit i := by
      rw [Nat.testBit_mod_two_pow]
      simp [h]
    unfold contains
    rw [← low, Nat.testBit]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj]
    simp [UInt64.toNat_shiftRight,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt fits,Nat.and_comm]
  · rfl

end BitMask
end Vive
