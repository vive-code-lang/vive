-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive

/-- A finite set of positions. Low bits use machine shifts even in a
    mask whose higher bits extend beyond a machine word. -/
abbrev BitMask := Nat

namespace BitMask

abbrev bit (i : Nat) : BitMask := 1 <<< i
abbrev contains (mask : BitMask) (i : Nat) : Bool := mask.testBit i

/-- Use a position within the word when addressing a chunk of a larger mask. -/
@[inline] def wordBit (i : Nat) : UInt64 := 1 <<< i.toUInt64

@[inline] def wordContains (x : UInt64) (i : Nat) : Bool :=
  (1 &&& (x >>> i.toUInt64)) != 0

theorem wordBit_nat (h : i < 64) : (wordBit i).toNat = 2^i := by
  have fits : i < 2^64 := by omega
  have pow : 2^i < 2^64 := Nat.pow_lt_pow_of_lt (by decide) h
  simp [wordBit,UInt64.toNat_shiftLeft,Nat.one_shiftLeft,Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt pow]

theorem wordContains_nat (x : UInt64) (h : i < 64) : wordContains x i = x.toNat.testBit i := by
  have fits : i < 2^64 := by omega
  unfold wordContains Nat.testBit
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj]
  simp [UInt64.toNat_shiftRight,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt fits]

@[inline] private def makeBit (i : Nat) :=
  if i < 64 then (wordBit i).toNat else 1 <<< i

@[inline] private def hasBit (mask i : Nat) :=
  if i < 64 then wordContains mask.toUInt64 i
  else if mask < 2^64 then false else mask.testBit i

@[csimp] private theorem bit_eq : bit = makeBit := by
  funext i
  unfold makeBit
  split
  · rename_i h
    simp [bit,wordBit_nat h,Nat.one_shiftLeft]
  · rfl

@[csimp] private theorem contains_eq : contains = hasBit := by
  funext mask i
  unfold hasBit
  split
  · rename_i h
    rw [wordContains_nat _ h]
    change _ = (mask % 2^64).testBit i
    rw [Nat.testBit_mod_two_pow]
    simp [contains,h]
  · rename_i high
    split
    · rename_i small
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    · rfl

/-- All positions below the supplied width. -/
abbrev full (width : Nat) : BitMask := bit width - 1

abbrev without (mask removed : BitMask) : BitMask := mask ^^^ (mask &&& removed)

def ofList (positions : List Nat) : BitMask :=
  positions.foldl (fun mask i => mask ||| bit i) 0

end BitMask
end Vive
