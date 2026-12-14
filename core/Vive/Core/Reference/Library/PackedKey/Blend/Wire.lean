-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Padding

/-! Replace a prefix of a high-aligned word inside one resident
    word. The untouched lanes retain their previous values. -/
namespace Vive.Core.Reference.Library.PackedKey.Blend
open Bytes.Lanes
open Endian (bits maxWord)
def mask (start count : Nat) := forward maxWord (8-count) >>> (bits start).toUInt64
def replace (old wire : UInt64) (start count : Nat) :=
  let m := mask start count
  (old &&& (m ^^^ maxWord)) ||| ((wire >>> (bits start).toUInt64) &&& m)

theorem covered (nz : 0<count) (fits : start+count≤8) (lt : i<8) :
    lane (mask start count) (7-i) = if start≤i ∧ i<start+count then 255 else 0 := by
  rw [mask,right _ (show start<8 by omega)]
  by_cases before : i<start
  · rw [outside _ (by omega),if_neg (by omega)]
  rw [up _ (by omega) (by omega)]
  by_cases after : start+count≤i
  · rw [if_neg (by omega),if_neg (by omega)]
  · rw [if_pos (by omega),if_pos (by omega),maxAt (by omega)]

private theorem all (a : UInt8) : a &&& 255=a := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and]
  change a.toNat &&& (2^8-1)=_
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt a.toNat_lt]

theorem laneAt (old wire : UInt64) (nz : 0<count) (fits : start+count≤8) (lt : i<8) :
    bytes (replace old wire start count) i =
      if start≤i ∧ i<start+count then bytes wire (i-start) else bytes old i := by
  change lane (replace ..) (7-i)=_
  unfold replace
  simp only [bor,band,bxor,covered nz fits lt,maxAt (i:=7-i) (by omega)]
  by_cases hit : start≤i ∧ i<start+count
  · rw [if_pos hit,if_pos hit,right _ (show start<8 by omega),show 7-i+start=7-(i-start) by omega]
    simp [all,bytes,stream]
  · rw [if_neg hit,if_neg hit]
    simp [all,bytes,stream]
end Vive.Core.Reference.Library.PackedKey.Blend
