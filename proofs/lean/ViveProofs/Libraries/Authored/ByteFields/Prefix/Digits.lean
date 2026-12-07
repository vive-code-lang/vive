-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteIO.Field
import Vive.Core.Reference.Library.Bytes.Lanes.Shift

namespace ViveProofs.Libraries.Authored.ByteFields.Prefix
open Vive.Core Reference Library
open Bytes.Lanes

def padded (v : ByteView) (m : Memory) (start : Nat) : UInt64 :=
  assembled fun k => if start+(7-k) < v.length then Bytes.byte m v (start+(7-k)) else 0

/-- In stream order the result holds the next eight bytes, padded with zero. -/
theorem octet (v : ByteView) (m : Memory) (start : Nat) (h : i < 8) :
    bytes (padded v m start) i =
      if start+i < v.length then Bytes.byte m v (start+i) else 0 := by
  unfold bytes stream padded
  rw [read _ (by omega),show 7-(8-1-i) = i by omega]

private theorem loaded (v : ByteView) (m : Memory) (start : Nat) (l : ByteLayout)
    (big : l.bigEndian ∨ l = .u8) (i : Nat) :
    lane (v.wordAt m start l) i =
      if i < l.bytes then Bytes.byte m v (start+(l.bytes-1-i)) else 0 := by
  by_cases inside : i < l.bytes
  · rw [if_pos inside,lane,ByteIO.Field.decode,ByteIO.Field.decoded,Endian.decode,Endian.unpack _ inside]
    have index : Endian.index (ByteIO.Field.order l) l.bytes i = l.bytes-1-i := by
      rcases big with yes|rfl
      · simp [Endian.index,ByteIO.Field.order,yes]
      · change i < 1 at inside
        have : i = 0 := by omega
        subst i; rfl
    simp [index, Bytes.byte,ByteIO.Field.window,Nat.add_assoc]
  · have fit := (ByteIO.Field.range _ l).mp (CopyBytes.value_fits v m start l)
    have small : (v.wordAt m start l).toNat < Endian.radix i :=
      Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
    simp [inside,lane,Endian.digit,Nat.div_eq_of_lt small]

theorem whole (v : ByteView) (m : Memory) (fit : i+8 ≤ v.length) :
    v.wordAt m i .u64be = padded v m i := by
  apply equal
  intro k hk
  rw [loaded _ _ _ _ (.inl rfl),padded,read _ hk]
  change (if k < 8 then Bytes.byte m v (i+(7-k)) else 0) = _
  rw [if_pos hk,if_pos (by omega)]

/-- A shift discards earlier bytes when the original word already
    covers the end of the descriptor. -/
theorem advance (v : ByteView) (m : Memory) (tail : v.length ≤ start+8) (h : n < 8) :
    forward (padded v m start) n = padded v m (start+n) := by
  apply equal
  intro i hi
  rw [up _ hi h]; unfold padded; rw [read _ hi]
  by_cases keep : n ≤ i
  · rw [if_pos keep,read _ (by omega),show start+(7-(i-n)) = start+n+(7-i) by omega]
  · rw [if_neg keep,if_neg (by omega)]

private theorem placed (v : ByteView) (m : Memory) (l : ByteLayout) (big : l.bigEndian ∨ l = .u8)
    (fit : start+l.bytes ≤ 8) (h : k < 8) :
    lane (forward (v.wordAt m start l) (8-(start+l.bytes))) k =
      if start ≤ 7-k ∧ 7-k < start+l.bytes then Bytes.byte m v (7-k) else 0 := by
  have pos : 0 < l.bytes := by cases l <;> decide
  rw [up _ h (by omega),loaded _ _ _ _ big]
  split <;> split <;> (try split) <;> first | rfl | omega | congr 1; omega

/-- The two reads cover the view. Overlapping positions carry the
    same octet, so OR leaves them unchanged. -/
theorem overlap (v : ByteView) (m : Memory) (l : ByteLayout) (big : l.bigEndian ∨ l = .u8)
    (fit : l.bytes ≤ v.length) (cover : v.length ≤ 2*l.bytes) (small : v.length ≤ 8) :
    forward (v.wordAt m 0 l) (8-l.bytes) |||
      forward (v.wordAt m (v.length-l.bytes) l) (8-v.length) = padded v m 0 := by
  apply equal
  intro k hk
  have lo := placed (start:=0) v m l big (by omega) hk
  have hi := placed (start:=v.length-l.bytes) v m l big (by omega) hk
  simp only [Nat.zero_add,Nat.sub_add_cancel fit] at lo hi
  rw [bor,lo,hi,padded,read _ hk,Nat.zero_add]
  split <;> split <;> split <;> first | omega | simp

end ViveProofs.Libraries.Authored.ByteFields.Prefix
