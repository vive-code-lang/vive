-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Shift
import Vive.Core.CopyBytes.Fields

/-! A packet holds its first n bytes at the most significant
    end. Short packets can be built one octet at a time. A
    full packet agrees with the ordinary big-endian word load. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

open Endian (Octets bits)
def buffer (f : Octets) (n : Nat) := assembled (fun i => if 7-i<n then f (7-i) else 0)
theorem raw (f : Octets) (n) (lt : i<8) : lane (buffer f n) i = if 7-i<n then f (7-i) else 0 := read _ lt
@[simp] theorem blank (f : Octets) : buffer f 0=0 := by
  apply equal; intro i lt; rw [raw _ _ lt]; simp
theorem load (f : Octets) (size : n≤8) (lt : i<n) : bytes (buffer f n) i=f i := by
  change lane (buffer f n) (7-i)=_
  rw [raw _ _ (by omega),show 7-(7-i)=i by omega,if_pos lt]

private theorem atom (b : UInt8) (i) : lane b.toUInt64 i = if i=0 then b else 0 := by
  by_cases z : i=0
  · subst i; simp [lane,Endian.digit,Endian.radix]
  have wide : 256≤Endian.radix i := Nat.pow_le_pow_right (n := 256) (i := 1) (by decide) (by omega)
  have small : b.toNat<Endian.radix i := Nat.lt_of_lt_of_le b.toNat_lt wide
  simp [lane,Endian.digit,Nat.div_eq_of_lt small,z]

theorem shiftedAtom (b : UInt8) (lt : i<8) (fits : k<8) :
    lane (forward b.toUInt64 k) i = if i=k then b else 0 := by
  rw [up _ lt fits,atom]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem append (f : Octets) (small : n<8) :
    buffer f n ||| forward (f n).toUInt64 (7-n) = buffer f (n+1) := by
  apply equal; intro i lt
  rw [bor,shiftedAtom _ lt (by omega),raw _ _ lt,raw _ _ lt]
  by_cases e : i=7-n
  · rw [if_pos e,show 7-i=n by omega]; simp
  · have cmp : 7-i < n+1 ↔ 7-i<n := by omega
    simp [e,cmp]

theorem full (v : ByteView) (m : Memory) (i : Nat) :
    v.wordAt m i .u64be = buffer (fun k => Bytes.byte m v (i+k)) 8 := by
  apply equal
  intro j hi
  rw [raw _ _ hi,if_pos (by omega),asShift _ hi]
  have e := CopyBytes.lane_roundtrip v m i (7-j) .u64be (show 7-j<8 by omega)
  change (v.wordAt m i .u64be >>> (bits (7-(7-j))).toUInt64).toUInt8 = _ at e
  rw [show 7-(7-j)=j by omega] at e
  simpa [Bytes.byte,Nat.add_assoc] using e

end Vive.Core.Reference.Library.Bytes.Lanes
