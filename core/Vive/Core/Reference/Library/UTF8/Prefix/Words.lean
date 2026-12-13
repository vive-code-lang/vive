-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Model

/-! The final packet is shifted into the high bytes of a word.
    Overlapping big-endian loads contribute identical bits wherever
    they meet. The shift discards bytes before the cursor. -/
namespace Vive.Core.Reference.Library.UTF8.Prefix
open Bytes.Lanes

def field (r : Request) (at_ : Nat) (l : ByteLayout) := r.view.wordAt r.mem at_ l

private theorem byte (r : Request) (a : Nat) (l : ByteLayout) (order : l.bigEndian ∨ l.bytes=1) (j : Nat) (h : j<8) :
    lane (field r a l) j = if j<l.bytes then r.data (a+(l.bytes-1-j)) else 0 := by
  split
  · rename_i fits
    have shift : l.shiftAt (l.bytes-1-j) = Endian.bits j := by
      unfold ByteLayout.shiftAt Endian.bits
      rcases order with yes | one
      · rw [if_pos yes]; omega
      · split <;> omega
    have got := CopyBytes.lane_roundtrip r.view r.mem a (l.bytes-1-j) l (by omega)
    rw [shift] at got
    rw [asShift _ h]
    simpa [field,Request.data,Bytes.byte,Nat.add_assoc] using got
  · rename_i wide
    have upper : l.maxValue.toNat < Endian.radix l.bytes := by cases l <;> decide
    have bound := UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits r.view r.mem a l)
    have le : Endian.radix l.bytes ≤ Endian.radix j := by
      unfold Endian.radix
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have lt : (field r a l).toNat < Endian.radix j := by unfold field; omega
    simp [lane,Endian.digit,Nat.div_eq_of_lt lt]

def merge (r : Request) (l : ByteLayout) :=
  forward (field r 0 l) (r.len-l.bytes) ||| field r (r.len-l.bytes) l

private theorem overlap (r : Request) (l : ByteLayout) (big : l.bigEndian)
    (small : r.len<8) (lo : l.bytes≤r.len) (hi : r.len≤2*l.bytes) (j : Nat) (inside : j<r.len) :
    lane (merge r l) j = r.data (r.len-1-j) := by
  rw [merge,bor,up _ (by omega) (by omega),byte r (r.len-l.bytes) l (.inl big) j (by omega)]
  by_cases head : r.len-l.bytes≤j
  · rw [if_pos head,byte _ _ _ (.inl big) _ (by omega),if_pos (by omega),
      show 0+(l.bytes-1-(j-(r.len-l.bytes)))=r.len-1-j by omega]
    split
    · rw [show r.len-l.bytes+(l.bytes-1-j)=r.len-1-j by omega]; simp
    · simp
  · rw [if_neg head,if_pos (by omega),show r.len-l.bytes+(l.bytes-1-j)=r.len-1-j by omega]
    simp

def joined (r : Request) :=
  if 8≤r.len then field r (r.len-8) .u64be
  else if 4≤r.len then merge r .u32be
  else if 2≤r.len then merge r .u16be
  else field r 0 .u8

private theorem last (r : Request) (inside : j<r.len) (h : j<8) :
    lane (joined r) j = r.data (r.len-1-j) := by
  unfold joined
  split
  · rw [byte _ _ _ (.inl rfl) _ h,if_pos (show j<ByteLayout.u64be.bytes from h)]
    congr 1; change r.len-8+(8-1-j)=r.len-1-j; omega
  split
  · exact overlap r .u32be rfl (by omega) (by change 4≤r.len; omega) (by change r.len≤8; omega) _ inside
  split
  · exact overlap r .u16be rfl (by omega) (by change 2≤r.len; omega) (by change r.len≤4; omega) _ inside
  · rw [byte _ _ _ (.inr rfl) _ h,if_pos (show j<ByteLayout.u8.bytes by change j<1; omega)]
    congr 1; change 0+(1-1-j)=r.len-1-j; omega

theorem suffix (x : Cursor) (pos : 0<x.room) (lt : x.room<8) :
    forward (joined x.r) (8-x.room) = x.packet := by
  have balanced := x.completes
  apply equal
  intro j h
  rw [up _ h (by omega),Cursor.packet,raw _ _ h,show x.limit=x.room from Nat.min_eq_left (by omega)]
  by_cases ok : 8-x.room≤j
  · rw [if_pos ok,if_pos (by omega),last _ (by omega) (by omega)]
    change x.r.data _ = x.r.data (x.i+(7-j))
    congr 1; omega
  · rw [if_neg ok,if_neg (by omega)]

end Vive.Core.Reference.Library.UTF8.Prefix
