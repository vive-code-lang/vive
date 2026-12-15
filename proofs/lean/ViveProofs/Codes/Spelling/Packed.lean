-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.BytePool
import ViveProofs.Text.Hex.Literal
import ViveProofs.Lists

/-! Decoding the packed words recovers every fitting
    value from its own byte span. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Grammar.ByteLiterals

/-- Packed offsets and sparse keys contain the low bytes first. -/
def octets : Nat → UInt64 → List UInt8
  | 0,_ => []
  | width+1,n => n.toUInt8 :: octets width (n >>> 8)

private def escaped (b : UInt8) :=
  if BytePool.appendByte.plain (Char.ofUInt8 b) then [Char.ofUInt8 b] else
    if b == 0 then ['\\','0'] else Text.Hex.escaped b

private theorem literal_body (data : List UInt8) : Body true (data.flatMap escaped ++ ['"']) data := by
  induction data with
  | nil => exact .endMark
  | cons b xs ih =>
    simp only [List.flatMap_cons,List.append_assoc,escaped]
    split
    · rename_i plain
      simp [BytePool.appendByte.plain] at plain
      obtain ⟨⟨⟨lo,hi⟩,mark⟩,slash⟩ := plain
      have small : b.toUInt32 ≤ 127 := Nat.le_trans hi (by decide)
      have raw := Body.raw mark slash (fun eq => by rw [eq] at lo; contradiction) ih
      simpa [String.utf8EncodeChar,small,Char.ofUInt8] using raw
    split
    · exact Body.escaped (by simp_all [Short]) ih
    · exact Text.Hex.escape_byte b ih

private theorem put_eq (width : Nat) (n : UInt64) (text : String) :
    (BytePool.words.put width n text).toList = text.toList ++ (octets width n).flatMap escaped := by
  induction width generalizing n text with
  | zero => simp [BytePool.words.put,octets]
  | succ k ih =>
    rw [BytePool.words.put,ih]
    simp only [octets,List.flatMap_cons,escaped,BytePool.appendByte,inline]
    split
    · simp [List.append_assoc]
    split <;> simp [Text.Hex.append_byte,Text.Hex.two_digits,Text.Hex.escaped,List.append_assoc]

theorem packed_literal (words : Array Nat) (width : Nat) :
    Vive.Core.ByteLiterals.decode (BytePool.words words width) =
      .ok (words.toList.flatMap fun n => octets width n.toUInt64).toArray := by
  apply decode_iff.mpr
  let data := words.toList.flatMap fun n => octets width n.toUInt64
  refine .binary ?_ (literal_body data)
  unfold BytePool.words
  rw [←Array.foldl_toList]
  change (_ : String).toList ++ ['"'] = _
  rw [Lists.folded (fun text (n : Nat) => put_eq width n.toUInt64 text),←List.flatMap_assoc]
  rfl

theorem octets_size (width : Nat) (n : UInt64) : (octets width n).length = width := by
  induction width generalizing n <;> simp [octets, *]

theorem packed_length (decoded : Vive.Core.ByteLiterals.decode (BytePool.words words width) = .ok data) :
    data.size = words.size * width := by
  rw [packed_literal] at decoded
  cases Except.ok.inj decoded
  simp [octets_size,List.map_const']

/-- Reading a fitting word's bytes little-endian recovers its value. -/
theorem octets_value {n : UInt64} (fits : n.toNat < 2^(8*width)) :
    (octets width n).foldr (fun b acc => b.toNat + 256*acc) 0 = n.toNat := by
  induction width generalizing n with
  | zero => simp [octets]; simp at fits; omega
  | succ w ih =>
    have high : (n >>> 8).toNat = n.toNat / 256 := by
      rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
      rfl
    have smaller : (n >>> 8).toNat < 2^(8*w) := by
      rw [high]
      rw [Nat.mul_succ,Nat.pow_add] at fits
      omega
    rw [octets,List.foldr_cons,ih smaller,UInt64.toNat_toUInt8,high]
    omega

private theorem at_octets (words : List Nat) (width : Nat) (hit : words[i]? = some n) :
    (((words.flatMap fun value => octets width value.toUInt64).drop (i*width)).take width) =
      octets width n.toUInt64 := by
  induction words generalizing i with
  | nil => simp at hit
  | cons v tail ih =>
    cases i with
    | zero =>
      simp at hit
      subst n
      simp [List.take_append,octets_size]
    | succ i =>
      simpa [Nat.succ_mul,List.drop_append_eq_append_drop,List.drop_of_length_le,octets_size]
        using ih (i := i) (by simpa using hit)

/-- Each original value can be read from its word-sized span in the
    decoded literal if it fits the selected width. -/
theorem packed_at (hit : words[i]? = some value) (wire : value < 2^64) (fits : value < 2^(8*width))
    (decoded : Vive.Core.ByteLiterals.decode (BytePool.words words width) = .ok data) :
    let cell := (data.toList.drop (i*width)).take width
    cell.length = width ∧ cell.foldr (fun b acc => b.toNat + 256*acc) 0 = value := by
  rw [packed_literal] at decoded
  cases Except.ok.inj decoded
  have word : value.toUInt64.toNat = value := by simp [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt wire]
  have entry : words.toList[i]? = some value := by simpa using hit
  dsimp only
  simp only [List.toList_toArray,at_octets _ width entry,octets_size,true_and]
  exact (octets_value (n:=value.toUInt64) (word.symm ▸ fits)).trans word

end ViveProofs.Codes
