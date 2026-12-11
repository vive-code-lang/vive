-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeNames.Pool
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Text.Hex

/-! Decoding the generated hexadecimal words recovers every fitting
    value from its own byte span. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Grammar.ByteLiterals

/-- Packed offsets and sparse keys contain the low bytes first. -/
def octets : Nat → UInt64 → List UInt8
  | 0,_ => []
  | width+1,n => n.toUInt8 :: octets width (n >>> 8)

private def escape (b : UInt8) := ['\\','x'] ++ Text.Hex.digits b

private theorem hex_byte (b : UInt8) (tail : Body rest bs) :
    Body (escape b ++ rest) (b :: bs) := by
  have nibble (d : Nat) (h : d < 16) : Nibble d.digitChar d :=
    hex_iff.mp ((by decide : ∀ i : Fin 16, Vive.Core.ByteLiterals.hex i.val.digitChar = some i.val) ⟨d,h⟩)
  have bound := b.toNat_lt
  have high := nibble (b.toNat/16) (by omega)
  have low := nibble (b.toNat%16) (by omega)
  have same : octet (b.toNat/16) (b.toNat%16) = b := by
    have restore : 16*(b.toNat/16)+b.toNat%16 = b.toNat := by omega
    simp [octet,restore]
  simpa [escape,Text.Hex.digits,same] using Body.hex high low tail

private theorem run_hex (bs : List UInt8) : Body (bs.flatMap escape ++ ['"']) bs := by
  induction bs with
  | nil => exact Body.endMark
  | cons b xs ih => simpa [List.append_assoc] using hex_byte b ih

private theorem put_eq (width : Nat) (n : UInt64) (text : String) :
    (BytePool.words.put width n text).toList = text.toList ++ (octets width n).flatMap escape := by
  induction width generalizing n text with
  | zero => simp [BytePool.words.put,octets]
  | succ k ih =>
    rw [BytePool.words.put,ih,Text.Hex.append_byte]
    dsimp only
    rw [Text.Hex.two_digits]
    simp [octets,escape,List.append_assoc]

private theorem fold_words (words : List Nat) (width : Nat) (text : String) :
    (words.foldl (fun out n => BytePool.words.put width n.toUInt64 out) text).toList =
      text.toList ++ (words.flatMap (fun n => octets width n.toUInt64)).flatMap escape := by
  induction words generalizing text with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons,ih,put_eq]
    simp [List.flatMap_append,List.append_assoc]

theorem packed_literal (words : Array Nat) (width : Nat) :
    Vive.Core.ByteLiterals.decode (BytePool.words words width) =
      .ok (words.toList.flatMap fun n => octets width n.toUInt64).toArray := by
  apply decode_iff.mpr
  let data := words.toList.flatMap fun n => octets width n.toUInt64
  refine ⟨data.flatMap escape ++ ['"'],?_,run_hex data⟩
  unfold BytePool.words
  rw [←Array.foldl_toList]
  change (_ : String).toList ++ ['"'] = _
  rw [fold_words]
  rfl

theorem octets_size (width : Nat) (n : UInt64) : (octets width n).length = width := by
  induction width generalizing n <;> simp [octets, *]

theorem packed_length (decoded : Vive.Core.ByteLiterals.decode (BytePool.words words width) = .ok data) :
    data.size = words.size * width := by
  have len (xs : List Nat) : (xs.flatMap fun value => octets width value.toUInt64).length = xs.length * width := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,octets_size,ih,List.length_cons,Nat.succ_mul]; omega
  rw [packed_literal] at decoded
  cases Except.ok.inj decoded
  exact len words.toList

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
      have skip := List.drop_append (l₁:=octets width v.toUInt64)
        (l₂:=tail.flatMap fun value => octets width value.toUInt64) (i*width)
      rw [octets_size,Nat.add_comm] at skip
      rw [List.flatMap_cons,Nat.succ_mul,skip]
      exact ih (by simpa using hit)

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
