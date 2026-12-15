-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Hex

namespace ViveProofs.Text.Hex
open Vive.Core.ByteLiterals (hex appendHexByte)

private theorem nibble (h : d < 16) : hex d.digitChar = some d :=
  (by decide : ∀ i : Fin 16, hex i.val.digitChar = some i.val) ⟨d,h⟩

private theorem head (h : n < 16) (fuel : Nat) (acc : List Char) :
    Nat.toDigitsCore 16 (fuel+1) n acc = Nat.digitChar n :: acc := by
  rw [Nat.toDigitsCore,if_pos (Nat.div_eq_of_lt h),Nat.mod_eq_of_lt h]

private theorem large (lo : 16 ≤ n) (hi : n < 256) :
    Nat.toDigits 16 n = [(n/16).digitChar,(n%16).digitChar] := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Nat.toDigits,Nat.toDigitsCore,if_neg (by omega),head (by omega)]

def digits (b : UInt8) : List Char := [(b.toNat/16).digitChar,(b.toNat%16).digitChar]

theorem two_digits (b : UInt8) : b.toBitVec.toHex = String.mk (digits b) := by
  have bound := b.toNat_lt
  change (List.replicate (2 - (Nat.toDigits 16 b.toNat).asString.length) '0').asString ++
    (Nat.toDigits 16 b.toNat).asString = _
  by_cases small : b.toNat < 16
  · rw [Nat.toDigits,head small]
    simp [digits,Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small]
    rfl
  · rw [large (by omega) bound]
    rfl

theorem append_byte : appendHexByte = fun out b => out ++ b.toBitVec.toHex := by
  funext out b
  rw [two_digits]
  have digit (x : UInt8) : appendHexByte.digit x = (x.toNat % 16).digitChar :=
    (by decide : ∀ i : Fin 16, Char.ofUInt8 ("0123456789abcdef".getUtf8Byte i.val i.isLt) =
      i.val.digitChar) ⟨x.toNat % 16,by omega⟩
  have high : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  simp [appendHexByte,digit,digits,String.push,UInt8.toNat_div,Nat.mod_eq_of_lt high]
  rfl

def decode : List Char → Option (List UInt8)
  | [] => some []
  | hi::lo::cs => do
    let a ← hex hi
    let b ← hex lo
    return (a*16+b).toUInt8 :: (← decode cs)
  | [_] => none

def encode (data : List UInt8) := String.mk (data.flatMap digits)

/-- Every character in the encoded stream represents a hexadecimal digit. -/
theorem encoded_digit (hit : c ∈ (encode data).toList) : ∃ n, hex c = some n := by
  change c ∈ data.flatMap digits at hit
  obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp hit
  simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at hit
  have bound := b.toNat_lt
  rcases hit with rfl | rfl
  · exact ⟨_, nibble (by omega)⟩
  · exact ⟨_, nibble (by omega)⟩

theorem roundtrip (data : List UInt8) : decode (encode data).toList = some data := by
  induction data with
  | nil => rfl
  | cons b tail ih =>
    have bound := b.toNat_lt
    have hi := nibble (d := b.toNat/16) (by omega)
    have lo := nibble (d := b.toNat%16) (by omega)
    have same : b.toNat/16*16+b.toNat%16 = b.toNat := by omega
    change decode ((b.toNat/16).digitChar :: (b.toNat%16).digitChar :: (encode tail).toList) = _
    rw [decode,hi]
    simp only [lo,ih,same,bind,Option.bind,pure]
    simp

theorem injective {xs ys} (h : encode xs = encode ys) : xs = ys := by
  have eq := congrArg (fun s : String => decode s.toList) h
  simpa only [roundtrip,Option.some.injEq] using eq

private theorem folded (data : List UInt8) (acc : String) :
    data.foldl (fun prefix_ b => prefix_ ++ b.toBitVec.toHex) acc = acc ++ encode data := by
  induction data generalizing acc with
  | nil => simp [encode]
  | cons b bs ih =>
    rw [List.foldl_cons,ih,two_digits,String.append_assoc]
    rfl

theorem appended (data : Array UInt8) (acc : String) :
    data.foldl appendHexByte acc = acc ++ encode data.toList := by
  rw [append_byte,←Array.foldl_toList,folded]

theorem appended_window (bs : ByteArray) (acc : String) (ordered : lo ≤ hi) (bound : hi ≤ bs.size) :
    bs.foldl appendHexByte acc lo hi = acc ++ encode (bs.extract lo hi).data.toList := by
  have loop (n i : Nat) (a : String) (range : i + n = hi) :
      ByteArray.foldlM.loop (m := Id) appendHexByte bs hi bound n i a =
        a ++ encode ((bs.data.toList.drop i).take n) := by
    induction n generalizing i a with
    | zero => simp [ByteArray.foldlM.loop,encode]
    | succ n ih =>
      have inside : i < hi := by omega
      have inBytes : i < bs.data.toList.length := Nat.lt_of_lt_of_le inside bound
      rw [ByteArray.foldlM.loop,dif_pos inside,List.drop_eq_getElem_cons inBytes,List.take_succ_cons]
      change ByteArray.foldlM.loop (m := Id) appendHexByte bs hi bound n (i + 1) (appendHexByte a bs[i]) = _
      rw [ih (i + 1) _ (by omega)]
      simp only [append_byte,two_digits,String.append_assoc]
      rfl
  simp only [ByteArray.foldl,ByteArray.foldlM,dif_pos bound]
  rw [loop _ _ _ (Nat.add_sub_of_le ordered)]
  simp [ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,Nat.add_sub_of_le ordered,Id.run]

theorem appended_bytes (bs : ByteArray) (acc : String) :
    bs.foldl appendHexByte acc = acc ++ encode bs.data.toList := by
  rw [appended_window _ _ (Nat.zero_le _) (Nat.le_refl _)]
  simp [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, ByteArray.emptyWithCapacity, ByteArray.size]

theorem encoded (data : Array UInt8) :
    data.foldl (fun out b => out ++ b.toBitVec.toHex) "" = encode data.toList := by
  rw [← Array.foldl_toList,folded,String.empty_append]

end ViveProofs.Text.Hex
