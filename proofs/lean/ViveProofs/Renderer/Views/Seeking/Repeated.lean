-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Model
import Vive.BitCount.Scan
import Vive.Core.FieldSlice.Packing

/-! The count of low zero bits of the normalized XOR determines
    the matching prefix of a word, including a padded short load. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
open BitCount (trailing)
open Core.FieldSlice (packLE pack_lt)

private theorem splitLow (width bits n : Nat) :
    if n % 2^bits = 0 then trailing (width+bits) n = bits + trailing width (n/2^bits)
    else trailing (width+bits) n < bits := by
  induction bits generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [show width+k.succ = (width+k)+1 by omega,trailing,Nat.pow_succ']
    by_cases even : n % 2 = 0
    · rw [if_pos even]
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero even
      rw [Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      have h := ih m
      have cancel : 2*m/2 = m := by omega
      rw [cancel]
      split at h <;> split <;> omega
    · rw [if_neg even]
      split
      · rename_i eq
        exact (even (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨_,rfl⟩ (Nat.dvd_of_mod_eq_zero eq)))).elim
      · omega

private theorem xor_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := Nat.xor_assoc a b b
    simpa [h] using e.symm
  · intro h; simp [h]

private theorem repeatPrefix (xs : List UInt8) (byte : UInt8) :
    trailing (xs.length*8) (packLE xs ^^^ packLE (List.replicate xs.length byte)) / 8 =
      (xs.takeWhile (· == byte)).length := by
  induction xs with
  | nil => simp [trailing]
  | cons x xs ih =>
    let a := packLE (x::xs)
    let b := packLE (byte::List.replicate xs.length byte)
    have split := splitLow (xs.length*8) 8 (a ^^^ b)
    have := x.toNat_lt
    have := byte.toNat_lt
    have low : (a ^^^ b) % 2^8 = 0 ↔ x = byte := by
      rw [Nat.xor_mod_two_pow,xor_zero_iff, ← UInt8.toNat_inj]
      simp only [a,b,packLE]
      omega
    have high : (a ^^^ b) / 2^8 = packLE xs ^^^ packLE (List.replicate xs.length byte) := by
      rw [Nat.xor_div_two_pow]
      simp only [a,b,packLE]
      congr 1 <;> omega
    rw [List.length_cons,List.replicate_succ,Nat.succ_mul]
    change trailing (xs.length*8 + 8) (a ^^^ b) / 8 = _
    rw [high] at split
    by_cases same : x = byte
    · rw [if_pos (low.mpr same)] at split
      simp [List.takeWhile,same]
      omega
    · rw [if_neg (mt low.mp same)] at split
      simp [List.takeWhile,show (x == byte) = false by simp [same]]
      omega

/-- For the runtime's normalized eight-byte word, ctz of the XOR
    locates the first differing byte. An all-match word returns eight. -/
private theorem normalized (xs : List UInt8) (fit : xs.length = 8) (b : UInt8) :
    (BitEnd.low.count ((packLE xs).toUInt64 ^^^ (b.toUInt64 * 0x0101010101010101))).toNat / 8 =
      (xs.takeWhile (· == b)).length := by
  have bound : packLE xs < 2^64 := by
    have := pack_lt xs
    rw [fit] at this
    exact this
  have fill : (b.toUInt64 * 0x0101010101010101).toNat = packLE (List.replicate 8 b) := by
    rw [UInt64.toNat_mul]
    have := b.toNat_lt
    simp [List.replicate,packLE]
    omega
  rw [BitCount.correct,UInt64.toNat_xor,UInt64.toNat_ofNat_of_lt' bound,fill]
  simpa [BitCount.scan,fit] using repeatPrefix xs b

variable {d : Descriptor} {m : Heap} {i : UInt64} {xs : List UInt8}

private theorem equalRun (value : UInt8) (read : C.Views.Lanes.samples d m i n = some xs) :
    (Query.repeated miss).scan value.toUInt64 d m i n = some (xs.takeWhile (· == value)).length := by
  induction n generalizing i xs with
  | zero => cases Option.some.inj read; rfl
  | succ n ih =>
    obtain ⟨b,got,step⟩ := Option.bind_eq_some.mp read
    obtain ⟨rest,hit,eq⟩ := Option.bind_eq_some.mp step
    cases Option.some.inj eq
    rw [Query.scan,got]
    by_cases same : b = value
    · simp [Query.permit,List.takeWhile,same,ih hit]
    · have test : (b == value) = false := by simp [same]
      have diff : b.toUInt64 ≠ value.toUInt64 := fun h => same (by simpa using congrArg UInt64.toUInt8 h)
      simp [Query.permit,List.takeWhile,test,diff]

private theorem clip (xs ys : List UInt8) (value : UInt8) :
    min xs.length ((xs ++ ys).takeWhile (· == value)).length = (xs.takeWhile (· == value)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases eq : x == value <;> simp [List.takeWhile,eq] <;> omega

/-- The runtime pads short loads with copies of the key. The matched
    prefix within the load is the normalized word's ctz divided by eight. -/
theorem repeatedWord (value : UInt8) (read : C.Views.Lanes.samples d m i n = some xs) (fit : xs.length ≤ 8) :
    let word := packLE (xs ++ List.replicate (8-xs.length) value)
    (Query.repeated miss).find value.toUInt64 d m i n = some
      (min xs.length ((BitEnd.low.count (word.toUInt64 ^^^ (value.toUInt64 * 0x0101010101010101))).toNat / 8)) := by
  dsimp
  rw [normalized _ (by simp; omega),clip]
  exact equalRun value read
end ViveProofs.Renderer.Views.Seeking
