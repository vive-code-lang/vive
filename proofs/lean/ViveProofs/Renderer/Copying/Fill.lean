-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Fill
import Vive.Core.Reference.ObjectCodec.Packing

namespace ViveProofs.Renderer.Copying
open Vive.C.Copying Vive.Core.Reference.ObjectCodec

private theorem digit (m b d : Nat) (nz : 0 < d) (small : b < 256)
    (low : (m % d)*255 < d) (high : m / d % 256 = 1) : (m*b/d)%256 = b := by
  have rest := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (m%d) (show b ≤ 255 by omega)) low
  rw [← Nat.mod_add_div m d,Nat.add_mul,Nat.mul_assoc,Nat.add_mul_div_left _ _ nz,
    Nat.div_eq_of_lt rest,Nat.zero_add,Nat.mul_mod,high]
  simp [Nat.mod_eq_of_lt small]

private theorem at_digit (hit : i < 8) :
    let m := (2^64-1)/255
    let d := 2^(8*i)
    (m%d)*255 < d ∧ m/d%256 = 1 := by
  have ways : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases ways with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem repeated_lane (b : UInt8) (hit : i < 8) : lane (repeatedWord b) i = b := by
  have small := UInt8.toNat_lt b
  let m := (2^64-1)/255
  have mm : m*b.toNat < 2^64 := by simp [m]; omega
  have raw : (repeatedWord b).toNat = m*b.toNat := by
    rw [repeatedWord,UInt64.toNat_mul,UInt8.toNat_toUInt64,UInt64.toNat_div]
    exact Nat.mod_eq_of_lt mm
  apply UInt8.toNat_inj.mp
  rw [lane, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,raw,Nat.shiftRight_eq_div_pow]
  have sh : (8*i).toUInt64.toNat % 64 = 8*i := by change (8*i%2^64)%64 = 8*i; omega
  rw [sh]
  exact digit m b.toNat (2^(8*i)) (Nat.pow_pos (by decide)) small (at_digit hit).1 (at_digit hit).2

private theorem chunk (data : Bytes UInt8) (pattern : UInt64) :
    word data 8 = pattern ↔ ∀ i < 8, data i = lane pattern i := by
  constructor
  · intro eq i lt
    rw [←eq,unpack _ _ (by decide) lt,if_pos lt]
  · intro same
    rw [word_eq _ _ _ same,joined _ _ (by decide)]
    apply UInt64.toNat_inj.mp
    rw [low_nat,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

private theorem uniform (data : Bytes UInt8) (pattern : UInt64) (b : UInt8)
    (pat : ∀ i < 8, lane pattern i = b) (start width : Nat) (diff : UInt64) :
    difference data pattern start width diff = 0 ↔ diff = 0 ∧ ∀ i < width, data (start+i) = b := by
  rw [difference]
  split
  · rename_i more
    rw [uniform data pattern b pat,UInt64.or_eq_zero_iff,UInt64.xor_eq_zero_iff,chunk]
    constructor
    · rintro ⟨⟨init,head⟩,tail⟩
      refine ⟨init,?_⟩
      intro i lt
      by_cases small : i < 8
      · exact (head i small).trans (pat i small)
      simpa only [show start+8+(i-8) = start+i by omega] using tail (i-8) (by omega)
    · rintro ⟨init,all⟩
      exact ⟨⟨init,fun i lt => (all i (by omega)).trans (pat i lt).symm⟩,
        fun i lt => by simpa [Nat.add_assoc] using all (8+i) (by omega)⟩
  · rw [UInt64.or_eq_zero_iff,UInt64.xor_eq_zero_iff,chunk]
    constructor
    · rintro ⟨init,tail⟩
      exact ⟨init,fun i lt => by simpa [lt,pat i (by omega)] using tail i (by omega)⟩
    · rintro ⟨init,all⟩
      refine ⟨init,?_⟩
      intro i lt
      by_cases hit : i < width
      · simp [hit,all i hit,pat i lt]
      · simp [hit]
termination_by width
theorem color_eq :
    color builtin fold data width =
      if builtin && fold && (List.range width).all (fun i => data i == data 0)
      then some (data 0) else none := by
  have act := uniform data _ _ (fun _ lt => repeated_lane (data 0) lt) 0 width 0
  simp only [true_and,Nat.zero_add] at act
  simp [color,List.all_eq_true,act]

end ViveProofs.Renderer.Copying
