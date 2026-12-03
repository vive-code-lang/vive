-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Std.Data.TreeMap.Lemmas

/-! The narrow mask and shared 64-bit chunks implement the same indexed
    Boolean update, including the transition that erases an empty chunk. -/

namespace Vive.Core.Occupancy

private def bit (i : Nat) : UInt64 := 1 <<< (i%64).toUInt64

private theorem bit_nat (i : Nat) : (bit i).toNat = 2^(i%64) := by
  have bound : i % 64 < 64 := by omega
  have fits : i % 64 < 2 ^ 64 := by omega
  have pow : 2 ^ (i%64) < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) bound
  simp [bit,UInt64.toNat_shiftLeft,Nat.one_shiftLeft,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt pow]

private theorem masked (x n : Nat) : (x &&& 2^n) = if x.testBit n then 2^n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases same : n = i
  · subst i
    split <;> simp_all [Nat.testBit_two_pow]
  split <;> simp [Nat.testBit_two_pow,same]

private theorem read (x : UInt64) (i : Nat) : ((x &&& bit i) != 0) = x.toNat.testBit (i%64) := by
  have val := masked x.toNat (i%64)
  rw [← bit_nat,← UInt64.toNat_and] at val
  cases eq : x.toNat.testBit (i%64)
  · simp [eq] at val
    have z : x &&& bit i = 0 := UInt64.toNat_inj.mp val
    simp [z]
  rw [if_pos eq,bit_nat] at val
  exact bne_iff_ne.mpr (by intro z; rw [z] at val; exact Nat.ne_of_gt (Nat.pow_pos (by decide)) val.symm)

private abbrev Words := Std.TreeMap Nat UInt64

private def store (words : Words) (i : Nat) (x : UInt64) :=
  if x == 0 then words.erase i else words.insert i x

private theorem store_get (ws : Words) (i j : Nat) (x : UInt64) :
    (store ws i x).getD j 0 = if i = j then x else ws.getD j 0 := by
  unfold store
  split <;> simp_all [Std.TreeMap.getD_erase,Std.TreeMap.getD_insert]

private def toggle (s : Occupancy) (i : Nat) : Occupancy :=
  match s with
  | .narrow bits => .narrow (bits ^^^ (1 <<< i))
  | .wide words => .wide (store words (i/64) (words.getD (i/64) 0 ^^^ bit i))

private theorem read_wide (ws : Words) (i : Nat) :
    (wide ws).contains i = (ws.getD (i/64) 0).toNat.testBit (i%64) := read _ _

private theorem flipped (s : Occupancy) (i j : Nat) :
    (toggle s i).contains j = (s.contains j ^^ decide (i=j)) := by
  cases s with
  | narrow b => simp [toggle,contains,Nat.one_shiftLeft,Nat.testBit_two_pow]
  | wide ws =>
    rw [toggle,read_wide,store_get,read_wide]
    by_cases word : i/64 = j/64
    · have offset : i % 64 = j % 64 ↔ i = j := by omega
      simp [word,UInt64.toNat_xor,bit_nat,Nat.testBit_two_pow,offset]
    have diff : i ≠ j := by omega
    simp [word,diff]

@[simp] theorem contains_set (s : Occupancy) (i j : Nat) (value : Bool) :
    (s.set i value).contains j = if i = j then value else s.contains j := by
  change (if s.contains i == value then s else toggle s i).contains j = _
  by_cases eq : i = j
  · subst j
    cases value <;> cases h : s.contains i <;> simp [h,flipped]
  split <;> simp [eq,flipped]

@[simp] theorem empty_narrow (i : Nat) : (narrow 0).contains i = false := by simp [contains]

@[simp] theorem empty_wide (i : Nat) : (wide {}).contains i = false := by simp [read_wide]

end Vive.Core.Occupancy
