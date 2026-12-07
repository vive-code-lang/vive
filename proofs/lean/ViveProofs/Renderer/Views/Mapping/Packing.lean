-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Layout

/-! The packed C load combines byte lanes with OR. The residual
    sequence uses XOR on the same shifted words. Distinct layout
    lanes occupy disjoint bit positions in either byte order. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive.Core (ByteLayout)
open Vive.C.ByteIO (lanes assemble)
variable {l : ByteLayout} {f : Nat → UInt8}

def shifted (l : ByteLayout) (f : Nat → UInt8) (i : Nat) := (f i).toUInt64 <<< (l.shiftAt i).toUInt64

def acc (l : ByteLayout) (f : Nat → UInt8) : Nat → UInt64
  | 0 => 0
  | k+1 => acc l f k ||| shifted l f k

private theorem separate (a : i < k) (b : k < l.bytes) :
    l.shiftAt i + 8 ≤ l.shiftAt k ∨ l.shiftAt k + 8 ≤ l.shiftAt i := by
  unfold ByteLayout.shiftAt
  cases l.bigEndian <;> simp <;> omega

theorem zero (valid : i < l.bytes) (away : pos < l.shiftAt i ∨ l.shiftAt i+8 ≤ pos) :
    (shifted l f i).toNat.testBit pos = false := by
  have shift := ByteIO.valid_shift l valid
  have width : (l.shiftAt i).toUInt64.toNat % 64 = l.shiftAt i := by
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans shift (by decide)),Nat.mod_eq_of_lt shift]
  simp only [shifted,UInt64.toNat_shiftLeft,width,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  rcases away with low|high
  · simp [Nat.not_le_of_gt low]
  · have lt : (f i).toUInt64.toNat < 2^(pos-l.shiftAt i) := by
      have first : (f i).toUInt64.toNat < 2^8 := by simpa using (f i).toNat_lt
      exact Nat.lt_of_lt_of_le first (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow lt]
    simp

private theorem pending (more : k ≤ i) (hit : i < l.bytes) (a : l.shiftAt i ≤ pos) (b : pos < l.shiftAt i+8) :
    (acc l f k).toNat.testBit pos = false := by
  induction k with
  | zero => simp [acc]
  | succ n ih =>
    have gap := separate (l:=l) (i:=n) more hit
    have z := zero (f:=f) (i:=n) (l:=l) (pos:=pos) (by omega) (by omega)
    rw [acc,UInt64.toNat_or,Nat.testBit_or,ih (by omega),z]
    rfl

theorem extend (hit : k < l.bytes) : acc l f k ^^^ shifted l f k = acc l f (k+1) := by
  apply UInt64.toNat_inj.mp
  refine Nat.eq_of_testBit_eq fun pos => ?_
  rw [acc,UInt64.toNat_xor,UInt64.toNat_or,Nat.testBit_xor,Nat.testBit_or]
  by_cases low : pos < l.shiftAt k ∨ l.shiftAt k+8 ≤ pos
  · rw [zero hit low]; simp
  · rw [pending (Nat.le_refl k) hit (by omega) (by omega)]; simp

/-- All bytes in the decoded prefix fit below bit 32. -/
theorem prefix32 (small : (if l.bigEndian then l.bytes else k) ≤ 4) :
    (acc l f k).toNat < 2^32 := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [acc,UInt64.toNat_or]
    apply Nat.or_lt_two_pow (ih (by split at small <;> simp_all <;> omega))
    have bound : l.shiftAt k ≤ 24 := by
      unfold ByteLayout.shiftAt
      split at small <;> simp_all <;> omega
    have top := Nat.pow_le_pow_right (n := 2) (by decide) bound
    have byte_ : (f k).toUInt64.toNat ≤ 255 := by simpa using Nat.le_of_lt_succ (f k).toNat_lt
    have fit := Nat.mul_le_mul byte_ top
    rw [shifted,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt bound (by decide)),
      Nat.mod_eq_of_lt (by omega : l.shiftAt k < 64),Nat.shiftLeft_eq]
    omega

theorem assembled : acc l f l.bytes = assemble (lanes l) f := by
  unfold assemble lanes
  generalize l.bytes = k
  induction k with
  | zero => rfl
  | succ n ih => rw [acc,ih,List.range_succ,List.map_append,List.foldl_append]; rfl

theorem pack {v : Vive.Core.Reference.ByteView} {m : Vive.Core.Reference.Memory} :
    acc l (ByteIO.fetch v m i) l.bytes = v.wordAt m i l :=
  assembled.trans (ByteIO.assembled _ _ _ _)

end ViveProofs.Renderer.Views.Mapping
