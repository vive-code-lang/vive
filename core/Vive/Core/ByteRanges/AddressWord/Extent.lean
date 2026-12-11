-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Check

/-! Unsigned host extents and their inclusive bounds at any positive address width. -/
namespace Vive.Core.ByteRanges.AddressWord
open Vive.Memory

structure Range (w : Nat) where
  base : BitVec w
  bytes : BitVec w

def Range.span (r : Range w) : Span := ⟨0, r.base.toNat, r.bytes.toNat⟩

def Range.fits (r : Range w) := r.bytes = 0 ∨ (r.base ≠ 0 ∧ r.base.toNat + r.bytes.toNat ≤ 2^w)
def Range.loan (r : Range w) (m : Mode) : Loan := ⟨r.span, m⟩

/-- C computes this endpoint in the unsigned pointer word. -/
def Range.last (r : Range w) := r.base + (r.bytes - 1)

def Range.opens (r : Range w) := r.bytes == 0 || (r.base != 0 && decide (r.base ≤ r.last))

def Range.bounds (r : Range w) : BitVec w × BitVec w :=
  if r.bytes = 0 then (BitVec.allOnes w, 0) else (r.base, r.last)

def overlap (a b : Range w) := decide (a.bounds.1 ≤ b.bounds.2 ∧ b.bounds.1 ≤ a.bounds.2)

private theorem positive (x : BitVec w) (h : x ≠ 0) : 0 < x.toNat := by
  by_cases z : x.toNat = 0
  · exact False.elim (h (BitVec.eq_of_toNat_eq (by simpa using z)))
  · omega

private theorem last_nat (hw : 0 < w) (r : Range w) (hn : r.bytes ≠ 0) :
    r.last.toNat = (r.base.toNat + (r.bytes.toNat - 1)) % 2^w := by
  have n := positive r.bytes hn
  have one_nat : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have one : (1 : BitVec w) ≤ r.bytes := BitVec.le_def.mpr (by rw [one_nat]; omega)
  rw [Range.last, BitVec.toNat_add, BitVec.toNat_sub_of_le one, one_nat]

/-- A nonempty interval opens precisely when its first byte is nonnull and its
    mathematical one-past address fits up to and including the address-space size. -/
theorem opens_iff (hw : 0 < w) (r : Range w) :
    r.opens = true ↔ r.bytes = 0 ∨ (r.base ≠ 0 ∧ r.base.toNat + r.bytes.toNat ≤ 2^w) := by
  by_cases empty : r.bytes = 0
  · simp [Range.opens, empty]
  have size := positive r.bytes empty
  have small := r.bytes.isLt
  have base := r.base.isLt
  have last := last_nat hw r empty
  by_cases fits : r.base.toNat + r.bytes.toNat ≤ 2^w
  · rw [Nat.mod_eq_of_lt (by omega)] at last
    have le : r.base ≤ r.last := BitVec.le_def.mpr (by omega)
    simp [Range.opens, empty, fits, le]
  · have wraps : 2^w ≤ r.base.toNat + (r.bytes.toNat - 1) := by omega
    rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (by omega)] at last
    have tooSmall : ¬r.base ≤ r.last := fun le => by have := BitVec.le_def.mp le; omega
    simp [Range.opens, empty, fits, tooSmall]

/-- A nonempty open range starts above zero and its last byte does not wrap. -/
theorem live_last (hw : 0 < w) (r : Range w) (ok : r.opens = true) (hn : r.bytes ≠ 0) :
    0 < r.base.toNat ∧ r.last.toNat = r.base.toNat + r.bytes.toNat - 1 := by
  obtain ⟨base, fit⟩ := ((opens_iff hw r).mp ok).resolve_left hn
  have n := positive r.bytes hn
  have last := last_nat hw r hn
  rw [Nat.mod_eq_of_lt (by omega)] at last
  exact ⟨positive r.base base, by omega⟩

private theorem empty_bounds (r : Range w) (h : r.bytes = 0) :
    r.bounds = (BitVec.allOnes w, 0) := if_pos h

private theorem live_bounds (r : Range w) (h : r.bytes ≠ 0) :
    r.bounds = (r.base, r.last) := if_neg h

/-- The C comparison on two opened inclusive ranges is exactly the overlap
    relation on the existing half-open Core memory spans, including empty views. -/
theorem no_overlap_iff (hw : 0 < w) (a b : Range w) (oa : a.opens = true) (ob : b.opens = true) :
    overlap a b = false ↔ a.span.disjoint b.span := by
  by_cases ea : a.bytes = 0 <;> by_cases eb : b.bytes = 0
  · rw [overlap, empty_bounds a ea, empty_bounds b eb]
    have := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    simp [Range.span, Span.disjoint, ea, eb, BitVec.le_def]
    omega
  · have pos := (live_last hw b ob eb).1
    rw [overlap, empty_bounds a ea, live_bounds b eb]
    simp [Range.span, Span.disjoint, ea, BitVec.le_def]
    omega
  · have pos := (live_last hw a oa ea).1
    rw [overlap, live_bounds a ea, empty_bounds b eb]
    simp [Range.span, Span.disjoint, eb, BitVec.le_def]
    omega
  · obtain ⟨_, lastA⟩ := live_last hw a oa ea
    obtain ⟨_, lastB⟩ := live_last hw b ob eb
    have n := positive a.bytes ea
    have m := positive b.bytes eb
    rw [overlap, live_bounds a ea, live_bounds b eb]
    simp [Range.span, Span.disjoint, BitVec.le_def, lastA, lastB]
    omega

/-- A nonempty typed host view needs aligned bytes that fit both size_t
    and the remaining address space. The native guard divides first. -/
def elementLimit (base : BitVec w) (sizeMax size alignment : Nat) : Nat :=
  if base ≠ 0 ∧ base.toNat % alignment = 0 then min sizeMax (2^w - base.toNat) / size else 0

/-- Unsigned negation of a flat address counts bytes through the last address.
    The null word has capacity zero. -/
private theorem negated_extent (base : BitVec w) :
    (-base).toNat = if base = 0 then 0 else 2^w - base.toNat := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact BitVec.toNat_neg_of_pos (positive base h)

theorem opens_negated_extent (hw : 0 < w) (r : Range w) :
    r.opens = true ↔ r.bytes ≤ -r.base := by
  rw [opens_iff hw, BitVec.le_def, negated_extent]
  have addr := r.base.isLt
  have empty : r.bytes = 0 ↔ r.bytes.toNat = 0 :=
    ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  rw [empty]
  by_cases h : r.base = 0
  · simp only [ne_eq, h, not_true_eq_false, false_and, or_false, ite_true]
    omega
  · simp only [ne_eq, h, not_false_eq_true, true_and, ite_false]
    omega

theorem elementLimit_negated_extent (base : BitVec w) (size alignment : Nat) :
    elementLimit base (2^w - 1) size alignment =
      if base.toNat % alignment = 0 then (-base).toNat / size else 0 := by
  rw [elementLimit, negated_extent]
  by_cases h : base = 0
  · simp [h]
  · have bound := positive base h
    have room : min (2^w - 1) (2^w - base.toNat) = 2^w - base.toNat := by omega
    simp only [ne_eq, h, not_false_eq_true, true_and, if_false, room]

theorem elements_open_iff (hw : 0 < w) (base : BitVec w) (count sizeMax size alignment : Nat)
    (hs : 0 < size) :
    let r : Range w := ⟨base, BitVec.ofNat w (count * size)⟩
    count ≤ elementLimit base sizeMax size alignment ↔
      (count = 0 ∨ base.toNat % alignment = 0) ∧ count * size ≤ sizeMax ∧
      r.bytes.toNat = count * size ∧ r.opens = true := by
  dsimp only
  rw [opens_iff hw]
  by_cases empty : count = 0
  · simp [empty]
  have extent := Nat.mul_pos (Nat.pos_of_ne_zero empty) hs
  have addr := base.isLt
  constructor
  · intro valid
    unfold elementLimit at valid
    split at valid
    · rename_i ok
      rw [Nat.le_div_iff_mul_le hs, Nat.le_min] at valid
      have live := positive base ok.1
      have length : (BitVec.ofNat w (count * size)).toNat = count * size :=
        Nat.mod_eq_of_lt (by omega)
      exact ⟨.inr ok.2, valid.1, length, .inr ⟨ok.1, by dsimp only; omega⟩⟩
    · omega
  · rintro ⟨align,bounded,len,open_⟩
    have nonempty : BitVec.ofNat w (count * size) ≠ 0 := by
      intro h
      have z : count * size = 0 := by simpa [h] using len.symm
      omega
    obtain ⟨live, fits⟩ := open_.resolve_left nonempty
    rw [elementLimit, if_pos ⟨live,align.resolve_left empty⟩, Nat.le_div_iff_mul_le hs, Nat.le_min]
    exact ⟨bounded,by dsimp only at fits; omega⟩

end Vive.Core.ByteRanges.AddressWord
