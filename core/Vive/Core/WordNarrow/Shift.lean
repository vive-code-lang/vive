-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.WordNarrow

/-- A logical right shift then sees no discarded high bits and its effective
    count is valid for a 32-bit C operand. -/
def fitsShift32 (source count : Nat) : Bool :=
  source < UInt32.size && count < 32

inductive Shift where
  | word32 (amount : Nat)
  | zero

/-- A slot mask in physical order. Private locals start at `first`. Earlier
    marks in a callee summary preserve bounds supplied by its caller. -/
structure Selection where
  first : Nat := 0
  mask : Array Bool := #[]

/-- Local selection discards the mask when no private word survives. -/
@[inline] def Selection.isEmpty (s : Selection) := s.mask.isEmpty

@[inline] def Selection.marked (s : Selection) (slot : Nat) := s.mask[slot]?.getD false

@[inline] def Selection.contains (s : Selection) (slot : Nat) :=
  decide (s.first ≤ slot) && s.marked slot

def Selection.toList (s : Selection) := (List.range s.mask.size).filter s.contains

instance : Membership Nat Selection := ⟨fun s i => i ∈ s.toList⟩

theorem Selection.members_live (s : Selection) : s.toList.contains = s.contains := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,Selection.toList,List.mem_filter,List.mem_range]
  by_cases h : i < s.mask.size
  · simp [h]
  · simp [h,Selection.contains,Selection.marked,Array.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem Selection.contains_iff_mem {s : Selection} : s.contains i = true ↔ i ∈ s := by
  rw [← s.members_live]
  exact List.contains_iff_mem

def shift? (slots : Selection) (i : Nat) (k : UInt64) : Option Shift :=
  if slots.contains i then
    let n := k.toNat % 64
    some (if n < 32 then .word32 n else .zero)
  else none

end Vive.Core.WordNarrow
