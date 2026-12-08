import Vive.Core.ByteRanges.AddressWord
import Vive.Core.ByteRanges

namespace Vive.Core.ByteRanges.AddressWord
open Vive.Memory

def of32 (base size : UInt32) : Range 32 := ⟨base.toBitVec, size.toBitVec⟩

private theorem zero32 (x : UInt32) : x.toBitVec = 0#32 ↔ x = 0 := UInt32.toBitVec_inj

/-- Unsigned C branches, specialized to actual 32-bit words. -/
def opens32 (base size : UInt32) :=
  size == 0 || (base != 0 && decide (base ≤ base + (size - 1)))

def bounds32 (base size : UInt32) : UInt32 × UInt32 :=
  if size = 0 then (0xffffffff, 0) else (base, base + (size - 1))

def overlaps32 (p n q m : UInt32) :=
  decide ((bounds32 p n).1 ≤ (bounds32 q m).2 ∧ (bounds32 q m).1 ≤ (bounds32 p n).2)

theorem opens32_bridge (p n : UInt32) : (of32 p n).opens = opens32 p n := by
  apply Bool.eq_iff_iff.mpr
  simp [Range.opens, Range.last, of32, opens32, UInt32.le_iff_toBitVec_le, zero32]

theorem bounds32_bridge (p n : UInt32) : (of32 p n).bounds =
    ((bounds32 p n).1.toBitVec, (bounds32 p n).2.toBitVec) := by
  by_cases h : n = 0
  · simp [of32, Range.bounds, bounds32, h, BitVec.allOnes]
  · simp [of32, Range.bounds, Range.last, bounds32, h, zero32]

theorem overlaps32_bridge (p n q m : UInt32) :
    overlap (of32 p n) (of32 q m) = overlaps32 p n q m := by
  rw [overlap, bounds32_bridge, bounds32_bridge]
  rfl

theorem opens32_iff (p n : UInt32) : opens32 p n = true ↔
    n = 0 ∨ (p ≠ 0 ∧ p.toNat + n.toNat ≤ 2^32) := by
  rw [← opens32_bridge, opens_iff (by decide)]
  simp [of32, zero32]

theorem no_overlap32_iff (p n q m : UInt32) (a : opens32 p n = true) (b : opens32 q m = true) :
    overlaps32 p n q m = false ↔ (Span.mk 0 p.toNat n.toNat).disjoint ⟨0,q.toNat,m.toNat⟩ := by
  rw [← overlaps32_bridge, no_overlap_iff (by decide) _ _ ((opens32_bridge p n).trans a) ((opens32_bridge q m).trans b)]
  rfl

/-- The full-width specialization agrees with the shipping, split host-wrapper
    predicate. The word result, concrete view mode and list order are unchanged. -/
theorem split64_iff (view : α → View) (args : List α) (outs : List UInt64) :
    splitChecks (fun a => ofView (view a)) (fun a => (view a).mode) args (outs.map UInt64.toBitVec) ↔
      ByteRanges.ExportChecks ByteRanges.boundsOverlap view args outs := by
  rw [splitChecks_iff (by decide), ByteRanges.export_bounds_iff, ByteRanges.admit_iff]
  simp only [List.forall_mem_append, List.forall_mem_map, List.pairwise_append, List.pairwise_map]
  simp [Range.fits, Range.loan, Range.span, ofView, wordAt, resultAt, View.fits, View.loan, toBitVec64_eq_zero,
    UInt64.size, and_assoc]

/-- Actual 32-bit addresses and counts, with the existing Core eight-byte
    result convention. Every result is an exclusive loan on eight bytes. -/
theorem split32_iff (base size : α → UInt32) (mode : α → Mode) (args : List α) (outs : List UInt32) :
    splitChecks (fun a => of32 (base a) (size a)) mode args (outs.map UInt32.toBitVec) ↔
    (∀ o ∈ outs, o ≠ 0 ∧ o.toNat + 8 ≤ 2^32) ∧
    (∀ a ∈ args, size a = 0 ∨ (base a ≠ 0 ∧ (base a).toNat + (size a).toNat ≤ 2^32)) ∧
    ((outs.map fun (o : UInt32) => Loan.mk ⟨0,o.toNat,8⟩ .write) ++
      args.map fun a => Loan.mk ⟨0,(base a).toNat,(size a).toNat⟩ (mode a)).Pairwise Loan.compatible := by
  rw [splitChecks_iff (by decide)]
  simp [Range.fits, Range.loan, Range.span, of32, wordAt, zero32, List.forall_mem_map, List.map_map,
    Function.comp_def]

end Vive.Core.ByteRanges.AddressWord
