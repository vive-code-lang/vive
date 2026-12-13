-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.AddressWord.Extent
import Vive.Core.ByteRanges.View

/-! Relate the flat 64-bit host checks to half-open Core memory spans. -/
namespace Vive.Core.ByteRanges
open Vive.Memory

theorem valid_iff (v : View) : valid v = true ↔ v.fits := by
  by_cases empty : v.size = 0
  · simp [valid, View.fits, empty]
  have positive : v.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using empty
  have one : 1 ≤ v.size := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have limit := v.base.toNat_lt
  have top : v.base ≤ 0xffffffffffffffff := UInt64.le_iff_toNat_le.mpr (by simp [UInt64.size] at *; omega)
  simp [valid, View.fits, empty, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ one,
    UInt64.toNat_sub_of_le _ _ top, UInt64.size]
  omega

theorem no_overlap_iff (a b : View) :
    overlap a b = false ↔ a.loan.span.disjoint b.loan.span := by
  by_cases ha : a.size = 0
  · simp [overlap, ha, View.loan, Span.disjoint]
  by_cases hb : b.size = 0
  · simp [overlap, hb, View.loan, Span.disjoint]
  have ha' : a.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using ha
  have hb' : b.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hb
  by_cases order : a.base ≤ b.base
  · have le := UInt64.le_iff_toNat_le.mp order
    simp [overlap, ha, hb, order, View.loan, Span.disjoint, UInt64.lt_iff_toNat_lt,
          UInt64.toNat_sub_of_le _ _ order]
    omega
  · have lt : b.base.toNat < a.base.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr order
      omega
    have back : b.base ≤ a.base := UInt64.le_iff_toNat_le.mpr (by omega)
    simp [overlap, ha, hb, order, View.loan, Span.disjoint, UInt64.lt_iff_toNat_lt,
          UInt64.toNat_sub_of_le _ _ back]
    omega

namespace AddressWord

def ofView (v : View) : Range 64 := ⟨v.base.toBitVec, v.size.toBitVec⟩

theorem toBitVec64_eq_zero (x : UInt64) : x.toBitVec = 0#64 ↔ x = 0 := UInt64.toBitVec_inj

theorem opens64 (v : View) : (ofView v).opens = ByteRanges.opens v := by
  apply Bool.eq_iff_iff.mpr
  simp [Range.opens, Range.last, ofView, ByteRanges.opens, UInt64.le_iff_toBitVec_le, toBitVec64_eq_zero]

theorem bounds64 (v : View) : (ofView v).bounds =
    ((ByteRanges.bounds v).1.toBitVec, (ByteRanges.bounds v).2.toBitVec) := by
  by_cases h : v.size = 0
  · simp [ofView, Range.bounds, ByteRanges.bounds, h, BitVec.allOnes]
  · simp [ofView, Range.bounds, Range.last, ByteRanges.bounds, h, toBitVec64_eq_zero]

theorem overlap64 (a b : View) : overlap (ofView a) (ofView b) = ByteRanges.boundsOverlap a b := by
  rw [overlap, bounds64, bounds64]
  rfl

end AddressWord

theorem opens_eq_valid (v : View) : opens v = valid v := by
  apply Bool.eq_iff_iff.mpr
  rw [← AddressWord.opens64, AddressWord.opens_iff (by decide), valid_iff]
  simp [AddressWord.ofView, AddressWord.toBitVec64_eq_zero, View.fits, UInt64.size]

private theorem opened (v : View) (h : valid v) : (AddressWord.ofView v).opens :=
  (AddressWord.opens64 v).trans ((opens_eq_valid v).trans h)

private theorem last_toNat (v : View) (fits : valid v = true) (nonempty : v.size ≠ 0) :
    (v.base + (v.size - 1)).toNat = v.base.toNat + v.size.toNat - 1 :=
  (AddressWord.live_last (by decide) _ (opened v fits)
    (mt (AddressWord.toBitVec64_eq_zero v.size).mp nonempty)).2

theorem bounds_overlap_eq (va : valid a = true) (vb : valid b = true) :
    boundsOverlap a b = overlap a b := by
  have apart := AddressWord.no_overlap_iff (by decide) _ _ (opened a va) (opened b vb)
  rw [AddressWord.overlap64] at apart
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.ne_false_iff] using not_congr (apart.trans (no_overlap_iff a b).symm)

theorem overlapLast_eq (va : valid a = true) (vb : valid b = true) :
    overlapLast a b = overlap a b := by
  by_cases ha : a.size = 0
  · simp [overlapLast, overlap, ha]
  by_cases hb : b.size = 0
  · simp [overlapLast, overlap, hb]
  simpa [overlapLast, boundsOverlap, bounds, ha, hb] using bounds_overlap_eq va vb

private theorem mod_once {n u : Nat} (h : n < u + u) :
    n % u = if n < u then n else n - u := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem overlapOffset_eq (va : valid a = true) (vb : valid b = true) :
    overlapOffset a b = overlap a b := by
  rw [← overlapLast_eq va vb]
  by_cases ha : a.size = 0
  · simp [overlapOffset, overlapLast, ha]
  by_cases hb : b.size = 0
  · simp [overlapOffset, overlapLast, hb]
  have na : a.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using ha
  have nb : b.size.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hb
  have one : 1 ≤ b.size := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have tail : (b.size - 1).toNat = b.size.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ one]; rfl
  have aw := a.size.toNat_lt
  have ab := a.base.toNat_lt
  have bw := b.size.toNat_lt
  have boundsA := ((valid_iff a).mp va).resolve_left ha
  have boundsB := ((valid_iff b).mp vb).resolve_left hb
  simp only [UInt64.size] at aw ab bw boundsA boundsB
  have width := @mod_once (a.size.toNat + (b.size.toNat - 1)) (2^64) (by omega)
  have dist := @mod_once (2^64 - a.base.toNat + (b.base.toNat + b.size.toNat - 1)) (2^64) (by omega)
  simp only [overlapOffset, overlapLast, ha, hb, or_self, ite_false]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub,
      last_toNat b vb hb, UInt64.toNat_add, tail, UInt64.le_iff_toNat_le,
      UInt64.le_iff_toNat_le, last_toNat a va ha, last_toNat b vb hb, width, dist]
  split <;> split <;> omega

/-- Equal positive extents aligned to their width overlap only at the same
    address. The C helper uses this fact when Clang knows the alignment. -/
theorem overlapOffset_aligned (a b : View) (va : valid a = true) (vb : valid b = true)
    (width i j : Nat) (positive : 0 < width)
    (alen : a.size.toNat = width) (blen : b.size.toNat = width)
    (astart : a.base.toNat = width * i) (bstart : b.base.toNat = width * j) :
    overlapOffset a b = false ↔ a.base ≠ b.base := by
  rw [overlapOffset_eq va vb, no_overlap_iff]
  have nonempty : width ≠ 0 := by omega
  simp [View.loan, Span.disjoint, alen, blen, astart, bstart, nonempty, ← UInt64.toNat_inj]
  constructor
  · rintro (h | h) eq <;> omega
  · intro ne
    have different : i ≠ j := fun eq => ne (congrArg (width * ·) eq)
    by_cases ij : i < j
    · left
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left width (Nat.succ_le_of_lt ij)
    · right
      have ji : j.succ ≤ i := by omega
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left width ji

def compatible (a b : View) : Bool :=
  (a.mode == .read && b.mode == .read) || !overlap a b

theorem compatible_iff (a b : View) :
    compatible a b = true ↔ a.loan.compatible b.loan := by
  simp [compatible, no_overlap_iff, Loan.compatible, View.loan, or_comm]

/-- At a word boundary even the highest nonzero start has room for eight
    bytes. Against earlier aligned words only an equal address conflicts.
    Any bucket function puts that address in the bucket we search. -/
theorem word_result_apart (a : View) (prior : List View) (bucket : UInt64 → UInt8)
    (width : a.size = 8) (aligned : a.base.toNat % 8 = 0)
    (opened : ∀ b ∈ prior, valid b = true ∧ b.size = 8 ∧ b.base.toNat % 8 = 0) :
    (valid a = true ∧ ∀ b ∈ prior, overlapOffset a b = false) ↔
    (a.base ≠ 0 ∧ ∀ b ∈ prior, bucket a.base = bucket b.base → a.base ≠ b.base) := by
  have room : valid a = true ↔ a.base ≠ 0 := by
    have bound := a.base.toNat_lt
    simp [valid_iff,View.fits,width,UInt64.size] at *
    omega
  have apart (v : valid a = true) (b : View) (mem : b ∈ prior) :
      overlapOffset a b = false ↔ a.base ≠ b.base := by
    obtain ⟨valid_,size,align⟩ := opened b mem
    exact overlapOffset_aligned a b v valid_ 8 (a.base.toNat/8) (b.base.toNat/8)
      (by decide) (by simp [width]) (by simp [size]) (by omega) (by omega)
  constructor
  · rintro ⟨v,h⟩
    exact ⟨room.mp v, fun b mem _ => (apart v b mem).mp (h b mem)⟩
  · rintro ⟨live,h⟩
    let v := room.mpr live
    exact ⟨v, fun b mem => (apart v b mem).mpr fun e => h b mem (congrArg bucket e) e⟩

/-- Check every unordered pair, including two occurrences of the same argument. -/
def admit : List View → Bool
  | [] => true
  | v :: rest => valid v && rest.all (compatible v) && admit rest

theorem admit_iff (views : List View) :
    admit views = true ↔ (∀ v ∈ views, v.fits) ∧
      views.Pairwise (fun a b => a.loan.compatible b.loan) := by
  induction views with
  | nil => simp [admit]
  | cons v rest ih => simp [admit, ih, valid_iff, compatible_iff, and_assoc, and_left_comm, and_comm]

/-- A size_t subtraction can combine a required minimum with the upper
    representable word count. Wrapped smaller counts fall above the interval. -/
theorem unsigned_between (x lo hi : UInt64) (ordered : lo ≤ hi) :
    x - lo ≤ hi - lo ↔ lo ≤ x ∧ x ≤ hi := by
  have cap := UInt64.toNat_lt hi
  have bot := UInt64.toNat_lt lo
  have value := UInt64.toNat_lt x
  rw [UInt64.le_iff_toNat_le] at ordered
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ordered)]
  rw [UInt64.toNat_sub]
  rw [@mod_once (2^64 - lo.toNat + x.toNat) (2^64) (by omega)]
  split <;> omega

end Vive.Core.ByteRanges
