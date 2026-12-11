-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Adapter
import Vive.Core.ByteRanges.Overlap

/-! A pointer wrapper checks each result's extent and every later
partner before the call. The single-result ABI expects its caller
to supply the one destination directly. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core.ByteRanges

export Vive.Compiler.ValueABI.Rendered (checks required)

def Lives (dst : Destinations) (i : Nat) := (dst i).toNat > 0 ∧ (dst i).toNat + 8 ≤ 2^64

def Apart (dst : Destinations) (i j : Nat) :=
  (dst i).toNat + 8 ≤ (dst j).toNat ∨ (dst j).toNat + 8 ≤ (dst i).toNat

private theorem lives_iff : valid (resultAt (dst i)) ↔ Lives dst i := by
  rw [valid_iff]
  simp [View.fits,resultAt,Lives,← UInt64.toNat_inj,UInt64.size]
  omega

private theorem apart_iff (a : Lives dst i) (b : Lives dst j) :
    (RangeTest.apart i j).passes dst ↔ Apart dst i j := by
  simp only [RangeTest.passes, Bool.not_eq_true']
  rw [overlapOffset_eq (lives_iff.mpr a) (lives_iff.mpr b), no_overlap_iff]
  simp [View.loan,Vive.Memory.Span.disjoint,resultAt,Apart]

open Vive.Compiler.ValueABI.Rendered (separations)

private theorem pairs_iff (is : List Nat) (test : RangeTest → Bool)
    (apart : ∀ i j, Lives dst i → Lives dst j → (test (.apart i j) ↔ Apart dst i j))
    (live : ∀ i ∈ is, Lives dst i) :
    (separations is).all test ↔ is.Pairwise (Apart dst) := by
  induction is with
  | nil => simp [separations]
  | cons i tail ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp live
    simp only [separations,List.all_append,List.all_map,Bool.and_eq_true,ih rest,List.pairwise_cons,
      List.all_eq_true,Function.comp_apply]
    exact and_congr_left fun _ => forall₂_congr fun j hj => apart i j first (rest j hj)

/-- Overlap need only agree on valid extents. A failed validity test
    rejects the frame regardless of the comparison's value. -/
theorem linked_checks (is : List Nat) (test : RangeTest → Bool)
    (one : ∀ i, test (.valid i) = valid (resultAt (dst i)))
    (two : ∀ i j, valid (resultAt (dst i)) → valid (resultAt (dst j)) →
      test (.apart i j) = (RangeTest.apart i j).passes dst) :
    (checks is).all test ↔ (∀ i ∈ is, Lives dst i) ∧ is.Pairwise (Apart dst) := by
  rw [checks,List.all_append,Bool.and_eq_true,List.all_map,List.all_eq_true]
  simp only [Function.comp_apply,one,lives_iff]
  apply and_congr_right
  intro live
  refine pairs_iff is test ?_ live
  intro i j a b
  rw [two i j (lives_iff.mpr a) (lives_iff.mpr b)]
  exact apart_iff a b

theorem checks_iff (is : List Nat) :
    (checks is).all (·.passes dst) ↔ (∀ i ∈ is, Lives dst i) ∧ is.Pairwise (Apart dst) :=
  linked_checks is _ (fun _ => rfl) (fun _ _ _ _ => rfl)

def DestinationsOK (a : TupleAdapter) (dst : Destinations) :=
  ¬a.byValue → a.count ≠ 1 → (∀ i < a.count, Lives dst i) ∧
    (List.range a.count).Pairwise (Apart dst)

theorem range_decision (a : TupleAdapter) (tested : a.ranges = required a) :
    a.ranges.all (·.passes dst) ↔ DestinationsOK a dst := by
  unfold DestinationsOK
  rw [tested,required]
  by_cases flag : a.byValue <;> by_cases single : a.count = 1 <;>
    simp [flag,single,checks_iff, -List.all_eq_true]

/-- For pointer results the destination bases are pairwise distinct,
including at the singleton arity. -/
theorem DestinationsOK.unique {i j : Nat} (ok : DestinationsOK a dst) (pointer : ¬a.byValue)
    (left : i < a.count) (right : j < a.count) (same : (dst i).toNat = (dst j).toNat) : i = j := by
  by_cases one : a.count = 1
  · omega
  have pairs := (ok pointer one).2
  have all (u v : Nat) (lt : u < v) (hi : v < a.count) : Apart dst u v := by
    have h := List.pairwise_iff_getElem.mp pairs u v (by simp; omega) (by simpa) lt
    rwa [List.getElem_range,List.getElem_range] at h
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := all i j lt right; unfold Apart at this; omega
  · exact eq
  · have := all j i gt left; unfold Apart at this; omega

end ViveProofs.ABI.Tuple
