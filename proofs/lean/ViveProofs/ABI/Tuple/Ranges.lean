-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Tuple

/-! A pointer wrapper checks each result's extent and every later
partner before the call. The single-result ABI expects its caller
to supply the one destination directly. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core.ByteRanges

def checks : List Nat → List RangeTest
  | [] => []
  | i::tail => .valid i :: tail.map (.apart i) ++ checks tail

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

theorem checks_iff (is : List Nat) :
    (checks is).all (·.passes dst) ↔ (∀ i ∈ is, Lives dst i) ∧ is.Pairwise (Apart dst) := by
  induction is with
  | nil => simp [checks]
  | cons i tail ih =>
    simp only [checks,List.all_append,List.all_cons,List.all_map, Bool.and_eq_true,ih,
      List.forall_mem_cons,List.pairwise_cons]
    simp only [List.all_eq_true,Function.comp_apply]
    constructor
    · rintro ⟨⟨a,pairs⟩,bs,other⟩
      have live := lives_iff.mp a
      exact ⟨⟨live,bs⟩,fun j hj => (apart_iff live (bs j hj)).mp (pairs j hj),other⟩
    · rintro ⟨⟨a,bs⟩,pairs,other⟩
      exact ⟨⟨lives_iff.mpr a,fun j hj => (apart_iff a (bs j hj)).mpr (pairs j hj)⟩,bs,other⟩

def required (a : TupleAdapter) :=
  if a.byValue ∨ a.count = 1 then [] else checks (List.range a.count)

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
