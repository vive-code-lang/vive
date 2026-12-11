-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ranges
import Vive.Core.ByteRanges.Overlap

namespace Vive.C.Views
open Core.ByteRanges

theorem Region.apart.symm (h : Region.apart a v w) : Region.apart a w v := by
  unfold Region.apart Memory.Span.disjoint at *
  omega

/-- The direct intersection calculation needs valid inputs. The
    enclosing preflight rejects any other input via its validity test. -/
structure Helpers.Linked (h : Helpers) : Prop where
  valid : ∀ v, h.valid v = Core.ByteRanges.valid v
  open_ : ∀ v, h.open_ v = opens v
  overlap : ∀ v w, Core.ByteRanges.valid v → Core.ByteRanges.valid w → h.overlap v w = overlapOffset v w
  cached : ∀ v w, h.cached v w = boundsOverlap v w

private theorem fits (ok : Helpers.Linked h) (a : Addresses) (v : Region) (cached : Bool) :
    Test.passes a ⟨.valid v,cached⟩ h ↔ (v.range a).fits := by
  cases cached <;> simp [Test.passes,ok.valid,ok.open_,opens_eq_valid,valid_iff]

private theorem separate (ok : Helpers.Linked h) (a : Addresses) (v w : Region) (left : (v.range a).fits) (right : (w.range a).fits) (cached : Bool) :
    Test.passes a ⟨.apart v w,cached⟩ h ↔ Region.apart a v w := by
  have hv := (valid_iff _).mpr left
  have hw := (valid_iff _).mpr right
  cases cached <;> simp [Test.passes,ok.overlap _ _ hv hw,ok.cached,bounds_overlap_eq hv hw,overlapOffset_eq hv hw,Region.apart,no_overlap_iff]

private theorem tested (ok : passed a tests h) (member : check ∈ tests.map Test.check) :
    ∃ cached, Test.passes a ⟨check,cached⟩ h := by
  obtain ⟨⟨key,cache⟩,h,rfl⟩ := List.mem_map.mp member
  exact ⟨cache,List.all_eq_true.mp ok _ h⟩

/-- The parsed tests accept precisely the mathematical interval policy.
    This includes aliasing between different positions whose pointers
    are equal, empty ranges, and the largest representable last byte. -/
theorem Covers.linked (proof : Covers regions tests) (link : Helpers.Linked h) (a : Addresses) :
    passed a tests h ↔ Admitted a regions := by
  constructor
  · intro ok
    have all v (hv : v ∈ regions) : (v.range a).fits := by
      obtain ⟨cache,test⟩ := tested ok (proof.2.1 v hv)
      exact (fits link ..).mp test
    refine ⟨all,fun v hv w hw distinct writes => ?_⟩
    rcases proof.2.2 v hv w hw distinct writes with vw | wv
    · obtain ⟨cache,test⟩ := tested ok vw
      exact (separate link _ _ _ (all v hv) (all w hw) _).mp test
    · obtain ⟨cache,test⟩ := tested ok wv
      exact Region.apart.symm ((separate link _ _ _ (all w hw) (all v hv) _).mp test)
  · intro ok
    apply List.all_eq_true.mpr
    rintro ⟨key,cache⟩ member
    have requirement := proof.1 _ member
    cases key with
    | valid v => exact (fits link ..).mpr (ok.fits _ requirement)
    | apart v w =>
      obtain ⟨hv,hw,distinct,write⟩ := requirement
      apply (separate link _ _ _ (ok.fits v hv) (ok.fits w hw) _).mpr
      rcases write with v' | w'
      · exact ok.separate v hv w hw distinct v'
      · exact Region.apart.symm (ok.separate w hw v hv distinct.symm w')

theorem Covers.exact (proof : Covers regions tests) (a : Addresses) : passed a tests ↔ Admitted a regions :=
  proof.linked ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩ a

/-- An edit in a writable range cannot hit a byte in another input
    view or output pointer, even when both belong to one allocation. -/
theorem Admitted.address_ne (ok : Admitted a regions) (left : v ∈ regions) (right : w ∈ regions)
    (different : v ≠ w) (write : v.writable)
    (i : Nat) (j : Nat) (hi : i < (v.range a).size.toNat) (hj : j < (w.range a).size.toNat) :
    (v.range a).base.toNat+i ≠ (w.range a).base.toNat+j := by
  have apart := ok.separate v left w right different write
  simp [Region.apart,View.loan,Memory.Span.disjoint] at apart
  omega

end Vive.C.Views
