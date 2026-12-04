-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Geometry
import ViveProofs.Renderer.Copying.Range
import ViveProofs.Renderer.Views.Runtime

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core.Native C.Objects C.Objects.Bulk
variable {j : Job} {base : Machine.Bases} {v : View}

def pointer (base : Machine.Bases) (v : View) := (base v.region).toNat+v.start.toNat

def overlap (h : C.Views.Helpers) (dst src size : Nat) :=
  h.overlap ⟨dst.toUInt64,size.toUInt64,.write⟩ ⟨src.toUInt64,size.toUInt64,.read⟩

private theorem apart (ok : C.Views.Helpers.Linked h)
    (len : 0 < n) (left : 0 < a ∧ a+n ≤ 2^64) (right : 0 < b ∧ b+n ≤ 2^64) :
    overlap h a b n = false ↔ Copying.Disjoint n b a := by
  let dst : Core.ByteRanges.View := ⟨a.toUInt64,n.toUInt64,.write⟩
  let src : Core.ByteRanges.View := ⟨b.toUInt64,n.toUInt64,.read⟩
  have x := ObjectC.narrow (show a < 2^64 by omega)
  have y := ObjectC.narrow (show b < 2^64 by omega)
  have z := ObjectC.narrow (show n < 2^64 by omega)
  have d : Core.ByteRanges.valid dst := (Core.ByteRanges.valid_iff dst).mpr
    (.inr ⟨by simp [dst,←UInt64.toNat_inj,x]; omega,by simpa [dst,x,z,UInt64.size] using left.2⟩)
  have s : Core.ByteRanges.valid src := (Core.ByteRanges.valid_iff src).mpr
    (.inr ⟨by simp [src,←UInt64.toNat_inj,y]; omega,by simpa [src,y,z,UInt64.size] using right.2⟩)
  change h.overlap dst src = false ↔ _
  rw [ok.overlap dst src d s,Core.ByteRanges.overlapOffset_eq d s,Core.ByteRanges.no_overlap_iff]
  simp only [dst,src,Core.ByteRanges.View.loan,Vive.Memory.Span.disjoint,x,y,z,Copying.Disjoint]
  omega

private theorem bounded (live : ObjectC.Machine.Live align base mem v j.width readonly)
    (nonnull : 0 < v.length.toNat → 0 < pointer base v)
    (inside : j.stop.toNat ≤ v.length.toNat) (start : j.first.toNat < j.stop.toNat) :
    0 < j.address base v ∧ j.address base v + j.size ≤ 2^64 := by
  have nz := nonnull (by omega)
  have end_ := (extent live.resident inside start).room
  have span := live.span
  simp only [Job.address,Job.pos,pointer] at nz end_ ⊢
  omega

/-- Select the branch from the actual range and overlap helpers. On a
    declined transfer the helper writes nothing and the caller falls through. -/
theorem linked_gate (gate : C.Copying.RangeChecked header) (views : C.Views.Runtime.Checked clang header)
    (macros : C.Scalar.Helpers) (positive : 0 < j.width)
    (src : ObjectC.Machine.Live align base mem j.src j.width readonly)
    (dst : ObjectC.Machine.Live align base mem j.dst j.width)
    (source : 0 < j.src.length.toNat → 0 < pointer base j.src)
    (target : 0 < j.dst.length.toNat → 0 < pointer base j.dst) (heap : C.Copying.Bytes α) :
    (C.Copying.readRange header).bind (·.tryRange (2^64-1) j.dst.length.toNat j.src.length.toNat
      j.first.toNat j.stop.toNat j.width (pointer base j.dst) (pointer base j.src)
      (overlap (views.library.link macros)) heap) =
        if j.accepts base then some (Copying.copied j.size (j.address base j.src) (j.address base j.dst) heap)
        else none := by
  rw [Copying.rangeResult gate positive]
  · simp only [pointer,Job.accepts,Job.address,Job.pos,Job.size,Job.count,Nat.add_assoc,Copying.Disjoint]
  intro holds
  obtain ⟨lt,d,s,_⟩ := (Copying.fits_iff positive).mp holds
  have size : 0 < j.size := Nat.mul_pos (Nat.sub_pos_of_lt lt) positive
  simpa only [pointer,Job.address,Job.pos,Job.size,Job.count,Nat.add_assoc] using
    apart (Views.Runtime.linked views macros) size (bounded dst target d lt) (bounded src source s lt)

/-- Project the transferred flat heap onto the destination allocation.
    Only the original source interval and destination allocation must agree
    with the initialized bytes in the region model. -/
theorem linked_prefix {s : Core.ObjectShape} (gate : C.Copying.RangeChecked header)
    (accepted : j.accepts base) (h : j.Fits m) (width : s.layout.size = j.width)
    (heap : C.Copying.Bytes UInt8)
    (loaded : ∀ i < j.size, (m[j.src.region]!).data[j.pos j.src+i]? = some (heap (j.address base j.src+i)))
    (initial : ∀ i < m[j.dst.region]!.size, (m[j.dst.region]!).data[i]? = some (heap ((base j.dst.region).toNat+i)))
    (hit : i < m[j.dst.region]!.size) :
    some (Copying.copied j.size (j.address base j.src) (j.address base j.dst) heap ((base j.dst.region).toNat+i)) =
      ((j.prefix m j.count)[j.dst.region]!).data[i]? := by
  have sep : Copying.Disjoint j.size (j.address base j.src) (j.address base j.dst) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  have enough := h.target.room
  have bound := h.target.bound
  have fit : j.size ≤ 2^64-1 := by omega
  have done := congrArg (Option.map (fun x => x ((base j.dst.region).toNat+i))) (Copying.bytes gate.library fit sep heap)
  simp only [Option.map_map,Function.comp_def,Option.map_some'] at done
  have size : j.count*s.layout.size = j.size := by simp [Job.size,width]
  have result := Copying.linked_elements (count := j.count) (s := s) (dst := j.pos j.dst)
    (src := j.pos j.src) (input := m[j.src.region]!) (output := m[j.dst.region]!) (from_ := j.address base j.src)
    (base := (base j.dst.region).toNat) (maxSize := 2^64-1) gate.library
    (by rw [size]; exact fit) (by rw [size]; exact h.source.room) (by rw [size]; exact enough)
    (by rw [size]; exact sep) heap (by rw [size]; exact loaded) initial hit
  rw [size] at result
  have saved : (j.prefix m j.count)[j.dst.region]! = j.output m j.count := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,destination h]
  rw [saved,←done]
  simpa only [Copying.takeElements,Job.output,Job.address,width] using result

end ViveProofs.Renderer.Objects.Bulk
