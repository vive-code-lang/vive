-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Bounds
import ViveProofs.Renderer.Views.Copy.Addresses
import ViveProofs.Renderer.Views.Runtime

/-! For live nonempty descriptors the parsed integer-address
    overlap test recognizes exactly the shared allocation cells.
    An empty span fails the rectangular preheader's minimum test. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle
open Renderer.Copying.Allocations (Placement address_plus)
private abbrev ptrAt := Renderer.Copying.Allocations.address
open ByteCopy (Lives)
variable {b : Bases} {m : Heap} {src dst : Descriptor} {p q : Location}
variable (layout : Placement b m)

def interval (b : Bases) (d : Descriptor) : Core.ByteRanges.View := ⟨d.address b,d.len,.read⟩

private theorem begin_ (back : Lives src m src.len) (pos : 0<src.len.toNat) : ∃ p, src.data=some p ∧ p.live m := by
  obtain ⟨p,eq,k⟩ := back 0 pos
  exact ⟨p,by simpa [Descriptor.at?,Location.plus] using eq,k⟩

private theorem cell_ (back : Lives src m src.len) (ptr : src.data=some p) (lt : i<src.len.toNat) : (p.plus i).live m := by
  have count : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt src.len.toNat_lt)
  obtain ⟨q,hit,live⟩ := back i.toUInt64 (by rwa [count])
  simp [Descriptor.at?,ptr,count] at hit
  rwa [hit]

include layout in
private theorem valid (back : Lives src m src.len) (hx : 0<src.len.toNat) : Core.ByteRanges.valid (interval b src) := by
  obtain ⟨p,eq,k⟩ := begin_ back hx
  have first := layout.nonnull p k
  have bound := layout.bounded _ (cell_ back eq (show src.len.toNat-1 < src.len.toNat by omega))
  rw [address_plus] at bound
  apply (Core.ByteRanges.valid_iff _).mpr
  right
  simp only [interval,Descriptor.address,eq,Option.map,Option.getD,ne_eq,←UInt64.toNat_inj,UInt64.toNat_zero,layout.exact k,UInt64.size]
  omega

include layout in
private theorem apart_ (left : Lives src m src.len) (right : Lives dst m dst.len) (ha : 0<src.len.toNat) (hb : 0<dst.len.toNat) :
    (interval b src).loan.span.disjoint (interval b dst).loan.span ↔ C.Views.Rectangle.disjoint src dst := by
  obtain ⟨p,lp,hp⟩ := begin_ left ha
  obtain ⟨q,lq,hq⟩ := begin_ right hb
  let u := ptrAt b p
  let v := ptrAt b q
  simp only [Vive.Memory.Span.disjoint,Core.ByteRanges.View.loan,interval,C.Views.Rectangle.disjoint,
    Descriptor.address,lp,lq,Option.map,Option.getD,layout.exact hp,layout.exact hq,ne_eq,not_true_eq_false,
    Nat.ne_of_gt ha,Nat.ne_of_gt hb,false_or]
  constructor
  · intro h
    by_cases e : p.region=q.region
    · unfold Renderer.Copying.Allocations.address at h;rw [e] at h;omega
    · exact .inl e
  · intro h
    change u+src.len.toNat ≤ v ∨ v+dst.len.toNat ≤ u
    by_cases exists_ : u+src.len.toNat ≤ v ∨ v+dst.len.toNat ≤ u
    · exact exists_
    let i := v-u
    let j := u-v
    have x : i < src.len.toNat := by omega
    have y : j < dst.len.toNat := by omega
    have at_ : ptrAt b (p.plus i) = ptrAt b (q.plus j) := by simp only [ptrAt,address_plus]; change u+i=v+j;omega
    have eq := layout.unique _ _ (cell_ left lp x) (cell_ right lq y) at_
    have k := congrArg Location.region eq
    change p.region=q.region at k
    have z : p.offset+i=q.offset+j := congrArg Location.offset eq
    omega

include layout in
theorem overlap (header : Helpers.Linked h)
    (left : Lives src m src.len) (right : Lives dst m dst.len) (ha : 0<src.len.toNat) (hb : 0<dst.len.toNat) :
    h.overlap (interval b src) (interval b dst) = false ↔ C.Views.Rectangle.disjoint src dst := by
  have va := valid layout left ha
  have vb := valid layout right hb
  rw [header.overlap _ _ va vb,Core.ByteRanges.overlapOffset_eq va vb,Core.ByteRanges.no_overlap_iff]
  exact apart_ layout left right ha hb

end ViveProofs.Renderer.Views.Rectangle
