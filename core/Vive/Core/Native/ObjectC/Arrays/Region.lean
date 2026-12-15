-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Logical
import Vive.Core.Native.ObjectC.Arrays.Rule
import Vive.Core.Native.ObjectC.Locals.Transfer

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed Segment)
open Locals (Bound Frozen)
open C.Objects.Arrays (Elements)
open C.Objects.Machine (Loan)
variable {p : Loan} {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {cells next : Subarray Value} {e : Elements}
open C.Objects.Arrays (narrow item)
variable {i n : Nat}

private theorem total (im : Packed p.captured (.array n t) p.off (.record vs)) (len : vs.length = n) (scaled : Machine.sized t n)
    (full : p.off + n*t.layout.size ≤ p.captured.size) : Segment t {p with length := n} vs.toArray.toSubarray := by
  refine ⟨by simp [Array.toSubarray,Subarray.size,len],scaled,full,?_⟩
  intro i lt
  have path : ObjectCodec.Path (.array n t) [i] t (i*t.layout.size) := ObjectCodec.Path.item lt
  obtain ⟨val,read,image⟩ := path.load im
  exact ⟨val,by rw [entire]; exact Locals.selected vs read,image⟩

private theorem represented (mode : Bool) (vs : List Value) : Source (Locals.wrapped mode (.record vs)) vs.toArray.toSubarray := by
  cases mode <;> first | exact .array | exact .ref

/-- Every live logical slice has the exact count of its physical
    descriptor. Empty slices have a null pointer. Each other slice
    still addresses its original owner in the active stack. -/
theorem backing (st : Match ctx base m s c) (frozen : Frozen passed need ctx c outer pins) (access : (ctx.kind j).points → need j) (kind : ctx.kind j = .slice t)
    (read : liveAt s j = .ok v) :
    ∃ cells : Subarray Value, v = .slice cells.array cells.start cells.stop ∧
      ((cells.size = 0 ∧ c[j]?.join = some .emptySlice) ∨
        ∃ p, p.length ≠ 0 ∧ c[j]?.join = some (.loan p) ∧ Bound passed ctx c outer pins p ∧ Segment t p cells) := by
  obtain ⟨_,here,h⟩ := st.live (Machine.Scope.named kind) read
  rw [kind] at h
  have hit := Option.join_eq_some.mpr here
  cases h with
  | empty z => exact ⟨_,rfl,.inl ⟨z,hit⟩⟩
  | slice seg live => exact ⟨_,rfl,.inr ⟨_,live,hit,(frozen.active access hit).2,seg⟩⟩

/-- The selected descriptor carries the original frame address and
    every element of the logical subarray. An indirect reference
    can designate a fixed array in a suspended caller. -/
theorem resolve (st : Match ctx base m s c) (frozen : Frozen passed need ctx c outer pins)
    (access : (ctx.kind e.source.slot).points → need e.source.slot) (match_ : Matches reg ctx e t) (read : liveAt s e.source.slot = .ok v) :
    ∃ q cells, Source v cells ∧ e.fetch c outer = some q ∧ (0 < q.length → Bound passed ctx c outer (e.source.slot::pins) q) ∧ Segment t q cells := by
  have from_ := match_.parent
  cases count : e.count with
  | none =>
    have kind : ctx.kind e.source.slot = .slice t := by simpa [basis,count] using from_
    rcases backing st (frozen.extend (next := e.source.slot::pins) (fun _ h => .tail _ h)) access kind read with
      ⟨xs,rfl,⟨z,hit⟩ | ⟨p,_,hit,origin,seg⟩⟩
    · let q := C.Objects.Arrays.null
      have none_ : ∀ i, ¬ i < q.length := by simp [q,C.Objects.Arrays.null]
      have image : Segment t q xs := ⟨z.symm,by simp [Machine.sized,q,C.Objects.Arrays.null],by simp [q,C.Objects.Arrays.null],fun i h => (none_ i h).elim⟩
      exact ⟨q,xs,.slice xs,by simp [Elements.fetch,count,Option.join_eq_some.mp hit,q],fun h => (none_ 0 h).elim,image⟩
    · exact ⟨p,xs,.slice xs,by simp [Elements.fetch,count,Option.join_eq_some.mp hit,Loan.current_eq origin.2,match_.extent,seg.fits,guard],fun _ => origin,seg⟩
  | some n =>
    simp only [basis,count] at from_
    obtain ⟨p,item,where_,h,old⟩ := Locals.owner st frozen access from_.1 read
    obtain ⟨vs,rfl,len⟩ := Locals.card old.fields
    have room : p.off+n*t.layout.size ≤ p.captured.size := by simpa [ObjectShape.layout] using old.extent
    refine ⟨{p with length := n},vs.toArray.toSubarray,h.symm ▸ represented _ vs,?_,fun _ => old.origin,total old.fields len (by simpa [count] using match_.size) room⟩
    simp [Elements.fetch,count,C.Objects.Locals.Source.locate,where_,from_.2,room,match_.extent,guard]

theorem contained (img : Segment t p cells) (inside : i+n ≤ cells.size) :
    (C.Objects.Arrays.narrow p i n t.layout.size).off + n*t.layout.size ≤ p.captured.size := by
  have h : (i+n)*t.layout.size ≤ p.length*t.layout.size := Nat.mul_le_mul_right _ (img.length.symm ▸ inside)
  rw [Nat.add_mul] at h
  have bound := img.fits
  simp only [C.Objects.Arrays.narrow]
  omega

theorem restrict (img : Segment t p cells) (selected : Span.project cells i n = some next) :
    Segment t (C.Objects.Arrays.narrow p i n t.layout.size) next := by
  obtain ⟨room,len,offset⟩ := projects selected
  have small : Machine.sized t n := by
    have le_ : n ≤ p.length := by rw [img.length]; omega
    exact ⟨Nat.lt_of_le_of_lt le_ img.bound.1,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le_) img.bound.2⟩
  refine ⟨len.symm,small,contained img room,?_⟩
  intro k inside
  change k < n at inside
  obtain ⟨val,read,packed⟩ := img.members (i+k) (by rw [img.length]; omega)
  refine ⟨val,(offset k inside).trans read,?_⟩
  simpa [C.Objects.Arrays.narrow,Nat.add_assoc,Nat.add_mul] using packed

theorem selectItem (source : Bound passed ctx c outer pins p) (img : Segment t p cells) (lt : i < p.length) :
    ∃ v, cells[i]? = some v ∧ Locals.Holds passed ctx c outer pins (item p i t.layout.size) t v := by
  obtain ⟨v,read,packed⟩ := img.members i lt
  have room := contained (n := 1) (i := i) img (by rw [←img.length]; omega)
  refine ⟨v,read,source,?_,?_⟩
  · simpa [item] using room
  · exact packed

end Vive.Core.Native.ObjectC.Arrays
