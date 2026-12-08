-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Storage
import Vive.C.Objects.Incoming.Execution

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.ObjectCodec Reference.Interleaving
open C.Objects (View)
open C.Objects.Machine (Datum Bases Loan)
open Machine (Packed Segment External)

abbrev immutable (v : ByteView) (stride : Nat) := Interleaving.covers (Interleaving.Objects.scale v stride)
abbrev other (p : Addresses) : Addresses := fun r i => ¬p r i
abbrev Covers (p : Addresses) (v : ByteView) (stride : Nat) := ∀ r i, immutable v stride r i → p r i

theorem Covers.inside (h : Covers p v stride) (region : w.region = v.region) (lo : v.start ≤ w.start)
    (hi : w.start+w.length*width ≤ v.start+v.length*stride) : Covers p w width := by
  intro r i hit
  apply h
  simp only [immutable,Interleaving.covers,Interleaving.Objects.scale,region] at hit ⊢
  exact ⟨hit.1,by omega,by omega⟩

def capture (m : Memory) (d : View) : Loan :=
  ⟨d.region,d.start.toNat,m.regions[d.region]!,0,d.length.toNat⟩

/-- The protected set consists of byte coordinates. Different
    disjoint intervals may designate the very same allocation. -/
structure Origin (p : Addresses) (base : Bases) (m : Memory) (d : View) (t : ObjectShape) : Prop where
  aligned : ObjectCodec.aligned t
  live : Machine.Live ⟨[],[]⟩ base m d t.layout.size
  protects : Covers p (logical d) t.layout.size

structure Range (p : Addresses) (base : Bases) (m : Memory) (d : View) (t : ObjectShape) (xs : Subarray Value) : Prop where
  origin : Origin p base m d t
  cells : Segment t (capture m d) xs

structure Item (p : Addresses) (base : Bases) (m : Memory) (d : View) (t : ObjectShape) (v : Value) : Prop where
  origin : Origin p base m d t
  one : d.length = 1
  packed : Packed m.regions[d.region]! t d.start.toNat v

inductive Physical (p : Addresses) (base : Bases) (m : Memory) (t : ObjectShape) : Bool → Value → Datum → Prop where
  | range (h : Range p base m d t xs) : Physical p base m t false (.slice xs.array xs.start xs.stop) (.descriptor d)
  | blank {xs : Subarray Value} (size : d.length = 0) (len : xs.size = 0) :
      Physical p base m t false (.slice xs.array xs.start xs.stop) (.descriptor d)
  | empty {xs : Subarray Value} (z : xs.size = 0) : Physical p base m t false (.slice xs.array xs.start xs.stop) .emptySlice
  | item (h : Item p base m d t v) : Physical p base m t true (.reference v) (.descriptor d)

theorem Physical.basic (h : Physical p base m t ref_ v d) : External v d := by
  cases h with
  | range h => exact .range h.cells.length
  | blank z len => exact .range (by simp [z,len])
  | empty z => exact .empty z
  | item h => exact .element h.one

theorem Origin.after (h : Origin p base m d t) (edit : Confined (other p) m next) : Origin p base next d t :=
  ⟨h.aligned,⟨⟨edit.valid h.live.resident.valid,by rw [edit.stored_extent]; exact h.live.resident.extent⟩,
    by rw [edit.stored_extent]; exact h.live.span,h.live.alignment,h.live.protectedRegion⟩,h.protects⟩

theorem Origin.retained (h : Origin p base m d t) (edit : Confined (other p) m next)
    (image : Packed m.regions[d.region]! t pos v) (lo : d.start.toNat ≤ pos)
    (hi : pos+t.layout.size ≤ d.start.toNat+d.length.toNat*t.layout.size) :
    Packed next.regions[d.region]! t pos v := by
  apply image.preserved h.aligned
  intro k hit
  have room := hit.inside
  apply edit.outside (.stored d.region)
  intro writes
  exact writes (h.protects _ _ ⟨rfl,by simpa [logical,Interleaving.Objects.scale] using Nat.le_trans lo room.1,
    by simpa [logical,Interleaving.Objects.scale] using Nat.lt_of_lt_of_le room.2 hi⟩)

theorem Range.after (s : Range p base m d t xs) (edit : Confined (other p) m next) : Range p base next d t xs := by
  refine ⟨s.origin.after edit,s.cells.length,s.cells.bound,?_,?_⟩
  · simpa [capture,edit.stored_extent] using s.cells.fits
  · intro i hi
    obtain ⟨v,here,cell⟩ := s.cells.members i hi
    have room := Nat.mul_le_mul_right t.layout.size (show i+1 ≤ d.length.toNat from hi)
    simp only [Nat.add_mul,Nat.one_mul] at room
    refine ⟨v,here,?_⟩
    change Packed next.regions[d.region]! t (d.start.toNat+i*t.layout.size) v
    exact s.origin.retained edit cell (by omega) (by omega)

theorem Physical.after (s : Physical p base m t ref_ v d) (edit : Confined (other p) m next) : Physical p base next t ref_ v d := by
  cases s with
  | range h => exact .range (h.after edit)
  | blank z len => exact .blank z len
  | empty z => exact .empty z
  | item h => exact .item ⟨h.origin.after edit,h.one,h.origin.retained edit h.packed (Nat.le_refl _) (by simp [h.one])⟩

end Vive.Core.Native.ObjectC.Incoming
