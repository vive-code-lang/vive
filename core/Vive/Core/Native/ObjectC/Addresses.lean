-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Execution
import Vive.Core.Reference.ObjectCodec.Lens

namespace Vive.Core.Native.ObjectC
open C.Objects (View)
open Reference Reference.ObjectCodec

def logical (v : View) : ByteView := ⟨v.region,v.start.toNat,v.length.toNat⟩

/-- A live typed extent within a region whose size fits in size_t. -/
structure Resident (m : Memory) (v : View) (width : Nat) : Prop where
  valid : Interleaving.valid m ((logical v).extent width)
  extent : m.regions[v.region]!.size < 2^64

section
variable {m : Memory} {v : View}

theorem stored_extent {id j : Nat} (has : id < m.regions.size) :
    (rewritten t m q j item).regions[id]!.size = m.regions[id]!.size :=
  rewritten_extent (k:=.stored id) has

theorem Resident.edited (live : Resident m v width) : Resident (rewritten t m q k item) v width :=
  ⟨rewritten_valid live.valid,by rw [stored_extent (show v.region < m.regions.size from live.valid.1)]; exact live.extent⟩

end

variable {v : View} {m : Memory} {i : UInt64} {s : ObjectShape}

theorem narrow (h : n < 2^64) : (Nat.toUInt64 n).toNat = n := Nat.mod_eq_of_lt h

theorem Resident.region (h : Resident m v width) : m.regions[v.region]? = some m.regions[v.region]! := by
  have fit : v.region < m.regions.size := h.valid.1
  rw [getElem?_pos m.regions _ fit,getElem!_pos m.regions _ fit]

theorem Resident.bound (h : Resident m v width) :
    v.start.toNat + v.length.toNat * width ≤ m.regions[v.region]!.size := by
  simpa only [ByteView.extent_eq,logical] using h.valid.2.1

theorem Resident.room (h : Resident m v s.layout.size) (hit : i < v.length) :
    address s (logical v) i.toNat + s.layout.size ≤ m.regions[v.region]!.size :=
  ObjectCodec.room h.valid (UInt64.lt_iff_toNat_lt.mp hit)

theorem position (fit : v.start.toNat+i.toNat*w < 2^64) :
    (v.position i w).toNat = v.start.toNat+i.toNat*w := by
  rw [View.position,UInt64.toNat_add,UInt64.toNat_mul,show w.toUInt64.toNat = w%2^64 from rfl,
    Nat.mul_mod_mod,Nat.mod_eq_of_lt (show i.toNat*w < 2^64 by omega),Nat.mod_eq_of_lt fit]

theorem Resident.position (h : Resident m v s.layout.size) (hit : i < v.length) :
    (v.position i s.layout.size).toNat = address s (logical v) i.toNat := by
  apply ObjectC.position
  have := h.room hit
  have := h.extent
  simp only [address,logical] at *
  omega

theorem Resident.project {pr : ObjectShape.Projection} (h : Resident m v pr.parent.layout.size)
    (off : pr.offset ≤ pr.parent.layout.size) (n : pr.count < 2^64) (hit : i < v.length) :
    logical (v.project i pr.parent.layout.size pr.offset pr.count) = projection pr (logical v) i.toNat := by
  have max := h.extent
  have bound := h.room hit
  have sum : address pr.parent (logical v) i.toNat + pr.offset < 2^64 := by omega
  simp only [View.project,logical,UInt64.toNat_add,narrow n,narrow (show pr.offset < 2^64 by omega),h.position hit]
  unfold logical at sum
  rw [Nat.mod_eq_of_lt sum]
  rfl

end Vive.Core.Native.ObjectC
