-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Observation
import Vive.Core.Reference.ObjectCodec.Relations
import Vive.Core.Reference.ObjectCodec.Selection

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (Inputs View)
open ScalarC (homes)
variable {env : Inputs Value} {m : Memory} {v child : View} {i j : UInt64}
variable {r : Resolution records outer element pr s route}

/-- The actual native descriptor has the same region, offset, and
    length as the window selected by the named source path. The
    enclosing element has a complete logical representation. -/
structure Lens (r : Resolution rs outer elem pr s route) (m : Memory) (v : View)
    (i : UInt64) (root : Value) (child : View) : Prop where
  value : Focus r m (logical v) i.toNat root
  extent : m.regions[v.region]!.size < 2^64
  address : logical child = projection pr (logical v) i.toNat

theorem Lens.region (k : Lens r m v i root child) : child.region = v.region :=
  ByteRegion.stored.inj (congrArg ByteView.region k.address)

theorem Lens.count (k : Lens r m v i root child) : child.length.toNat = pr.count :=
  congrArg ByteView.length k.address

theorem Lens.hit (k : Lens r m v i root child) (index : j.toNat < pr.count) : j < child.length :=
  UInt64.lt_iff_toNat_lt.mpr (by rwa [k.count])

theorem Lens.resident (k : Lens r m v i root child) : Resident m child s.layout.size :=
  ⟨k.address.symm ▸ k.value.window,by rw [k.region]; exact k.extent⟩

def Projects (c : Certificate e (.project dst src idx pr) y n text) (env : Inputs Value) (m : Memory)
    (v : View) (i : UInt64) (root : Value) :=
  ∃ (decl : Declaration (types e) dst src pr), ∃ place child, (homes e).place dst = some place ∧
    Lens decl.resolution m v i root child ∧ c.run env m = some (C.Objects.assign m.regions y place (.descriptor child))

theorem Certificate.publishes (c : Certificate e (.project dst src idx pr) y n text)
    (access : Addressed e env src idx v i) (live : Resident m v pr.parent.layout.size)
    (found : ValueAt pr.parent m (logical v) i.toNat root) :
    ∃ place child, (homes e).place dst = some place ∧ logical child = projection pr (logical v) i.toNat ∧
      c.run env m = some (C.Objects.assign m.regions y place (.descriptor child)) := by
  have hit : i < v.length := UInt64.lt_iff_toNat_lt.mpr found.1
  have sel := (accepts c.format.1 live hit).mp found
  have max := c.format.2.2
  obtain ⟨p,place⟩ := Option.isSome_iff_exists.mp c.destination
  refine ⟨p,_,place,live.project (by omega) c.format.2.1 hit,?_⟩
  rw [c.inspect access place,scan c.format.1 live (inside hit),sel]; rfl

theorem Certificate.projected (c : Certificate e (.project dst src idx pr) y n text)
    (typed : ((types e).ty dst).isTypedView)
    (access : Addressed e env src idx v i) (live : Resident m v pr.parent.layout.size) :
    Projects c env m v i root ↔ ValueAt pr.parent m (logical v) i.toNat root := by
  constructor
  · rintro ⟨_,_,_,_,lens,_⟩
    exact lens.value.value
  · intro found
    obtain ⟨d⟩ := declaration typed c.typed
    obtain ⟨p,child,place,window,ran⟩ := c.publishes access live found
    exact ⟨d,p,child,place,⟨⟨c.format.1.1,live.valid,found⟩,live.extent,window⟩,ran⟩

theorem Certificate.refusedProjection (c : Certificate e (.project dst src idx pr) y n text)
    (access : Addressed e env src idx v i) (live : Resident m v pr.parent.layout.size) :
    c.run env m = some (C.Objects.refuse m.regions n) ↔ ¬∃ root, ValueAt pr.parent m (logical v) i.toNat root := by
  constructor
  · rintro refused ⟨_,found⟩
    obtain ⟨_,_,_,_,got⟩ := c.publishes access live found
    rw [refused] at got
    cases got
  · intro absent
    obtain ⟨p,place⟩ := Option.isSome_iff_exists.mp c.destination
    rw [c.inspect access place]
    by_cases out : i ≥ v.length
    · simp [C.Objects.project,out]
    rw [scan c.format.1 live out]
    cases sel : sample m v pr.parent i with
    | none => rfl
    | some x => exact False.elim (absent ⟨x,(accepts c.format.1 live (ObjectC.outside out)).mpr sel⟩)

theorem Lens.read (k : Lens r m v i root child) (c : Certificate e (.read d a idx s) y n text)
    (access : Addressed e env a idx child j) (hit : j.toNat < pr.count) :
    ∃ x, readFields root (route.indices j.toNat) = .ok x ∧ Returns c env m x := by
  obtain ⟨x,field,val⟩ := k.value.element hit
  exact ⟨x,field,c.returned access k.resident (k.address.symm ▸ val)⟩

theorem Lens.reader (k : Lens r m v i root child) (c : Certificate e (.read d a idx s) y n text)
    (access : Addressed e env a idx child j) :
    Returns c env m x ↔ j.toNat < pr.count ∧ readFields root (route.indices j.toNat) = .ok x := by
  rw [c.receive access k.resident,k.address]
  constructor
  · intro h
    obtain ⟨item,sel,placed⟩ := k.value.element h.1
    cases Option.some.inj (placed.2.decoded.symm.trans h.2.decoded)
    exact ⟨h.1,sel⟩
  · rintro ⟨hit,sel⟩
    obtain ⟨item,found,placed⟩ := k.value.element hit
    cases Except.ok.inj (found.symm.trans sel)
    exact placed

end Vive.Core.Native.ObjectC
