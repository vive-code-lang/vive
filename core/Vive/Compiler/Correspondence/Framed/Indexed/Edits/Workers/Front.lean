-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Reader

/-! A generated edit.call opens its outer buffer at the first
    index and hands that resident value to the selected editor. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open FrameOccupancy.Composition (Shaped)

def Input.isBuffer (x : Input) := x.storage = .buffer x.cap x.cells
def Input.within (x : Input) (k : Arg) := decide (x.numbers.value k < x.cells.size.toUInt64)

theorem Input.buffer_of_shape {x : Input} (h : Shaped rs (.buffer ty) x.storage) : x.isBuffer := by
  cases x with
  | mk storage item numbers policy mem slots => cases h; rfl

theorem Input.inside {x : Input} (ok : x.within k = true) : x.first k < x.cells.size := by
  have lt : x.numbers.value k < x.cells.size.toUInt64 := of_decide_eq_true ok
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat'] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.mod_le ..)

theorem Input.index {x : Input} (fit : x.cells.size < UInt64.size) : x.within k = true ↔ x.first k < x.cells.size := by
  simp [Input.within,Input.first,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit]

theorem remainder {x : Input} (seen : Fits x.numbers i (.cell k sparse::keys) x.storage)
    (buffer : x.isBuffer) (ok : x.within k = true) : i ∈ branches keys := by
  cases seen with
  | hit _ _ tail_ => exact tail_.branch
  | absent _ missed _ =>
    change cell? x.storage (x.first k) = none at missed
    rw [buffer,cell?,Array.getElem?_eq_getElem (Input.inside ok)] at missed
    cases missed

structure Wrapped extends Case where
  key : Arg
  below : Bool

def Wrapped.Given (b : Wrapped) := {x : b.toCase.Given // x.val.isBuffer ∧ x.val.within b.key = b.below}
def Wrapped.env (b : Wrapped) (x : b.Given) := x.val.val.env
abbrev Wrapped.world (b : Wrapped) := Adapter.World.structured b.env

def Wrapped.index (b : Wrapped) : Address := address b.key
def length_ : Address := .ref .len

structure Front (b : Wrapped) where
  row : Transfer
  owner : Atom
  available : Access.mk [] b.key false (some row) ∈ b.spec.accesses
  holder : row.next = .atom owner

private def leading (b : Wrapped) (r : Access) (valid : r ∈ b.spec.accesses) : Option (Front b) :=
  match h : r.result with
  | some t => match n : t.next with
    | .atom owner =>
      if use : r.base = [] ∧ r.pos = b.key ∧ r.sparse = false then
        some ⟨t,owner,by obtain ⟨_,_,_,_⟩ := r; obtain ⟨rfl,rfl,rfl⟩ := use; cases h; exact valid,n⟩
      else none
    | _ => none
  | _ => none

def Wrapped.front? (b : Wrapped) : Option (Front b) :=
  b.spec.accesses.attach.findSome? (fun ⟨r,h⟩ => leading b r h)

variable {b : Wrapped}

structure Row (x : Input) (k : Arg) (q : Transfer) (owner : Atom) : Prop where
  before : x.cells[(x.first k)]? = some (q.old.value x.env)
  after : x.get owner = .buffer x.cap (x.cells.setIfInBounds (x.first k) (q.item.value x.env))

theorem Front.contents (f : Front b) (u : b.Given) : Row u.val.val b.key f.row f.owner := by
  let x := u.val.val
  have h := ((Case.described u.val).accesses _ f.available).2
  simp only [Access.key,Input.position] at h
  change cell? x.storage (x.first b.key) = some (f.row.old.value x.env) ∧
    set x.storage (x.first b.key) (f.row.item.value x.env) = f.row.next.value x.env at h
  have buffer : x.storage = .buffer x.cap x.cells := u.property.1
  rw [buffer,f.holder] at h
  exact ⟨h.1,h.2.symm⟩

theorem Row.bound (r : Row x k t owner) : (x.first k) < x.cells.size := (Array.getElem?_eq_some_iff.mp r.before).1

theorem Row.put (r : Row x k t owner) :
    x.get (.kept k owner) = .compact x.cap (kept x.cells (x.first k) (t.item.value x.env)) := by
  simp [Input.get,r.after,cell?,r.bound]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
