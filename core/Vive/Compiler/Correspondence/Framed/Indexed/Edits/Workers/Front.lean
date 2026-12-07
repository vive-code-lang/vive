-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Template

/-! A wrapped edit opens one buffer at a saved position. The
    source path identifies the same cursor until it is closed. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library

def Input.isBuffer (x : Input) (base : Path) := x.holder base = .buffer (x.cap base) (x.cells base)

theorem Access.Describes.buffer {r : Access} (h : r.Describes x) (kind : r.mode = .cursor) :
    x.isBuffer r.base := by
  have store : Storage r.mode (x.holder r.base) := h.1
  rw [kind] at store
  unfold Input.isBuffer Input.cap Input.cells
  generalize x.holder r.base = v at *
  cases store; rfl

theorem Access.Describes.within {r : Access} (h : r.Describes x) (kind : r.mode = .cursor) :
    decide (x.env.number r.key < (x.cells r.base).size.toUInt64) = r.result.isSome := by
  rw [←h.present,kind,h.buffer kind]
  simp only [Mode.read?,↓reduceIte,UInt64.lt_iff_toNat_lt]
  split <;> rename_i bound
  · have limit := bound
    rw [UInt64.toNat_ofNat'] at limit
    have inside := Nat.lt_of_lt_of_le limit (Nat.mod_le ..)
    rw [Array.getElem?_eq_getElem inside]
    exact decide_eq_true bound
  · exact decide_eq_false bound

structure Row (x : Input) (base : Path) (k : Arg) (q : Transfer) (owner : Atom) : Prop where
  before : (x.cells base)[(x.first k)]? = some (q.old.value x.env)
  after : x.get owner = .buffer (x.cap base) ((x.cells base).setIfInBounds (x.first k) (q.item.value x.env))

theorem Access.Describes.contents {r : Access} (h : r.Describes x) (kind : r.mode = .cursor)
    (got : r.result = some t) (next : t.next = .atom owner) : Row x r.base r.pos t owner := by
  have slots := h.2
  simp only [got,Access.key,Input.position] at slots
  have hit := Mode.resident slots.1
  have out := slots.2
  change cell? (x.holder r.base) _ = some _ at hit
  change set (x.holder r.base) _ _ = _ at out
  rw [h.buffer kind] at hit out
  rw [next] at out
  exact ⟨hit,out.symm⟩

theorem Row.bound (r : Row x base k t owner) : x.first k < (x.cells base).size :=
  (Array.getElem?_eq_some_iff.mp r.before).1

theorem Row.put (r : Row x base k t owner) :
    x.get (.kept base k owner) = .compact (x.cap base) (kept (x.cells base) (x.first k) (t.item.value x.env)) := by
  simp [Input.get,r.after,cell?,r.bound]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
