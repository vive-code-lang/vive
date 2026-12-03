-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Values
import Vive.C.Storage.Access

/-!
# Locations in a C service activation

Each automatic allocation has a lifetime identity, including when a
later call reuses the same cell number. A separate table stores typed
dynamic elements with sparse initialization. The two tables and the
word-owner heap share the same member and subscript operations.
-/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Ty Types Data Address Location Value Base Result)

private def object (w : World) (ts : Types) (cell life : Nat) (ty : Ty) : Option Data := do
  guard (life > 0 && w.life[cell]? == some life)
  let val ← w.cells[cell]?
  if let some x := val then return ← x.pack ts ty
  return Storage.blank (← ts.size ty)

def regionData (ts : Types) (r : Region) (i : Nat) : Option Data := do
  guard (i < r.count)
  if let some x := r.data[i]? then return x
  return Storage.blank (← ts.size r.elem)

private def wordData (buf : Buffer) (i : Nat) : Option Data := do
  guard (i < buf.count)
  if let some value := buf.get i then return ← Storage.encode [] .u64 (.word value)
  return Storage.blank 8

structure Element where
  ty : Ty
  index : Nat
  offset : Nat
  data : Data

private def element (w : World) (ts : Types) (addr : Address) : Option Element := do
  let p := addr.pos
  match addr.base with
  | .automatic i life root => return ⟨root,0,p,← object w ts i life root⟩
  | .elements id =>
    let r ← w.regions[id]?.join
    let size ← ts.size r.elem
    if r.flags && p ≥ r.count*size then
      let j := p-r.count*size
      guard (j < r.count)
      let idx := r.count+j
      return ⟨.u8,idx,0,r.data[idx]?.getD #[.bits 0]⟩
    return ⟨r.elem,p/size,p%size,← regionData ts r (p/size)⟩
  | .owned id =>
    let b ← w.heap[id]?.join
    return ⟨.u64,p/8,p%8,← wordData b (p/8)⟩
  | .literal data => return ⟨.u8,p,0,#[.bits (← data[p]?)]⟩
  | .null => none

private def locate (w : World) (ts : Types) (l : Location) : Option (Element × Nat) := do
  let layout ← ts.layout l.ty
  guard (l.addr.access layout)
  let elem ← element w ts l.addr
  guard (ts.allows elem.ty elem.offset l.ty && elem.offset + layout.size ≤ elem.data.size)
  return (elem,layout.size)

def bytes (ts : Types) (w : World) (l : Location) : Option Data := do
  let (elem,size) ← locate w ts l
  return elem.data.extract elem.offset (elem.offset+size)

def load (ts : Types) (w : World) (l : Location) : Option Value := do
  Storage.decode ts l.ty (← bytes ts w l)

private def put (w : World) (ts : Types) (base : Base) (idx : Nat) (data : Data) : Option World := do
  match base with
  | .automatic i _ ty =>
    let val ← Datum.unpack ts ty data
    return {w with cells := w.cells.set! i (some val)}
  | .elements id =>
    let r ← w.regions[id]?.join
    return {w with regions := w.regions.set! id (some {r with data := r.data.insert idx data})}
  | .owned id =>
    let b ← w.heap[id]?.join
    let v ← (← Storage.decode ts .u64 data).asWord
    return {w with heap := w.heap.set! id (some {b with words := b.words.insert idx v})}
  | _ => none

def overwrite (ts : Types) (w : World) (l : Location) (value : Data) : Option World := do
  guard (!l.readOnly)
  let (elem,size) ← locate w ts l
  guard (size == value.size)
  put w ts l.addr.base elem.index (← Storage.patch elem.data elem.offset value)

def store (ts : Types) (w : World) (l : Location) (v : Value) : Option World := do
  overwrite ts w l (← Storage.encode ts l.ty v)

def binding (f : Frame) (w : World) (name : String) : Option Result := do
  let decl ← f.vars.find? (·.name == name)
  let ty := storageType decl.ty
  let slot ← f.at? decl.slot
  let life ← w.life[slot]?
  guard (life > 0)
  let loc := Location.mk ty (Address.whole (.automatic slot life ty) (← f.fn.types.size ty)) false
  return if decl.pointer then .rvalue (.pointer loc) else .lvalue loc

theorem inBounds (h : load ts w l = some x) : ∃ layout, ts.layout l.ty = some layout ∧ l.addr.access layout := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,site,_⟩ := Option.bind_eq_some.mp read
  obtain ⟨shape,ty,ok⟩ := Option.bind_eq_some.mp site
  refine ⟨shape,ty,?_⟩
  obtain ⟨_,allowed,_⟩ := Option.bind_eq_some.mp ok
  cases seen : l.addr.access shape
  · simp [seen,guard] at allowed
  · rfl

theorem writable (h : store ts w l v = some next) : l.readOnly = false := by
  obtain ⟨_,_,write⟩ := Option.bind_eq_some.mp h
  unfold overwrite at write
  obtain ⟨_,allowed,_⟩ := Option.bind_eq_some.mp write
  cases ro : l.readOnly
  · rfl
  · simp [ro,guard] at allowed

end Vive.C.Service.Body.Objects
