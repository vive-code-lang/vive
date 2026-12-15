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

def object (w : World) (ts : Types) (cell life : Nat) (ty : Ty) : Option Data := do
  guard (life > 0 && w.life[cell]? == some life)
  let val ← w.cells[cell]?
  if let some x := val then return ← x.pack ts ty
  return Storage.blank (← ts.size ty)

def regionData (ts : Types) (r : Region) (i : Nat) : Option Data := do
  guard (i < r.count)
  if let some x := r.data[i]? then return x
  let size ← ts.size r.elem
  return if i < r.zeroed then Array.replicate size (.bits 0) else Storage.blank size

private def wordData (buf : Buffer) (i : Nat) : Option Data := do
  guard (i < buf.count)
  if let some value := buf.get i then return ← Storage.encode [] .u64 (.word value)
  return Storage.blank 8

structure Element where
  ty : Ty
  index : Nat
  offset : Nat
  data : Data

def element (w : World) (ts : Types) (addr : Address) : Option Element := do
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
  | .literal data | .table _ _ data => return ⟨.u8,p,0,#[.bits (← data[p]?)]⟩
  | .null => none

def locate (w : World) (ts : Types) (l : Location) : Option (Element × Nat) := do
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

def put (w : World) (ts : Types) (base : Base) (idx : Nat) (data : Data) : Option World := do
  match base with
  | .automatic i _ ty =>
    let val := (Datum.unpack ts ty data).getD (.stored ty data)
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

def automatic (ts : Types) (ty : Ty) (slot life : Nat) : Option Location := do
  return ⟨ty,Address.whole (.automatic slot life ty) (← ts.size ty),false⟩

private def temp (f : Frame) (index : Nat) := f.endCell - f.fn.tempCount + index

def retire (f : Frame) (visible : Storage.Bindings) (w : World) (v : Storage.Binding) :=
  if visible.any (·.index == v.index) then w else {w with life := w.life.set! (temp f v.index) 0}

def introduce (f : Frame) (fresh : Option Nat) (w : World) (v : Storage.Binding) : Option World := do
  guard (v.index < f.fn.tempCount)
  let i := temp f v.index
  if (← w.life[i]?) == 0 || fresh == some v.index then
    return {w with life := w.life.set! i w.serial,cells := w.cells.set! i none,serial := w.serial+1}
  return w

def scope (a : Active) (visible : Storage.Bindings) (fresh : Option Nat) : Option Active := do
  let w := a.frame.visible.foldl (retire a.frame visible) a.world
  let w ← visible.foldlM (introduce a.frame fresh) w
  return {a with world := w,frame := {a.frame with visible}}

def binding (f : Frame) (w : World) (name : String) : Option Result := do
  if let some v := f.visible.find? (·.name == name) then
    if let some data := v.table then
      let addr := Address.whole (.table f.fn.symbol v.index data) data.size
      return .rvalue (.pointer ⟨.u8,addr,true⟩)
    let i := temp f v.index
    let loc ← automatic f.fn.types v.ty i (← w.life[i]?)
    return .lvalue {loc with readOnly := v.readOnly}
  let decl ← f.vars.find? (·.name == name)
  let loc ← f.at? decl.slot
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
