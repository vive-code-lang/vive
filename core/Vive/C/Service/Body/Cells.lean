-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Memory

/-! A formal may address a complete caller variable, a field of a
record or an element of a live collection. Ordinary word and owner
accesses share the location with the typed interpreter. -/
namespace Vive.C.Service.Body

def rootSlot (w : World) (l : Storage.Location) : Option Nat := do
  let .automatic i life ty := l.addr.base | none
  guard (l.addr.pos == 0 && ty == l.ty && life > 0 && w.life[i]? == some life)
  return i

def get (w : World) (f : Frame) (x : Nat) : Option Datum := do
  let loc ← f.at? x
  if let some i := rootSlot w loc then return ← w.cells[i]?.join
  Datum.unpack f.fn.types loc.ty (← Objects.bytes f.fn.types w loc)

/-- Find the first declaration without rebuilding the frame's variable list. -/
def Frame.declared? (f : Frame) (i : Nat) :=
  let find := fun (vs : Mapped.Body.Vars) => Id.run <| vs.findM? (·.slot == i)
  ((find f.fn.proc.params).or (find f.fn.proc.locals)).map (·.ty)

@[simp] theorem Frame.declared_eq (f : Frame) (i : Nat) : f.declared? i = f.vars.type? i := by
  simp [Frame.declared?,Frame.vars_eq,Scalar.Worker.vars,Mapped.Body.Vars.type?,Mapped.Body.Vars.slot?,List.findM?_id,Id.run]

def set (w : World) (f : Frame) (x : Nat) (v : Datum) : Option World := do
  guard (v.hasType (← f.declared? x))
  let loc ← f.at? x
  guard (!loc.readOnly)
  if let some i := rootSlot w loc then
    guard (i < w.cells.size)
    return {w with cells := w.cells.set! i (some v)}
  Objects.overwrite f.fn.types w loc (← v.pack f.fn.types loc.ty)

def buffer (w : World) (f : Frame) (x : Nat) : Option Buffer := do
  let .owner a ← get w f x | none
  let b ← match a.ptr with
    | none => some {count := 0 : Buffer}
    | some i => w.heap[i]?.join
  guard (b.count == a.count)
  return b

def storeBuffer (w : World) (f : Frame) (x : Nat) (b : Buffer) : Option World := do
  let .owner a ← get w f x | none
  let i ← a.ptr
  guard (w.heap[i]?.join.isSome)
  return {w with heap := w.heap.set! i (some b)}

end Vive.C.Service.Body
