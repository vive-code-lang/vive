-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Pieces

namespace Vive.C.Objects.Locals
open Machine (Slots Datum Loan Frame Bases Code)

/-- Dereference the actual owner slot. A freshly constructed loan
    remembers the backing at formation, while a later operation
    fetches the bytes currently stored in that home. -/
def Source.owner (src : Source) (s : Slots) : Option (Nat × Nat × Nat) := do
  if src.indirect then
    let .loan p ← s[src.slot]?.join | none
    return (p.slot,p.off,p.depth)
  return (src.slot,0,0)

def Source.locate (src : Source) (s : Slots) (outer : List Slots) (delta width : Nat) : Option Loan := do
  let (root,begin,depth) ← src.owner s
  let .inline data ← Machine.slot s outer depth root | none
  let pos := begin+src.offset+delta
  guard (pos+width ≤ data.size)
  return ⟨root,pos,data,depth,1⟩

def copyAt (k : Option Storage) (data : ByteArray) (off width : Nat) :=
  match k with
  | some ty => Machine.converted (Machine.ctype ty) (load data off width).toNat
  | none => Datum.inline (memcpy data (buffer width (fun _ => 0)) off 0 width)

def copy (k : Option Storage) (p : Loan) (width : Nat) :=
  copyAt k p.captured p.off width

/-- An element pointer into host storage reads the current allocation on
    dereference. The selected C field can have its own byte offset. -/
def Source.readDescriptor (src : Source) (s : Slots) (m : Memory) (k : Option Storage) (width : Nat) : Option Datum := do
  guard src.indirect
  let .descriptor v ← s[src.slot]?.join | none
  let data ← m[v.region]?
  let pos := v.start.toNat+src.offset
  guard (v.length == 1 && pos+width ≤ data.size)
  return copyAt k data pos width

def write (s : Slots) (m : Memory) (dst : Nat) (v : Datum) (label : String) : Option Frame :=
  if dst < s.size then some ⟨label,s.set! dst (some v),m⟩ else none

theorem write_kept (h : write s m i v k = some f) : f.heap = m := by
  unfold write at h; split at h <;> cases h; rfl

end Vive.C.Objects.Locals
