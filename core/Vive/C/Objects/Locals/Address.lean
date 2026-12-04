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

def copy (k : Option Storage) (p : Loan) (width : Nat) :=
  match k with
  | some ty => Machine.converted (Machine.ctype ty) (load p.captured p.off width).toNat
  | none => Datum.inline (memcpy p.captured (buffer width (fun _ => 0)) p.off 0 width)

def write (s : Slots) (m : Memory) (dst : Nat) (v : Datum) (label : String) : Option Frame :=
  if dst < s.size then some ⟨label,s.set! dst (some v),m⟩ else none

theorem write_kept (h : write s m i v k = some f) : f.heap = m := by
  unfold write at h; split at h <;> cases h; rfl

end Vive.C.Objects.Locals
