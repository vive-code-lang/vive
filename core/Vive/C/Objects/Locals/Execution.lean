-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Parser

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
  return ⟨root,pos,data,depth⟩

def copy (k : Option Storage) (p : Loan) (width : Nat) :=
  match k with
  | some ty => Machine.converted (Machine.ctype ty) (load p.captured p.off width).toNat
  | none => Datum.inline (memcpy p.captured (buffer width (fun _ => 0)) p.off 0 width)

def write (s : Slots) (m : Memory) (dst : Nat) (v : Datum) (label : String) : Option Frame :=
  if dst < s.size then some ⟨label,s.set! dst (some v),m⟩ else none

def patch (data : ByteArray) (off : Nat) (v : Bool) := data.set! off (if v then 1 else 0)

def flagBytes (s : Slots) (owner off : Nat) (value : Bool) : Option ByteArray := do
  let .inline data ← s[owner]?.join | none
  guard (off < data.size)
  return patch data off value

def Block.eval (vars : Machine.Vars) (s : Slots) (outer : List Slots) (base : Bases) (m : Memory) : Block → Option Frame
  | .flagField owner off val y => do write s m owner (.inline (← flagBytes s owner off val)) y
  | .flag dst val y => write s m dst (.number (if val then 1 else 0)) y
  | .build dst width ps y => do write s m dst (.inline (← assemble s ps (blank width))) y
  | .copy dst src width k y => do write s m dst (Locals.copy k (← src.locate s outer 0 width) width) y
  | .borrow dst src width y => do write s m dst (.loan (← src.locate s outer 0 width)) y
  | .cell dst src idx count width y n => do
    let j ← (Machine.env vars s base).word idx
    if j.toNat ≥ count then some ⟨n,s,m⟩ else write s m dst (.loan (← src.locate s outer (j.toNat*width) width)) y

private theorem write_kept (h : write s m i v k = some f) : f.heap = m := by
  unfold write at h; split at h <;> cases h; rfl

theorem Block.heap {b : Block} (h : b.eval vars s outer base m = some f) : f.heap = m := by
  cases b with
  | flag => exact write_kept h
  | copy | borrow | build | flagField =>
    obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp h
    exact write_kept put
  | cell =>
    obtain ⟨_,_,res⟩ := Option.bind_eq_some.mp h
    split at res
    · cases res; rfl
    · obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp res
      exact write_kept put

end Vive.C.Objects.Locals
