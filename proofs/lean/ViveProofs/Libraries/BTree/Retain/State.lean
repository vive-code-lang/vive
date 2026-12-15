-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Start

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open Traversal
open Resident.Stable (Indices)

/-- While filtering, cursor ranks refer to the original node table.
    Removed residents leave holes in the sparse store. -/
structure State where
  n : Nat
  cells : Array (Option Value)
  links : Indices
  free : UInt64
  head : UInt64
  removed : UInt64

namespace State

def init (v : Arena) : State := ⟨v.n,v.cells,v.links,v.free,0,0⟩

def fields (u : State) (v : Arena) :=
  [v.table,.indexed u.n u.cells,.owner u.links.id_ u.links.table,.word v.root.toUInt64,
    .word v.topNode,.word v.freeNode,.word v.top,.word u.free]

def map (u : State) (v : Arena) := Value.record (u.fields v)
def cursor (u : State) (v : Arena) (t : Tape) := Value.record (Mutable.Cursor.fields (u.map v) 0 t)
def parts (u : State) (v : Arena) (t : Tape) := [u.cursor v t,.word u.head,.word u.removed]
def image (u : State) (v : Arena) (t : Tape) := Value.record (u.parts v t)

def position (u : State) (v : Arena) (t : Tape) (i : Nat) := [u.image v t,.word (v.slot i).toUInt64]
def read (u : State) (v : Arena) (t : Tape) (i : Nat) := Value.record (u.position v t i)

def holds (u : State) (v : Arena) (i : Nat) := u.cells[v.slot i]? = some (some (v.pair i))

def keep (u : State) (v : Arena) (i : Nat) : State :=
  {u with links := u.links.write (v.slot i) u.head.toNat, head := (v.slot i+1).toUInt64}

def hole (u : State) (v : Arena) (i : Nat) : State :=
  {u with n := u.n-1, cells := u.cells.set! (v.slot i) none}

def take (u : State) (v : Arena) (i : Nat) : State :=
  {u.hole v i with links := u.links.write (v.slot i) u.free.toNat, free := (v.slot i+1).toUInt64, removed := 1}

theorem takeItem {n : Nat} {u : State} {v : Arena} (hit : u.holds v i) (live : i<v.n)
    (site : q.code[pc]? = some (.step (.stake src key dst) y z))
    (held : readIndexed (packed n s) src = .ok (u.n,u.cells))
    (index : readArg (packed n s) key = .ok (v.slot i).toUInt64)
    (next_ : At p pol q n y m ((s.set src (some (.indexed (u.n-1) (u.cells.set! (v.slot i) none)))).set dst (some (v.pair i))) P) :
    At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  unfold holds at hit
  simp [runOp,held,index,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),hit,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

end State

end Retain

end ViveProofs.Libraries.BTree
