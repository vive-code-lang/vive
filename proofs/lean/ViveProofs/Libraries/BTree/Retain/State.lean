-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Sparse
import ViveProofs.Libraries.BTree.Mutable.Cursor.Start

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open Traversal

/-- While filtering, cursor ranks refer to the original node table.
    Removed residents leave holes in the sparse store. -/
structure State extends Sparse where
  head : UInt64
  removed : UInt64

namespace State

def init (v : Arena) : State := ⟨Sparse.init v,0,0⟩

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

end State

end Retain

end ViveProofs.Libraries.BTree
