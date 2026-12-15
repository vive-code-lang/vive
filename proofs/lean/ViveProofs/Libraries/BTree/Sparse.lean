-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

/-- A mutable traversal keeps the node index while the physical
    residents and free links change. Ranks still refer to the index. -/
structure Sparse where
  n : Nat
  cells : Array (Option Value)
  links : Resident.Stable.Indices
  free : UInt64

namespace Sparse

def init (v : Arena) : Sparse := ⟨v.n,v.cells,v.links,v.free⟩
def fields (u : Sparse) (v : Arena) :=
  [v.table,.indexed u.n u.cells,.owner u.links.id_ u.links.table,.word v.root.toUInt64,
    .word v.topNode,.word v.freeNode,.word v.top,.word u.free]
def map (u : Sparse) (v : Arena) := Value.record (u.fields v)
def hole (u : Sparse) (v : Arena) (i : Nat) : Sparse :=
  {u with n := u.n-1, cells := u.cells.set! (v.slot i) none}
def replace (u : Sparse) (v : Arena) (i : Nat) (key val : Value) : Sparse :=
  {u with cells := u.cells.set! (v.slot i) (some (.record [key,val]))}
def holds (u : Sparse) (v : Arena) (i : Nat) := u.cells[v.slot i]? = some (some (v.pair i))

variable {n : Nat} {u : Sparse} {v : Arena}

theorem takeItem (hit : u.holds v i) (live : i<v.n)
    (site : q.code[pc]? = some (.step (.stake src key dst) y z))
    (held : readIndexed (packed n s) src = .ok (u.n,u.cells))
    (index : readArg (packed n s) key = .ok (v.slot i).toUInt64)
    (next_ : At p pol q n y m ((s.set src (some (.indexed (u.n-1) (u.cells.set! (v.slot i) none)))).set dst (some (v.pair i))) P) :
    At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  unfold holds at hit
  simp [runOp,held,index,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),hit,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem restore (live : i < v.n) (at_ : v.slot i < u.cells.size) (nonempty : 0 < u.n)
    (site : q.code[pc]? = some (.step (.sput src pos dst) y z))
    (held : readIndexed (packed n s) src = .ok (u.n-1,u.cells.set! (v.slot i) none))
    (index : readArg (packed n s) pos = .ok (v.slot i).toUInt64)
    (item : liveAt (packed n s) dst = .ok (.record [key,val]))
    (next_ : At p pol q n y m ((s.set dst none).set src (some (.indexed u.n (u.replace v i key val).cells))) P) :
    At p pol q n pc m s P := by
  have loc : (u.cells.set! (v.slot i) none)[v.slot i]? = some none := by simp [at_]
  have count : u.n-1+1 = u.n := by omega
  have filled : (u.cells.set! (v.slot i) none).set! (v.slot i) (some (.record [key,val])) =
      (u.replace v i key val).cells := by simp [replace]
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,held,index,item,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),loc,filled,count,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

end Sparse

end ViveProofs.Libraries.BTree
