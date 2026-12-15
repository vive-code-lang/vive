-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Replace.Shape
import ViveProofs.Libraries.BTree.Records
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Replace

abbrev removed (v : Arena) (i : Nat) := v.cells.set! (v.slot i) none
def hole (v : Arena) (i : Nat) := Value.indexed (v.n-1) (removed v i)
def fields (v : Arena) (vals : Value) :=
  [v.table,vals,.owner v.links.id_ v.links.table,.word v.root.toUInt64,.word v.topNode,.word v.freeNode,.word v.top,.word v.free]
abbrev original (v : Arena) := fields v v.entries
def pending (v : Arena) (i : Nat) := Value.record (fields v (hole v i))

theorem take (v : Arena) (live : i<v.n)
    (site : q.code[pc]? = some (.step (.stake src key dst) y z))
    (held : readIndexed (packed n u) src = .ok (v.n,v.cells))
    (index : readArg (packed n u) key = .ok (v.slot i).toUInt64)
    (next_ : At p pol q n y m ((u.set src (some (hole v i))).set dst (some (v.pair i))) P) :
    At p pol q n pc m u P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,held,index,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),v.resident i live,hole,removed,Store.pair,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem patched (v : Arena) (live : i<v.n) (val : Value) (ks : Keys v.toStore i) :
    (removed v i).set! (v.slot i) (some (.record [ks.key i,val])) = (tree v i live val ks).cells := by
  simp [removed,tree,updated]

theorem put (v : Arena) (live : i<v.n) (val : Value) (ks : Keys v.toStore i)
    (site : q.code[pc]? = some (.step (.sput src key dst) y z))
    (held : readIndexed (packed n u) src = .ok (v.n-1,removed v i))
    (index : readArg (packed n u) key = .ok (v.slot i).toUInt64)
    (item : liveAt (packed n u) dst = .ok (.record [ks.key i,val]))
    (next_ : At p pol q n y m ((u.set dst none).set src (some (tree v i live val ks).entries)) P) :
    At p pol q n pc m u P := by
  have loc : (removed v i)[v.slot i]? = some none := by simp [removed,v.inside live]
  have n_ : v.n-1+1=v.n := by omega
  have e : (tree v i live val ks).entries = .indexed v.n (tree v i live val ks).cells := rfl
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,held,index,item,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),loc,patched v live val ks,n_,e,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

end Replace

end Entry

end ViveProofs.Libraries.BTree
