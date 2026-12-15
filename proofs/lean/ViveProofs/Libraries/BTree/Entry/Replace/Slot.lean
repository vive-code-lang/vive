-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Replace.Shape
import ViveProofs.Libraries.BTree.Sparse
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
    At p pol q n pc m u P :=
  Sparse.takeItem (u:=Sparse.init v) (v.resident i live) live site held index next_

end Replace

end Entry

end ViveProofs.Libraries.BTree
