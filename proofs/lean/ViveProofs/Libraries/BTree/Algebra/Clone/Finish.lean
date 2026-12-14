-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Clone.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Clone

def fields (t : Trees) (c : State) :=
  [c.a.value t.a,c.b.value t.b,.word c.mode.word,.word c.a.n.toUInt64,.word c.b.n.toUInt64]

theorem refused (g : Layout p q key) (h : Result t c k pol m none mem) (s : Bank) :
    At p pol q 15 10 mem (bank t c s) (post t c k pol m) := by
  refine Records.pack (g.body.site 10) (fields t c) rfl ?_
  exact At.finish (g.body.site 11) (args t c none) rfl ⟨none,rfl,rfl,h⟩

theorem done_ (g : Layout p q key) (h : Result t c k pol m (some (cursor t c k x y)) mem) (s : Bank) :
    At p pol q 15 3 mem (filled t c (cursor t c k x y) s) (post t c k pol m) := by
  let d := cursor t c k x y
  refine At.set (g.body.site 3) c.mode.word rfl ?_
  refine At.set (g.body.site 4) c.a.n.toUInt64 rfl ?_
  refine At.set (g.body.site 5) c.b.n.toUInt64 rfl ?_
  refine Records.pack (g.body.site 6) (fields t d) rfl ?_
  refine Resident.Stable.move (g.body.site 7) (val:=d.value t) rfl ?_
  refine Records.pack (g.body.site 8) (fields t c) rfl ?_
  exact At.finish (g.body.site 9) (args t c (some d)) rfl ⟨_,rfl,rfl,h⟩

end Clone

end Algebra

end ViveProofs.Libraries.BTree
