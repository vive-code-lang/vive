-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Write
import ViveProofs.Libraries.BTree.Append.Emit

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

private theorem dropLeft (g : Layout p q key) (item : Value)
    (hit : liveAt (packed 45 s) 24 = .ok item) (done : At p pol q 45 59 (release item m) (s.set 24 none) P) :
    At p pol q 45 58 m s P := by
  refine At.advance (g.body.site 58) (ok:=true) ?_ done
  simp [runOp,hit,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

def both (res : Arena) (dst : Dense) (a : Side v (i+1)) (b : Side w (j+1)) :=
  bank res dst a b (some (v.pair i)) (some (w.pair j))

theorem choose {t : Trees} (g : Layout p q t.a.projection) (a : Side t.a (i+1)) (b : Side t.b (j+1))
    (l : i < t.a.n) (r : j < t.b.n)
    (left : Before t.a.projection (t.a.key i) (t.b.key j) → Runs p pol q m P 51 (both res dst a b))
    (right : Before t.a.projection (t.b.key j) (t.a.key i) → Runs p pol q m P 43 (both res dst a b))
    (tie : t.tied i j → Runs p pol q (release (t.a.pair i) m) P 59 (bank res dst a b none (some (t.b.pair j)))) :
    Runs p pol q m P 38 (both res dst a b) := by
  intro s
  obtain ⟨_,tag,ran,rank⟩ := g.compare pol m (t.a.key i) (t.b.key j) (t.a.valid _ l) (by rw [t.order];exact t.b.valid _ r)
  refine At.borrow (g.body.site 38) (t.a.key i) rfl ?_
  refine At.borrow (g.body.site 39) (t.b.key j) rfl ?_
  refine At.write (g.body.site 40) 28 1 rfl ?_
  refine At.call g.rank (g.body.site 41) (·.put 28 tag) ran rfl (restore_set rfl) ?_
  refine At.endLoans (g.body.site 96) rfl ?_
  rcases rank.values with rfl|rfl|rfl
  · refine At.test (g.body.site 42) false rfl ?_
    refine At.test (g.body.site 50) true rfl ?_
    exact At.rebase (left ⟨rank.left.mp (by decide),fun h => rank.right.mpr h rfl⟩) rfl
  · refine At.test (g.body.site 42) false rfl ?_
    refine At.test (g.body.site 50) false rfl ?_
    refine dropLeft g (t.a.pair i) rfl ?_
    exact At.rebase (tie ⟨rank.left.mp (by decide),rank.right.mp (by decide)⟩) rfl
  · refine At.test (g.body.site 42) true rfl ?_
    exact At.rebase (right ⟨rank.right.mp (by decide),fun h => rank.left.mpr h rfl⟩) rfl

end ViveProofs.Libraries.BTree.Append
