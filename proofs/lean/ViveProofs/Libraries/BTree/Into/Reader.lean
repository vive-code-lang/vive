-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Step.Path

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Reader

theorem worker (g : Layout p q b) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (decide x.live)
      (args v (x.next b) out (Step.output v x b)) m ∧ Consuming v out (x.next b) ∧ Step.Effect v x s b out := by
  let a := Bank.empty.set 0 (some (value v s x))
  have proof : Produces p pol (Machine.frame q (args v x s none)) m (Step.answer v x s b m) := by
    refine Produces.start g.body (n:=18) (s:=a) ?_ rfl
    refine Records.unpack (g.body.site 0) (Step.fields v s x) rfl ?_
    refine At.set (g.body.site 1) (dir b) rfl ?_
    refine Records.pack (g.body.site 2) (Step.fields v s x) rfl ?_
    refine At.borrow (g.body.site 3) (value v s x) rfl ?_
    refine Records.unpack (g.body.site 4) (Step.fields v s x) rfl ?_
    refine At.borrow (g.body.site 5) (.indexed x.length s.cells) rfl ?_
    refine At.write (g.body.site 6) 3 x.length.toUInt64 rfl ?_
    refine Resident.dropRef (g.body.site 7) (.indexed x.length s.cells) rfl ?_
    refine At.clear (g.body.site 21) 2 rfl ?_
    refine testZero (g.body.site 8) ok.items.fits rfl ?_ ?_
    · intro no
      have blank : ¬x.live := by unfold Interval.length at no; unfold Interval.live; omega
      exact At.rebase (Step.spent_ g ok blank) rfl
    · intro h
      have active : x.live := by unfold Interval.length at h; unfold Interval.live; omega
      refine At.borrow (g.body.site 11) v.table rfl ?_
      refine At.write (g.body.site 12) 6 (zone v b).floor.toUInt64 (by cases b <;> rfl) ?_
      refine At.set (g.body.site 13) (s.side b).used.toUInt64 (by cases b <;> rfl) ?_
      exact At.rebase (Step.path g ok active fit) (by cases b <;> rfl)
  obtain ⟨cost,_,_,_,ran,out,rfl,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,ran,post⟩

end Reader

end Into

end ViveProofs.Libraries.BTree
