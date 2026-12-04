-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Create.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Create

open Resident.Stable.Scratch (retire)
open Relations.Merge (test)

theorem grants (t : Trees) (k : Kind) (g : Layout p q t.a.projection) (plan : Mode) (h : Plan t k plan) :
    At p pol q 11 11 m (bank t k plan) (post t k pol m) := by
  let l := plan.leftOn
  let r := plan.rightOn
  obtain ⟨_,a,mid,left_,got⟩ := Side.Open.worker (m:=m) (pol:=pol) g.initJob t.left l
  refine At.call g.init (g.body.site 11) (·.set 4 (a.map (piece t.a l))) left_ rfl (by exact Nat.le_refl 3)
    (restore_set (by simp) rfl) ?_
  cases a with
  | none =>
    exact At.finish (g.body.site 16) (args t k none) rfl
      ⟨none,rfl,rfl,plan,h,.noFront (Range.rejected got),by simp⟩
  | some a =>
    obtain ⟨_,b,last,right_,ok⟩ := Side.Open.worker (m:=mid) (pol:=pol) g.initJob t.right r
    refine At.call g.init (g.body.site 12) (·.set 5 (b.map (piece t.b r))) right_ rfl (by exact Nat.le_refl 3)
      (restore_set (by simp) rfl) ?_
    cases b with
    | none =>
      refine undo (g.body.site 15) t.a (Side.Open.at_ t.a l) a rfl ?_
      exact At.finish (g.body.site 16) (args t k none) rfl
        ⟨none,rfl,rfl,plan,h,.noBack (Range.issued got) (Range.rejected ok),by simp⟩
    | some b =>
      let out := initial t plan a b
      refine Records.pack (g.body.site 13) [piece t.a l a,piece t.b r b,.word plan.word,.word t.a.n.toUInt64,.word t.b.n.toUInt64] rfl ?_
      refine At.finish (g.body.site 14) (args t k (some out)) rfl
        ⟨some out,rfl,rfl,plan,h,.complete (Range.issued got) (Range.issued ok),?_⟩
      intro s eq
      have same := Option.some.inj eq
      subst s
      exact ⟨rfl,initialGood h got.next ok.next⟩

end Create

end Algebra

end ViveProofs.Libraries.BTree
