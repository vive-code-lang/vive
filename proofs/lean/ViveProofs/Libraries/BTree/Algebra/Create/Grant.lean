-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Create.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Create

open Resident.Stable.Scratch (retire)
open Relations.Merge (test)

private theorem either (site : q.code[pc]? = some (.step op y x)) (a b : Bool)
    (read_ : runOp pol (packed n s) m op = .ok ⟨a,packed n s,m⟩)
    (rest : At p pol q n (if b then y else z) m s P → At p pol q n x m s P)
    (done_ : At p pol q n (if a || b then y else z) m s P) : At p pol q n pc m s P := by
  refine test site a read_ ?_
  cases a
  · exact rest done_
  · exact done_

private theorem flag (yes : q.code[x]? = some (.step (.set i (.lit 1)) y y))
    (jump : q.code[y]? = some (.jump end_)) (no : q.code[z]? = some (.step (.set i (.lit 0)) end_ end_))
    (ready : At p pol q n end_ m (Bank.put s i (number b)) P) : At p pol q n (if b then x else z) m s P := by
  cases b
  · exact At.set no 0 rfl ready
  · exact At.set yes 1 rfl (At.jump jump ready)

theorem left (g : Layout p q key) (pl : Mode) (ready : At p pol q 11 9 m (bank t k pl) P) :
    At p pol q 11 3 m (mode t k pl) P := by
  let a := decide (pl.word < 5)
  let b := pl.word == 6
  let c := decide (10 ≤ pl.word)
  have active : (a || (b || c)) = pl.leftOn := by
    cases pl <;> (first | rfl | rename_i f; cases f <;> rfl)
  refine either (g.body.site 3) a (b || c) (z:=8) rfl ?_ ?_
  · intro next
    exact either (g.body.site 4) b c rfl (test (g.body.site 5) c rfl) next
  · rw [active]
    exact flag (g.body.site 6) (g.body.site 7) (g.body.site 8) ready

private theorem right (g : Layout p q key) (pl : Mode) {val : Option Value}
    (ready : At p pol q 11 15 m (((bank t k pl).set 8 val).put 9 (number pl.rightOn)) P) :
    At p pol q 11 10 m ((bank t k pl).set 8 val) P := by
  let a := decide (pl.word < 4)
  let b := pl.word == 5
  have active : (a || b) = pl.rightOn := by
    cases pl <;> (first | rfl | rename_i f; cases f <;> rfl)
  refine either (g.body.site 10) a b (z:=14) rfl (test (g.body.site 11) b rfl) ?_
  rw [active]
  exact flag (g.body.site 12) (g.body.site 13) (g.body.site 14) ready

theorem grants (t : Trees) (k : Kind) (g : Layout p q t.a.projection) (plan : Mode) (h : Plan t k plan) :
    At p pol q 11 9 m (bank t k plan) (post t k pol m) := by
  let l := plan.leftOn
  let r := plan.rightOn
  obtain ⟨_,a,mid,left_,got⟩ := Side.Open.worker (m:=m) (pol:=pol) g.initJob t.left l
  refine At.call g.init (g.body.site 9) (·.set 8 (a.map (piece t.a l))) left_ rfl
    (restore_set rfl) ?_
  cases a with
  | none =>
    exact At.finish (g.body.site 19) (args t k none) rfl
      ⟨none,rfl,rfl,plan,h,.noFront (Range.rejected got),by simp⟩
  | some a =>
    obtain ⟨_,b,last,right_,ok⟩ := Side.Open.worker (m:=mid) (pol:=pol) g.initJob t.right r
    refine right g plan ?_
    refine At.call g.init (g.body.site 15) (·.set 10 (b.map (piece t.b r))) right_ rfl
      (restore_set rfl) ?_
    cases b with
    | none =>
      refine undo (g.body.site 18) t.a (Side.Open.at_ t.a l) a rfl ?_
      exact At.finish (g.body.site 19) (args t k none) rfl
        ⟨none,rfl,rfl,plan,h,.noBack (Range.issued got) (Range.rejected ok),by simp⟩
    | some b =>
      let out := initial t plan a b
      refine Records.pack (g.body.site 16) [piece t.a l a,piece t.b r b,.word plan.word,.word t.a.n.toUInt64,.word t.b.n.toUInt64] rfl ?_
      refine At.finish (g.body.site 17) (args t k (some out)) rfl
        ⟨some out,rfl,rfl,plan,h,.complete (Range.issued got) (Range.issued ok),?_⟩
      intro s eq
      have same := Option.some.inj eq
      subst s
      exact ⟨rfl,initialGood h got.next ok.next⟩

end Create

end Algebra

end ViveProofs.Libraries.BTree
