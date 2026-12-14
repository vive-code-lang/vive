-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)

include g

theorem useSaved (saved : x.points k k c) (s : Bank) : PC p pol q m x k 17 (leaf x c s) := by
  cases eq : x.neighbor k k with
  | none =>
    simp only [Query.points,eq] at saved
    subst c
    refine At.zero (g.body.site 17) 0 rfl (fun _ => ?_) (by simp)
    let released := ((leaf x 0 s).set 5 none).set 6 none
    refine At.advance (g.body.site 23) (ok:=true) (t:=released) (after:=m) rfl ?_
    refine At.finish (g.body.site 18) (args x none) rfl ?_
    simp [result,out,Query.answer,eq,binding]
  | some i =>
    simp only [Query.points,eq] at saved
    refine testZero (g.body.site 17) saved.fit rfl (fun h => ?_) (fun _ => ?_)
    · have := saved.nonzero
      omega
    refine v.load (g.body.site 19) saved.inside saved.equal rfl rfl ?_
    refine At.clear (g.body.site 24) 5 rfl ?_
    refine v.toStore.borrow (g.body.site 20) saved.rank (.inl rfl) rfl ?_
    refine At.clear (g.body.site 26) 6 rfl ?_
    refine At.finish (g.body.site 21) (args x (ref (v.pair i))) rfl ?_
    simp [result,out,Query.answer,eq,binding,ref]

theorem finish (saved : x.points k k c) (s : Bank) : PC p pol q m x k 4 (start x 0 c s) := by
  refine At.zero (g.body.site 4) 0 rfl (fun _ => ?_) (by simp)
  exact At.rebase (useSaved g saved) rfl

theorem endNode (t : Node v a l h) (marker : t.child 0 = 0)
    (stop : ∀ i, i ≤ t.count → t.left i = t.right i) : Descend p pol q m x k t := by
  intro i low match_ c saved s
  have eq := stop i low
  obtain ⟨left,right⟩ := match_
  rw [show t.left i = k by omega,show t.right i = k by omega] at saved
  rw [Closest.below,if_pos marker]
  exact finish g saved s

omit g in
theorem follow (t : Node v a l h) (active : ∀ i, i ≤ t.count → t.child i ≠ 0)
    (next : ∀ i, i ≤ t.count → Route p pol q m x k (t.child i) (t.left i) (t.right i)) :
    Descend p pol q m x k t := by
  intro i low match_ c saved s
  rw [Closest.below,if_neg (active 0 (Nat.zero_le _))]
  exact next _ low match_.1 match_.2 c saved s

private theorem keep (go : ∀ s, PC p pol q m x k 4 (start x next c s)) (s : Bank) :
    PC p pol q m x k 15 ((leaf x c s).set 12 (reg next)) := by
  refine At.set (g.body.site 15) next.toUInt64 rfl ?_
  exact At.jump (g.body.site 16) (At.rebase go rfl)

theorem choose {t : Node v a l h} (down : Descend p pol q m x k t)
    (decision : Closest.Decision x t k i next) (saved : x.points l h c) (s : Bank) :
    PC p pol q m x k 12 (node x t i next c s) := by
  let j := Locate.candidate x.reverse i
  refine At.lt (g.body.site 12) decision.fits (Nat.lt_of_le_of_lt t.width (by decide)) rfl rfl ?_ ?_
  · intro live
    refine At.bin (g.body.site 13) (inc a) rfl ?_
    refine At.bin (g.body.site 14) (add (a+1) j) rfl ?_
    cases decision with
    | done _ hit =>
      have here : x.points k k (a+1+j) := by
        unfold Query.answer at hit
        simpa [Query.points,hit] using t.points live
      exact At.rebase (keep g (finish g here)) rfl
    | follow edge inside =>
      have here : x.points (t.left i) (t.right i) (a+1+j) := by
        rcases Locate.present live with ⟨fwd,eq⟩ | ⟨back,eq⟩
        · unfold j; rw [eq]; exact t.forward fwd (eq ▸ live)
        · rw [show a+1+j=a+i by unfold j;omega]
          exact t.backward back (by omega) edge
      exact At.rebase (keep g (down _ edge inside _ here)) rfl
  · intro no
    cases decision with
    | done live _ => exact (no live).elim
    | follow edge inside =>
      have here : x.points (t.left i) (t.right i) c := by
        rcases Locate.missing edge no with ⟨fwd,past⟩ | ⟨back,eq⟩
        · exact t.past fwd past saved
        · subst i; exact t.first back saved
      exact At.rebase (keep g (down _ edge inside _ here)) rfl

end Bound

end ViveProofs.Libraries.BTree
