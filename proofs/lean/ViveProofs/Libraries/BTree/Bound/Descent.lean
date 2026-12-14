-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)

include g

theorem useSaved (saved : x.points k k c) (s : Bank) : PC p pol q m x k 26 (leaf x c s) := by
  cases eq : x.neighbor k k with
  | none =>
    simp only [Query.points,eq] at saved
    subst c
    refine At.zero (g.body.site 26) 0 rfl (fun _ => ?_) (by simp)
    let released := ((leaf x 0 s).set 5 none).set 6 none
    refine At.advance (g.body.site 35) (ok:=true) (t:=released) (after:=m) rfl ?_
    refine At.finish (g.body.site 27) (args x none) rfl ?_
    simp [result,out,Query.answer,eq,binding]
  | some i =>
    simp only [Query.points,eq] at saved
    refine testZero (g.body.site 26) saved.fit rfl (fun h => ?_) (fun _ => ?_)
    · have := saved.nonzero
      omega
    refine v.load (g.body.site 28) saved.inside saved.equal rfl rfl ?_
    refine At.clear (g.body.site 36) 5 rfl ?_
    refine v.toStore.borrow (g.body.site 29) saved.rank (.inl rfl) rfl ?_
    refine At.clear (g.body.site 38) 6 rfl ?_
    refine At.finish (g.body.site 30) (args x (ref (v.pair i))) rfl ?_
    simp [result,out,Query.answer,eq,binding,ref]

theorem endNode (t : Node v a l h) (marker : t.child 0 = 0)
    (stop : ∀ i, i ≤ t.count → t.left i = t.right i) : Descend p pol q m x k t := by
  intro i low match_ c saved s
  have eq := stop i low
  obtain ⟨left,right⟩ := match_
  rw [show t.left i = k by omega,show t.right i = k by omega] at saved
  refine At.bin (g.body.site 19) (add a 10) rfl ?_
  refine v.load (g.body.site 20) (t.links (i:=0) (Nat.zero_le _)) marker rfl rfl ?_
  refine At.zero (g.body.site 21) 0 rfl (fun _ => ?_) (by simp)
  refine At.jump (g.body.site 22) ?_
  exact At.rebase (useSaved g saved) rfl

theorem follow (t : Node v a l h) (active : ∀ i, i ≤ t.count → t.child i ≠ 0)
    (next : ∀ i, i ≤ t.count → Route p pol q m x k (t.child i) (t.left i) (t.right i)) :
    Descend p pol q m x k t := by
  intro i low match_ c saved s
  have first := Nat.zero_le t.count
  have fits (j : Nat) : t.child j < UInt64.size := v.nodes.sized _
  refine At.bin (g.body.site 19) (add a 10) rfl ?_
  refine v.load (g.body.site 20) (t.links first) (show v.cell (a+10) = t.child 0 from rfl) rfl rfl ?_
  refine testZero (g.body.site 21) (fits 0) rfl (fun h => (active 0 first h).elim) (fun _ => ?_)
  refine At.bin (g.body.site 23) (add (a+10) i) rfl ?_
  refine v.load (g.body.site 24) (t.links low) (show v.cell _ = t.child i from rfl) rfl rfl ?_
  refine At.jump (g.body.site 25) ?_
  exact At.rebase (next _ low match_.1 match_.2 c saved) rfl

private theorem keep {t : Node v a l h} (down : Descend p pol q m x k t) (edge : i ≤ t.count)
    (inside : t.inside_ i k) (saved : x.points (t.left i) (t.right i) c) (s : Bank) :
    PC p pol q m x k 16 ((node x t i c s).put 12 0) := by
  refine At.write (g.body.site 16) 17 0 rfl ?_
  refine At.test (g.body.site 17) true rfl ?_
  exact At.rebase (down _ edge inside _ saved) rfl

theorem choose {t : Node v a l h} (down : Descend p pol q m x k t)
    (decision : Closest.Decision x t k b i j) (saved : x.points l h c) (s : Bank) :
    PC p pol q m x k 13 (((node x t i c s).put 12 (Locate.bit b)).set 14 (reg j)) := by
  have size : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  cases decision with
  | done live hit =>
    have here : x.points k k (a+1+i) := by
      unfold Query.answer at hit
      simpa [Query.points,hit] using t.points live
    refine At.lt (g.body.site 13) (Nat.lt_trans live size) size rfl rfl (fun _ => ?_) (fun bad => (bad live).elim)
    refine At.bin (g.body.site 14) (inc a) rfl ?_
    refine At.bin (g.body.site 15) (add (a+1) i) rfl ?_
    refine At.write (g.body.site 16) 17 1 rfl ?_
    refine At.test (g.body.site 17) false rfl (At.jump (g.body.site 18) ?_)
    exact At.rebase (useSaved g here) rfl
  | follow edge inside =>
    let j := Locate.candidate x.reverse i
    refine At.lt (g.body.site 13) (Locate.fits x.reverse (Nat.lt_of_le_of_lt edge size)) size rfl rfl ?_ ?_
    · intro live
      have here : x.points (t.left i) (t.right i) (a+1+j) := by
        rcases Locate.present live with ⟨fwd,eq⟩ | ⟨back,eq⟩
        · unfold j; rw [eq]; exact t.forward fwd (eq ▸ live)
        · rw [show a+1+j=a+i by unfold j;omega]
          exact t.backward back (by omega) edge
      refine At.bin (g.body.site 14) (inc a) rfl ?_
      refine At.bin (g.body.site 15) (add (a+1) j) rfl ?_
      exact At.rebase (keep g down edge inside here) rfl
    · intro no
      have here : x.points (t.left i) (t.right i) c := by
        rcases Locate.missing edge no with ⟨fwd,past⟩ | ⟨back,eq⟩
        · exact t.past fwd past saved
        · subst i; exact t.first back saved
      exact At.rebase (keep g down edge inside here) rfl

end Bound

end ViveProofs.Libraries.BTree
