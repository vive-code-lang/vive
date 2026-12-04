-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

open Resident (dropRef)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)

include g

private theorem useSaved (saved : x.points k k c) (s : Bank) : PC p pol q m x k 35 (leaf x c s) := by
  cases eq : x.neighbor k k with
  | none =>
    simp only [Query.points,eq] at saved
    subst c
    refine At.zero (g.body.site 35) 0 rfl (fun _ => ?_) (by simp)
    exact At.rebase (missing g eq) rfl
  | some i =>
    simp only [Query.points,eq] at saved
    refine testZero (g.body.site 35) saved.fit rfl (fun h => ?_) (fun _ => ?_)
    · have := saved.nonzero
      omega
    refine v.load (g.body.site 36) saved.inside saved.equal rfl rfl ?_
    refine v.toStore.borrow (g.body.site 37) saved.rank (.inl rfl) rfl ?_
    exact At.rebase (found g eq) rfl

theorem endNode (t : Node v a l h) (marker : t.child 0 = 0)
    (stop : ∀ i, i ≤ t.count → t.left i = t.right i) : Descend p pol q m x k t := by
  intro i low match_ c saved s
  have eq := stop i low
  obtain ⟨left,right⟩ := match_
  rw [show t.left i = k by omega,show t.right i = k by omega] at saved
  refine At.compute (g.body.site 29) 15 (add a 10) rfl ?_
  refine v.load (g.body.site 30) (t.links (i:=0) (Nat.zero_le _)) marker rfl rfl ?_
  refine At.zero (g.body.site 31) 0 rfl (fun _ => ?_) (by simp)
  exact At.rebase (useSaved g saved) rfl

theorem follow (t : Node v a l h) (active : ∀ i, i ≤ t.count → t.child i ≠ 0)
    (next : ∀ i, i ≤ t.count → Route p pol q m x k (t.child i) (t.left i) (t.right i)) :
    Descend p pol q m x k t := by
  intro i low match_ c saved s
  have first := Nat.zero_le t.count
  have fits (j : Nat) : t.child j < UInt64.size := v.nodes.sized _
  refine At.compute (g.body.site 29) 15 (add a 10) rfl ?_
  refine v.load (g.body.site 30) (t.links first) (show v.cell (a+10) = t.child 0 from rfl) rfl rfl ?_
  refine testZero (g.body.site 31) (fits 0) rfl (fun h => (active 0 first h).elim) (fun _ => ?_)
  refine At.compute (g.body.site 32) 15 (add (a+10) i) rfl ?_
  refine v.load (g.body.site 33) (t.links low) (show v.cell _ = t.child i from rfl) rfl rfl ?_
  refine testZero (g.body.site 34) (fits i) rfl (fun h => (active i low h).elim) (fun _ => ?_)
  exact At.rebase (next _ low match_.1 match_.2 c saved) rfl

theorem choose {t : Node v a l h} (down : Descend p pol q m x k t) (low : i ≤ t.count)
    (match_ : t.inside_ i k) (saved : x.points l h c) (s : Bank) : PC p pol q m x k 23 (node x t i c s) := by
  have size : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  have fit := Nat.lt_of_le_of_lt low size
  refine At.zero (g.body.site 23) x.reverse rfl ?_ ?_
  · intro fwd
    refine At.lt (g.body.site 24) fit size rfl rfl ?_ ?_
    · intro yes
      refine At.compute (g.body.site 25) 11 (add (a+1) i) rfl (At.jump (g.body.site 26) ?_)
      exact At.rebase (down _ low match_ _ (t.forward fwd yes)) rfl
    · intro no
      exact down _ low match_ _ (t.past fwd no saved) s
  · intro rev
    refine testZero (g.body.site 27) fit rfl ?_ ?_
    · intro eq
      subst i
      exact down _ low match_ _ (t.first rev saved) s
    · intro nz
      refine At.compute (g.body.site 28) 11 (add a i) rfl ?_
      exact At.rebase (down _ low match_ _ (t.backward rev (by omega) low)) rfl

end Bound

end ViveProofs.Libraries.BTree
