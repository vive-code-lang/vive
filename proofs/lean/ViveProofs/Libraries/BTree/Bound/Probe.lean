-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Descent

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

open Resident (dropRef)

def tested (x : Query v) (t : Node v a l h) (i saved : Nat) (r : UInt64) (s : Bank) :=
  ((node x t i saved s).set 4 (ref (v.pair (t.rank i)))).put 12 r

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)
variable {t : Node v a l h} (cut : x.Cut k) (down : Descend p pol q m x k t) (saved : x.points l h c)
  (low : i < t.count)

include g cut down saved low

private theorem same (tied : v.Tied x.needle (t.rank i)) (s : Bank) :
    PC p pol q m x k 14 (tested x t i c 1 s) := by
  have inside := (t.points low).rank
  refine At.zero (g.body.site 14) x.exclusive rfl ?_ ?_
  · intro inclusive
    exact At.rebase (found g (cut.inclusive inside tied inclusive)) rfl
  · intro strict
    have pos := cut.tie inside tied
    refine dropRef (g.body.site 15) (v.pair (t.rank i)) rfl ?_
    refine At.zero (g.body.site 16) x.reverse rfl ?_ ?_
    · intro forward
      have eq : k = t.rank i+1 := by simpa [Query.equalLeft,strict,forward] using pos
      have match_ : t.inside_ (i+1) k := eq ▸ t.equalNext low
      refine At.compute (g.body.site 17) 14 (inc i) rfl (At.jump (g.body.site 18) ?_)
      exact At.rebase (choose g down low match_ saved) rfl
    · intro back
      have eq : k = t.rank i := by simpa [Query.equalLeft,strict,back] using pos
      have match_ : t.inside_ i k := eq ▸ t.equalHere low
      exact At.rebase (choose g down (Nat.le_of_lt low) match_ saved) rfl

variable (lo : t.left i ≤ k)
  (again : t.left (i+1) ≤ k → ∀ s, PC p pol q m x k 10 (node x t (i+1) c s))

include lo again

private theorem test {r : UInt64} (tag : Rank v.order (v.key (t.rank i)) x.needle r) (s : Bank) :
    PC p pol q m x k 13 (tested x t i c r s) := by
  have inside := (t.points low).rank
  refine At.eq (g.body.site 13) r rfl ?_ ?_
  · intro eq
    subst r
    exact same g cut down saved low ((v.toStore.tag tag).mp rfl) s
  · intro ne
    refine dropRef (g.body.site 19) (v.pair (t.rank i)) rfl ?_
    refine At.zero (g.body.site 20) r rfl ?_ ?_
    · intro eq
      have prior := t.moveRight (cut.lt inside (eq ▸ tag))
      refine At.compute (g.body.site 21) 14 (inc i) rfl (At.jump (g.body.site 22) ?_)
      exact At.rebase (again prior) rfl
    · intro nz
      have eq : r = 2 := by rcases tag.values with z|e|two; exact (nz z).elim; exact (ne e).elim; exact two
      have bound := t.stayLeft low (cut.gt inside (eq ▸ tag))
      exact At.rebase (choose g down (Nat.le_of_lt low) ⟨lo,bound⟩ saved) rfl

theorem probe (s : Bank) : PC p pol q m x k 11 (node x t i c s) := by
  obtain ⟨_,r,ran,cmp⟩ := Probe.worker (v:=v) (m:=m) (pol:=pol) g.pick x.valid (t.points low) (s 12)
  refine At.compute (g.body.site 11) 15 (add (a+1) i) rfl ?_
  refine At.call g.probe (g.body.site 12) (fun s => (s.set 4 (ref (v.pair (t.rank i)))).put 12 r)
    ran rfl (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
  exact At.rebase (test g cut down saved low lo again cmp) rfl

end Bound

end ViveProofs.Libraries.BTree
