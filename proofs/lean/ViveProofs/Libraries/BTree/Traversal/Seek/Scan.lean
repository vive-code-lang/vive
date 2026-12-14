-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Choice

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {v : Arena} {orig : Indices} {k a l h z i : Nat} (w : Layout p q v.projection) (x : Query v)
  (cut : x.Cut k) {t : Node v a l h} {s : Tape}
variable (links : Links t z) (pos : Position x orig s l h z)
  (end_ : End p pol q m x orig k P) (down : Descend p pol q m x orig k t z P)

include w cut links pos end_ down

private theorem compare (tag : Rank v.order (v.key (t.rank i)) x.needle r) (lt : i < t.count) (left : t.left i ≤ k)
    (again : t.left (i+1) ≤ k → ∀ u, PC p pol q 11 m (midway x t (i+1) s u) P) (u : Bank) :
    PC p pol q 15 m ((midway x t i s u).put 14 r) P := by
  have valid := (t.points lt).rank
  refine At.zero (w.body.site 15) r rfl ?_ ?_
  · intro less
    refine At.bin (w.body.site 16) (inc i) rfl (At.jump (w.body.site 17) ?_)
    exact At.rebase (again (t.moveRight (cut.lt valid (less ▸ tag)))) rfl
  · intro nz
    refine At.eq (w.body.site 18) r rfl ?_ ?_
    · intro eq
      exact At.rebase (equal w x cut links pos end_ down lt ((v.toStore.tag tag).1 eq)) rfl
    · intro different
      have eq : r = 2 := by rcases tag.values with z|e|two; exact (nz z).elim; exact (different e).elim; exact two
      exact At.rebase (choose w x links pos down (Nat.le_of_lt lt) ⟨left,t.stayLeft lt (cut.gt valid (eq ▸ tag))⟩) rfl

variable (stop : k ≤ h)

include stop in
private theorem scan (i : Nat) (low : i ≤ t.count) (left : t.left i ≤ k) (u : Bank) :
    PC p pol q 11 m (midway x t i s u) P := by
  have cap : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  refine At.lt (w.body.site 11) (Nat.lt_of_le_of_lt low cap) cap rfl rfl ?_ ?_
  · intro more
    obtain ⟨_,r,ran,cmp⟩ := Probe.worker (v:=v) (m:=m) (pol:=pol) w.run_.read x.valid (t.points more) (u 14)
    let value := v.pair (t.rank i)
    refine At.bin (w.body.site 12) (add (a+1) i) rfl ?_
    refine At.call w.run_.probe (w.body.site 13) (fun b => (b.set 8 (ref value)).put 14 r) ran rfl
      (restore_pair rfl) ?_
    refine Resident.dropRef (w.body.site 14) value rfl ?_
    exact At.rebase (compare w x cut links pos end_ down cmp more left (scan (i+1) more)) rfl
  · intro endRow
    exact choose w x links pos down low ⟨left,by simp [Node.right,endRow,stop]⟩ u
termination_by t.count-i

omit pos in
private theorem node : Route p pol q m x orig k a l h z P := by
  intro lo hi s state_ u
  refine v.load (w.body.site 6) t.base t.header rfl rfl ?_
  refine At.bin (w.body.site 7) (add a 10) rfl ?_
  refine v.load (w.body.site 8) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
  refine At.bin (w.body.site 9) (inc a) rfl ?_
  refine At.set (w.body.site 10) 0 rfl ?_
  exact scan w x cut links state_ end_ down hi 0 (Nat.zero_le _) lo u

omit pos links down in
theorem walk (tree : Tree v a l h z) : Route p pol q m x orig k a l h z P := by
  induction tree with
  | leaf t marker stop =>
    exact node w x cut (.leaf marker stop) end_ (leaf w x end_ marker stop)
  | branch t ok full kids ih =>
    exact node w x cut (.branch ok full kids) end_ (follow w x (fun i lt => (kids i lt).nonzero) ih)

end Seek

end Traversal

end ViveProofs.Libraries.BTree
