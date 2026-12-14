-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {v : Arena} {orig : Indices} {k a l h z i : Nat} (w : Walk p q v.projection) (x : Query v)
  (cut : x.Cut k) {t : Node v a l h} {s : Tape}
variable (links : Links t z) (pos : Position x orig s l h z)
  (end_ : End p pol q m x orig k P) (down : Descend p pol q m x orig k t z P)

include links pos in
theorem addFrame (active : i < t.count) :
    PreparedAt x orig (s.push t x.reverse i) (at_ x.reverse (t.rank i)) ∧ (area x orig).space (s.push t x.reverse i) (z-1) ∧ s.used+2 ≤ s.path.size := by
  have in_ := t.inside i active
  have room := pos.room (by omega)
  have live := links.positive t
  obtain ⟨ok,edit⟩ := pos.ready.push t links room active
  refine ⟨⟨pos.same.trans edit.toSame,ok⟩,?_,Push.room pos.ready room live⟩
  change s.used+2+2*(z-1) ≤ orig.size
  change s.used+2*z ≤ orig.size at room
  omega

include pos in
theorem unchanged (low : i ≤ t.count) (done : rest x.reverse l h = rest x.reverse (t.left i) (t.right i)) :
    Position x orig s (t.left i) (t.right i) (z-1) := by
  refine ⟨done ▸ pos.toPreparedAt,fun active => ?_⟩
  have bounds := t.between low
  have room := pos.room (by omega)
  unfold Region.space at room ⊢
  omega

include w in
theorem push (j : Nat) (live : j < t.count) (room : s.used+2 ≤ s.path.size) (fit : s.path.size < UInt64.size)
    (input : gatherArgs (packed 15 b) [6,8,9,10,11,5,14] = Push.args s t x.reverse j)
    (output : gatherArgs (packed 15 (save (s.push t x.reverse j) b)) [6,8,9,10,11,5,14] =
      Push.args (s.push t x.reverse j) t x.reverse j)
    (more : PC p pol q 15 m (save (s.push t x.reverse j) b) P) : PC p pol q 14 m b P := by
  obtain ⟨_,ran⟩ := Push.worker (p:=p) (pol:=pol) (m:=m) w.add s t x.reverse j live fit room
  exact At.call w.push (w.body.site 14) (save (s.push t x.reverse j)) ran input (restore_pair output) more

include w end_ in
theorem finish (pos : PreparedAt x orig s k) (u : Bank) : PC p pol q 3 m (state x 0 s u) P := by
  refine At.zero (w.body.site 3) 0 rfl (fun _ => ?_) (by simp)
  exact At.rebase (end_ s pos) rfl

include w end_ in
theorem leaf (marker : t.child 0 = 0) (stop : ∀ i, i ≤ t.count → t.left i = t.right i) :
    Descend p pol q m x orig k t 1 P := by
  intro i low match_ s pos u
  have eq := stop i low
  obtain ⟨left,right⟩ := match_
  have cursor : rest x.reverse (t.left i) (t.right i) = k := by unfold rest; split <;> omega
  rw [Bound.Closest.below,if_pos marker]
  exact finish w x end_ (cursor ▸ pos.toPreparedAt) u

theorem follow (active : ∀ i, i ≤ t.count → t.child i ≠ 0)
    (more : ∀ i, i ≤ t.count → Route p pol q m x orig k (t.child i) (t.left i) (t.right i) z P) :
    Descend p pol q m x orig k t (z+1) P := by
  intro i low match_ s ready u
  rw [Bound.Closest.below,if_neg (active 0 (Nat.zero_le _))]
  exact more _ low match_.1 match_.2 s ready u

end Seek

end Traversal

end ViveProofs.Libraries.BTree
