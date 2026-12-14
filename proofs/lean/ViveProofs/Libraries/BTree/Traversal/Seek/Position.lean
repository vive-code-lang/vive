-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Code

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

private abbrev pushFields (u : Nat) (b : Bank) :=
  ([12,13,9,10,11,3,u].map fun i => (packed 21 b)[i]!).toArray

include w in
theorem push (site : q.code[pc]? = some (.step (.call w.run_.push.name [] [12,13,9,10,11,3,u] []) next_ no))
    (j : Nat) (room : s.used+2 ≤ s.path.size) (fit : s.path.size < UInt64.size)
    (input : pushFields u b = Push.args s t x.reverse j)
    (output : pushFields u (save (s.push t x.reverse j) b) = Push.args (s.push t x.reverse j) t x.reverse j)
    (more : PC p pol q next_ m (save (s.push t x.reverse j) b) P) : PC p pol q pc m b P := by
  obtain ⟨_,ran⟩ := Push.worker (p:=p) (pol:=pol) (m:=m) w.run_.add s t x.reverse j fit room
  exact At.call w.run_.push site (save (s.push t x.reverse j)) ran input (restore_pair output) more

include w end_ in
theorem leaf (marker : t.child 0 = 0) (stop : ∀ i, i ≤ t.count → t.left i = t.right i) :
    Descend p pol q m x orig k t 1 P := by
  intro i low match_ s pos u
  have eq := stop i low
  obtain ⟨left,right⟩ := match_
  have cursor : rest x.reverse (t.left i) (t.right i) = k := by unfold rest; split <;> omega
  refine testZero (w.body.site 31) (i:=t.child 0) (v.nodes.sized _) rfl (fun _ => ?_) (fun no => (no marker).elim)
  refine At.clear (w.body.site 50) 7 rfl ?_
  exact At.rebase (end_ s (cursor ▸ pos.toPreparedAt)) rfl

include w in
theorem follow (active : ∀ i, i ≤ t.count → t.child i ≠ 0)
    (more : ∀ i, i ≤ t.count → Route p pol q m x orig k (t.child i) (t.left i) (t.right i) z P) :
    Descend p pol q m x orig k t (z+1) P := by
  intro i low match_ s ready u
  have first := Nat.zero_le t.count
  have fit (j : Nat) : t.child j < UInt64.size := v.nodes.sized _
  refine testZero (w.body.site 31) (fit 0) rfl (fun h => (active 0 first h).elim) (fun _ => ?_)
  refine At.bin (w.body.site 32) (add (a+10) i) rfl ?_
  refine v.load (w.body.site 33) (t.links low) (show v.cell _ = t.child i from rfl) rfl rfl ?_
  refine testZero (w.body.site 34) (fit i) rfl (fun h => (active i low h).elim) (fun _ => ?_)
  exact At.rebase (more _ low match_.1 match_.2 s ready) rfl

end Seek

end Traversal

end ViveProofs.Libraries.BTree
