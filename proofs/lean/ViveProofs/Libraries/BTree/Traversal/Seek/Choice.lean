-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Position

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

include w links pos down

theorem choose (bound : i ≤ t.count) (inside : t.inside_ i k) (slot : UInt64) (u : Bank) :
    PC p pol q 18 m (midway x t i s slot u) P := by
  have cap : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  let j := Locate.candidate x.reverse i
  refine Locate.select (w.body.site 18) x.reverse rfl ?_
  refine At.bin (w.body.site 19) (Locate.edge x.reverse i) rfl ?_
  refine At.lt (w.body.site 20) (Locate.fits x.reverse (Nat.lt_of_le_of_lt bound cap)) cap rfl rfl ?_ ?_
  · intro live
    obtain ⟨ok,space,room⟩ := addFrame x links pos live
    have here : at_ x.reverse (t.rank j) = rest x.reverse (t.left i) (t.right i) := by
      rcases Locate.present live with ⟨fwd,eq⟩ | ⟨back,eq⟩
      · have active := eq ▸ live
        unfold j; rw [eq]
        simp [at_,rest,Node.right,active,fwd]
      · have active : i ≠ 0 := by omega
        have pred_ : j = i-1 := by unfold j;omega
        simp [at_,rest,Node.left,active,pred_,back]
    refine push w x (t:=t) (w.body.site 21) j room pos.ready.fits rfl rfl ?_
    exact At.rebase (down _ bound inside _ ⟨here ▸ ok,fun _ => space⟩ slot) rfl
  · intro no
    have here : rest x.reverse l h = rest x.reverse (t.left i) (t.right i) := by
      rcases Locate.missing bound no with ⟨fwd,past⟩ | ⟨back,eq⟩
      · simp [rest,Node.right,past,fwd]
      · simp [rest,Node.left,eq,back]
    exact At.rebase (down _ bound inside _ (unchanged x pos bound here) slot) rfl

include cut end_ in
theorem equal (lt : i < t.count) (tie : v.Tied x.needle (t.rank i)) (slot : UInt64) (u : Bank) :
    PC p pol q 13 m (midway x t i s slot u) P := by
  have where_ := cut.tie (t.points lt).rank tie
  refine At.zero (w.body.site 13) x.exclusive rfl ?_ ?_
  · intro inclusive
    obtain ⟨ok,_,room⟩ := addFrame x links pos lt
    have here : at_ x.reverse (t.rank i) = k := by
      rw [where_]
      by_cases fwd : x.reverse=0 <;> simp [at_,Query.equalLeft,inclusive,fwd]
    refine push w x (t:=t) (w.body.site 14) i room pos.ready.fits rfl rfl (At.jump (w.body.site 15) ?_)
    exact At.rebase (end_ _ (here ▸ ok)) rfl
  · intro strict
    refine At.zero (w.body.site 16) x.reverse rfl ?_ ?_
    · intro forward
      have k_ : k = t.rank i+1 := by simpa [Query.equalLeft,strict,forward] using where_
      refine At.bin (w.body.site 17) (inc i) rfl ?_
      exact At.rebase (choose w x links pos down lt (k_ ▸ t.equalNext lt) slot) rfl
    · intro reverse_
      have k_ : k = t.rank i := by simpa [Query.equalLeft,strict,reverse_] using where_
      exact choose w x links pos down (Nat.le_of_lt lt) (k_ ▸ t.equalHere lt) slot u

end Seek

end Traversal

end ViveProofs.Libraries.BTree
