-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Position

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

include w links pos down

theorem choose (bound : i ≤ t.count) (match_ : t.inside_ i k) (u : Bank) : PC p pol q 22 m (midway x t i s u) P := by
  have cap : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  have fit := Nat.lt_of_le_of_lt bound cap
  refine At.zero (w.body.site 22) x.reverse rfl ?_ ?_
  · intro fwd
    refine At.lt (w.body.site 23) fit cap rfl rfl ?_ ?_
    · intro live
      obtain ⟨ok,space,room⟩ := addFrame x links pos live
      have here : at_ x.reverse (t.rank i) = rest x.reverse (t.left i) (t.right i) := by
        simp [at_,rest,Node.right,live,fwd]
      refine push w (a:=a) (w.body.site 24) i room pos.ready.fits rfl rfl (At.jump (w.body.site 25) ?_)
      exact At.rebase (down _ bound match_ _ ⟨here ▸ ok,fun _ => space⟩) rfl
    · intro no
      have here : rest x.reverse l h = rest x.reverse (t.left i) (t.right i) := by simp [rest,Node.right,no,fwd]
      exact down _ bound match_ _ (unchanged x pos bound here) u
  · intro back
    refine testZero (w.body.site 26) fit rfl ?_ ?_
    · intro nil_
      have here : rest x.reverse l h = rest x.reverse (t.left i) (t.right i) := by simp [rest,Node.left,nil_,back]
      exact down _ bound match_ _ (unchanged x pos bound here) u
    · intro nz
      obtain ⟨ok,space,room⟩ := addFrame x links pos (show i-1<t.count by omega)
      have here : at_ x.reverse (t.rank (i-1)) = rest x.reverse (t.left i) (t.right i) := by
        simp [at_,rest,Node.left,nz,back]
      have val : i.toUInt64 - 1 = (i-1).toUInt64 := (congrArg (fun k : Nat => k.toUInt64 - 1) (show i = i-1+1 by omega)).trans (dec _)
      refine At.compute (w.body.site 27) 17 val rfl ?_
      refine push w (a:=a) (w.body.site 28) (i-1) room pos.ready.fits rfl rfl ?_
      exact At.rebase (down _ bound match_ _ ⟨here ▸ ok,fun _ => space⟩) rfl

include cut end_ in
theorem equal (lt : i < t.count) (tie : v.Tied x.needle (t.rank i)) (u : Bank) :
    PC p pol q 17 m (midway x t i s u) P := by
  have where_ := cut.tie (t.points lt).rank tie
  refine At.zero (w.body.site 17) x.exclusive rfl ?_ ?_
  · intro inclusive
    obtain ⟨ok,_,room⟩ := addFrame x links pos lt
    have here : at_ x.reverse (t.rank i) = k := by
      rw [where_]
      by_cases fwd : x.reverse=0 <;> simp [at_,Query.equalLeft,inclusive,fwd]
    refine At.clear (w.body.site 49) 7 rfl (At.jump (w.body.site 50) ?_)
    refine push w (a:=a) (w.body.site 18) i room pos.ready.fits rfl rfl (At.jump (w.body.site 19) ?_)
    exact At.rebase (end_ _ (here ▸ ok)) rfl
  · intro strict
    refine At.zero (w.body.site 20) x.reverse rfl ?_ ?_
    · intro forward
      have k_ : k = t.rank i+1 := by simpa [Query.equalLeft,strict,forward] using where_
      refine At.compute (w.body.site 21) 15 (inc i) rfl ?_
      exact At.rebase (choose w x links pos down lt (k_ ▸ t.equalNext lt)) rfl
    · intro reverse_
      have k_ : k = t.rank i := by simpa [Query.equalLeft,strict,reverse_] using where_
      exact choose w x links pos down (Nat.le_of_lt lt) (k_ ▸ t.equalHere lt) u

end Seek

end Traversal

end ViveProofs.Libraries.BTree
