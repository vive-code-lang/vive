-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {v : Arena} {orig : Indices} {k a l h z i next : Nat} (w : Walk p q v.projection) (x : Query v)
  {t : Node v a l h} {s : Tape}
variable (links : Links t z) (pos : Position x orig s l h z)
  (end_ : End p pol q m x orig k P) (down : Descend p pol q m x orig k t z P)

include w in
private theorem keep (go : ∀ u, PC p pol q 3 m (state x next s u) P) (u : Bank) :
    PC p pol q 15 m ((stash x s u).set 13 (reg next)) P := by
  refine At.set (w.body.site 15) next.toUInt64 rfl ?_
  exact At.jump (w.body.site 16) (At.rebase go rfl)

private theorem atHit (hit : x.answer k = some j) : at_ x.reverse j = k := by
  unfold Query.answer Query.neighbor at hit
  unfold at_
  split at hit <;> split at hit <;> simp_all <;> omega

include w links pos end_ down in
theorem choose (decision : Bound.Closest.Decision x t k i next) (u : Bank) :
    PC p pol q 13 m (midway x t i next s u) P := by
  have cap : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  let j := Locate.candidate x.reverse i
  refine At.lt (w.body.site 13) decision.fits cap rfl rfl ?_ ?_
  · intro live
    obtain ⟨ok,space,room⟩ := addFrame x links pos live
    refine push w x (t:=t) j live room pos.ready.fits rfl rfl ?_
    cases decision with
    | done _ hit =>
      exact At.rebase (keep w x (finish w x end_ (atHit x hit ▸ ok))) rfl
    | follow bound inside =>
      have here : at_ x.reverse (t.rank j) = rest x.reverse (t.left i) (t.right i) := by
        rcases Locate.present live with ⟨fwd,eq⟩ | ⟨back,eq⟩
        · have active := eq ▸ live
          unfold j; rw [eq]
          simp [at_,rest,Node.right,active,fwd]
        · have active : i ≠ 0 := by omega
          have pred_ : j = i-1 := by unfold j;omega
          simp [at_,rest,Node.left,active,pred_,back]
      exact At.rebase (keep w x (down _ bound inside _ ⟨here ▸ ok,fun _ => space⟩)) rfl
  · intro no
    cases decision with
    | done live _ => exact (no live).elim
    | follow bound inside =>
      have here : rest x.reverse l h = rest x.reverse (t.left i) (t.right i) := by
        rcases Locate.missing bound no with ⟨fwd,past⟩ | ⟨back,eq⟩
        · simp [rest,Node.right,past,fwd]
        · simp [rest,Node.left,eq,back]
      exact At.rebase (keep w x (down _ bound inside _ (unchanged x pos bound here))) rfl

end Seek

end Traversal

end ViveProofs.Libraries.BTree
