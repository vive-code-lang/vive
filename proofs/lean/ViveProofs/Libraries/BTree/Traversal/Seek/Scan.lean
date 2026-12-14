-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Choice
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Seek

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {v : Arena} {orig : Indices} {k a l h z i : Nat} (w : Walk p q v.projection) (x : Query v)
  (cut : x.Cut k) {t : Node v a l h} {s : Tape}
variable (links : Links t z)
  (end_ : End p pol q m x orig k P) (down : Descend p pol q m x orig k t z P)

include w cut links end_ down

private theorem node : Route p pol q m x orig k a l h z P := by
  intro lo hi s pos u
  obtain ⟨_,i,next,ran,decision⟩ := Bound.Closest.worker (m:=m) (pol:=pol) (t:=t) w.read cut lo hi
  refine testZero (w.body.site 3) (Nat.lt_trans t.base v.words) rfl
    (fun bad => (Nat.ne_of_gt t.addr_ bad).elim) (fun _ => ?_)
  refine At.clear (w.body.site 4) 10 rfl ?_
  refine At.clear (w.body.site 5) 11 rfl ?_
  refine At.clear (w.body.site 6) 12 rfl ?_
  refine At.clear (w.body.site 7) 13 rfl ?_
  refine At.call w.closest (w.body.site 8)
    (fun b => (((b.set 10 (reg t.count)).set 11 (reg (t.child 0))).set 12 (reg i)).set 13 (reg next))
    ran rfl (restore_four rfl) ?_
  have more := choose w x links pos end_ down decision
  refine At.zero (w.body.site 9) x.reverse rfl ?_ ?_
  · intro fwd
    have eq : Locate.candidate x.reverse i = i := by simp [Locate.candidate,fwd]
    refine At.set (w.body.site 10) i.toUInt64 rfl (At.jump (w.body.site 11) ?_)
    unfold midway at more
    rw [eq] at more
    exact At.rebase more rfl
  · intro back
    have sub := Locate.edge x.reverse i
    rw [if_neg back] at sub
    refine At.bin (w.body.site 12) sub rfl ?_
    exact At.rebase more rfl

omit links down in
theorem walk (tree : Tree v a l h z) : Route p pol q m x orig k a l h z P := by
  induction tree with
  | leaf t marker stop =>
    exact node w x cut (.leaf marker stop) end_ (leaf w x end_ marker stop)
  | branch t ok full kids ih =>
    exact node w x cut (.branch ok full kids) end_ (follow x (fun i lt => (kids i lt).nonzero) ih)

end Seek

end Traversal

end ViveProofs.Libraries.BTree
