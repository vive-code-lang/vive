-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Seek.Choice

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
  intro lo hi s pos old prev u
  obtain ⟨_,b,i,slot,ran,trace⟩ := Locate.worker (m:=m) (pol:=pol) (t:=t) w.read x.valid (Nat.le_refl _) old prev
  refine testZero (w.body.site 5) (Nat.lt_trans t.base v.words) rfl
    (fun bad => (Nat.ne_of_gt t.addr_ bad).elim) (fun _ => ?_)
  refine v.load (w.body.site 6) t.base t.header rfl rfl ?_
  refine At.bin (w.body.site 7) (add a 10) rfl ?_
  refine v.load (w.body.site 8) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
  refine At.clear (w.body.site 9) 15 rfl ?_
  refine At.call w.locate (w.body.site 10) (fun a => ((a.set 10 (reg i)).put 11 slot).put 15 (Locate.bit b))
    ran rfl (restore_three rfl) ?_
  refine At.write (w.body.site 11) 16 (Locate.bit b) rfl ?_
  cases Locate.match_ cut trace lo hi with
  | gap edge inside =>
    refine At.test (w.body.site 12) false rfl ?_
    exact At.rebase (choose w x links pos down edge inside slot) rfl
  | equal live tie =>
    refine At.test (w.body.site 12) true rfl ?_
    exact At.rebase (equal w x cut links pos end_ down live tie slot) rfl

omit links down in
theorem walk (tree : Tree v a l h z) : Route p pol q m x orig k a l h z P := by
  induction tree with
  | leaf t marker stop =>
    exact node w x cut (.leaf marker stop) end_ (leaf w x end_ marker stop)
  | branch t ok full kids ih =>
    exact node w x cut (.branch ok full kids) end_ (follow w x (fun i lt => (kids i lt).nonzero) ih)

end Seek

end Traversal

end ViveProofs.Libraries.BTree
