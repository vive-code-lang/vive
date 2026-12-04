-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Advance.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Advance

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  (w : Layout p q) {g : Region} {s : Tape} (x : Top g s)

include w

private theorem forward (zero : g.r = 0) (u : Bank) : PC p pol q x m 9 (state x u) := by
  have size : x.node.count < UInt64.size := Nat.lt_of_le_of_lt x.node.width (by decide)
  have after := Nat.lt_of_le_of_lt (show x.pos+1 ≤ x.node.count from x.live) size
  have goal : x.cont ↔ x.pos+1 < x.node.count := by simp [Top.cont,remains,zero]
  have pos : x.following = x.pos+1 := by simp [Top.following,next,zero]
  have ptr : x.child = x.pos+1 := by simp [Top.child,child,zero]
  refine At.compute (w.body.site 9) 7 (inc x.pos) rfl ?_
  refine At.write (w.body.site 10) 8 (x.pos+1).toUInt64 rfl ?_
  refine g.v.load (w.body.site 11) x.node.base x.node.header rfl rfl ?_
  refine At.lt (w.body.site 12) after size rfl rfl ?_ ?_
  · intro active
    refine At.rebase (push w x (goal.mpr active)) ?_
    simp only [pending,going,pos,ptr]
    rfl
  · intro end_
    refine At.rebase (descend w x s.pop (x.pop fun y => end_ (goal.mp y))) ?_
    simp only [going,ptr]
    rfl

private theorem reverse_ (more : g.r ≠ 0) (u : Bank) : PC p pol q x m 13 (state x u) := by
  have size : x.pos < UInt64.size := Nat.lt_trans x.live (Nat.lt_of_le_of_lt x.node.width (by decide))
  have goal : x.cont ↔ x.pos ≠ 0 := by simp [Top.cont,remains,more]
  have pos : x.following = x.pos-1 := by simp [Top.following,next,more]
  have ptr : x.child = x.pos := by simp [Top.child,child,more]
  refine At.write (w.body.site 13) 8 x.pos.toUInt64 rfl ?_
  refine testZero (w.body.site 14) size rfl ?_ ?_
  · intro end_
    refine At.rebase (descend w x s.pop (x.pop fun y => goal.mp y end_)) ?_
    simp only [going,ptr]
    rfl
  · intro active
    have sub_ : x.pos.toUInt64 - 1 = (x.pos-1).toUInt64 :=
      (congrArg (fun n : Nat => n.toUInt64 - 1) (show x.pos = x.pos-1+1 by omega)).trans (dec _)
    refine At.compute (w.body.site 15) 7 sub_ rfl ?_
    refine At.rebase (push w x (goal.mpr active)) ?_
    simp only [pending,going,pos,ptr]
    rfl

theorem choose (u : Bank) : PC p pol q x m 8 (state x u) :=
  At.zero (w.body.site 8) g.r rfl (fun yes => forward w x yes u) (fun no => reverse_ w x no u)

end Advance

end Traversal

end ViveProofs.Libraries.BTree
