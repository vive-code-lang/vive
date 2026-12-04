-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Install

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)
variable (enough : Enough w pol m) {a b : Indices} (pair : Pairing w m a b)

include g valid cmp enough pair

private theorem compute (s : Bank) : PC p pol q 21 (allocated w m) (buffers w r a b s) (result w pol m) := by
  let setup : IndexPlan.Setup p g.plan.proc w a b := ⟨g.planner,valid,cmp.planner,(size pair).1,(size pair).2⟩
  obtain ⟨_,ok,x,y,ran,post⟩ := IndexPlan.worker (pol := pol) (m := allocated w m) setup r.nonempty
  have ends : Pairing w m x y := by
    rcases post.buffers with ⟨one,two⟩ | ⟨one,two⟩
    · exact pair.change one two
    · exact (pair.change one two).flip
  refine At.call g.plan (g.body.site 21) (fun s => (s.set 9 x.slot).set 10 y.slot) ran rfl (by exact Nat.le_refl 5)
    (restore_pair (by simp) (by simp) rfl) ?_
  cases ok with
  | true => exact At.rebase (install g valid r enough ends (post.sorted rfl)) rfl
  | false => exact At.rebase (aborted g valid r enough ends (post.refused rfl)) rfl

private theorem merge (runs : Pair (Merge.ordering w) a.map 0 r.cut w.n) (s : Bank) :
    PC p pol q 16 (allocated w m) (buffers w r a b s) (result w pol m) := by
  have h := size pair
  obtain ⟨_,ok,z,ran,post⟩ := Merge.worker (pol := pol) (m := allocated w m) g.combine
    ⟨valid,Nat.le_refl _,h.1,runs⟩ h.2 cmp.combine
  have updated := pair.change (.refl a) post.changed.toSame
  refine At.call g.merge (g.body.site 16) (·.set 10 z.slot) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false => exact At.rebase (aborted g valid r enough updated (post.refused rfl)) rfl
  | true =>
    refine move (g.body.site 17) (val := .owner a.id_ a.table) rfl ?_
    refine move (g.body.site 18) (val := .owner z.id_ z.table) rfl ?_
    refine move (g.body.site 19) (val := .owner a.id_ a.table) rfl (At.jump (g.body.site 20) ?_)
    exact At.rebase (install g valid r enough updated.flip (post.run_ rfl)) rfl

private theorem two (last : r.end_ = w.n) (s : Bank) :
    PC p pol q 14 (allocated w m) (buffers w r a b s) (result w pol m) := by
  have active := Nat.le_of_lt r.active
  have enough_ := (size pair).1
  obtain ⟨_,ys,first,one⟩ := RunIndices.worker (m := allocated w m) (pol := pol) (p := p) (back := r.left)
    g.populate (Nat.le_trans active enough_) (Nat.lt_of_le_of_lt active w.sized) (Nat.zero_le _)
  have length_ : w.n ≤ ys.size := by rw [one.changed.size]; exact enough_
  obtain ⟨_,zs,second,last_⟩ := RunIndices.worker (m := allocated w m) (pol := pol) (p := p) (back := r.right)
    g.populate length_ w.sized active
  have pair_ := pair.change (one.changed.toSame.trans last_.changed.toSame) (.refl b)
  have runs : Pair (Merge.ordering w) zs.map 0 r.cut w.n :=
    ⟨Nat.zero_le _,active,last_.changed.before (one.full r.first.chain),last_.full (r.full last)⟩
  refine At.call g.indices (g.body.site 14) (·.set 9 ys.slot) first rfl (by exact Nat.le_refl 4)
    (restore_set (by simp) rfl) ?_
  refine At.call g.indices (g.body.site 15) (·.set 9 zs.slot) second rfl (by exact Nat.le_refl 4)
    (restore_set (by simp) rfl) ?_
  exact At.rebase (merge g valid cmp r enough pair_ runs) rfl

theorem planning (s : Bank) : PC p pol q 13 (allocated w m) (buffers w r a b s) (result w pol m) := by
  have bound := Nat.lt_of_le_of_lt r.next.limit w.sized
  refine testEq (g.body.site 13) rfl rfl bound w.sized ?_ ?_
  · intro e; exact two g valid cmp r enough pair e s
  · intro _; exact compute g valid cmp r enough pair s

end Sorting

end ViveProofs.Libraries.Resident.Stable
