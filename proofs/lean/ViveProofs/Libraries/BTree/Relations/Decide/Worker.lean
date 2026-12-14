-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Decide.Select

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Decide

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (w : Bool) (g : Layout p q t.a.projection)
include g

private theorem sizes (s : Bank) : PC p pol q t w m 4 (bank t w s) := by
  refine testZero (g.body.site 4) t.a.fit rfl ?_ ?_
  · intro empty_
    refine erase (g.body.site 25) rfl ?_
    have ok : t.holds w 0 0 := Trees.empty (by omega)
    refine At.set (g.body.site 5) 1 rfl ?_
    exact At.finish (g.body.site 6) (args t w (some true)) rfl
      ⟨_,rfl,rfl,picked ⟨fun _ => ok,fun _ => rfl⟩ (.emptyL empty_)⟩
  intro nonzero
  have lo : 0 < t.a.n := by omega
  refine testZero (g.body.site 7) t.b.fit rfl ?_ ?_
  · intro empty_
    have eq : t.holds w 0 0 ↔ w = false := Trees.noRight lo (by omega)
    refine erase (g.body.site 26) rfl ?_
    refine At.write (g.body.site 8) 8 (number (!w)) (by cases w <;> rfl) ?_
    refine At.set (g.body.site 9) (number (!w)) rfl ?_
    exact At.finish (g.body.site 10) (args t w (some (!w))) rfl
      ⟨_,rfl,rfl,picked (by simp [answer,eq]) (.emptyR empty_)⟩
  intro rn
  have hi : 0 < t.b.n := by omega
  refine At.lt (g.body.site 11) t.b.fit t.a.fit rfl rfl ?_ ?_
  · intro lt
    refine Merge.wanted (g.body.site 12) w rfl ?_ ?_
    · intro sub_
      have false_ : ¬ t.holds w 0 0 := by
        intro h
        rw [sub_] at h
        have bound := Trees.cardinality t 0 0 h
        omega
      refine erase (g.body.site 27) rfl ?_
      refine At.set (g.body.site 13) 0 rfl ?_
      exact At.finish (g.body.site 14) (args t w (some false)) rfl
        ⟨_,rfl,rfl,picked (by simp [answer,false_]) (.cardinality lt sub_)⟩
    · intro apart
      exact select t w g ⟨lo,hi,fun _ => apart⟩ s
  intro ge
  exact select t w g ⟨lo,hi,fun lt => (ge lt).elim⟩ s

theorem worker :
    ∃ n ans mem, Returns p pol n (Machine.frame q (args t w none)) m ans.isSome (args t w ans) mem ∧ valid t w pol m ans mem := by
  obtain ⟨_,sizeA⟩ := Length.count (p:=p) (pol:=pol) (m:=m) g.countJob t.a
  obtain ⟨_,sizeB⟩ := Length.count (p:=p) (pol:=pol) (m:=m) g.countJob t.b
  have proof : Produces p pol (Machine.frame q (args t w none)) m (post t w pol m) := by
    refine Produces.start g.body (n:=10) (s:=base t w Bank.empty) ?_ rfl
    refine At.borrow (g.body.site 0) t.a.object rfl ?_
    refine At.borrow (g.body.site 1) t.b.object rfl ?_
    refine At.call g.count (g.body.site 2) (·.set 6 (reg t.a.n)) sizeA rfl (restore_set rfl) ?_
    refine At.call g.count (g.body.site 3) (·.set 7 (reg t.b.n)) sizeB rfl (restore_set rfl) ?_
    exact At.rebase (sizes t w g) rfl
  obtain ⟨n,_,_,mem,ran,b,rfl,rfl,h⟩ := proof
  exact ⟨n,b,mem,ran,h⟩

end Decide

end Relations

end ViveProofs.Libraries.BTree
