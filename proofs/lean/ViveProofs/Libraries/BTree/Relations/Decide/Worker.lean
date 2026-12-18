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
  have yes (plan : Plan t w []) (holds : t.holds w 0 0) : PC p pol q t w m 10 (clear (bank t w s)) := by
    refine At.write (g.body.site 10) 3 1 rfl ?_
    exact At.finish (g.body.site 11) (args t w (some true)) rfl
      ⟨_,rfl,rfl,picked ⟨fun _ => holds,fun _ => rfl⟩ plan⟩
  have check_ (size : t.b.n < t.a.n → w = false) : PC p pol q t w m 8 (bank t w s) := by
    refine testZero (g.body.site 8) t.a.fit rfl ?_ ?_
    · intro empty_
      exact erase (g.body.site 32) rfl (yes (.emptyL empty_) (Trees.empty (by omega)))
    intro nonzero
    have lo : 0 < t.a.n := by omega
    refine testZero (g.body.site 9) t.b.fit rfl ?_ ?_
    · intro empty_
      have holds := (Trees.noRight lo (by omega : t.b.n ≤ 0)).mpr (size (by omega))
      exact erase (g.body.site 33) rfl (yes (.emptyR empty_) holds)
    intro rn
    exact select t w g ⟨lo,by omega,size⟩ s
  refine At.lt (g.body.site 4) t.b.fit t.a.fit rfl rfl ?_ ?_
  · intro lt
    refine Merge.wanted (g.body.site 5) w rfl ?_ ?_
    · intro sub_
      have false_ : ¬ t.holds w 0 0 := by
        intro h
        rw [sub_] at h
        have bound := Trees.cardinality t 0 0 h
        omega
      refine erase (g.body.site 31) rfl ?_
      refine At.write (g.body.site 6) 3 0 rfl ?_
      exact At.finish (g.body.site 7) (args t w (some false)) rfl
        ⟨_,rfl,rfl,picked (by simp [answer,false_]) (.cardinality lt sub_)⟩
    · intro apart
      exact check_ fun _ => apart
  · intro ge
    exact check_ fun lt => (ge lt).elim

theorem worker :
    ∃ n ans mem, Returns p pol n (Machine.frame q (args t w none)) m ans.isSome (args t w ans) mem ∧ valid t w pol m ans mem := by
  obtain ⟨_,sizeA⟩ := Length.count (p:=p) (pol:=pol) (m:=m) g.countJob t.a
  obtain ⟨_,sizeB⟩ := Length.count (p:=p) (pol:=pol) (m:=m) g.countJob t.b
  have proof : Produces p pol (Machine.frame q (args t w none)) m (post t w pol m) := by
    refine Produces.start g.body (n:=13) (s:=base t w Bank.empty) ?_ rfl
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
