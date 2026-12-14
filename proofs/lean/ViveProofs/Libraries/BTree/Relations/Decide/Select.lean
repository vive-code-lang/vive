-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Decide.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Decide

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (w : Bool) (g : Layout p q t.a.projection)
include g

private theorem search (active : Active t w) (unsettled : Boundary.cut t w none) (s : Bank) :
    PC p pol q t w m 19 ((bank t w s).put 9 2) := by
  refine At.lt (g.body.site 19) t.b.fit t.a.fit rfl rfl ?_ ?_
  · intro flip
    have l : Scan.Layout p g.choose.proc t.b.projection := t.order ▸ g.chooseJob
    obtain ⟨_,i,j,ans,mem,ran,claim,cost⟩ := Scan.worker (pol:=pol) (m:=m) t.flip w l
    have plan : Plan t w (Scan.widths t.flip) := by simpa [smaller,flip] using Plan.search active unsettled
    have proved : decided (t.holds w 0 0) ans := by
      intro y h
      have eq := claim y h
      rw [active.size flip] at eq ⊢
      exact eq.trans Trees.disjoint.symm
    have result : post t w pol m ans.isSome (args t w ans) mem := ⟨ans,rfl,rfl,proved,_,plan,cost⟩
    refine At.call g.choose (g.body.site 20) (fun u => ((u.set 7 (reg (count_ t.b i))).set 6 (reg (count_ t.a j))).set 3 (wordOf ans)) ran rfl
      (Resident.restore_three rfl) ?_
    cases ans
    · refine erase (g.body.site 31) rfl ?_
      exact At.finish (g.body.site 24) _ (by rfl) result
    · refine erase (g.body.site 30) rfl (At.jump (g.body.site 21) ?_)
      exact At.finish (g.body.site 23) _ (by rfl) result
  · intro flip
    obtain ⟨_,i,j,ans,mem,ran,claim,cost⟩ := Scan.worker (pol:=pol) (m:=m) t w g.chooseJob
    have plan : Plan t w (Scan.widths t) := by simpa [smaller,flip] using Plan.search active unsettled
    have result : post t w pol m ans.isSome (args t w ans) mem := ⟨ans,rfl,rfl,claim,_,plan,cost⟩
    refine At.call g.choose (g.body.site 22) (fun u => ((u.set 6 (reg (count_ t.a i))).set 7 (reg (count_ t.b j))).set 3 (wordOf ans)) ran rfl
      (Resident.restore_three rfl) ?_
    cases ans
    · refine erase (g.body.site 33) rfl ?_
      exact At.finish (g.body.site 24) _ (by rfl) result
    · refine erase (g.body.site 32) rfl ?_
      exact At.finish (g.body.site 23) _ (by rfl) result

theorem select (active : Active t w) (s : Bank) : PC p pol q t w m 15 (bank t w s) := by
  obtain ⟨_,res,ran,cut⟩ := Boundary.worker (m:=m) (pol:=pol) t g.boundsJob active.l active.r w
  refine At.call g.bounds (g.body.site 15) (·.put 9 (Boundary.encode res)) ran rfl
    (restore_set rfl) ?_
  cases res with
  | none =>
    refine Merge.test (g.body.site 16) true rfl ?_
    exact search t w g active cut s
  | some b =>
    refine Merge.test (g.body.site 16) false (by cases b <;> rfl) ?_
    refine erase (g.body.site 29) rfl ?_
    refine At.set (g.body.site 17) (number b) rfl ?_
    exact At.finish (g.body.site 18) (args t w (some b)) rfl
      ⟨_,rfl,rfl,Boundary.pick cut active.l active.r,[],.edge active cut,.done⟩

end Decide

end Relations

end ViveProofs.Libraries.BTree
