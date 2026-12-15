-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Code

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {x : Entry.Needle v}

theorem result (g : Layout p q v.projection)
    (yes : Vacancy.Allocation.Receipt pol m (capacity x) true mem) (parts : Partition x m a b) :
    Runs p pol q mem (post false x pol m) 19 (carry x a b) := by
  have h := Outcome.granted yes parts
  intro s
  have fit : (high x).toNat<UInt64.size := by cases high x <;> decide
  refine Resident.testEq (g.body.site 19) (j:=0) rfl rfl fit (by decide) ?_ ?_
  · intro same
    have down : high x=false := by cases t : high x <;> simp [t] at same ⊢
    rw [down] at h
    refine Resident.Stable.move (val:=b.object) (g.body.site 20) rfl ?_
    refine Resident.Stable.move (val:=a.object) (g.body.site 21) rfl ?_
    refine Resident.Stable.move (val:=b.object) (g.body.site 22) rfl ?_
    refine Resident.Stable.move (val:=a.object) (g.body.site 23) rfl ?_
    exact At.finish (g.body.site 24) (args false x b (some a)) rfl ⟨b,some a,rfl,h⟩
  intro off
  have up : high x=true := by cases t : high x <;> simp [t] at off ⊢
  rw [up] at h
  exact At.finish (g.body.site 24) (args false x a (some b)) rfl ⟨a,some b,rfl,h⟩

theorem empty (g : Layout p q v.projection) (zero : (moving x).n=0) :
    Runs p pol q m (post false x pol m) 4 (counted x) := by
  have cap : capacity x=0 := if_pos zero
  obtain ⟨_,ok,after,ran,receipt⟩ := Vacancy.Allocation.worker (m:=m) (pol:=pol) (n:=0) g.empty (by decide)
  have yes := receipt.zero.1
  subst ok
  obtain ⟨dst,image,order,len,_,ready⟩ := Insert.initial receipt (by decide) v.projection
  have next := result g (cap.symm ▸ receipt) (.empty zero image order len ready)
  change Returns _ _ _ _ _ true (Vacancy.Allocation.args 0 (some (Vacancy.Allocation.image m 0))) _ at ran
  rw [←image] at ran
  intro s
  refine At.call g.alloc (g.body.site 4) (·.set 6 (some dst.object)) ran rfl (restore_set rfl) ?_
  refine Resident.Stable.move (val:=dst.object) (g.body.site 5) rfl (At.jump (g.body.site 6) ?_)
  exact At.rebase next rfl

end ViveProofs.Libraries.BTree.Divide
