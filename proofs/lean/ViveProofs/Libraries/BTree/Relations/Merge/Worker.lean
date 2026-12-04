-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Merge.Compare

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Merge

open Resident.Stable.Scratch (retire)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (w : Bool) (g : Layout p q t.a.projection)
include g

/-- At most a.n+b.n heads can be read. The comparison state
    advances the left side, the right side, or both. -/
theorem drive (i j : Nat) : Compare p q pol m t w i j ∧ Need p q pol m t w i j ∧ Entry p q pol m t w i j := by
  have follow : Follow p q pol m t w i j := by
    intro l r
    exact ⟨(drive (i+1) j).1,(drive i (j+1)).2.1,(drive (i+1) (j+1)).2.2⟩
  have both := pairStep g follow
  have second := right g both
  exact ⟨both,second,left g second⟩
termination_by (t.a.n-i) + (t.b.n-j)
decreasing_by all_goals omega

abbrev costs (t : Trees) := [firstWidth t,secondWidth t]

def spec (t : Trees) (w : Bool) (m : Memory) (pol : RunPolicy) : Post := fun ok vals mem =>
  ∃ i j ans, ok = ans.isSome ∧ vals = args t w i j ans ∧ decided (t.holds w 0 0) ans ∧ Bill pol m (costs t) ok mem

theorem worker :
    ∃ n i j ans mem, Returns p pol n (Machine.frame q (args t w 0 0 none)) m ans.isSome (args t w i j ans) mem ∧
      decided (t.holds w 0 0) ans ∧ Bill pol m (costs t) ans.isSome mem := by
  let a := t.a
  let b := t.b
  obtain ⟨_,l,mid,first_,claim⟩ := Cursor.Open.start (pol:=pol) (m:=m) g.start_Job a 0 t.left
  have proof : Produces p pol (Machine.frame q (args t w 0 0 none)) m (spec t w m pol) := by
    refine Produces.start g.body (n:=12) (s:=base t w 0 0 Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 11 0 rfl ?_
    refine At.call g.start_ (g.body.site 1) (·.set 6 (l.map (path a 0))) first_ rfl
      (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    cases l with
    | none =>
      exact At.finish (g.body.site 32) (args t w 0 0 none) rfl ⟨0,0,none,rfl,rfl,decided_none,.denied (Range.rejected claim)⟩
    | some u =>
      obtain ⟨_,r,last,second,added⟩ := Cursor.Open.start (pol:=pol) (m:=mid) g.start_Job b 0 t.right
      refine At.call g.start_ (g.body.site 2) (·.set 7 (r.map (path b 0))) second rfl
        (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
      cases r with
      | none =>
        refine dropPath (g.body.site 31) a 0 u rfl ?_
        exact At.finish (g.body.site 32) (args t w 0 0 none) rfl
          ⟨0,0,none,rfl,rfl,decided_none,Bill.take claim (.denied (Range.rejected added))⟩
      | some v =>
        have route (bank : Bank) : At p pol q 12 3 last (fresh t w 0 0 u v bank) (spec t w m pol) :=
          ((drive t w g 0 0).2.2 u v claim.next added.next bank).weaken fun _ _ _ ⟨i,j,ans,ok,vals,done_,res⟩ =>
            ⟨i,j,some ans,ok,vals,decided_some res,by rw [done_,ok];exact Bill.take claim (Bill.take added .done)⟩
        exact At.rebase route rfl
  obtain ⟨n,_,_,mem,ran,i,j,ans,rfl,rfl,res⟩ := proof
  exact ⟨n,i,j,ans,mem,ran,res⟩

end Merge

end Relations

end ViveProofs.Libraries.BTree
