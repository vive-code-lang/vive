-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Merge.Compare

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal Scan

namespace Merge

open Resident.Stable.Scratch (retire)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (t : Trees) (w : Bool) (g : Layout p q t.a.projection)
include g

/-- At most a.n+b.n heads can be read. The comparison state
    advances the left side, the right side, or both. -/
theorem drive (i j : Nat) : Compare p q pol m t w i j ∧ Need p q pol m t w i j := by
  have follow : Follow p q pol m t w i j := by
    intro l r
    exact ⟨(drive (i+1) j).1,(drive i (j+1)).2,(drive (i+1) (j+1)).2⟩
  have both := pairStep g follow
  exact ⟨both,right g both⟩
termination_by (t.a.n-i) + (t.b.n-j)
decreasing_by all_goals omega

theorem worker : Scan.Result p pol q m t w [firstWidth t,secondWidth t] := by
  let a := t.a
  let b := t.b
  obtain ⟨_,l,mid,first_,claim⟩ := Cursor.Open.start (pol:=pol) (m:=m) g.start_Job a 0 t.left
  apply Scan.result
  refine Produces.start g.body (n:=10) (s:=base t w Bank.empty) ?_ rfl
  refine At.set (g.body.site 0) 0 rfl ?_
  refine At.call g.start_ (g.body.site 1) (·.set 4 (l.map (path a 0))) first_ rfl (restore_set rfl) ?_
  cases l with
  | none =>
    exact At.finish (g.body.site 32) (args t w none) rfl ⟨none,rfl,rfl,decided_none,.denied (Range.rejected claim)⟩
  | some u =>
    obtain ⟨_,r,last,second,added⟩ := Cursor.Open.start (pol:=pol) (m:=mid) g.start_Job b 0 t.right
    refine At.call g.start_ (g.body.site 2) (·.set 5 (r.map (path b 0))) second rfl (restore_set rfl) ?_
    cases r with
    | none =>
      refine dropPath (g.body.site 31) a 0 u rfl ?_
      exact At.finish (g.body.site 32) (args t w none) rfl
        ⟨none,rfl,rfl,decided_none,Bill.take claim (.denied (Range.rejected added))⟩
    | some v =>
      have route (bank : Bank) : At p pol q 10 3 last (fresh t w 0 0 u v bank)
          (spec t pol w m [firstWidth t,secondWidth t]) :=
        (left g (drive t w g 0 0).2 u v claim.next added.next bank).weaken fun _ _ _ ⟨ans,ok,vals,done_,res⟩ =>
          ⟨some ans,ok,vals,decided_some res,by rw [done_,ok];exact Bill.take claim (Bill.take added .done)⟩
      exact At.rebase route rfl

end Merge

end Relations

end ViveProofs.Libraries.BTree
