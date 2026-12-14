-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Direction.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Direction

open Stable.RunEnd (follows match_iff)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m : Memory} (g : Layout p q v.plan)

include g

private theorem scan (b : Bool) (k : Nat) (pos : 0 < k) (top : k < v.n)
    (run_ : Run v b (k+1)) (s : Bank) : At p pol q 10 10 m (state v b k s) (result v m) := by
  refine At.bin (g.body.site 10) (inc k) rfl ?_
  refine At.lt (g.body.site 11) (Nat.lt_of_le_of_lt top v.limit) v.limit rfl rfl ?_ ?_
  · intro inside
    obtain ⟨_,r,ran,rank⟩ := Compare.worker (pol:=pol) (m:=m) (v:=v) g.work top inside (s 3)
    refine At.bin (g.body.site 12) (inc k) rfl ?_
    refine At.call g.cmp (g.body.site 13) (·.put 3 r) ran rfl (restore_set rfl) ?_
    have more (yes : follows b r) (t : Bank) : At p pol q 10 22 m (state v b k t) (result v m) := by
      refine At.bin (g.body.site 22) (inc k) rfl (At.jump (g.body.site 23) ?_)
      exact At.rebase (scan b (k+1) (by omega) inside (run_.next ((match_iff rank).mp yes))) rfl
    have stop (no : ¬follows b r) : Matches v .mixed :=
      mixed (by omega) inside run_ fun hit => no ((match_iff rank).mpr hit)
    cases b
    case false =>
      refine At.advance (g.body.site 14) (ok:=true) rfl (At.eq (g.body.site 19) r rfl ?_ ?_)
      · intro down
        refine At.set (g.body.site 20) 2 rfl ?_
        exact At.finish (g.body.site 21) (args v (some .mixed)) rfl ⟨.mixed,rfl,rfl,rfl,stop (fun no => no down)⟩
      · intro up; exact At.rebase (more up) rfl
    case true =>
      refine At.advance (g.body.site 14) (ok:=false) rfl (At.eq (g.body.site 15) r rfl ?_ ?_)
      · intro down; exact At.jump (g.body.site 18) (At.rebase (more down) rfl)
      · intro up
        refine At.set (g.body.site 16) 2 rfl ?_
        exact At.finish (g.body.site 17) (args v (some .mixed)) rfl ⟨.mixed,rfl,rfl,rfl,stop up⟩
  · intro done
    have eq : k+1 = v.n := by omega
    refine At.set (g.body.site 24) (orient b).word rfl ?_
    exact At.finish (g.body.site 25) (args v (some (orient b))) rfl
      ⟨orient b,rfl,rfl,rfl,oriented (by omega) (eq ▸ run_)⟩
termination_by v.n-k
decreasing_by omega

theorem worker : ∃ cost tag, Returns p pol cost (Machine.frame q (args v none)) m true (args v (some tag)) m ∧
    Matches v tag := by
  have out : Produces p pol (Machine.frame q (args v none)) m (result v m) := by
    refine Produces.start g.body (n := 10) (s := Bank.empty.set 0 v.slot) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 1 rfl ?_
    refine At.write (g.body.site 2) 2 v.n.toUInt64 rfl ?_
    refine At.lt (g.body.site 3) v.limit (show 2 < UInt64.size by decide) rfl rfl ?_ ?_
    · intro small
      refine At.set (g.body.site 4) 0 rfl ?_
      exact At.finish (g.body.site 5) (args v (some .forward)) rfl
        ⟨.forward,rfl,rfl,rfl,Stable.NaturalRun.Chain.short (by omega)⟩
    · intro pair_
      obtain ⟨_,r,ran,rank⟩ := Compare.worker (pol:=pol) (m:=m) (v:=v) g.work (show 0 < v.n by omega) (show 1 < v.n by omega) (word 1)
      have initial (b : Bool) (yes : follows b r) :=
        scan (pol:=pol) (m:=m) g b 1 (by decide) (by omega)
          ((show Run v b 1 from .short (Nat.le_refl _)).next ((match_iff rank).mp yes))
      refine At.set (g.body.site 6) 1 rfl ?_
      refine At.call g.cmp (g.body.site 7) (·.put 3 r) ran rfl (restore_set rfl) ?_
      refine At.selectEq (g.body.site 8) r 1 0 rfl rfl rfl ?_ ?_
      · intro yes; exact At.set (g.body.site 9) 1 rfl (At.rebase (initial true yes) rfl)
      · intro no; exact At.set (g.body.site 9) 1 rfl (At.rebase (initial false no) rfl)
  obtain ⟨fuel,_,_,_,ran,v_,rfl,rfl,rfl,answer⟩ := out
  exact ⟨fuel,v_,ran,answer⟩

end Direction

end ViveProofs.Libraries.Resident.KeySort
