-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Direction.Sites

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Direction

open Stable.RunEnd (follows match_iff)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m : Memory} (g : Layout p q v.plan)

include g

private theorem scan (b : Bool) (k : Nat) (pos : 1 < k) (top : k ≤ v.n) : Goes p pol q v m b k := by
  intro run_ s
  let sites := g.sites b
  refine At.lt sites.test (Nat.lt_of_le_of_lt top v.limit) v.limit rfl rfl ?_ ?_
  · intro inside
    obtain ⟨_,r,ran,rank⟩ := Compare.worker (pol := pol) (m := m) (v := v) g.work (show k-1 < v.n by omega) inside (s 3)
    refine At.compute sites.prior 5 (word_sub (show 1 ≤ k by omega)) rfl ?_
    refine At.call g.cmp sites.call (·.put 3 r) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    refine sites.split (r := r) rfl ?_ ?_
    · intro yes
      refine At.compute sites.inc_ 4 (inc k) rfl (At.jump sites.jump_ ?_)
      have next : Run v b (k+1) := run_.next ((match_iff rank).mp yes)
      exact At.rebase (scan b (k+1) (by omega) inside next) rfl
    · intro no
      have broken := mixed pos inside run_ fun hit => no ((match_iff rank).mpr hit)
      exact At.rebase (finish g broken) rfl
  · intro done
    have eq : k = v.n := by omega
    exact At.rebase (finish g (oriented (by omega) (eq ▸ run_))) rfl
termination_by v.n-k
decreasing_by omega

theorem worker : ∃ cost tag, Returns p pol cost (Machine.frame q (args v none)) m true (args v (some tag)) m ∧
    Matches v tag := by
  have out : Produces p pol (Machine.frame q (args v none)) m (result v m) := by
    refine Produces.start g.body (n := 8) (s := Bank.empty.set 0 v.slot) ?_ rfl
    refine At.write (g.body.site 0) 6 0 rfl ?_
    refine At.write (g.body.site 1) 7 1 rfl ?_
    refine At.write (g.body.site 2) 2 v.n.toUInt64 rfl ?_
    refine At.lt (g.body.site 3) (show 1 < UInt64.size by decide) v.limit rfl rfl ?_ ?_
    · intro pair_
      change 1 < v.n at pair_
      obtain ⟨_,r,ran,rank⟩ := Compare.worker (pol := pol) (m := m) (v := v) g.work (show 0 < v.n by omega) pair_ (word 1)
      have initial (b : Bool) (yes : follows b r) : ∀ s, PC p pol q (first b) m (state v 2 s) (result v m) := by
        have first : Run v b 1 := .short (Nat.le_refl _)
        exact scan g b 2 (by decide) pair_ (first.next ((match_iff rank).mp yes))
      refine At.write (g.body.site 4) 3 1 rfl ?_
      refine At.call g.cmp (g.body.site 5) (·.put 3 r) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
      refine At.write (g.body.site 6) 4 2 rfl ?_
      refine At.eq (g.body.site 7) r rfl ?_ ?_
      · intro yes; exact At.rebase (initial true yes) rfl
      · intro no; exact At.rebase (initial false no) rfl
    · intro small
      change ¬1 < v.n at small
      have h : Matches v .forward := Stable.NaturalRun.Chain.short (by omega)
      exact At.rebase (finish g h) rfl
  obtain ⟨fuel,_,_,_,ran,v_,rfl,rfl,rfl,answer⟩ := out
  exact ⟨fuel,v_,ran,answer⟩

end Direction

end ViveProofs.Libraries.Resident.KeySort
