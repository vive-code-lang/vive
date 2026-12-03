-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Passes

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch
open Stable (edge)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows}
  {width k : Nat} (g : Layout p q v.plan) (grants : Grants pol m v.n) (small : width ≤ v.n)

variable (positive : 0 < v.n) (first : permits pol m v.n)

include g positive first

private theorem second (src : Indices) (same : (fresh m v.n).Same src) (fixed : Stable.Fixed src.map v.n) (s : Bank) :
    PC p pol q 7 (grant m v.n) (base v src none s) (result v pol m) := by
  have runs : Runs v.positions src.map v.n 1 0 := Runs.seed fixed 0 (Nat.zero_le _)
  refine At.lt (g.body.site 7) (show 1 < UInt64.size by decide) v.limit rfl rfl ?_ ?_
  · intro many
    change 1 < v.n at many
    refine allocate (g.body.site 8) rfl positive v.limit ?_ ?_
    · intro permitted
      let dst := fresh (grant m v.n) v.n
      have pair_ : pair m v.n src dst := .inl ⟨same,.refl _⟩
      refine At.write (g.body.site 9) 6 1 rfl ?_
      exact At.rebase (passes g ⟨many,first,permitted⟩ 1 (by decide) positive src dst pair_ runs) rfl
    · intro declined
      refine Stable.Scratch.drop (g.body.site 31) src rfl ?_
      have release : retire src (deny (grant m v.n)) = Path.secondRefusal.after m := by
        rw [← retire_one (n := v.n)]; unfold retire; rw [same.size,same.id_]
      rw [release]
      exact done (idx := none) (g.body.site 32) rfl (.no (.second many first declined))
  · intro single
    change ¬1 < v.n at single
    exact done (idx := some src) (g.body.site 29) rfl (.yes (.single (by omega) first same) (runs.complete (by omega)))

theorem fill (i : Nat) (low : i ≤ v.n) (src : Indices) (same : (fresh m v.n).Same src)
    (fixed : Stable.Fixed src.map i) (s : Bank) :
    PC p pol q 3 (grant m v.n) (seed v src i s) (result v pol m) := by
  have limit := Nat.lt_of_le_of_lt low v.limit
  refine At.lt (g.body.site 3) limit v.limit rfl rfl ?_ ?_
  · intro active
    have h : i < src.size := by rw [same.size,size_fresh]; exact active
    let next := src.write i i
    have update : (fresh m v.n).Same next := same.trans ⟨rfl,Indices.size_write⟩
    have after : Stable.Fixed next.map (i+1) := by
      intro j lt
      by_cases eq : j = i
      · subst j; exact src.at_write h limit
      · exact (src.kept (Ne.symm eq)).trans (fixed j (by omega))
    refine Indices.store (g.body.site 4) src (j := i) rfl rfl rfl h limit ?_
    refine At.compute (g.body.site 5) 5 (inc i) rfl (At.jump (g.body.site 6) ?_)
    exact At.rebase (fill (i+1) active next update after) rfl
  · intro done_
    have ok : i = v.n := by omega
    rw [ok] at fixed
    exact At.rebase (second g positive first src same fixed) rfl
termination_by v.n-i
decreasing_by omega

end Planning

end ViveProofs.Libraries.Resident.KeySort
