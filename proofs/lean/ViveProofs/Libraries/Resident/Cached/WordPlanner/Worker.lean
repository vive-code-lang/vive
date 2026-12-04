-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Split

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

open KeySort (Rows)
open Stable (Indices)
open KeySort.Direction (Class Matches)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m : Memory} (g : Layout p q v.plan)

include g

private theorem directed (d : Class) (dir : Matches v d) : PC p pol q v m 2 m (entry v d) := by
  refine At.eq (g.body.site 2) d.word rfl ?_ ?_
  · intro mix
    have same : d = .mixed := by cases d <;> simp_all [Class.word]
    subst d
    exact scan g dir
  · intro mono
    have post : Produced v pol m (some (Plan.full m d)) (KeySort.Planning.identity m) := by
      cases d with
      | mixed => exact (mono rfl).elim
      | forward => exact .common (fun h => h.1 dir) (.forward dir)
      | reverse => exact .common (fun h => h.2 dir.2) (.reverse dir)
    refine KeySort.Planning.zero (g.body.site 19) rfl ?_
    exact At.rebase (packed_ g (Plan.full m d) post) rfl

theorem worker : ∃ cost plan after, Returns p pol cost (Machine.frame q (Planner.args v none)) m plan.isSome
    (Planner.args v plan) after ∧ Produced v pol m plan after := by
  have out : Produces p pol (Machine.frame q (Planner.args v none)) m (answer v pol m) := by
    obtain ⟨_,d,run_,ans⟩ := KeySort.Direction.worker (m:=m) (pol:=pol) (v:=v) g.direction
    refine Produces.start g.body (n:=14) (s:=Bank.empty.set 0 v.slot) ?_ rfl
    refine At.write (g.body.site 0) 13 0 rfl ?_
    refine At.call g.dir (g.body.site 1) (·.put 4 d.word) run_ rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    exact directed g d ans
  obtain ⟨n,_,_,t,ran,plan,rfl,rfl,post⟩ := out
  exact ⟨n,plan,t,ran,post⟩

end ViveProofs.Libraries.Resident.Cached.WordPlanner
