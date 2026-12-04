-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Regions

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (eachGate bodies part bounded)

private def arm (p : Checked) (name : String) := (bodies p name).toOption.any (part · bounded)

/-- Bounded byte accesses are required while siblings coexist.
    A parent can use other instructions between dispatches. -/
def parallelBytes (p : Checked) := eachGate p fun f => arm p f.left.name && arm p f.right.name

private theorem arm_fit (ok : arm p name) (found : Machine.findProc p name = .ok q)
    (live : Hosted.Visits src p names policy q args t) : Fill.Fit t := by
  cases seen : bodies p name <;> simp only [arm,seen,Except.toOption,Option.any] at ok
  · contradiction
  exact fun _ hit => Interference.part.schedule seen found live ok hit

private theorem children (ok : parallelBytes p) (tree : Hosted.Visits src p names policy q args (.joining a site cut l r)) :
    Fill.Fit (.joining a site cut l r) := by
  cases tree with
  | joining parent gate lf rf left right =>
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp (eachGate.lookup ok parent.site.known gate)
    intro b where_
    exact (List.mem_append.mp where_).elim (arm_fit L lf left b) (arm_fit R rf right b)

theorem parallelBytes.fits (ok : parallelBytes p) (tree : Hosted.Visits src p names policy q args t)
    (event : Hosted.Event d p cfg policy t w host (.joining a site cut l r) v last) : Fill.Fit t := by
  cases t with
  | returned => intro _ hit; cases hit
  | joining => exact children ok tree
  | active before =>
    cases event with
    | ordinary _ action =>
      generalize w.memory = m, v.memory = n at action
      cases action with
      | launch valid _ _ =>
        have pc := (ParallelReturn.site_calls _ _ _ valid).2.1
        intro b where_
        cases List.mem_singleton.mp where_
        simp [Confluence.accepts,thread,pc,bounded,Confluence.instruction]

end ViveProofs.Scheduling.Admission.Dynamic.External
