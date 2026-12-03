-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Preserving.Recover
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Records

/-! For every successful return of a selected preserving
    group, recover every original record exactly once and
    characterize the observed flag and processed suffix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Preserving

open Scheduled.Public (Certificate Contract Report)
open Group (Input)
open Interleaving.CallTree (Waiting projectedOracle)
open Interleaving.Hosted (Driver)

abbrev Linked := Scheduled.Public.Records Plan 1
def link? (c : Certificate src p q) : Option (Linked src p q) := Scheduled.Public.records? 1 select? c
def certify? (src : Program) (p : Checked) (q : CheckedProc) : Option (Linked src p q) := do
  link? (←Scheduled.Public.certify? src p q)

variable {x : Input} {xs : Array UInt64} {d : Driver σ} {load : σ → Store} (s : Linked src p q)

theorem Linked.valid (jobs : x.jobs = xs.map job) : s.group_.methods.valid x.prepared := by
  intro i v got
  change x.jobs[i]? = some v at got
  rw [jobs,Array.getElem?_map] at got
  obtain ⟨id_,_,rfl⟩ := Option.map_eq_some.mp got
  exact s.record_.suitable [id_]

def Observed (s : Linked src p q) (x : Input) (xs : Array UInt64) (before : Store) (clones : Nat) (flag : Bool)
    (slots : Slots) (after : Store) :=
  recover slots = some (x.jobs.map some) ∧ after = Group.signaled x before clones (stopped s.task.bad xs flag) ∧
    ∃ k, Portion s.task.bad xs flag k ∧ Prefix (split x s.task.bad xs k) slots

theorem Linked.executed (given : Contract s.group_.methods x (projectedOracle d load)) (wait : Waiting d load)
    (live : Group.live x (load before) clones flag) (jobs : x.jobs = xs.map job)
    {a : Scheduler.Activation} {w : Scheduler.World} (stack : a.stack = [])
    (frame : a.frame = Machine.frame q x.args) (memory : w.memory = x.memory)
    (run_ : Interleaving.Hosted.run d p cfg x.policy (.active a) (w,before) ticks admit =
      .ok (.returned (.returned true slots) grants banks,v,after)) :
    Observed s x xs (load before) clones flag slots (load after) := by
  obtain ⟨_,see,rep⟩ := s.group_.plan.output (given.service (s.valid jobs) wait) live stack frame memory run_
  obtain ⟨k,part,rfl,store⟩ := s.task.group jobs (rep.success live)
  exact ⟨by rw [jobs]; exact recover_prefix see,store,k,part,see⟩

end Vive.Core.Reference.Library.TaskGroup.Preserving
