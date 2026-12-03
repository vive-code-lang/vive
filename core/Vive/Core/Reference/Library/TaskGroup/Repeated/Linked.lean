-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Repeated.Batch
import Vive.Core.Reference.Library.TaskGroup.Lane.WordRecord
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Certificate

/-! Link the repeated scalar directly to the method selected
    by the group dispatcher. The declaration check supplies
    the physical layout premise for every pair of words. -/
namespace Vive.Core.Reference.Library.TaskGroup.Repeated

open Scheduled.Public (Contract Certificate)
open Group (Input)
open Interleaving.CallTree (Waiting projectedOracle)
open Interleaving.Hosted (Driver)

structure Linked (src : Program) (p : Checked) (q : CheckedProc) where
  group_ : Certificate src p q
  record_ : Lane.WordRecord group_.methods.dispatch.lane.method 2
  task : Plan p group_.methods.dispatch.lane.method.proc

def link? (c : Certificate src p q) : Option (Linked src p q) := do
  if h : Lane.WordRecord c.methods.dispatch.lane.method 2 then
    return ⟨c,h,←select? p c.methods.dispatch.lane.method.proc⟩
  none

def certify? (src : Program) (p : Checked) (q : CheckedProc) : Option (Linked src p q) := do
  link? (←Scheduled.Public.certify? src p q)

variable {x : Input} {d : Driver σ} {load : σ → Store} (s : Linked src p q)

theorem Linked.valid (jobs : x.jobs = batch n (items seed rounds)) : s.group_.methods.valid x.prepared := by
  intro i v got
  change x.jobs[i]? = some v at got
  rw [jobs] at got
  have fit := (Array.getElem?_eq_some_iff.mp got).1
  rw [batch_size] at fit
  rw [batch_item _ fit] at got
  rw [← Option.some.inj got]
  exact s.record_.suitable [seed i,rounds i]

theorem Linked.executed (given : Contract s.group_.methods x (projectedOracle d load)) (wait : Waiting d load)
    (live : Group.live x (load before) clones false) (jobs : x.jobs = batch n (items seed rounds))
    {a : Scheduler.Activation} {w : Scheduler.World} (stack : a.stack = [])
    (frame : a.frame = Machine.frame q x.args) (memory : w.memory = x.memory)
    (run_ : Interleaving.Hosted.run d p cfg x.policy (.active a) (w,before) ticks admit =
      .ok (.returned (.returned true slots) grants banks,v,after)) :
    Prefix (full x (s.task.output seed rounds)) slots ∧ load after = load before ∧
      {v.memory with arenas := x.memory.arenas} = Scheduled.Public.charged x false ∧
      (x.memory.arenas[x.pool]? = none → ∀ i : Nat, v.memory.arenas[i]? = x.memory.arenas[i]?) := by
  obtain ⟨_,see,rep⟩ := s.group_.plan.output (given.service (s.valid jobs) wait) live stack frame memory run_
  obtain ⟨rfl,kept⟩ := s.task.group live jobs (rep.success live)
  exact ⟨see,kept,rep.storage,rep.arenas⟩

end Vive.Core.Reference.Library.TaskGroup.Repeated
