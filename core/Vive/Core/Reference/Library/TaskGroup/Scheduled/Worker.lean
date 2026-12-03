-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Projected
import Vive.Core.Reference.Library.TaskGroup.Workers.Agreement

/-! A checked memory-independent callback in an actual scheduled
    tree yields the value of a standalone invocation on the same
    job. This includes its own branches, loops and ordinary calls. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Quiet)
open Lane (suitable workArgs worked computes)
variable {d : Interleaving.Hosted.Driver σ} {o : Observe α} {f : Dialogue.Method p dst}

structure Task (source : Program) (f : Dialogue.Method p dst) where
  worker : Lane.Worker source f
  portable : Interleaving.CallTree.Selection p f.name

def task? (work : Lane.Worker source f) : Option (Task source f) :=
  (Interleaving.CallTree.select? p f.name).map fun q => ⟨work,q⟩

def Computed (f : Dialogue.Method p dst) (policy : RunPolicy) (job : Value) (ok : Bool) (val : Value) :=
  ∀ m, computes f policy job m ok val m

theorem Task.run (c : Task source f) (silent : Quiet o) (valid : suitable f job)
    (ran : Eval o d p policy (Machine.frame f.proc (workArgs job)) xs ok slots) :
    xs = [] ∧ ∃ v, Prefix (worked ok v) slots ∧ Computed f policy job ok v := by
  have local_ (m : Memory) := c.portable.replay f.found (by simp [c.worker.toWorker.plain]) silent ran m
  have exec := c.portable.isolated c.worker.isolated c.worker.local_ f.selected silent ran
  have once := (f.execution c.worker.toWorker.plain).mpr (local_ {})
  obtain ⟨tag,val,⟨_,eq,seen⟩,_⟩ := c.worker.effect valid once
  cases eq
  refine ⟨(exec {}).1,val,seen,fun m => ?_⟩
  obtain ⟨fuel,proof⟩ := (exec m).2
  exact ⟨fuel,slots,proof,seen⟩

theorem Task.unique (one : Computed f policy job ok x) (two : Computed f policy job tag y) : ok = tag ∧ x = y :=
  let same := Workers.computed (one {}) (two {})
  ⟨same.1,same.2.1⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
