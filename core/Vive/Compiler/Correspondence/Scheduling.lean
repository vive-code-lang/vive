-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Host
import Vive.Compiler.Correspondence.Scheduling.Execute
import Vive.Core.Reference.Interleaving.Execution

/-! The source and linked graphs can be compared under the very same
    schedule when each reachable instruction takes a corresponding step.
    Compare returned slots and all scheduler data, including observations
    inside a worker or on a pending join. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference Interleaving

def observation (v : Scheduler.Task × σ) := (snapshot v.1,v.2)

theorem Advance.observe {σ : Type} {x y : Result (Scheduler.Task × σ)}
    (both : Advance p names Eq x y) : x.map observation = y.map observation :=
  both.projection observation observation fun _ _ h => Prod.ext h.1.snapshot_eq h.2

theorem run (cert : Certificate p q root) (pair : Tasks p cert.scope a b) :
    Advance p cert.scope Eq (Schedule.run p cfg policy a w ticks) (Schedule.run q cfg policy b w ticks) := by
  induction ticks generalizing w a b with
  | nil => exact ⟨pair,rfl⟩
  | cons i rest ih =>
    unfold Schedule.run
    apply (step cert pair).bind
    rintro ⟨_,x⟩ ⟨_,y⟩ ⟨trees,eq⟩
    change x = y at eq
    subst y
    exact ih trees

theorem start (cert : Certificate p q root pace) (one : p.findProc? root = some a)
    (two : q.findProc? root = some b) :
    Tasks p cert.scope (Execution.start a args banks) (Execution.start b args banks) := by
  have site := cert.root one two
  unfold Execution.start
  rw [site.header.capabilities]
  exact site.start _ _ _

theorem schedule (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    (Schedule.run p cfg policy (Execution.start a args banks) w ticks).map observation =
      (Schedule.run q cfg policy (Execution.start b args banks) w ticks).map observation :=
  (run cert (start cert one two)).observe

/-- Choices may depend on a worker's identity and observable frame
    data. Corresponding dispatches then make the same decision. -/
def admit (policy : Nat → Worker → Bool) (tick : Nat) (a : Scheduler.Activation) := policy tick (worker a)

theorem admitted (c : Certificate p q root pace) (policy : Nat → Worker → Bool) (tick : Nat) :
    Policies c (admit policy tick) (admit policy tick) :=
  fun _ _ h _ => congrArg (policy tick) h.worker_eq

/-- Even while a provider is waiting, both graphs have the same
    observations, world and host at the end of every common schedule. -/
theorem hosted (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies cert first second Eq) (policyOf : Nat → Worker → Bool) :
    (Hosted.run first p cfg policy (Execution.start a args banks) (w,s) ticks (admit policyOf)).map observation =
      (Hosted.run second q cfg policy (Execution.start b args banks) (w,s) ticks (admit policyOf)).map observation := by
  have both := hostedRun (w := w) (cfg := cfg) (policy := policy) (ticks := ticks)
    (start (args := args) (banks := banks) cert one two) (s := s) rfl replies (admitted cert policyOf)
  exact both.projection observation observation fun _ _ h => Prod.ext h.1.snapshot_eq (Prod.ext h.2.1 h.2.2)

end Vive.Compiler.Correspondence.Scheduling
