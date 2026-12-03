-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Visit
import ViveProofs.Concurrency.Fairness.Service

/-! # The exact held count at each reachable prefix

    A typed initial worker and an empty lock account suffice
    at entry. Provider transfers are checked against the calls
    in the chosen prefix. At its end, the host's count equals
    the sum of the held bits in the live task tree. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Runnable (boot)
open External (Credit Needs History Allows)

structure Plan (p : Checked) (name : String) (src : Program := Vive.Compiler.Inspect.declarations p) where
  worker : External.Plan p name src
  locks : Certificate p name

variable {σ : Type} {p : Checked} {plan : Plan p name src} {driver : Driver σ} {bond : σ → Credit} {count : σ → Nat} {host : σ}

abbrev Plan.transfers (plan : Plan p name src) (count : σ → Nat) (bond : σ → Credit) (driver : Driver σ)
    (cfg : RunOptions) (policy : RunPolicy) (allow : External.Admission) (args : Slots) (mem : Memory) (host : σ) :=
  Allows (plan.worker.environment cfg policy allow bond) driver (transfer count) (boot plan.worker.root args mem).1
    ((boot plan.worker.root args mem).2,host)

private theorem follow {s : External.State σ}
    (needs : Needs plan.worker.method p plan.worker.root args mem (bond host))
    (front : plan.worker.history bond driver cfg policy allow args mem host before t s.1 s.2)
    (state : Inventory plan.locks.facts t (count s.2))
    (more : History (plan.worker.environment cfg policy allow bond) driver t s ticks u z)
    (accounted : Allows (plan.worker.environment cfg policy allow bond) driver (transfer count) t s ticks) :
    Inventory plan.locks.facts u (count z.2) := by
  induction more generalizing before with
  | empty => exact state
  | step ok ran _ ih =>
    have code := Blocking.known needs front
    have safe := (Fairness.initial needs).tree front
    have next := step (accounted.head ran) (restricted count driver) plan.locks.verified code safe state
    exact ih (front.append (.step ok ran .empty)) next (accounted.tail ran)

theorem Plan.account (needs : Needs plan.worker.method p plan.worker.root args mem (bond host))
    (start : count host = 0)
    (ran : plan.worker.history bond driver cfg policy allow args mem host ticks u w after)
    (accounted : plan.transfers count bond driver cfg policy allow args mem host ticks) :
    Inventory plan.locks.facts u (count after) := by
  have first : Inventory plan.locks.facts (boot plan.worker.root args mem).1 (count host) := by
    rw [start]
    apply Inventory.active (held := false)
    exact Worker.frame (args := args) plan.locks.start plan.locks.verified plan.worker.resolved
  exact follow needs .empty first ran accounted

theorem Plan.released (needs : Needs plan.worker.method p plan.worker.root args mem (bond host))
    (start : count host = 0)
    (ran : plan.worker.history bond driver cfg policy allow args mem host ticks (.returned stop held banks) w after)
    (accounted : plan.transfers count bond driver cfg policy allow args mem host ticks) : count after = 0 :=
  (Plan.account needs start ran accounted).zero

private theorem runnable (c : External.Plan p name src) : Nonempty (Runnable.Certificate src p c.root c.names) := by
  obtain ⟨_,_,_,_,family⟩ := c
  cases family <;> exact ⟨by assumption⟩

theorem Plan.nonblocking (ran : plan.worker.history bond driver cfg policy allow args mem host ticks u w after) (i : Nat) :
    Waiting.blocked cfg w.protocols u i = false := by
  obtain ⟨run⟩ := runnable plan.worker
  obtain ⟨valid,_⟩ := Authority.after_hosted run.authority run.member run.fresh mem args 17 ran.run
  exact Bool.eq_false_iff.mpr (Waiting.never plan.locks.waits valid)

end ViveProofs.Concurrency.Locking
