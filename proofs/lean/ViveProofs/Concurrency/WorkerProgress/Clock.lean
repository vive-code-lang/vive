-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.WorkerProgress.Internal

/-! # Service without an external provider

    Typed entry arguments and any required arena funding suffice
    for every finite prefix. On a live tree, an action is enabled
    in every period and eventually under every recurrent selector. -/
namespace ViveProofs.Concurrency.WorkerProgress
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

structure Local (p : Checked) (name : String) where
  worker : External.Plan p name
  free : External.closed p worker.names
  enabled : Waiting.Certificate p worker.root

variable {σ : Type} {p : Checked} {bond : σ → External.Credit} {driver : Driver σ} {c : Local p name}

theorem Local.history (need : External.Needs c.worker.method p c.worker.root args mem (bond host)) (ticks : List Nat) :
    ∃ t w after, c.worker.history bond driver cfg policy allow args mem host ticks t w after := by
  have ready := c.worker.starts bond host args mem need cfg policy allow
  obtain ⟨t,⟨w,after⟩,seen⟩ := ready.history (ready.closed (ticks := ticks) (driver := driver) c.free)
  exact ⟨t,w,after,seen⟩

theorem Local.opened (ran : c.worker.history bond driver cfg policy allow args mem host ticks t w after) :
    ¬Waiting.Deadlocked cfg w.protocols t := by
  obtain ⟨r⟩ := c.worker.runnable
  exact c.enabled.hosted r ran.run

theorem Local.serves (need : External.Needs c.worker.method p c.worker.root args mem (bond host))
    (ran : c.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (some_ : ∃ i ∈ order, Waiting.blocked cfg w.protocols t i = false) :
    Served (c.worker.environment cfg policy allow bond) driver t w after order := by
  obtain ⟨r⟩ := c.worker.runnable
  obtain ⟨held,_⟩ := Authority.after_hosted r.authority r.member r.fresh mem args 17 ran.run
  exact seek held ((Fairness.initial need).after ran).valid c.free some_

theorem Local.timely (need : External.Needs c.worker.method p c.worker.root args mem (bond host))
    (ran : c.worker.history bond driver cfg policy allow args mem host ticks t w after) :
    Timely (c.worker.environment cfg policy allow bond) driver t w after start :=
  (Local.serves need ran (stock _ (Local.opened ran))).stock

theorem Local.recurrent (need : External.Needs c.worker.method p c.worker.root args mem (bond host))
    (ran : c.worker.history bond driver cfg policy allow args mem host ticks t w after) (repeats : Waiting.Recurrent selector) :
    ∃ n, Served (c.worker.environment cfg policy allow bond) driver t w after (Fairness.interval selector start n) := by
  obtain ⟨n,enabled⟩ := fair start (Local.opened ran) repeats
  exact ⟨n,Local.serves need ran enabled⟩

end ViveProofs.Concurrency.WorkerProgress
