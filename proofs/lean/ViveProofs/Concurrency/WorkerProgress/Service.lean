-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.WorkerProgress.Models

/-! # The service guarantee for a checked worker entry

    Count every suspended tick until the first productive turn.
    The stock count is strictly smaller than the selector
    period. Recurrence supplies an eventual turn. -/
namespace ViveProofs.Concurrency.WorkerProgress
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Vive.Compiler.Correspondence.Scheduling (phase)

variable {σ : Type} {p : Checked} {bond : σ → External.Credit} {driver : Driver σ} {c : Plan p name}

def window (t : Task) (start : Nat) (order : List Nat) := order = List.range' start (2^Waiting.depth t)
def interval (selector : Nat → Nat) (start : Nat) (order : List Nat) := ∃ n, order = Fairness.interval selector start n

theorem Plan.timely (need : External.Needs c.worker.method p c.worker.root args mem (bond host))
    (ran : c.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (live_ : phase t = .live)
    (calls : c.requires bond driver cfg policy allow args mem host ticks t w after (window t start)) :
    Timely (c.worker.environment cfg policy allow bond) driver t w after start := by
  obtain ⟨worker,h⟩ := c
  cases h with
  | builtin free enabled => exact Local.timely (c := ⟨worker,free,enabled⟩) need ran
  | provider names carry p =>
    obtain ⟨issued,rel,begin,log,polls⟩ := calls
    exact Timely.provider (Blocking.Plan.timely (plan := ⟨worker,p⟩) (env := ⟨args,issued⟩) need begin ran log live_ (polls _ rfl))
  | shared locks ports assets =>
    obtain ⟨bank,rfl,clear,ok,polls⟩ := calls
    exact Timely.provider (Locking.Cells.Plan.timely (c := ⟨⟨worker,locks⟩,ports,assets⟩) need clear ran.run ok live_ (polls _ rfl))

theorem Plan.recurrent (need : External.Needs c.worker.method p c.worker.root args mem (bond host))
    (ran : c.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (live_ : phase t = .live) (repeat_ : Waiting.Recurrent selector)
    (calls : c.requires bond driver cfg policy allow args mem host ticks t w after (interval selector start)) :
    ∃ n, Served (c.worker.environment cfg policy allow bond) driver t w after (Fairness.interval selector start n) := by
  obtain ⟨worker,h⟩ := c
  cases h with
  | builtin free enabled => exact Local.recurrent (c := ⟨worker,free,enabled⟩) need ran repeat_
  | provider names carry p =>
    obtain ⟨issued,rel,begin,log,polls⟩ := calls
    obtain ⟨n,yes⟩ := Blocking.Plan.recurrent (plan := ⟨worker,p⟩) (env := ⟨args,issued⟩) (start := start) need begin ran log live_ repeat_
      (fun n => polls _ ⟨n,rfl⟩)
    exact ⟨n,Served.provider yes⟩
  | shared locks ports assets =>
    obtain ⟨bank,rfl,clear,ok,polls⟩ := calls
    obtain ⟨n,yes⟩ := Locking.Cells.Plan.recurrent (c := ⟨⟨worker,locks⟩,ports,assets⟩) (first := start) need clear ran.run ok live_ repeat_
      (fun n => polls _ ⟨n,rfl⟩)
    exact ⟨n,Served.provider yes⟩

theorem Plan.history (need : External.Needs c.worker.method p c.worker.root args mem (bond host)) (pure_ : WorkerService.Plan.intrinsic c) (ticks : List Nat) :
    ∃ t w after, c.worker.history bond driver cfg policy allow args mem host ticks t w after := by
  obtain ⟨worker,h⟩ := c
  cases h with
  | builtin free enabled => exact Local.history (c := ⟨worker,free,enabled⟩) need ticks
  | provider | shared => contradiction

theorem Plan.requires_intrinsic (internal : WorkerService.Plan.intrinsic c) :
    c.requires bond driver cfg policy allow args mem host ticks t w after orders := by
  obtain ⟨_,h⟩ := c
  cases h <;> first | contradiction | exact True.intro

theorem Plan.autonomous (need : External.Needs c.worker.method p c.worker.root args mem (bond host)) (pure_ : WorkerService.Plan.intrinsic c) (ticks : List Nat) :
    ∃ t w after, c.worker.history bond driver cfg policy allow args mem host ticks t w after ∧
      (phase t = .live → (∀ start, Timely (c.worker.environment cfg policy allow bond) driver t w after start) ∧
        ∀ selector start, Waiting.Recurrent selector →
          ∃ n, Served (c.worker.environment cfg policy allow bond) driver t w after (Fairness.interval selector start n)) := by
  obtain ⟨t,w,after,ran⟩ := Plan.history (driver := driver) (cfg := cfg) (policy := policy) (allow := allow) need pure_ ticks
  exact ⟨t,w,after,ran,fun live_ => ⟨fun _ => Plan.timely need ran live_ (Plan.requires_intrinsic pure_),
    fun _ _ fair_ => Plan.recurrent need ran live_ fair_ (Plan.requires_intrinsic pure_)⟩⟩

end ViveProofs.Concurrency.WorkerProgress
