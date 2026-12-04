-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Picked
import ViveProofs.Scheduling.Admission.Dynamic.External.Root
import ViveProofs.Scheduling.Admission.Dynamic.External.Workers
import ViveProofs.Scheduling.Admission.Dynamic.Arrival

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
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)

theorem NoErrors.accepts (reply : NoErrors poll) (linked : Linked p d poll) : Runnable.Accepts p names d := by
  intro q reg has args _ m h
  obtain ⟨n,_,hit⟩ := reg
  have found : Machine.findProc p n = .ok q := by rw [Machine.findProc,hit]
  obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp has
  rw [linked found leaf]
  exact reply _ _ _ _


namespace Workers
variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (ans : Hosted.Respondent p c.names d)
  {poll : Poller σ} (service : Supplies p c.names d poll)

include c fit ans in
theorem deferred_now (past : (c.session d cfg policy xs m h).Seen t s) (i : Nat) (b : Bits) :
    ∃ u z, take (deferred d) p cfg policy i s t b = .ok (u,z) := by
  let e := c.session (deferred d) cfg policy xs m h
  have reach : e.Seen t s := by
    obtain ⟨ts,vote,r⟩ := past
    exact ⟨ts,vote,defer_run r⟩
  exact (reach.ready (c.available fit (respondent ans) (accepts d))).now i b

include c fit service

private theorem projected (past : (c.session d cfg policy xs m h).Seen t s)
    (live : phase t = .live) (go : take d p cfg policy i s t bits = .ok (u,z)) :
    Projection.hosted.transfer ((engine poll).action p cfg policy) i t s bits u z :=
  projects service.linked live (c.safe fit service.replies past).1 (c.safe fit service.replies past).2 go

/-- Projection and realization require a contract only for
    delivered replies. A failing poll disables the same step
    in the model and in the hosted scheduler. -/
theorem coupled : Model (c.session d cfg policy xs m h) poll where
  advance := fun p l g => c.projected fit service p l g
  actual := by
    intro t s i b v seen_ go
    obtain ⟨u,z,ok⟩ := c.deferred_now fit service.replies seen_ i b
    have eq : take d p cfg policy i s t b = take (deferred d) p cfg policy i s t b := take_if service.linked go
    rw [←eq] at ok
    have live := (Interference.phase_job t).symm.trans (Move.live go)
    have route := (c.projected fit service seen_ live ok).1
    exact ⟨u,z,ok,Projection.follows.unique route go,rfl⟩

/-- A supplier invocation is the sole live worker. Whenever
    one order can progress, every order can progress. -/
theorem all (external_ : outside p) : (c.session d cfg policy xs m h).AllOrders := by
  intro t s b i u z past run j
  by_cases solo : ∃ a, t = .active a
  · obtain ⟨a,rfl⟩ := solo
    exact ⟨u,z,run⟩
  have known := c.visits fit service.replies past
  have eq : take d p cfg policy j s t b = take (deferred d) p cfg policy j s t b :=
    same_turn (fun a sel q => (solo ⟨a,outside.root external_ known sel q⟩).elim)
  obtain ⟨u,z,ok⟩ := c.deferred_now fit service.replies past j b
  exact ⟨u,z,eq.trans ok⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
