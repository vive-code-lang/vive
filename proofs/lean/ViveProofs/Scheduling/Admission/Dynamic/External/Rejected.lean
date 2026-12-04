-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Cause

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
open Provider.Replay (Request)

open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)

namespace Workers
variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (service : Supplies p c.names d poll)
  (solo : outside p)
include c fit service solo

/-- A diagnostic from a reachable worker comes from a
    particular prepared native call and retains its exact text. -/
theorem rejected_at (past : (c.session d cfg policy xs m host).Seen t (w,h))
    (bad : take d p cfg policy i (w,h) t bits = .error msg) :
    ∃ a, t = .active a ∧ ∃ q : Request p a.frame, rejected poll msg q.leaf q.values w.memory h := by
  obtain ⟨a,sel,q,hit⟩ := c.cause fit service past bad
  exact ⟨a,outside.root solo (c.visits fit service.replies past) sel q,q,hit⟩

end Workers

def FailsAt (e : Session σ) (b : Bits) (ticks : List Nat) (i : Nat) (msg : String) :=
  ∃ t s rest, e.path b ticks t s rest ∧ e.step i s t rest = .error msg

theorem Workers.fails {c : Workers src p name target nominal} (fit : aligned c.proc xs)
    (service : Supplies p c.names d poll) (solo : outside p) :
    FailsAt (c.session d cfg policy xs m h) bits ticks i msg ↔
      Probes (c.session d cfg policy xs m h) (watch (rejected poll msg)) bits ticks := by
  constructor
  · rintro ⟨t,⟨w,s⟩,rest,path,bad⟩
    obtain ⟨a,rfl,q,hit⟩ := c.rejected_at fit service solo (Session.seen path) bad
    exact ⟨_,_,(w.memory,rest,s),⟨a,w,path,rfl,rfl,rfl⟩,q,hit⟩
  · intro at_
    obtain ⟨a,w,s,rest,path,q,hit⟩ := at_.active
    exact ⟨_,_,rest,path,(submitted_error q service.linked).mpr hit⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
