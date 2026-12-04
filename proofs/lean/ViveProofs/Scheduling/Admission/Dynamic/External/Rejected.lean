-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Occurrence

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

def rejected (poll : Poller σ) (msg : String) : Notice σ := fun leaf args m h => poll leaf args m h = .error msg

theorem submitted_error (q : Request p a.frame) (service : Linked p d poll) :
    take d p cfg policy i (w,h) (.active a) bits = .error msg ↔ rejected poll msg q.leaf q.values w.memory h := by
  rw [submitted q service]
  unfold rejected
  cases poll _ _ _ _ <;> simp [Except.map]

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
  by_cases req : ∃ a, pick i t = some a ∧ Nonempty (Request p a.frame)
  · obtain ⟨a,sel,⟨q⟩⟩ := req
    have root := outside.root solo (c.visits fit service.replies past) sel q
    subst t
    exact ⟨a,rfl,q,(submitted_error q service.linked).mp bad⟩
  · have eq : take d p cfg policy i (w,h) t bits = take (deferred d) p cfg policy i (w,h) t bits :=
      same_turn (fun a sel q => (req ⟨a,sel,⟨q⟩⟩).elim)
    obtain ⟨_,_,ok⟩ := c.deferred_now fit service.replies past i bits
    cases bad.symm.trans (eq.trans ok)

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
