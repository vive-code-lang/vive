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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}

def rejected (poll : Poller σ) (msg : String) : Notice σ := fun leaf args m h => poll leaf args m h = .error msg

theorem submitted_error (q : Request p a.frame) (service : Linked p d poll) :
    take d p cfg policy i (w,h) (.active a) bits = .error msg ↔ rejected poll msg q.leaf q.values w.memory h := by
  rw [submitted q service]
  unfold rejected
  cases poll _ _ _ _ <;> simp [Except.map]

private theorem branch_error {b : Branch} (sel : b.selected i t) :
    Scheduler.visit f i s (b.place t) = .error msg ↔ Scheduler.visit f (i/2) s t = .error msg := by
  rw [b.visit sel]
  cases Scheduler.visit f (i/2) s t <;> simp [Except.map]

theorem selected_error (sel : pick i t = some a) : Scheduler.visit f i s t = .error msg ↔ f a s = .error msg := by
  induction t generalizing i with
  | active => cases Option.some.inj sel; rfl
  | returned => cases sel
  | joining p site cut l r il ir =>
    cases edge : turn i l r <;> simp only [pick,edge] at sel <;> try contradiction
    rename_i side
    cases side
    · exact (branch_error (b := ⟨p,site,cut,.left,r⟩) edge).trans (il sel)
    · exact (branch_error (b := ⟨p,site,cut,.right,l⟩) edge).trans (ir sel)

theorem declined (sel : pick i t = some a) (q : Request p a.frame) (service : Linked p d poll) :
    take d p cfg policy i (w,h) t bits = .error msg ↔ rejected poll msg q.leaf q.values w.memory h :=
  (selected_error sel).trans (submitted_error (i := i) (bits := bits) (cfg := cfg) (policy := policy) q service)

open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)

namespace Workers
variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (service : Supplies p c.names d poll)
include c fit service

/-- A diagnostic from a reachable worker comes from a
    particular prepared native call and retains its exact text. -/
theorem cause (past : (c.session d cfg policy xs m host).Seen t (w,h))
    (bad : take d p cfg policy i (w,h) t bits = .error msg) :
    ∃ a, pick i t = some a ∧ ∃ q : Request p a.frame, rejected poll msg q.leaf q.values w.memory h := by
  by_cases req : ∃ a, pick i t = some a ∧ Nonempty (Request p a.frame)
  · obtain ⟨a,sel,⟨q⟩⟩ := req
    exact ⟨a,sel,q,(declined sel q service.linked).mp bad⟩
  · have eq : take d p cfg policy i (w,h) t bits = take (deferred d) p cfg policy i (w,h) t bits :=
      same_turn (fun a sel q => (req ⟨a,sel,⟨q⟩⟩).elim)
    obtain ⟨_,_,ok⟩ := c.deferred_now fit service.replies past i bits
    cases bad.symm.trans (eq.trans ok)

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
