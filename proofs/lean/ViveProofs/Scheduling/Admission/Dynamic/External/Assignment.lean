-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import ViveProofs.Scheduling.Admission.Dynamic.External.ReplayPoll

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
open Interference (bounded)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)
open Provider.Replay (Request request?)

namespace Workers
variable (c : Workers src p name target nominal) {poll : Poller σ} (fit : aligned c.proc xs)
  (service : Supplies p c.names d poll) (providers : outside p ∨ Portable poll) (simple : parallelBytes p)
  (grants : Hosted.permissions p c.names) (division : Hosted.Partitions p c.names)
  (sep : Hosted.ExclusiveArgs p.records c.scope.proc (c.args xs))

theorem forest (replies : Hosted.Respondent p c.names d) (fit : aligned c.proc xs)
    (seen_ : (c.session d cfg policy xs m host).Seen t s) :
    Hosted.Forest p.declarations p c.names policy c.scope.proc (c.args xs) t := by
  obtain ⟨_,_,run⟩ := seen_
  unfold session at run
  rw [←c.worker_eq] at run
  exact (Hosted.prefixes (c := c.scope) (c.typed fit) replies run).1

include c fit service providers simple grants division sep

/-- A supplier may alter the region inventory while it runs
    alone. At the next fork the workers receive a fresh set
    of permissions for the new inventory. -/
theorem assign (seen_ : (c.session d cfg policy xs m host).Seen t s) (before : Assigned p s.1.memory t)
    (go : take d p cfg policy i s t bits = .ok (u,z)) : Assigned p z.1.memory u := by
  obtain ⟨w,h⟩ := s
  obtain ⟨v,state_⟩ := z
  have known := c.forest service.replies fit seen_
  have visits_ := known.visits c.scope.control
  cases u with
  | active => exact .active
  | returned => exact .done
  | joining a site cut l r =>
    have fit_ := parallelBytes.fits simple visits_ (known.step c.scope.control service.replies go).2
    have copied : take d p cfg policy i (Fill.state (w,h)) t bits = .ok (.joining a site cut l r,Fill.state (v,state_)) ∧
        v.memory.regions.size = w.memory.regions.size := by
      rcases providers with solo | port
      · apply Fill.localStep _ fit_ go
        intro a_ sel
        cases request? p a_.frame
        · rfl
        rename_i q
        have root := outside.root solo visits_ sel q
        subst t
        obtain ⟨_,bad⟩ := no_fork q service.linked go
        cases bad
      · exact port.turn service.linked fit_ go
    obtain ⟨same,size⟩ := copied
    have done := (known.step c.scope.control service.replies same).2
    have views := (Bool.and_eq_true_iff.mp grants).1
    have gates := visits_.isolated division c.scope.control views known.registered (fun _ => sep)
    unfold Assigned
    rw [size]
    exact done.workers c.scope.control grants (origins_backed w.memory) visits_ before gates

private theorem during_run (past : (c.session d cfg policy xs m host).Seen t s) (before : Assigned p s.1.memory t)
    (go : Script d p cfg policy t s b ts u z r) : Assigned p z.1.memory u := by
  induction go with
  | nil => exact before
  | cons one _ ih => exact ih (past.after one) (c.assign fit service providers simple grants division sep past before one)

theorem assigned (past : (c.session d cfg policy xs m host).Seen t s) : Assigned p s.1.memory t := by
  obtain ⟨_,_,r⟩ := past
  obtain ⟨b,run⟩ := scripted r (fun _ => true)
  exact c.during_run fit service providers simple grants division sep (Session.initial_seen _) .active run

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
