-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Deferred
import ViveProofs.Scheduling.Admission.Dynamic.External.Session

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
open Confluence (Job)
open Serial (pulse current)
variable {a : Activation} {poll : Poller σ} {op : Interference.Action κ}

private theorem left (sel : Interference.turn i L R = .child .left) (go : Move op i (.join parent site L R) x u y) :
    ∃ next, Move op (i/2) L x next y := by
  cases go with
  | collect => cases sel
  | left _ step => exact ⟨_,step⟩
  | right other _ => cases sel.symm.trans other

private theorem right (sel : Interference.turn i L R = .child .right) (go : Move op i (.join parent site L R) x u y) :
    ∃ next, Move op (i/2) R x next y := by
  cases go with
  | collect => cases sel
  | right _ step => exact ⟨_,step⟩
  | left other _ => cases sel.symm.trans other

theorem picked_action (sel : pick i t = some a) (go : Move op i (job t) x u y) :
    ∃ v, op (thread a) x = .ok v := by
  induction t generalizing i u with
  | active => cases Option.some.inj sel; exact ⟨_,first go⟩
  | returned => cases sel
  | joining _ _ _ l r il ir =>
    cases pick_ : turn i l r <;> simp only [pick,pick_] at sel
    case child pos =>
      cases pos
      · obtain ⟨_,act⟩ := left ((Interference.turn_job ..).trans pick_) go
        exact il sel act
      · obtain ⟨_,act⟩ := right ((Interference.turn_job ..).trans pick_) go
        exact ir sel act
    all_goals cases sel

theorem take_other {other : Bits} (linked : Linked p d poll) (go : Projection.follows ((engine poll).action p cfg policy) i (snapshot t s bits) result_) :
    take d p cfg policy i s t other = take (deferred d) p cfg policy i s t other := by
  apply same_turn
  intro a here q
  obtain ⟨v,run⟩ := picked_action here go
  have in_ : pulse ((engine poll).action p cfg policy) (current a.frame a.stack (s.1.memory,bits,s.2)) v := .act run
  obtain ⟨_,_,step,_⟩ := (Engine.plain q.site rfl).mp in_
  obtain ⟨_,reply,_⟩ := (attempts q).mp step
  rw [linked q.found q.native,reply]
  rfl

theorem take_if (linked : Linked p d poll) (go : Projection.follows ((engine poll).action p cfg policy) i (snapshot t s bits) result_) :
    take d p cfg policy i s t bits = take (deferred d) p cfg policy i s t bits :=
  take_other linked go

end ViveProofs.Scheduling.Admission.Dynamic.External
