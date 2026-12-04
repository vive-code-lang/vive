-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Mixed

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Interference.Choices (step Free possible)
variable {r : Interference.Source}


abbrev host (F : Family α) := driver (tape F)
abbrev boot (r : Interference.Source) (F : Family α) (values : List α) : Session (List α) := ⟨r,host F,values⟩
abbrev offer (r : Interference.Source) (F : Family α) := actions r.graph r.cfg r.policy F
abbrev visits (r : Interference.Source) (F : Family α) := take (host F) r.graph r.cfg r.policy

def Seen (r : Interference.Source) (F : Family α) (t : Task) (w : World) := ∃ values rest, (boot r F values).Seen t (w,rest)
def Located (r : Interference.Source) (F : Family α) (x : Ballots.Point Unit) := ∃ t w, Seen r F t w ∧ point t w = x

theorem seen : Seen r F r.start r.world := ⟨[],[],Session.initial_seen _⟩

theorem Seen.reserve (h : Seen r F t w) (rest : List α) : ∃ initial, (boot r F initial).Seen t (w,rest) := by
  obtain ⟨_,_,ts,vote,path⟩ := h
  obtain ⟨xs,go⟩ := replay (g := tape F) (selects F) path rest
  exact ⟨xs,ts,vote,go⟩

structure Support (r : Interference.Source) (F : Family α) : Prop where
  model : ∀ initial, Model (boot r F initial) (tape F)
  ready : ∀ initial, (boot r F initial).ready r.start (r.world,initial)

variable (good : Support r F)
include good

theorem permitted (loc : Seen r F t w) (on : phase t = .live) (i : Nat) (choice : Bool × α) :
    ∃ u z rest, visits r F i (w,[choice.2]) t (Ballots.fixed choice.1) = .ok (u,z,rest) ∧ Seen r F u z ∧
      step (offer r F) i choice (point t w) (point u z) := by
  obtain ⟨held,known⟩ := loc.reserve [choice.2]
  obtain ⟨u,⟨z,rest⟩,go⟩ := (known.ready (good.ready held)).now i (Ballots.fixed choice.1)
  refine ⟨u,z,rest,go,⟨held,rest,known.after go⟩,?_⟩
  exact forward (b := Ballots.fixed choice.1) (good.model held) known on go

theorem chosen (loc : Seen r F t w) {choice : Bool × α} (go : step (offer r F) i choice (point t w) dest) :
    ∃ u z rest, visits r F i (w,[choice.2]) t (Ballots.fixed choice.1) = .ok (u,z,rest) ∧ Seen r F u z ∧ point u z = dest := by
  obtain ⟨u,z,k,got,seen_,move⟩ := permitted good loc ((Interference.phase_job t).symm.trans (Move.live go)) i choice
  exact ⟨u,z,k,got,seen_,Prod.ext (Move.unique move go).1 (Move.unique move go).2⟩

omit good
abbrev origin (c : Workers src p name target nominal) (cfg : RunOptions) (pol : RunPolicy) (xs : Actuals) (m : Memory) :=
  Interference.Source.entry p cfg pol c.proc (c.args xs) m

variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (valid_ : Valid F p c.names)
include c fit valid_

theorem support : Support (origin c cfg pol xs m) F where
  model := fun _ => c.coupled fit valid_.service
  ready := fun _ => c.available fit valid_.service.replies ((no_errors valid_.succeeds).accepts valid_.service.linked)

abbrev FlexibleRun (r : Interference.Source) (F : Family α) := Free (offer r F) (Located r F)

theorem movable (permitted_ : c.Protected xs) : FlexibleRun (origin c cfg pol xs m) F := by
  have ok := support (cfg := cfg) (pol := pol) (m := m) c fit valid_
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ _ ⟨t,w,loc,rfl⟩ ⟨i,a,step_⟩
    obtain ⟨u,z,_,_,next_,eq⟩ := chosen ok loc step_
    exact ⟨u,z,next_,eq⟩
  · rintro _ ⟨t,w,⟨_,_,seen_⟩,rfl⟩
    exact (c.safe fit valid_.service.replies seen_).1
  · rintro _ ⟨t,w,⟨_,_,seen_⟩,rfl⟩
    exact flexible valid_.memory (c.memory_plan fit valid_.service (.inr (recordable valid_.memory)) permitted_ seen_)
  · rintro _ _ ⟨t,w,loc,rfl⟩ ⟨_,_,go⟩ i choice
    obtain ⟨u,z,_,_,_,one⟩ := permitted ok loc ((Interference.phase_job t).symm.trans (Move.live go)) i choice
    exact ⟨point u z,one⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
