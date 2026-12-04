-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Change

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

open Deadline (Returns)
open History (marker)

abbrev system (r : Interference.Source) (g : Poller σ) (h : σ) : Session σ := ⟨r,driver g,h⟩

def CompleteAt (r : Interference.Source) (F : Family α) (ts : List Nat) := ∀ xs b, Returns (boot r F xs) b ts

def Universal (r : Interference.Source) (F : Family α) (ts : List Nat) :=
  ∀ (σ : Type) (g : Poller σ), Selects F g → NoErrors g → ∀ s, Deadline.All (system r g s) ts

abbrev Budget (r : Interference.Source) (F : Family α) := Admission.Threshold (Universal r F)

variable (ok : Support r F) (free : FlexibleRun r F)
include ok free

theorem living (live : Ballots.Live (boot r F xs) ts) (size : ys.length = ts.length) : ∃ labels, Ballots.Live (boot r F labels) ys := by
  obtain ⟨b,t,s,z,run,on⟩ := live
  obtain ⟨n,_,len,trace⟩ := Ballots.walk (ok.model xs) run (Session.initial_seen _)
  have path := transform trace
  rw [len on,←size] at path
  obtain ⟨_,route,active⟩ := free.arrive free.live ⟨_,_,seen,rfl⟩ path ((Interference.phase_job t).trans on)
  obtain ⟨labels,b',u,x,script_,rfl⟩ := realize ok seen route [] marker
  exact ⟨labels,b',u,(x,[]),marker,script_,(Interference.phase_job u).symm.trans active⟩

theorem shift (size : ts.length = ys.length) (all : CompleteAt r F ts) : CompleteAt r F ys := by
  intro labels
  apply (Ballots.stops (ok.ready labels)).mpr
  intro live
  obtain ⟨s,late⟩ := living ok free live size
  exact (Ballots.stops (ok.ready s)).mp (all s) late

omit ok free

theorem settled_ (all : CompleteAt r F ts) (h : Selects F g)
    (run : (system r g s).run ts vote = .ok (t,w,k)) : phase t ≠ .live := by
  obtain ⟨xs,go⟩ := replay (F := F) (g := g) h run []
  obtain ⟨b,path⟩ := scripted go marker
  obtain ⟨_,_,_,stop_,end_⟩ := all xs b
  rw [←(Prod.mk.inj (path.unique stop_)).1] at end_
  exact end_

variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (members : Valid F p c.names)
include c fit members

theorem universal (all : CompleteAt (origin c cfg pol xs m) F ts) : Universal (origin c cfg pol xs m) F ts := by
  intro τ g h no s vote
  have service := service_of (g := g) (F := F) h members.members
  obtain ⟨t,⟨w,k⟩,go⟩ := (c.available (cfg := cfg) (policy := pol) (m := m) (h := s) fit service.replies (no.accepts service.linked)).all ts vote
  have stop_ := settled_ (g := g) all h go
  cases t <;> try contradiction
  exact ⟨_,_,_,_,go⟩

theorem required (all : Universal (origin c cfg pol xs m) F ts) (fresh : ts.Nodup) : CompleteAt (origin c cfg pol xs m) F ts :=
  fun labels => Deadline.required ((support c fit members).ready labels) fresh (all _ _ (selects F) (no_errors members.succeeds) labels)

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
