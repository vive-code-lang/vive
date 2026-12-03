-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Progress

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Compiler.Correspondence.Tasks.History (hosted_log)
open Vive.Runtime.Service (RunOptions)
open Interleaving

def Stops (run : Result (Scheduler.Task × σ)) := ∃ stop hs bs w, run = .ok (.returned stop hs bs,w)

def choose (id : Option String) : Votes := fun _ => Mask.admit id.toList

def Terminates (src : Result α) (root : String) (policy : RunPolicy)
    (missed : Denials) (args : Actuals) (mem : Memory) :=
  ∃ answer final, Produced src root policy missed args mem answer final

namespace Catalog
variable (c : Catalog src compiled root target nominal) {id : Option String} {driver : Hosted.Driver σ}

def Total (policy : RunPolicy) (xs : Actuals) (mem : Memory) :=
  ∀ missing, Pattern c.keys missing → Terminates src root policy missing xs mem

def Time (id : Option String) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (n : Nat) :=
  ∀ ticks, Stops (c.frozen id cfg policy xs mem ticks) ↔ n ≤ ticks.length

theorem frozen_iff :
    Stops (c.frozen id cfg policy xs mem ticks) ↔ Stops (c.run driver cfg policy host xs mem (choose id) ticks) := by
  constructor
  · rintro ⟨o,hs,bs,v,ran⟩
    obtain ⟨s,actual,done⟩ := Mask.realize (driver := driver) (h := host) c.closed ran
    rw [Mask.unmapped done] at actual
    exact ⟨o,hs,bs,(v,host),actual⟩
  · rintro ⟨o,hs,bs,⟨v,last⟩,ran⟩
    obtain ⟨_,log⟩ := hosted_log ran
    obtain ⟨done,_⟩ := Mask.replay c.closed log (Mask.chosen c.closed log)
    exact ⟨o,hs,bs,v,done⟩

theorem turns (hit : id ∈ c.choices) (ok : c.assumptions xs mem)
    (source : Terminates src root policy (c.caseKeys id) xs mem) : ∃ n, c.Time id cfg policy xs mem n := by
  let cert := c.instances id hit
  obtain ⟨_,_,_,p,produced⟩ := source
  rw [c.original.original] at p
  cases p
  have a := Lexical.alignment cert.lexical produced
  obtain ⟨n,_,_,_,time⟩ := cert.duration (cfg := cfg) (cert.accepts a (ok id hit)) produced
  refine ⟨n,fun ticks => ?_⟩
  obtain ⟨short,long⟩ := time ticks
  constructor
  · rintro ⟨_,_,_,_,ran⟩
    apply short
    rw [Instance.prepared cert]
    exact ran
  · intro le
    obtain ⟨_,_,_,ran,_⟩ := long le
    rw [Instance.prepared cert] at ran
    exact ⟨_,_,_,_,ran⟩

end Catalog

end ViveProofs.Scheduling.Admission
