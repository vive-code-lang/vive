-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Progress

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Compiler.Correspondence.Tasks.History (hosted_log)
open Vive.Runtime.Service (RunOptions)
open Interleaving

def Stops (run : Result (Scheduler.Task × σ)) := ∃ stop hs bs w, run = .ok (.returned stop hs bs,w)

/-- A universal stopping threshold. Distinct timestamps allow
    independent host decisions at successive visits. -/
structure Threshold (holds : List Nat → Prop) (n : Nat) : Prop where
  sufficient : ∀ ticks, n ≤ ticks.length → holds ticks
  necessary : ∀ ticks, ticks.Nodup → holds ticks → n ≤ ticks.length

theorem Threshold.unique (left : Threshold holds n) (right : Threshold holds k) : n = k := by
  have l := left.necessary (List.range k) List.nodup_range (right.sufficient (List.range k) (by simp))
  have r := right.necessary (List.range n) List.nodup_range (left.sufficient (List.range n) (by simp))
  simp only [List.length_range] at l r
  omega

def Terminates (src : Result α) (root : String) (policy : RunPolicy)
    (missed : Denials) (args : Actuals) (mem : Memory) :=
  ∃ answer final, Produced src root policy missed args mem answer final

variable {c : Translation src compiled root target nominal selection} {driver : Hosted.Driver σ}

abbrev fixed (mask : Mask) : Votes := fun _ => mask.admit

def Duration (c : Translation src compiled root target nominal selection) (mask : Mask) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (n : Nat) :=
  ∀ ticks, Stops (trial c mask cfg policy xs mem ticks) ↔ n ≤ ticks.length

theorem trial_iff (closed : Closed c.graph) :
    Stops (trial c mask cfg policy xs mem ticks) ↔ Stops (hosted c driver cfg policy host xs mem (fixed mask) ticks) := by
  constructor
  · rintro ⟨o,hs,bs,v,ran⟩
    obtain ⟨s,actual,done⟩ := Mask.realize (driver := driver) (h := host) closed ran
    rw [Mask.unmapped done] at actual
    exact ⟨o,hs,bs,(v,host),actual⟩
  · rintro ⟨o,hs,bs,⟨v,last⟩,ran⟩
    obtain ⟨_,log⟩ := hosted_log ran
    obtain ⟨done,_⟩ := Mask.replay closed log (Mask.chosen closed log)
    exact ⟨o,hs,bs,v,done⟩

theorem Instance.turns (cert : Instance c keys mask) (ok : cert.assumptions xs mem)
    (source : Terminates src root policy keys xs mem) : ∃ n, Duration c mask cfg policy xs mem n := by
  obtain ⟨_,_,_,p,produced⟩ := source
  rw [c.original] at p
  cases p
  have a := Lexical.alignment cert.lexical produced
  obtain ⟨n,_,_,_,time⟩ := cert.duration (cfg := cfg) (cert.accepts a ok) produced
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

theorem Instance.resolves (cert : Instance c keys mask) (inputs : aligned c.lexical.entry.proc xs) (ok : cert.assumptions xs mem)
    (r : Stops (hosted c driver cfg policy host xs mem (fixed mask) ticks)) :
    Terminates src root policy keys xs mem := by
  obtain ⟨_,_,_,⟨_,_⟩,run⟩ := r
  obtain ⟨_,log⟩ := hosted_log run
  obtain ⟨⟨v,_,source,_⟩,_⟩ := Instance.observed cert inputs ok log (Mask.chosen (Mask.closed _ cert.parallel.closed) log)
  exact ⟨v,_,source⟩

end ViveProofs.Scheduling.Admission
