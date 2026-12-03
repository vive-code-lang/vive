-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Outcome
import ViveProofs.Scheduling.Admission.Events
import ViveProofs.Scheduling.Admission.Reflect
import ViveProofs.Scheduling.Lexical.Execute

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open Vive.Compiler.Correspondence.Tasks.History (hosted_log)
open ViveProofs.Expressions
open Vive.Runtime.Service (RunOptions)
open Interleaving

def Runs (graph : Checked) (worker : CheckedProc) (policy : RunPolicy) (driver : Hosted.Driver σ)
    (cfg : RunOptions) (host : σ) (vote : Nat → Scheduler.Activation → Bool)
    (args : Actuals) (mem : Memory) (answer : Option Packet) (final : Memory) :=
  let start := Runnable.boot worker (Lexical.arguments worker args) mem
  aligned worker args ∧ ∃ ticks slots hs bs w,
    Hosted.run driver graph cfg policy start.1 (start.2,host) ticks vote = .ok (.returned (.returned answer.isSome slots) hs bs,w,host) ∧
      w.memory = final ∧ emitted args.length (resultWidth worker) answer slots ∧ returned args slots

abbrev Executes (c : Translation src compiled root target nominal) (policy : RunPolicy) (driver : Hosted.Driver σ) :=
  Runs c.graph c.lexical.entry.proc policy driver

theorem Mask.unmapped {mask : Mask} {t : Scheduler.Task} (done : mask.task t = .returned out hs bs) :
    t = .returned out hs bs := by cases t <;> cases done; rfl

namespace Instance
variable {c : Translation src compiled root target nominal} {mask : Mask} {driver : Hosted.Driver σ}
variable (cert : Instance c keys mask) (ok : cert.assumptions xs mem)

include cert ok in
/-- A static launch policy can be chosen independently for each
    observed worker. Its source result occurs exactly when the
    actual host scheduler returns that result and memory. -/
theorem fixed_iff :
    Produced src root policy keys xs mem value final ↔
      Executes c policy driver cfg host (fun _ => mask.admit) xs mem value final := by
  simp only [Produced,c.original,Except.ok.injEq,exists_eq_left']
  have h := cert.all_schedules (cfg := cfg) (policy := policy) (value := value) (final := final) ok
  rw [h]
  constructor
  · rintro ⟨align,ticks,slots,hs,bs,w,run,memory,words,views⟩
    rw [prepared cert] at run
    obtain ⟨t,actual,done⟩ := Mask.realize (driver := driver) (h := host) (mask.closed cert.parallel.closed) run
    rw [Mask.unmapped done] at actual
    rw [worker cert,Mask.fits] at align
    rw [worker cert,Mask.width] at words
    exact ⟨align,ticks,slots,hs,bs,w,actual,memory,words,views⟩
  · rintro ⟨align,ticks,slots,hs,bs,w,run,memory,words,views⟩
    obtain ⟨_,record⟩ := hosted_log run
    have local_ := mask.closed cert.parallel.closed
    obtain ⟨mapped,_⟩ := Mask.replay local_ record (Mask.chosen local_ record)
    refine ⟨by rwa [worker cert,Mask.fits],ticks,slots,hs,bs,w,?_,memory,by rwa [worker cert,Mask.width],views⟩
    rw [prepared cert]
    exact mapped

end Instance

end ViveProofs.Scheduling.Admission
