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

abbrev ResultAt (graph : Checked) (worker : CheckedProc) (policy : RunPolicy) (driver : Hosted.Driver σ)
    (cfg : RunOptions) (host : σ) (vote : Nat → Scheduler.Activation → Bool)
    (args : Actuals) (mem : Memory) (answer : Option Packet) (final : Memory) (ticks : List Nat) :=
  let start := Runnable.boot worker (Lexical.arguments worker args) mem
  ∃ slots hs bs w,
    Hosted.run driver graph cfg policy start.1 (start.2,host) ticks vote = .ok (.returned (.returned answer.isSome slots) hs bs,w,host) ∧
      w.memory = final ∧ emitted args.length (resultWidth worker) answer slots ∧ returned args slots

def Runs (graph : Checked) (worker : CheckedProc) (policy : RunPolicy) (driver : Hosted.Driver σ)
    (cfg : RunOptions) (host : σ) (vote : Nat → Scheduler.Activation → Bool)
    (args : Actuals) (mem : Memory) (answer : Option Packet) (final : Memory) :=
  aligned worker args ∧ ∃ ticks, ResultAt graph worker policy driver cfg host vote args mem answer final ticks

abbrev Executes (c : Translation src compiled root target nominal selection) (policy : RunPolicy) (driver : Hosted.Driver σ) :=
  Runs c.graph c.lexical.entry.proc policy driver

theorem Mask.unmapped {mask : Mask} {t : Scheduler.Task} (done : mask.task t = .returned out hs bs) :
    t = .returned out hs bs := by cases t <;> cases done; rfl

namespace Instance
variable {c : Translation src compiled root target nominal selection} {mask : Mask} {driver : Hosted.Driver σ}
variable (cert : Instance c keys mask) (ok : cert.assumptions xs mem)

include cert ok in
/-- A fixed admission has a witness using consecutive turns,
    so distinct dynamic decisions can be assigned timestamps. -/
theorem consecutive (source : Produced src root policy keys xs mem value final) :
    aligned c.lexical.entry.proc xs ∧ ∃ n, ResultAt c.graph c.lexical.entry.proc policy driver cfg host
      (fun _ => mask.admit) xs mem value final (List.range n) := by
  simp only [Produced,c.original,Except.ok.injEq,exists_eq_left'] at source
  have align : aligned cert.proc xs := Lexical.alignment cert.lexical source
  obtain ⟨n,slots,words,views,time⟩ := cert.duration (cfg := cfg) (cert.accepts align ok) source
  obtain ⟨hs,bs,w,run,memory⟩ := (time (List.range n)).2 (by simp)
  rw [prepared cert] at run
  obtain ⟨t,actual,done⟩ := Mask.realize (driver := driver) (h := host) (mask.closed cert.parallel.closed) run
  rw [Mask.unmapped done] at actual
  rw [worker cert,Mask.fits] at align
  rw [worker cert,Mask.width] at words
  exact ⟨align,n,slots,hs,bs,w,actual,memory,words,views⟩

include cert ok in
/-- A static launch policy can be chosen independently for each
    observed worker. Its source result occurs exactly when the
    actual host scheduler returns that result and memory. -/
theorem fixed_iff :
    Produced src root policy keys xs mem value final ↔
      Executes c policy driver cfg host (fun _ => mask.admit) xs mem value final := by
  constructor
  · intro source
    obtain ⟨fits,n,run⟩ := consecutive (driver := driver) (cfg := cfg) (host := host) cert ok source
    exact ⟨fits,List.range n,run⟩
  · rintro ⟨align,ticks,slots,hs,bs,w,run,memory,words,views⟩
    simp only [Produced,c.original,Except.ok.injEq,exists_eq_left']
    apply (cert.all_schedules (cfg := cfg) ok).mpr
    obtain ⟨_,record⟩ := hosted_log run
    have local_ := mask.closed cert.parallel.closed
    obtain ⟨mapped,_⟩ := Mask.replay local_ record (Mask.chosen local_ record)
    refine ⟨by rwa [worker cert,Mask.fits],ticks,slots,hs,bs,w,?_,memory,by rwa [worker cert,Mask.width],views⟩
    rw [prepared cert]
    exact mapped

end Instance

end ViveProofs.Scheduling.Admission
