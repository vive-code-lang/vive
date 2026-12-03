-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Confluence.Plan

/-! # Schedule independence of a public host observation

    The host assigns separate regions to supplied byte views. A static
    worker certificate therefore applies to every argument frame the
    public binder constructs. The first returned report determines the
    final memory under all sufficiently long schedules. -/
namespace ViveProofs.HostEntry.Confluence
open Vive.Core Reference Interleaving
open Vive.Compiler
open ViveProofs.Concurrency

private theorem executed (requested : graph.procs.any Capabilities.usesSchedule)
    (call : Scheduler.callable graph q args policy fuel m = .ok (stop,final)) :
    ∃ hs bs w, (Interference.Source.entry graph {} policy q args m).run (List.range fuel) =
      .ok (.returned stop hs bs,w) ∧ w.memory = final := by
  unfold Scheduler.callable at call
  simp only [requested,Bool.not_true,Bool.false_eq_true,if_false] at call
  obtain ⟨_,_,rest⟩ := Result.bind_ok call
  obtain ⟨_,_,rest⟩ := Result.bind_ok rest
  obtain ⟨out,ran,done⟩ := Result.bind_ok rest
  cases done
  obtain ⟨_,hs,bs,w,took,rfl⟩ := Schedule.executed_iff.mp ran
  exact ⟨hs,bs,w,took,rfl⟩

private theorem callable (c : Workers src g name) (valid : c.input args m)
    (route : g.procs.any Capabilities.usesSchedule ∨ Serial.replayable g)
    (call : Scheduler.callable g c.proc args policy fuel m = .ok (stop,final)) :
    ∃ hs bs w, (Interference.Source.entry g {} policy c.proc args m).run (List.range fuel) =
      .ok (.returned stop hs bs,w) ∧ w.memory = final := by
  by_cases use_ : g.procs.any Capabilities.usesSchedule
  · exact executed use_ call
  · cases c with
    | full _ e => contradiction
    | ordinary c =>
      have serial : Machine.exec g policy fuel (Machine.frame c.scope.proc args) [] m = .ok (stop,final) := by
        simpa [Scheduler.callable,use_,Workers.proc] using call
      exact Serial.scheduled (route.resolve_left use_) c.scope.resolved (c.connection valid) serial

def Behavior (s : Selection p name) (inputs : List HostInput) (fuel : Nat) (policy : RunPolicy)
    (report : RunReport) (regions : Array ByteArray) :=
  let graph := s.lowered.declineAssembly
  let q := s.workers.proc
  ∃ args m stop final, Initial graph q.decl inputs args m ∧ Reported graph q.decl stop final report regions ∧
    let entry := Interference.Source.entry graph {} policy q args m
    let cost := entry.time (List.range fuel)
    cost ≤ fuel ∧ ∀ ticks,
      (∀ {result_ hs bs w}, entry.run ticks = .ok (.returned result_ hs bs,w) → cost ≤ ticks.length) ∧
      (cost ≤ ticks.length → ∃ hs bs w, entry.run ticks = .ok (.returned stop hs bs,w) ∧ w.memory = final)

theorem Selection.observed (s : Selection p name) (forms : HostProducts p.records)
    (done : runHostObserved p name xs fuel policy = .ok (report,regions)) :
    Behavior s xs fuel policy report regions := by
  obtain ⟨graph,proc,prep,args,m,stop,final,bound,ran,seen⟩ := observed_iff.mp done
  obtain ⟨other,lower,rfl⟩ := prep.specialized
  cases Except.ok.inj (lower.symm.trans s.chosen)
  cases Option.some.inj (prep.resolved.symm.trans s.workers.resolved)
  obtain ⟨_,types⟩ := s.typed
  have valid : s.workers.input args m := Workers.accepted bound types (forms.lowered s.chosen)
  obtain ⟨hs,bs,w,run,rfl⟩ := callable s.workers valid s.route ran
  have all := s.workers.complete valid run
  exact ⟨args,m,stop,w.memory,bound,seen,by simpa using (all _).1 run,all⟩

theorem Selection.files {files : Vive.Source.Files} (s : Selection p name) (compiled : Vive.Compiler.fromFiles files = .ok p)
    (done : runHostObserved p name xs fuel policy = .ok (report,regions)) : Behavior s xs fuel policy report regions :=
  s.observed (file_products compiled) done

theorem Selection.source {source : String} (s : Selection p name) (compiled : Vive.Compiler.fromSource source = .ok p)
    (done : runHostObserved p name xs fuel policy = .ok (report,regions)) : Behavior s xs fuel policy report regions :=
  s.observed (source_products compiled) done

private theorem restore (c : Workers src g name) (valid : c.input args m)
    (route : g.procs.any Capabilities.usesSchedule ∨ Serial.replayable g) (caps : Capabilities.checkCallable g = .ok ())
    (first : (Interference.Source.entry g {} policy c.proc args m).run ticks = .ok (.returned stop hs bs,w)) :
    let time := (Interference.Source.entry g {} policy c.proc args m).time ticks
    ∃ fuel, 4*fuel ≤ 5*time ∧ Scheduler.callable g c.proc args policy fuel m = .ok (stop,w.memory) := by
  let time := (Interference.Source.entry g {} policy c.proc args m).time ticks
  by_cases selected : g.procs.any Capabilities.usesSchedule
  · obtain ⟨hs,bs,z,run,mem⟩ := (c.complete valid first (List.range time)).2 (by simp [time])
    have permit : Scheduler.execute g c.proc args (Runnable.grants c.proc) {} policy time m =
        .ok (Scheduler.report stop hs bs z) := Schedule.executed_iff.mpr ⟨_,_,_,_,run,rfl⟩
    refine ⟨time,Nat.mul_le_mul_right _ (by decide),?_⟩
    unfold Runnable.grants at permit
    simp [Scheduler.callable,selected,caps,permit,Scheduler.report,mem,bind,Except.bind,pure,Except.pure]
  · cases c with
    | full _ e => contradiction
    | ordinary c =>
      obtain ⟨n,budget,run⟩ := Serial.serialize (route.resolve_left selected) c.closed c.scope.resolved (c.connection valid) first
      exact ⟨n,by simp only [Workers.proc]; omega,by simpa [Scheduler.callable,selected,Workers.proc] using run⟩

/-- A completed scheduler observation also has a host execution. The
    public runner needs at most 5/4 of the elapsed turns in fuel. -/
theorem Selection.realizes (s : Selection p name) (forms : HostProducts p.records)
    (prep : Prepared p name s.lowered.declineAssembly s.workers.proc)
    (initial : Initial s.lowered.declineAssembly s.workers.proc.decl xs args m)
    (first : (Interference.Source.entry s.lowered.declineAssembly {} policy s.workers.proc args m).run ticks =
      .ok (.returned stop hs bs,w))
    (result : Reported s.lowered.declineAssembly s.workers.proc.decl stop w.memory report regions) :
    let time := (Interference.Source.entry s.lowered.declineAssembly {} policy s.workers.proc args m).time ticks
    ∃ fuel, 4*fuel ≤ 5*time ∧ runHostObserved p name xs fuel policy = .ok (report,regions) := by
  obtain ⟨_,types⟩ := s.typed
  have supplied : s.workers.input args m := Workers.accepted initial types (forms.lowered s.chosen)
  obtain ⟨fuel,le,run⟩ := restore s.workers supplied s.route prep.capabilities first
  exact ⟨fuel,le,prep.invokes.mpr ⟨args,m,stop,w.memory,initial,run,result⟩⟩

/-- Existential scheduler execution with the public argument binding
    and observation function. -/
def Possible (s : Selection p name) (inputs : List HostInput) (policy : RunPolicy)
    (report : RunReport) (regions : Array ByteArray) :=
  let graph := s.lowered.declineAssembly
  let proc := s.workers.proc
  Prepared p name graph proc ∧ ∃ args m ticks result_ hs bs w,
    Initial graph proc.decl inputs args m ∧
    (Interference.Source.entry graph {} policy proc args m).run ticks = .ok (.returned result_ hs bs,w) ∧
    Reported graph proc.decl result_ w.memory report regions

theorem Selection.equivalent (s : Selection p name) (forms : HostProducts p.records) :
    (∃ fuel, runHostObserved p name xs fuel policy = .ok (report,regions)) ↔ Possible s xs policy report regions := by
  constructor
  · rintro ⟨_,done⟩
    obtain ⟨graph,proc,prep,args,m,stop,final,bound,ran,seen⟩ := observed_iff.mp done
    obtain ⟨other,lower,rfl⟩ := prep.specialized
    cases Except.ok.inj (lower.symm.trans s.chosen)
    cases Option.some.inj (prep.resolved.symm.trans s.workers.resolved)
    obtain ⟨_,types⟩ := s.typed
    have supplied : s.workers.input args m := Workers.accepted bound types (forms.lowered s.chosen)
    obtain ⟨hs,bs,w,run,rfl⟩ := callable s.workers supplied s.route ran
    exact ⟨prep,args,m,_,stop,hs,bs,w,bound,run,seen⟩
  · rintro ⟨prep,_,_,_,_,_,_,_,initial,run,result⟩
    obtain ⟨fuel,_,call⟩ := s.realizes forms prep initial run result
    exact ⟨fuel,call⟩

theorem Selection.file_iff {files : Vive.Source.Files} (s : Selection p name) (compiled : Vive.Compiler.fromFiles files = .ok p) :
    (∃ fuel, runHostObserved p name xs fuel policy = .ok (report,regions)) ↔ Possible s xs policy report regions :=
  s.equivalent (file_products compiled)

end ViveProofs.HostEntry.Confluence
