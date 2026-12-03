-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference
import ViveProofs.Concurrency.Serial.Left
import ViveProofs.HostEntry
import ViveProofs.HostEntry.Separation
import Vive.Compiler.Inspect

/-! # Schedule independence of a public host observation

    The host assigns separate regions to supplied byte views. A static
    worker certificate therefore applies to every argument frame the
    public binder constructs. The first returned report determines the
    final memory under all sufficiently long schedules. -/
namespace ViveProofs.HostEntry.Confluence
open Vive.Core Reference Interleaving
open Vive.Compiler
open ViveProofs.Concurrency

theorem input {c : Interference.Certificate src graph name} (bound : Initial graph c.scope.proc.decl values slots m)
    (types : Typing.WellTyped graph name notes) (forms : HostProducts graph.records) : c.input slots m := by
  refine ⟨bound.typed forms types c.scope.resolved,?_⟩
  cases c.plan <;> try trivial
  refine ⟨bound.exclusive,Interference.Occupied.host ?_⟩
  obtain ⟨_,_,rfl⟩ := bound
  rfl

structure Selection (p : Checked) (name : String) where
  lowered : Checked
  chosen : lowerKeys p name = .ok lowered
  route : lowered.declineAssembly.procs.any Capabilities.usesSchedule ∨ Serial.replayable lowered.declineAssembly
  typed : ∃ notes, Typing.WellTyped lowered.declineAssembly name notes
  workers : Interference.Certificate (Inspect.declarations lowered.declineAssembly) lowered.declineAssembly name

def select (p : Checked) (name : String) : Result (Selection p name) :=
  match h : lowerKeys p name with
  | .error why => .error why
  | .ok lowered => do
    let graph := lowered.declineAssembly
    if route : graph.procs.any Capabilities.usesSchedule ∨ Serial.replayable graph then
      let types ← (Typing.certify graph name).mapError reprStr
      let workers ← Interference.certify (Inspect.declarations graph) graph name
      return ⟨lowered,h,route,⟨types.val,types.property⟩,workers⟩
    throw "the serial entry lacks a replayable dispatch site"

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

private theorem callable (c : Interference.Certificate src g name) (valid : c.input args m)
    (route : g.procs.any Capabilities.usesSchedule ∨ Serial.replayable g)
    (call : Scheduler.callable g c.scope.proc args policy fuel m = .ok (stop,final)) :
    ∃ hs bs w, (Interference.Source.entry g {} policy c.scope.proc args m).run (List.range fuel) =
      .ok (.returned stop hs bs,w) ∧ w.memory = final := by
  by_cases use_ : g.procs.any Capabilities.usesSchedule
  · exact executed use_ call
  · have serial : Machine.exec g policy fuel (Machine.frame c.scope.proc args) [] m = .ok (stop,final) := by
      simpa [Scheduler.callable,use_] using call
    exact Serial.scheduled (route.resolve_left use_) c.scope.resolved (c.connection valid) serial

def Behavior (s : Selection p name) (inputs : List HostInput) (fuel : Nat) (policy : RunPolicy)
    (report : RunReport) (regions : Array ByteArray) :=
  let graph := s.lowered.declineAssembly
  let q := s.workers.scope.proc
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
  cases Option.some.inj (prep.resolved.symm.trans s.workers.scope.resolved)
  obtain ⟨_,types⟩ := s.typed
  have valid : s.workers.input args m := input bound types (forms.lowered s.chosen)
  obtain ⟨hs,bs,w,run,rfl⟩ := callable s.workers valid s.route ran
  have all := s.workers.complete valid run
  exact ⟨args,m,stop,w.memory,bound,seen,by simpa using (all _).1 run,all⟩

theorem Selection.files {files : Vive.Source.Files} (s : Selection p name) (compiled : Vive.Compiler.fromFiles files = .ok p)
    (done : runHostObserved p name xs fuel policy = .ok (report,regions)) : Behavior s xs fuel policy report regions :=
  s.observed (file_products compiled) done

theorem Selection.source {source : String} (s : Selection p name) (compiled : Vive.Compiler.fromSource source = .ok p)
    (done : runHostObserved p name xs fuel policy = .ok (report,regions)) : Behavior s xs fuel policy report regions :=
  s.observed (source_products compiled) done

end ViveProofs.HostEntry.Confluence
