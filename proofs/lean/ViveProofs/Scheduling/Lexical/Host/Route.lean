-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Execute

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)
open Interleaving

/-- The public callable may select the serial machine directly.
    Otherwise its workers must admit a serial replay. -/
inductive Route (graph : Checked) (target : String) where
  | plain (serial : graph.procs.any Capabilities.usesSchedule = false)
  | scheduled (active : graph.procs.any Capabilities.usesSchedule)
      (group : Interference.Certificate (Vive.Compiler.Inspect.declarations graph) graph target)
      (replay : Serial.replayable graph)

def route (graph : Checked) (target : String) : Result (Route graph target) := do
  if active : graph.procs.any Capabilities.usesSchedule then
    let group ← Interference.certify (Vive.Compiler.Inspect.declarations graph) graph target
    if replay : Serial.replayable graph then return .scheduled active group replay
    throw "the selected workers lack a serial replay proof"
  else return .plain (Bool.eq_false_iff.mpr active)

variable (c : Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate program graph name target [] false nominal layout)
    (r : Route graph target)

include r in
theorem invokedRoot_iff (domain : Domains nominal c.entry.defn.decl xs) (valid : Capabilities.checkCallableRoot graph c.entry.proc.decl.name = .ok ())
    (apart : Hosted.ExclusiveArgs graph.records c.entry.proc (arguments c.entry.proc xs)) :
    (program.serial policy).produces name xs mem value final ↔ invokes graph c.entry.proc policy xs mem value final layout := by
  cases r with
  | plain no => rw [serial_iff c domain]; unfold invokes; simp only [ordinary no]; rfl
  | scheduled _ group replay =>
    let proof : Certificate program graph name target [] nominal layout := ⟨c,group,replay⟩
    exact proof.callableRoot_iff (requirements.mpr ⟨domain,proof.separate (mem := mem) apart⟩) (fun _ => valid)

include r in
theorem invoked_iff (domain : Domains nominal c.entry.defn.decl xs) (valid : Capabilities.checkCallable graph = .ok ())
    (apart : Hosted.ExclusiveArgs graph.records c.entry.proc (arguments c.entry.proc xs)) :
    (program.serial policy).produces name xs mem value final ↔ invokes graph c.entry.proc policy xs mem value final layout := by
  exact invokedRoot_iff c r domain (Capabilities.checkCallableRoot_valid valid) apart

include r in
private theorem serial (domain : Domains nominal c.entry.defn.decl xs) (apart : Hosted.ExclusiveArgs graph.records c.entry.proc (arguments c.entry.proc xs))
    (types : aligned c.entry.proc xs)
    (run : Scheduler.callable graph c.entry.proc (arguments c.entry.proc xs) policy fuel mem = .ok (out,final)) :
    ∃ n, Machine.exec graph policy n (Machine.frame c.entry.proc (arguments c.entry.proc xs)) [] mem = .ok (out,final) := by
  cases r with
  | plain no => rw [ordinary no] at run; exact ⟨_,run⟩
  | scheduled active group replay =>
    let proof : Certificate program graph name target [] nominal layout := ⟨c,group,replay⟩
    have ok : proof.input xs mem := proof.accepts types (requirements.mpr ⟨domain,proof.separate (mem := mem) apart⟩)
    simp only [Scheduler.callable,Scheduler.Engine.run,active,↓reduceIte,pure_bind] at run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨_,exec,eq⟩ := Result.bind_ok run
    obtain ⟨stop,hs,bs,w,ran,rfl⟩ := Schedule.executed_iff.mp exec
    cases eq
    exact (proof.equivalent (cfg := {}) ok).mpr ⟨_,hs,bs,w,ran,rfl⟩

include r in
theorem backward (domain : Domains nominal c.entry.defn.decl xs) (apart : Hosted.ExclusiveArgs graph.records c.entry.proc (arguments c.entry.proc xs))
    (types : aligned c.entry.proc xs)
    (run : Scheduler.callable graph c.entry.proc (arguments c.entry.proc xs) policy fuel mem = .ok (out,final)) :
    ∃ v slots, (program.serial policy).produces name xs mem v final ∧ out = .returned (layout.flag v) slots ∧
      layout.exposed c.entry.profile.arity (layout.width c.entry.profile.result) v slots := by
  obtain ⟨_,done⟩ := serial c r domain apart types run
  obtain ⟨v,slots,h,_,st,emitted_,_⟩ := serial_back c domain types
    (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) done)
  exact ⟨v,slots,h,st,emitted_.1⟩

end ViveProofs.Scheduling.Lexical.Host
