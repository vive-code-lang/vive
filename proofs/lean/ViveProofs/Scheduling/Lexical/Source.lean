-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Execute

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Expressions
open ViveProofs.Concurrency

/-- The three Reference entry points for the selected root. -/
inductive Runner where
  | schedule (cfg : RunOptions)
  | execute (cfg : RunOptions)
  | callable

def result (r : Runner) (graph : Checked) (q : CheckedProc) (policy : RunPolicy) (xs : Actuals) (mem : Memory)
    (v : Option Packet) (final : Memory) :=
  match r with
  | .schedule cfg => emits graph q cfg policy xs mem v final
  | .execute cfg => executes graph q cfg policy xs mem v final
  | .callable => invokes graph q policy xs mem v final

def Compiled (runner : Runner) (compiled : Result Checked) (target : String) (xs : Actuals) (policy : RunPolicy)
    (mem : Memory) (v : Option Packet) (final : Memory) :=
  ∃ input graph names q, compiled = .ok input ∧ input.prepareRoots target = .ok (graph,names) ∧
    graph.findProc? target = some q ∧ result runner graph q policy xs mem v final

structure Verified (src : Result Vive.Surface.Frontend) (compiled : Result Checked) (name target : String) where
  origin : Views.Certificate src compiled name target
  scope : Certificate (Borrowed.Program.ofModule origin.front.checked) origin.graph name target
  allowed : origin.graph.procs.any Capabilities.usesSchedule → Capabilities.checkCallable origin.graph = .ok ()

private def check (c : Views.Certificate src compiled name target) : Result (Verified src compiled name target) := do
  let scope ← connect c.lexical
  if ok : c.graph.procs.any Capabilities.usesSchedule then
    match h : Capabilities.checkCallable c.graph with
    | .error why => throw why
    | .ok _ => return ⟨c,scope,fun _ => h⟩
  else return ⟨c,scope,fun used => (ok used).elim⟩

abbrev Text (text name : String) (target := name) := Verified (resolveText text) (Vive.Compiler.fromSource text) name target
abbrev Files (files : Vive.Source.Files) (name : String) (target := name) :=
  Verified (resolveFiles files) (Vive.Compiler.fromFiles files) name target

def certifyText (text name : String) (target := name) : Result (Text text name target) :=
  Views.certifyText text name target >>= check

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) : Result (Files files name target) :=
  Views.certifyFiles files name target >>= check

private def independent : Interference.Plan p names → Bool
  | .partitioned .. => false
  | _ => true

def Verified.unrestricted (c : Verified src compiled name target) := independent c.scope.parallel.plan

theorem Verified.any_memory (c : Verified src compiled name target) (ok : c.unrestricted) :
    c.scope.memory xs mem := by
  unfold unrestricted at ok
  unfold Certificate.memory
  cases eq : c.scope.parallel.plan <;> simp [eq,independent,Interference.Plan.input] at *

theorem Verified.produces_iff (c : Verified src compiled name target) (m : c.scope.memory xs mem) :
    Views.SourceProduces (Borrowed.Program.resolved src) name xs policy mem value final ↔
      Compiled runner compiled target xs policy mem value final := by
  have present := c.scope.lexical.selected
  simp at present
  have h : ((Borrowed.Program.ofModule c.origin.front.checked).serial policy).produces name xs mem value final ↔
      result runner c.origin.graph c.scope.proc policy xs mem value final := by
    cases runner with
    | schedule => exact c.scope.all_schedules m
    | execute => exact c.scope.executes_iff m
    | callable => exact c.scope.callable_iff m c.allowed
  simpa [Views.SourceProduces,Compiled,c.origin.original,c.origin.built,c.origin.selected,present] using h

theorem Verified.evaluates_iff (c : Verified src compiled name target) (m : c.scope.memory xs mem) :
    Views.Evaluated (Borrowed.Program.resolved src) name xs policy mem value final ↔
      Compiled runner compiled target xs policy mem value final :=
  (c.origin.evaluate_iff.trans c.origin.emits_iff.symm).trans (c.produces_iff m)

theorem files_iff (c : Files files name target) (m : c.scope.memory xs mem) :
    Views.SourceProduces (Borrowed.Program.fromFiles files) name xs policy mem value final ↔
      Compiled runner (Vive.Compiler.fromFiles files) target xs policy mem value final := c.produces_iff m

theorem text_iff (c : Text text name target) (m : c.scope.memory xs mem) :
    Views.SourceProduces (Borrowed.Program.fromText text) name xs policy mem value final ↔
      Compiled runner (Vive.Compiler.fromSource text) target xs policy mem value final := c.produces_iff m

end ViveProofs.Scheduling.Lexical
