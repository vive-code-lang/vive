-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Domain
import ViveProofs.Concurrency.Serial
import ViveProofs.Expressions.Views
import Vive.Compiler.Inspect

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (resultWidth Packet Denials Encoding)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals callArgs)
open ViveProofs.Concurrency
open Vive.Runtime.Service (RunOptions)

/-- Independent checks of the authored program and of the ability
    to reorder the selected workers. Both name the same entry of
    the graph selected for this invocation. -/
structure Certificate (program : Vive.Compiler.Correspondence.Lexical.Borrowed.Program) (graph : Checked) (name target : String) (denials : Denials := []) (nominal := false) (layout := Encoding.packet) where
  lexical : Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate program graph name target denials false nominal layout
  parallel : Interference.Certificate (Vive.Compiler.Inspect.declarations graph) graph target
  replay : Serial.replayable graph

def connect (c : Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate p g name target denials false nominal layout) :
    Result (Certificate p g name target denials nominal layout) := do
  let parallel ← Interference.certify (Vive.Compiler.Inspect.declarations g) g target
  if ok : Serial.replayable g then return ⟨c,parallel,ok⟩
  throw "the selected workers lack a serial replay proof"

def arguments (q : CheckedProc) (xs : Actuals) := callArgs xs (resultWidth q)

def entry (p : Checked) (q : CheckedProc) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) :=
  Interference.Source.entry p cfg policy q (arguments q xs) mem

namespace Certificate
variable (c : Certificate src p name target denials nominal layout)

abbrev proc := c.lexical.entry.proc

theorem same : c.parallel.scope.proc = c.proc := Option.some.inj (c.parallel.scope.resolved.symm.trans c.lexical.selected)

def input (xs : Actuals) (mem : Memory) :=
  requires nominal c.lexical.entry.defn.decl xs (c.parallel.input (arguments c.proc xs) mem)

theorem connection (args : c.input xs mem) : Interference.Connection (entry p c.proc cfg policy xs mem) := by
  have ready := c.parallel.connection (cfg := cfg) (policy := policy) (requirements.mp args).2
  rw [c.same] at ready
  exact ready

theorem equivalent (args : c.input xs mem) :
    (∃ fuel, Machine.exec p policy fuel (Machine.frame c.proc (arguments c.proc xs)) [] mem = .ok (stop,final)) ↔
      ∃ ticks held banks w, (entry p c.proc cfg policy xs mem).run ticks = .ok (.returned stop held banks,w) ∧ w.memory = final := by
  have iff_ := Serial.equivalent (policy := policy) (cfg := cfg) (result_ := stop) (endMem := final) c.parallel (requirements.mp args).2 c.replay
  rw [c.same] at iff_
  exact iff_

end Certificate

end ViveProofs.Scheduling.Lexical
