-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Route
import ViveProofs.HostEntry
import ViveProofs.Scheduling.Admission.Origin

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open ViveProofs.Scheduling.Admission (Origin)
open ViveProofs.HostEntry (Prepared)
open Vive.Compiler.Correspondence.Lexical (resolveText resolveFiles Encoding)

variable {α : Type} [Origin α]

/-- The lexical derivation targets the graph selected by the
    public reference runner, including its specialized callees. -/
structure Certificate (src : Result α) (compiled : Result Checked) (name target : String) (nominal := false) (layout := Encoding.packet) where
  original : α
  resolved : src = .ok original
  input : Checked
  built : compiled = .ok input
  graph : Checked
  lexical : Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate (Origin.program original) graph name target [] false nominal layout
  prepared : Prepared input target graph lexical.entry.proc
  route : Route graph target

def selectedNames (p : Checked) (target : String) : Result (List (ProcInstance × String)) := do
  let all ← KeyLower.concreteInstances p target
  return (← KeyLower.ConcreteImage.build p target all (← KeyLower.requests p all)).named

def certify (src : Result α) (compiled : Result Checked) (name : String) (target := name) (nominal := false)
    (layout := Encoding.packet) : Result (Certificate src compiled name target nominal layout) :=
  match src with
  | .error why => .error why
  | .ok original =>
    match compiled with
    | .error why => .error why
    | .ok input =>
      match made : prepareHostEntry input target with
      | .error why => .error why
      | .ok entry => do
        let root ← Origin.check original entry.program (← selectedNames input target) name target [] nominal layout
        have prep := Prepared.checked made
        have same := Option.some.inj (prep.resolved.symm.trans root.selected)
        return ⟨original,rfl,input,rfl,entry.program,root,same ▸ prep,← route entry.program target⟩

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) (nominal := false) :=
  certify (resolveFiles files) (Vive.Compiler.fromFiles files) name target nominal

def certifyText (text name : String) (target := name) (nominal := false) :=
  certify (resolveText text) (Vive.Compiler.fromSource text) name target nominal

end ViveProofs.Scheduling.Lexical.Host
