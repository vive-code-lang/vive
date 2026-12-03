-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Route
import ViveProofs.HostEntry
import ViveProofs.Scheduling.Admission.Origin

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open ViveProofs.Scheduling.Admission (Origin)
open ViveProofs.HostEntry (Prepared)
open Vive.Compiler.Correspondence.Lexical (resolveText resolveFiles)

variable {α : Type} [Origin α]

/-- The lexical derivation targets the graph selected by the
    public reference runner, including its specialized callees. -/
structure Certificate (src : Result α) (compiled : Result Checked) (name target : String) where
  original : α
  resolved : src = .ok original
  input : Checked
  built : compiled = .ok input
  graph : Checked
  lexical : Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate (Origin.program original) graph name target
  prepared : Prepared input target graph lexical.entry.proc
  route : Route graph target

private def names (p : Checked) (target : String) : Result (List (ProcInstance × String)) := do
  let all ← KeyLower.concreteInstances p target
  return (← KeyLower.ConcreteImage.build p target all (← KeyLower.requests p all)).named

def certify (src : Result α) (compiled : Result Checked) (name : String) (target := name) :
    Result (Certificate src compiled name target) :=
  match res : src with
  | .error why => .error why
  | .ok original =>
    match built : compiled with
    | .error why => .error why
    | .ok input =>
      match made : prepareHostEntry input target with
      | .error why => .error why
      | .ok entry => do
        let root ← Origin.check original entry.program (← names input target) name target []
        have prep := Prepared.checked made
        have same := Option.some.inj (prep.resolved.symm.trans root.selected)
        return ⟨original,rfl,input,rfl,entry.program,root,same ▸ prep,← route entry.program target⟩

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) :=
  certify (resolveFiles files) (Vive.Compiler.fromFiles files) name target

def certifyText (text name : String) (target := name) :=
  certify (resolveText text) (Vive.Compiler.fromSource text) name target

end ViveProofs.Scheduling.Lexical.Host
