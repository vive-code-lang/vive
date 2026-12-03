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

/-- A single host preparation can serve multiple source readers.
    Its failure is already the final host diagnostic. -/
structure Target (input : Checked) (name : String) where
  graph : Checked
  proc : CheckedProc
  prepared : Prepared input name graph proc
  names : Result Vive.Compiler.Correspondence.Selection.Names

def prepare (input : Checked) (name : String) : Result (Target input name) :=
  match ok : prepareHostEntry input name with
  | .error why => .error why
  | .ok entry => .ok ⟨entry.program,entry.proc,Prepared.checked ok,selectedNames input name⟩

theorem unavailable (failed : prepare input name = .error why) :
    runHostObserved input name args n policy = .error why := by
  unfold prepare at failed
  split at failed
  · rename_i made; cases failed; unfold runHostObserved; rw [made]; rfl
  · cases failed

def check (t : Target input target) (src : Result α) (name : String) (nominal := false) (layout := Encoding.packet) :
    Result (Certificate src (.ok input) name target nominal layout) :=
  match src with
  | .error why => .error why
  | .ok original => do
    let root ← Origin.check original t.graph (← t.names) name target [] nominal layout input
    have same := Option.some.inj (t.prepared.resolved.symm.trans root.selected)
    return ⟨original,rfl,input,rfl,t.graph,root,same ▸ t.prepared,← route t.graph target⟩

def certify (src : Result α) (compiled : Result Checked) (name : String) (target := name) (nominal := false)
    (layout := Encoding.packet) : Result (Certificate src compiled name target nominal layout) :=
  match src,compiled with
  | .error why,_ | _,.error why => .error why
  | .ok a,.ok input => do
    check (← prepare input target) (.ok a) name nominal layout

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) (nominal := false) :=
  certify (resolveFiles files) (Vive.Compiler.fromFiles files) name target nominal

def certifyText (text name : String) (target := name) (nominal := false) :=
  certify (resolveText text) (Vive.Compiler.fromSource text) name target nominal

end ViveProofs.Scheduling.Lexical.Host
