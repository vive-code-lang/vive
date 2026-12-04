-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Packages.Execution
import ViveProofs.Scheduling.Admission.Dynamic.Certificate
import ViveProofs.Scheduling.Admission.Memory
import ViveProofs.Scheduling.Lexical.Host.Layout.Retained

/-! Task scheduling and public host calls from package documents.
    The source consumes the manifest, local texts and dependency
    archives. The linked image supplies the actual callable. -/
namespace ViveProofs.Scheduling.Manifest
open Vive.Core (Checked Result HostInput RunPolicy runHostObserved)
open ViveProofs.Expressions.Packages (Text Meaning)
open Vive.Compiler.Package (link)
open Admission (Origin HostResult SourceResult)
open Lexical.Host (accepted)

instance : Origin Meaning where
  program := Meaning.program
  parent m name := Origin.parent m.catalog name
  reader m linked names := .ok (m.verifier,m.symbols linked names)

instance : Lexical.Host.Layout.Interface Meaning := ⟨Meaning.catalog⟩

abbrev Tasks (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (target := name) :=
  Admission.Catalog t.read (link units) name target true

def tasks (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (target := name) : Result (Tasks t units name target) :=
  Admission.translate t.read (link units) name target true >>= Admission.catalog

private theorem assumes (c : Tasks t units name target) (input : t.accepts name xs) (memory : c.memory xs m) :
    c.assumptions xs m := by
  have src : t.program = .ok c.original.front.program := c.original.original
  have body : c.original.front.program name = some c.original.lexical.entry.defn := c.original.lexical.entry.body
  have valid : c.original.lexical.entry.defn.decl.accepts xs := by simpa [Text.accepts,src,body] using input
  exact c.assumptions_iff.mpr ⟨fun _ => valid,memory⟩

/-- The manifest's lexical task outcomes are the possible
    answers from the linked package, ranging over all schedules
    and all dynamic decisions at each selected worker. -/
theorem scheduled (c : Tasks t units name target) (input : t.accepts name xs) (memory : c.memory xs m) :
    SourceResult t.read name policy xs m v final ↔ HostResult (link units) target policy driver cfg host xs m v final :=
  c.results (assumes c input memory)

theorem shared (a : Tasks t units name target) (b : Tasks t libs name other)
    (input : t.accepts name xs) (l : a.memory xs m) (r : b.memory xs m) :
    HostResult (link units) target policy first cfg h xs m v final ↔ HostResult (link libs) other policy second options s xs m v final :=
  (scheduled a input l).symm.trans (scheduled b input r)

abbrev Streams (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (target := name) :=
  Admission.Dynamic.Certificate t.read (link units) name target true

def streams (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (target := name) : Result (Streams t units name target) :=
  Admission.Dynamic.certify t.read (link units) name target true

theorem Streams.valid (c : Streams t units name target) (input : t.accepts name xs) (memory : c.workers.memory xs m) :
    c.assumptions xs m := by
  have src : t.program = .ok c.front.program := by simp [Text.program,c.resolved,Except.map]
  have body : c.front.program name = some c.workers.lexical.entry.defn := c.workers.lexical.entry.body
  refine ⟨fun _ => ?_,memory⟩
  simpa [Text.accepts,src,body] using input

/-- Every invocation reads its next grant from the stream,
    even at repeated visits to one lexical call. -/
theorem successive (c : Streams t units name target) (input : t.accepts name xs) (memory : c.workers.memory xs m) :
    Admission.Dynamic.Produces t.read name policy xs m v final ↔ HostResult (link units) target policy driver cfg host xs m v final :=
  c.results (Streams.valid c input memory)

def interpret (t : Text) (name : String) (args : List HostInput) (policy : RunPolicy) (fuel : Nat) :=
  t.read.toOption.bind (fun m => Lexical.Host.Layout.interpret m name args fuel policy)

def observe (units : List Vive.Compiler.Package.Unit) (name : String) (args : List HostInput) (policy : RunPolicy) (fuel : Nat) :=
  link units >>= fun g => runHostObserved g name args fuel policy

structure Callable (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (nominal := false) where
  meaning : Meaning
  input : Checked
  read : t.read = .ok meaning
  built : link units = .ok input
  certified : Lexical.Host.Layout.Verified meaning input name nominal

def callable (t : Text) (units : List Vive.Compiler.Package.Unit) (name : String) (nominal := false) : Result (Callable t units name nominal) :=
  match h : t.read, g : link units with
  | .error why, _ | _, .error why => .error why
  | .ok m, .ok input => do
    return ⟨m,input,h,g,← Lexical.Host.Layout.certify m input name nominal⟩

/-- The lexical interpreter reads the published result layout
    from the manifest. The complete report and external bytes
    must agree at every completed public call. -/
theorem observed (c : Callable t units name nominal) (valid : nominal → accepted t.program name xs) :
    (∃ n, observe units name xs policy n = .ok answer) ↔ (∃ n, interpret t name xs policy n = some answer) := by
  have domain : nominal → accepted (.ok (Origin.program c.meaning)) name xs := by
    change nominal → accepted (.ok c.meaning.program) name xs
    simpa [Text.program,c.read,Except.map] using valid
  simpa [observe,c.built,bind,Except.bind,interpret,c.read,Except.toOption] using
    Lexical.Host.Layout.interpreted (policy := policy) (result := answer) c.certified domain

end ViveProofs.Scheduling.Manifest
