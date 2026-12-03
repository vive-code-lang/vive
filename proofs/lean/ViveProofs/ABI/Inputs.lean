-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI
import Vive.Compiler.ValueABI.Results.Sources
import Vive.Compiler.Load
import Vive.Compiler.Correspondence.Sources
import Vive.Core.Native
import ViveProofs.ABI.Tuple.Publication

/-!
# Public record inputs (S-RECORD-006 through S-RECORD-008)

The reader starts from the same file snapshot, name and link policy as
the native exporter. It checks the specialized Reference procedure and
the worker graph returned by Native.prepareCallable, against one layout
from the retained Surface declaration. Neither graph is modified.
-/

namespace ViveProofs.ABI.Inputs
open Vive.Core Vive.Compiler
open Vive.Compiler.Correspondence

structure Request where
  name : String
  symbol : String
  byValue : Bool := false
  many : Bool := false
  policy : Loops.PolicyFile := {}
  options : Optimizer.Options := {}

def Request.select (r : Request) (input : Checked) :=
  (if r.many then input.prepareRoots else input.reachableNamed) r.name

def Request.prepare (r : Request) (graph : Checked) :=
  Native.prepareCallable graph r.name r.symbol false r.byValue r.policy r.options

structure Prepared (types : Vive.Surface.TypeEnv) (fn : Vive.Surface.CheckedFunction)
    (input : Checked) (r : Request) where
  layout : ValueABI.Signature types fn
  described : ValueABI.signature types fn = .ok layout
  graph : Checked
  selected : ∃ names, r.select input = .ok (graph, names)
  proc : CheckedProc
  refFound : Native.lookupProc graph r.name = .ok proc
  callable : Native.Callable
  prepared : r.prepare graph = .ok callable
  worker : CheckedProc
  workerFound : Native.lookupProc callable.lowering.graph r.name = .ok worker
  validation : ValueABI.Validation layout proc worker

/-- Recover a complete word adapter with the expected arity and result
style. Direct Surface value inputs are checked in the worker. -/
def Prepared.adapter {r : Request} (p : Prepared types fn input r) :=
  Tuple.inspect p.callable.wrapper.code r.symbol r.byValue p.layout.inputs.width p.layout.output.width

abbrev Certificate (s : Expression.Source) := Prepared s.types s.fn

def get (action : Result α) : Result {x // action = .ok x} :=
  match action with
  | .ok x => .ok ⟨x, rfl⟩
  | .error e => .error e

def prepare (types : Vive.Surface.TypeEnv) (fn : Vive.Surface.CheckedFunction) (input : Checked)
    (r : Request) : Result (Prepared types fn input r) := do
  let ⟨layout, described⟩ ← get (ValueABI.signature types fn)
  let ⟨(graph, names), selected⟩ ← get (r.select input)
  let ⟨proc, refFound⟩ ← get (Native.lookupProc graph r.name)
  let ⟨callable, prepared⟩ ← get (r.prepare graph)
  let ⟨worker, workerFound⟩ ← get (Native.lookupProc callable.lowering.graph r.name)
  let validation ← (ValueABI.check layout proc worker).mapError ValueABI.Failure.explain
  return ⟨layout,described,graph,⟨names, selected⟩,proc,refFound,callable,prepared,worker,workerFound,validation⟩

def check (s : Expression.Source) (input : Checked) (r : Request) : Result (Certificate s input r) :=
  prepare s.types s.fn input r

structure File (files : Vive.Source.Files) (r : Request) where
  input : Checked
  loaded : Vive.Compiler.fromFiles files = .ok input
  body : Expression.Source
  retained : fileCatalog files input r.name = .ok (some (.value body))
  certificate : Certificate body input r

def certify (files : Vive.Source.Files) (r : Request) : Result (File files r) := do
  let ⟨input, loaded⟩ ← get (Vive.Compiler.fromFiles files)
  match member : fileCatalog files input r.name with
  | .ok (some (.value body)) =>
    return ⟨input,loaded,body,member, ← check body input r⟩
  | .error e => throw e
  | _ => throw s!"expected a retained value function for '{r.name}'"

open ValueABI

def File.results {r : Request} (f : File files r) :=
  Results.read f.certificate.graph r.name f.certificate.layout (Results.fromCatalog (fileCatalog files f.input))

theorem Certificate.inspects (c : Certificate s input r) (w : Words) :
    Inspects c.layout w c.proc c.validation.reference.continuation.pc ∧
      Inspects c.layout w c.worker c.validation.lowered.continuation.pc :=
  c.validation.inspects w

end ViveProofs.ABI.Inputs
