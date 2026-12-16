-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ExportGroup
import Vive.Compiler.Rendered.Host
import ViveProofs.ABI.Mapped.Publication
import ViveProofs.Exports.Source
import ViveProofs.Exports.Emission
import ViveProofs.Renderer.Views.Runtime

/-!
# Borrowing application records from C (VC-013)

Read the application mapping and issue the ordinary native export
from the captured input. Its parsed guards decide exactly the sizes
and loans declared for this boundary. Use the same runtime helper
certificate as the public byte-view proof. The host supplies the
physical C layout, initialized members and the actual worker behavior.
-/
namespace ViveProofs.ABI.Mapped
open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.C.Mapped (Heap Kind Wrapper Worker Footprints)
open Vive.C.Scalar (Store TupleResult)
open Vive.HostView.C (Binding)
open Native

def request (symbol : String) (byValue : Bool) (b : Binding) : Request :=
  {symbol,options := {cBinding := some b, valueRoots := if byValue then [symbol] else []}}

abbrev Export (input : Checked) (name : String) (req : Request) (issued := req.emit input name) :=
  Vive.Compiler.Rendered.Host.Artifact input name req issued

def certify (input : Checked) (name : String) (req : Request) : Result (Export input name req) :=
  Vive.Compiler.Rendered.Host.readArtifact input name req (req.emit input name)

theorem Export.application {e : Export input name req issued_} (spec : req.options.cBinding = some b) : e.binding = b := by
  rw [e.mapped,Vive.Compiler.Rendered.Host.mapping,spec]

theorem Export.declarations {e : Export input name req issued_} (default_ : req.options.cBinding = none)
    (required : MappedC.Declarations.Required ⟨e.graph.records,e.binding⟩ (MappedC.Declarations.types e.proc) key) :
    ∃ r physical, MappedC.Declarations.lookup ⟨e.graph.records,e.binding⟩ key = some r ∧
      MappedC.Declarations.declaration ⟨e.graph.records,e.binding⟩ r = some physical ∧
      (∃ part ∈ e.product.unit.declarations, ∃ line, Vive.C.Mapped.Declarations.parse ((part.splitOn "\n").drop line) = some physical) ∧
      ∃ line, Vive.C.Mapped.Declarations.parse ((e.product.publicHeader.splitOn "\n").drop line) = some physical := by
  obtain ⟨r,record,p,hdr,impl,shape⟩ := e.types (by simp [default_]) _ required
  obtain ⟨_,hit,i,seen⟩ := Vive.C.Mapped.Declarations.found hdr
  cases List.mem_singleton.mp hit
  exact ⟨r,p,record,shape,Vive.C.Mapped.Declarations.found impl,i,seen⟩

structure Document (files : Vive.Source.Files) (name : String) (req : Request) where
  input : Checked
  built : Vive.Compiler.fromFiles files = .ok input
  issued : Export input name req

def document (files : Vive.Source.Files) (name : String) (req : Request) : Result (Document files name req) := do
  let ⟨input,built⟩ ← Result.attach (Vive.Compiler.fromFiles files)
  return ⟨input,built,← certify input name req⟩

def resolve (files : Vive.Source.Files) (input : Checked) (name : String) (authored : Binding) :
    Result Binding := do
  let worker ← input.procedure name
  authored.resolve ((Vive.Compiler.hostNames files (some authored)).get worker.decl.origin).resolve

structure Files (files : Vive.Source.Files) (spec name symbol : String) (style : Bool) where
  input : Checked
  built : Vive.Compiler.fromFiles files = .ok input
  authored : Binding
  parsed : Binding.parse spec = .ok authored
  binding : Binding
  resolved : resolve files input name authored = .ok binding
  issued : Export input name (request symbol style binding)

def certifyFiles (files : Vive.Source.Files) (spec name symbol : String) (style := false) :
    Result (Files files spec name symbol style) := do
  let ⟨input,built⟩ ← Result.attach (Vive.Compiler.fromFiles files)
  let ⟨authored,parsed⟩ ← Result.attach (Binding.parse spec)
  let ⟨binding,resolved⟩ ← Result.attach (resolve files input name authored)
  return ⟨input,built,authored,parsed,binding,resolved,← certify input name (request symbol style binding)⟩

def parse (product : Vive.C.Export) (inputs : List Kind) (header : String) (clang : Bool)
    (hints : Vive.C.Scalar.Helpers) : Option (Wrapper × Vive.C.Views.Helpers) := do
  let text ← product.unit.definitions.getLast?
  let wrap ← Vive.C.Mapped.Parser.parse inputs text
  let runtime ← Vive.C.Views.Runtime.Parser.library clang header
  return (wrap,runtime.link hints)

def run (product : Vive.C.Export) (inputs : List Kind) (header : String) (clang : Bool)
    (hints : Vive.C.Scalar.Helpers) (heap : Heap) (worker : Worker) (caller : Store) : Option TupleResult := do
  let (wrap,rt) ← parse product inputs header clang hints
  return wrap.run rt heap worker caller

namespace Export
variable (c : Export input name req issued_)

def image := c.result.image
def wrapper := c.image.wrapper
def loans := c.wrapper.footprints
def byValue (_c : Export input name req issued_) := req.options.valueRoots.contains req.symbol

theorem definition (c : Export input name req) : req.emit input name = .ok c.product ∧ Exports.Occurs c.result.text c.product.code ∧
    Vive.C.Mapped.Parser.parse c.image.args c.result.text = some c.wrapper ∧ c.wrapper.head.name = req.symbol := by
  obtain ⟨_,_,_,_,pub_⟩ := Exports.emission c.emitted
  exact ⟨c.emitted,Exports.inUnit _ (List.mem_of_getLast? c.result.last),c.image.parsed,c.image.name.trans pub_.symbol⟩

variable (runtime : Vive.C.Views.Runtime.Checked clang header) (hints : Vive.C.Scalar.Helpers)
include runtime hints

theorem parsed : parse c.product c.image.args header clang hints = some (c.wrapper,runtime.library.link hints) := by
  simp [parse,c.result.last,image,wrapper,c.result.image.parsed,runtime.parsed]

private theorem linked : run c.product c.image.args header clang hints heap worker caller =
    some (c.wrapper.run (runtime.library.link hints) heap worker caller) := by
  simp [run,c.parsed runtime hints]

variable (typed : c.loans.Sized heap)
include typed

theorem allows : Vive.C.Mapped.evaluate c.loans (runtime.library.link hints) heap c.wrapper.checks.sequence = some true ↔
    c.loans.Admitted heap := permits c.image (Renderer.Views.Runtime.linked runtime hints) typed

/-- Invalid extents, negative counts, null nonempty data or writable
aliases refuse before the worker call and leave the caller cells alone. -/
theorem refusal (invalid : ¬c.loans.Admitted heap) :
    run c.product c.image.args header clang hints heap worker caller = some (Tuple.declined c.byValue c.image.count caller) := by
  rw [c.linked runtime hints]
  exact congrArg some (rejected c.image (Renderer.Views.Runtime.linked runtime hints) typed invalid worker caller)

theorem invoke (ok : c.loans.Admitted heap) :
    run c.product c.image.args header clang hints heap worker caller =
      some (c.wrapper.finish heap (c.wrapper.invoke heap worker caller)) := by
  rw [c.linked runtime hints]
  exact congrArg some (admitted c.image (Renderer.Views.Runtime.linked runtime hints) typed ok worker caller)

theorem stores (ok : c.loans.Admitted heap) (reply : c.wrapper.invoke heap worker caller = r)
    (yes : c.wrapper.call.status.accepts r.status) (ready : c.wrapper.staged.mapM r.locals = some values)
    (fields : ¬c.byValue → Tuple.Writable (c.wrapper.destinations heap) r.after_ c.image.count) :
    ∃ result, run c.product c.image.args header clang hints heap worker caller = some result ∧
      Tuple.Delivered c.byValue (c.wrapper.destinations heap) (values.map fun x => (x.toNat : Int)) r.after_ result :=
  ⟨_,c.linked runtime hints,published c.image (Renderer.Views.Runtime.linked runtime hints) typed ok reply yes ready fields⟩

end Export
end ViveProofs.ABI.Mapped
