-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.ScalarC.Hosted.Routes
import Vive.C.Scalar.Foreign.Export

/-! Read a scalar public export with external calls. Each invoked
    provider must have a matching prototype in the product's declarations
    and a staged adapter among its definitions. The exporter uses the
    request's trust settings when preparing this product. -/
namespace Vive.Compiler.Rendered.Hosted
open Core Native.ScalarC.Hosted
open Vive.C.Scalar (Worker)

structure Body (registry : Catalog) (p : Checked) (name sym : String) (u : C.TranslationUnit) (q : CheckedProc) (w : Worker) where
  notes : Typing.Notes
  image : Image registry p name sym u notes (some u.declarations)
  typed : Typing.WellTyped p name notes
  proc : image.root.proc = q
  worker : image.root.worker = w

theorem Body.signature : Layout (Body registry) := by
  intro p name sym u q w b
  have ok := b.image.root.entry.2.1
  simpa only [b.proc,b.worker] using ok

def inspectBodies (registry : Catalog) (name : String) : Inspector (Body registry) name :=
  fun p sym u notes => do
    let g ← inspectUnit registry p name sym u notes (some u.declarations)
    return fun typed => g.asImage ⟨notes,g,typed,rfl,rfl⟩

structure Artifact (source : Checked) (root : String) (output : Result C.Export)
    extends Rendered.Artifact source root output (Body (catalog source)) .byValue where
  covered : Covers (catalog source) source

def readArtifact (source : Checked) (root : String) (output : Result C.Export)
    (optimized : Thunk (Result Checked)) (types := Typing.certify source root)
    (choices : Thunk (List Optimization.Worker) := Thunk.pure []) : Result (Artifact source root output) := do
  let env := catalog source
  if h : Covers env source then
    return ⟨← readArtifactWith source root output optimized (inspectBodies env root) Body.signature types choices .byValue,h⟩
  else throw "incompatible source declarations of a provider"

def readExport (input source : Checked) (root : String) (req : Request) (types := Typing.certify source root) :
    Result (Artifact source root (req.emit input root)) :=
  let plan := req.candidate source root
  readArtifact source root (req.emit input root) plan.graph types plan.choices

end Vive.Compiler.Rendered.Hosted
