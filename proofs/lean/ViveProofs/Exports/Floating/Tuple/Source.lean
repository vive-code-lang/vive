-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Tuple.Publication

/-!
# Public numerical tuple behavior from the selected source file

A successful file check links the declared word inputs and outputs
to the actual exported C definition under the requested module
grants. Every completion includes the final provider state, whether
it reports worker success, worker refusal, or preflight refusal.
The bit-transfer corollary covers ambient callers with any platform
for their intervening instructions.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.RenderedFloating.Hosted (TupleArtifact)
open Renderer.Floating.Hosted (Environment Compatible)

variable {control : Bool}

structure File (files : Vive.Source.Files) (root : String) (req : Request) where
  translation : Surface.Translation files root
  artifact : TupleArtifact translation.selected.graph root (req.emit translation.input root)

def certifyFile (files : Vive.Source.Files) (name : String) (req : Request) : Result (File files name req) := do
  let tr ← Surface.certify files name
  return ⟨tr,← Vive.Compiler.RenderedFloating.Hosted.tuple tr.input tr.selected.graph name req⟩

variable (f : File files name req)

theorem source_iff (model : Compatible f.artifact.call.image platform) {env : Environment f.translation.selected.graph σ} :
    Emitted (req.emit f.translation.input name) f.artifact.call.header.text f.artifact.call.header.inputs
        control platform env xs dst caller state out final ↔
      Expected f.translation.selected.graph name f.artifact.call.header control policy env m xs dst caller state out final :=
  artifact_iff f.artifact model

theorem source_bits (raw : f.artifact.call.image.primitives = []) {env : Environment f.translation.selected.graph σ} :
    Emitted (req.emit f.translation.input name) f.artifact.call.header.text f.artifact.call.header.inputs
        control platform env xs dst caller state out final ↔
      Expected f.translation.selected.graph name f.artifact.call.header control policy env m xs dst caller state out final :=
  source_iff f (Renderer.Floating.Group.Compatible.raw raw)

end ViveProofs.Exports.Floating.Tuple
