-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Hosted.Staging

/-!
# Comparing the original public request with the optimized C product

The issuing proof starts at the selected source declaration, applies
the checked optimizer correspondence to the complete provider
history, and follows its result to the C output object. The status
and entire caller store include the public preflight on this path.
Each observable history ends with the same shared service state.
-/

namespace ViveProofs.Exports.Floating.Hosted

open Vive.Core Reference
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.RenderedFloating.Hosted (PublicComparison changedExport)
open Renderer.Floating.Hosted (Environment Compatible)

structure OptimizedFile (files : Vive.Source.Files) (root : String) (req : Request) where
  translation : Surface.Translation files root
  proof : PublicComparison translation.selected.graph root (req.emit translation.input root)

def optimizedFile (files : Vive.Source.Files) (root : String) (req : Request) : Result (OptimizedFile files root req) := do
  let tr ← Surface.certify files root
  return ⟨tr,← changedExport tr.input tr.selected.graph root req⟩

theorem optimized_iff (c : PublicComparison p name output) (h : Original c xs) (ready : Ready c.artifact.call dst caller)
    (model : Compatible c.artifact.call.image platform) {env : Environment p σ} :
    Emitted output c.artifact.call.text ctrl env platform xs dst caller state out final ↔
      SourceResult p name c.artifact.call.arity policy env mem xs dst caller (c.artifact.call.adapter.permits ctrl) state out final := by
  rw [expected_iff c h]
  exact issued_iff (env := env.restrict c.proof.providers) c.artifact (admissible h).1 ready model

theorem optimized_bits (f : OptimizedFile files name req) (h : Original f.proof xs) (ready : Ready f.proof.artifact.call dst caller)
    (raw : f.proof.artifact.call.image.primitives = []) {env : Environment f.translation.selected.graph σ} :
    Emitted (req.emit f.translation.input name) f.proof.artifact.call.text ctrl env platform xs dst caller state out final ↔
      SourceResult f.translation.selected.graph name f.proof.artifact.call.arity policy env mem xs dst caller
        (f.proof.artifact.call.adapter.permits ctrl) state out final :=
  optimized_iff f.proof h ready (Renderer.Floating.Group.Compatible.raw raw)

end ViveProofs.Exports.Floating.Hosted
