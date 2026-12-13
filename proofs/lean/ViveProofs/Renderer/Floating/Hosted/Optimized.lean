-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Grant
import Vive.Compiler.RenderedFloating.Hosted.Optimized
import ViveProofs.Renderer.Floating.Flow.Inputs
import ViveProofs.Renderer.Floating.Hosted.Worker
import ViveProofs.Renderer.Floating.Hosted.Projection

/-!
# Original provider executions of optimized C workers

The numerical and word providers supply the optimizer's by-value
premises. The corresponding source observations and final service
state therefore agree between the selected graph and its typed
reconstruction. The reconstruction is linked to the actual emitted
C definitions by the worker validation, at the same input values.
The external provider registry is unchanged across the comparison.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (Comparison WorkerComparison compareWorker)

variable {p q : Checked} {env : Environment p σ}

abbrev Arguments (proof : Comparison p q root work) := Flow.Inputs p.records proof.original.decl

theorem comparison (proof : Comparison p q root work) (args : Arguments proof xs) :
    SourceRun p root policy env xs m state ok values final ↔
      SourceRun q root policy (env.restrict proof.providers) xs m state ok values final := by
  rw [observation_iff,observation_iff,Environment.same]
  exact proof.optimizer.outcomes (proof.optimizer.requires_of proof.selected args.toInputs (supplies_values proof.source env))

theorem optimized_iff (cert : WorkerComparison p l root) (args : Arguments cert.proof xs)
    (model : Compatible cert.artifact.image platform) :
    Emitted l root cert.artifact.image.proc.decl platform env xs state ok values final ↔
      SourceRun p root policy env xs m state ok values final := by
  have use_ : Inputs cert.artifact.image xs :=
    args.transfer cert.artifact.image.root.view.body.shape.1 cert.proof.parameters
  have end_ := (comparison (env := env) (m := m) (policy := policy) (state := state)
    (final := final) (values := values) (ok := ok) cert.proof args).symm
  exact (issued_iff (host := env.restrict cert.proof.providers) cert.artifact use_ model).trans end_

abbrev OptimizedFile (files : Vive.Source.Files) (name : String) := Floating.FileCertificate files name WorkerComparison

def optimizedFile (files : Vive.Source.Files) (name : String) : Result (OptimizedFile files name) :=
  certifyFileWith compareWorker files name

theorem optimized_bits (f : OptimizedFile files name) (args : Arguments f.issued.proof xs)
    (raw : f.issued.artifact.image.primitives = []) (host : Environment f.translation.selected.graph σ) :
    Emitted f.lowering name f.issued.artifact.image.proc.decl platform host xs state ok values final ↔
      SourceRun f.translation.selected.graph name policy host xs m state ok values final :=
  optimized_iff f.issued args (Group.Compatible.raw raw)

end ViveProofs.Renderer.Floating.Hosted
