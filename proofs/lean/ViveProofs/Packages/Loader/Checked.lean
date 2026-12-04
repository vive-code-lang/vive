-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Input
import ViveProofs.Effects.Package.Preparation.Pipeline
import ViveProofs.Effects.Package.Preparation.Stages
import ViveProofs.Inference.Package.Workers.Placement
import ViveProofs.Inference.Origins.Registration

/-! A retained package worker comes from a concrete pipeline checking the resolved logical units. -/
namespace ViveProofs.Packages.Loader

open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)

open Vive.Surface (Pipeline ParsedModule CheckedFunction)
open ViveProofs.Effects.Package.Preparation (Stages Run Active stages from_pipeline)
open ViveProofs.Inference.Package.Workers (materialized Kept)

structure Checked {files : Option Overlay} (i : Input r deps files u idx) where
  phases : Stages
  run : Run i.inputs i.provider files.isSome i.frames phases i.prepared
  original : idx.units = i.inputs.units
  units : Array (String × ParsedModule)
  pipeline : Pipeline
  logical : phases.checked.pipeline = some pipeline
  elaboration : Active i.inputs.scope phases.sources.sources phases.imported i.provider phases.required.names units pipeline
  emitted : idx.functions = pipeline.checked.functions

theorem Input.retained (i : Input r deps files u idx) :
    ∃ stage, Run i.inputs i.provider files.isSome i.frames stage i.prepared ∧
      idx.units = i.inputs.units ∧ idx.functions = (stage.checked.pipeline.map (·.checked.functions)).getD #[] := by
  obtain ⟨stage,run⟩ := stages i.source
  have kept := (materialized run.materialize).1
  rw [←run.index,i.index] at kept
  unfold Kept at kept
  split at kept <;> try contradiction
  obtain ⟨_,eq,orig,_,rows⟩ := kept
  cases Option.some.inj eq
  exact ⟨stage,run,orig,rows⟩

theorem Input.checked (i : Input r deps files u idx) (member : fn ∈ idx.functions) : Nonempty (Checked i) := by
  obtain ⟨stage,run,orig,rows⟩ := i.retained
  cases use_ : stage.checked.pipeline with
  | none => simp [rows,use_] at member
  | some p =>
    obtain ⟨us,ok,_⟩ := from_pipeline run.checked use_
    exact ⟨⟨stage,run,orig,us,p,use_,ok,by simpa [use_] using rows⟩⟩

theorem Checked.worker {i : Input r deps files u idx} (p : Checked i) (member : fn ∈ idx.functions) :
    Inference.Origins.Worker p.units fn :=
  Inference.Origins.admitted_worker p.elaboration.admits (p.emitted ▸ member)

end ViveProofs.Packages.Loader
