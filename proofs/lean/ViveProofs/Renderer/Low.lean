-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Low.Entry
import ViveProofs.Renderer.Low.Step

/-! Worker execution with private word projection. The target stores
    each local in the representation selected by its C declaration.
    All formal positions retain the original Reference value. -/
namespace ViveProofs.Renderer.Low
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers (AgreementFor Initialized Aligned Publishes)
open WordDemand (project)

theorem validated_result (img : ScalarC.Low.Image p name symbol u) (typed : Typing.WellTyped p name notes)
    (sep : Workers.Distinct img.definition.worker addr)
    (initialized : Initialized img.proc (entrySlots img.proc args))
    (live : Aligned img.definition.worker addr store (entrySlots img.proc args)) (fuel : Nat) :
    AgreementFor (project img.certificate.demand.mask) img.definition.worker addr m
      (exec p policy fuel (frame img.proc args) [] m) (runWorker img.definition.text addr fuel store) ∧
      Publishes img.proc (exec p policy fuel (frame img.proc args) [] m) := by
  have ready := Workers.Ready.start typed img.selected (Workers.initialized_entry initialized)
  simp only [runWorker,img.definition.parsed,img.certificate.entry]
  exact Workers.Steps.run (steps img.certificate sep typed) (fun _ => by simp [project])
    img.certificate.signature typed .entry img.certificate.first ready (aligned img.certificate live) fuel

end ViveProofs.Renderer.Low
