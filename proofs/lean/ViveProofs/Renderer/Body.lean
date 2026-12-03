-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Body
import ViveProofs.Renderer.Low

/-! The source and target agree on every logical parameter. Each
    private object's contents encode its selected representation. -/
namespace ViveProofs.Renderer.Body
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers (AgreementFor Initialized Aligned Publishes)

def represent : ScalarC.Body q w → Slots → Slots
  | .exact _ => id
  | .projected proof => WordDemand.project proof.demand.mask

theorem parameter (proof : ScalarC.Body q w) (formal : i < q.decl.args.length) :
    (represent proof slots)[i]? = slots[i]? := by
  cases proof with
  | exact => rfl
  | projected low => exact low.demand.returned_arg formal

theorem validated_result (img : ScalarC.BodyImage p name symbol u) (typed : Typing.WellTyped p name notes)
    (sep : Workers.Distinct img.definition.worker addr)
    (has : Initialized img.proc (entrySlots img.proc args))
    (cells : Aligned img.definition.worker addr store (entrySlots img.proc args)) (fuel : Nat) :
    AgreementFor (represent img.certificate) img.definition.worker addr m
      (exec p policy fuel (frame img.proc args) [] m) (runWorker img.definition.text addr fuel store) ∧
      Publishes img.proc (exec p policy fuel (frame img.proc args) [] m) := by
  cases img.certificate with
  | exact check =>
    exact Workers.validated_result ⟨img.proc,img.selected,img.definition,check⟩ typed sep has cells fuel
  | projected check =>
    exact Low.validated_result ⟨img.proc,img.selected,img.definition,check⟩ typed sep has cells fuel

end ViveProofs.Renderer.Body
