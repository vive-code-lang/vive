-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC
import ViveProofs.Renderer.Workers.Execution

/-! Connect validation of a supplied worker to the text the compiler emits. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
variable {addr : Address} {store : Store} {m : Memory}

/-- The text comes from the default production rendering of this
    lowering. Every defined complete Reference execution has a defined
    C execution in the scalar target profile. -/
theorem issued_return (issued : ScalarC.Verified p l name)
    (initialized : Initialized issued.image.proc (entrySlots issued.image.proc args))
    (sep : Distinct issued.image.definition.worker addr)
    (live : Aligned issued.image.definition.worker addr store (entrySlots issued.image.proc args))
    (ran : exec p policy fuel (frame issued.image.proc args) [] m = .ok (out,final)) :
    l.render = .ok issued.unit ∧ issued.image.definition.text ∈ issued.unit.definitions ∧
      ∃ ok slots' store', out = .returned ok slots' ∧ final = m ∧
        runWorker issued.image.definition.text addr fuel store = .returned ok store' ∧
        Aligned issued.image.definition.worker addr store' slots' :=
  ⟨issued.rendered,issued.image.definition.member,validated_return issued.image issued.typed initialized sep live ran⟩

/-- Executing the emitted C definition and its checked Core worker
    agree for every fuel budget. The certificate includes typing of
    the selected graph, syntax of the actual definition and a closed
    table of matching control locations. -/
theorem issued_agreement (verified : ScalarC.Verified p l name)
    (sep : Distinct verified.image.definition.worker addr)
    (initialized : Initialized verified.image.proc (entrySlots verified.image.proc args))
    (live : Aligned verified.image.definition.worker addr store (entrySlots verified.image.proc args)) (fuel : Nat) :
    l.render = .ok verified.unit ∧ verified.image.definition.text ∈ verified.unit.definitions ∧
      Agreement verified.image.definition.worker addr m (exec p policy fuel (frame verified.image.proc args) [] m)
        (runWorker verified.image.definition.text addr fuel store) :=
  ⟨verified.rendered,verified.image.definition.member,
    validated_agreement verified.image verified.typed sep initialized live fuel⟩

end ViveProofs.Renderer.Workers
