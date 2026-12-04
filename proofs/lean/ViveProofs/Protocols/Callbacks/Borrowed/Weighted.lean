-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Callbacks.Borrowed.Transcript

/-! For the concrete supplied C implementation of call_weigh, both sides are closed. The verified row initializers, array contents, declared count and actual C worker determine the result for every input bias. Count zero refuses and leaves the entire public heap intact. -/
namespace ViveProofs.Protocols.Callbacks.Borrowed

open Vive Core Core.Reference
open Vive.Core.Reference.Library
open Compiler.Rendered (Request)
open C.Callback.Borrowed (Enough)
open Renderer.Views.ABI (Caller Objects)
open Callbacks.Client (Written)

structure Weighted (files : Source.Files) (req : Request) (name text : String) where
  image : Image .weigh files req name
  implementation : Compiler.Rendered.Callbacks.Borrowed.Host image.result text

def weighted (files : Source.Files) (req : Request) (name text : String) : Result (Weighted files req name text) := do
  let b ← check .weigh files req name
  let some impl := Compiler.Rendered.Callbacks.Borrowed.host b.result text | throw "incompatible call_weigh provider"
  return ⟨b,impl⟩

theorem Image.scalar (b : Image .weigh files req name) {m : Memory} {h : Caller} (given : h.inputs = [.word bias])
    (dst : Objects h 1 m.regions) : Incoming b lib h m bias := by
  have shape : b.header.record = none := b.result.public_.layout
  exact ⟨by simp [preflight,shape],by simp [argument,shape,given],dst⟩

variable (c : Weighted files req name text) {m : Memory} {h : Caller}

def Weighted.provider := C.Callback.Borrowed.Host.supply text c.image.unit c.image.port.names.element

theorem Weighted.equivalent (room : Enough c.image.unit n) (given : h.inputs = [.word bias])
    (dst : Objects h 1 m.regions) (policy : RunPolicy) (log : List (BorrowedCallback.Turn .weigh)) :
    let packet := c.implementation.sample.packet
    let result := c.implementation.sample.result bias
    Replays c.image (BorrowedCallback.once packet) policy bias m log result ∧
      Written h m.regions (invoke c.image.unit lib n c.provider h m.regions) result := by
  constructor
  · rw [←c.implementation.sample.formula c.implementation.valid]
    unfold Replays
    rw [BorrowedCallback.one]
    exact c.image.plan.once (Nat.le_refl _) _ bias m log
  · exact c.image.publishes (c.image.scalar given dst) (c.image.result.client.body.supplied c.implementation room bias)

end ViveProofs.Protocols.Callbacks.Borrowed
