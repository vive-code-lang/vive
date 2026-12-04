-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Bridge.Setup

/-!
# Relating the physical receive helper to the worker instruction

A successful receive returns the exact pending word. Its optional
output store preserves the queue, so the physical receive count and
the modeled receipt agree after the write.
-/
namespace Vive.C.Service.Runtime

namespace Bridge
open Vive.Runtime.Service (RunOptions)
variable (cert : Certificate files true) {a : Body.Active} {cfg : RunOptions}

attribute [local simp] Method.monitor Frame.wake raw resume store apply installQueue localView
  Option.bind Except.bind Except.pure Except.toOption

def recvArgs (blocking io : Bool) (dst : Option Nat) : Args := {blocking,io,output := dst.isSome}

include cert in
theorem recv (fits : a.world.libraries.fifo.received+1 < 2^64) :
    action files .recv a (recvArgs wait cfg.channelIO dst) h dst y n =
      (Body.react a y n (.receive wait dst)).run cfg := by
  rw [action,cert.invoked]
  simp only [transition,Body.react,Body.Effect.run,Body.receive,Channel.recv,raw,recvArgs]
  have size := Nat.mod_eq_of_lt fits
  cases io : cfg.channelIO
  · simp
  cases pend : a.world.pending
  · by_cases held : wait && a.world.tx <;> simp [held,Body.Active.jump] <;> rw [←pend]
  · rename_i v
    cases dst with
    | none => simp [size,Body.Active.jump]
    | some idx =>
      cases hit : Body.set a.world a.frame idx (.word v)
      · simp [hit]
      · obtain ⟨libs,tx,_,_,_⟩ := stored hit
        simp [hit,size,libs,←tx,Body.Active.jump]

end Bridge

end Vive.C.Service.Runtime
