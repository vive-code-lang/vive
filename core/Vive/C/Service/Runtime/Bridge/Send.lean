-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Bridge.Setup

/-!
# Relating the physical send helper to the worker instruction

The receipt append must have capacity or successfully allocate
when the send commits. A blocked or refused send needs no append.
-/
namespace Vive.C.Service.Runtime

namespace Bridge
open Vive.Runtime.Service (RunOptions)
variable (cert : Certificate files true) {a : Body.Active} {cfg : RunOptions}

attribute [local simp] Method.monitor Frame.wake raw resume store apply installQueue localView
  Option.bind Except.bind Except.pure Except.toOption

private theorem wait_eq (wait io rx full : Bool) : (wait && rx && io && full) = (wait && io && rx && full) := by
  cases io <;> cases rx <;> simp

private theorem refused (rx io full : Bool) : (!rx || !io || full) = !(rx && io && !full) := by
  cases rx <;> cases io <;> simp

def sendArgs (blocking io alloc : Bool) (value : UInt64) : Args := {blocking,io,alloc,word := value}

def fits (a : Body.Active) (io alloc : Bool) (h : Hidden) :=
  let log := Journal.mk a.world.libraries.fifo.sent h.capacity
  (a.world.libraries.fifo.rx && io && !a.world.pending.isSome) = true → log.Valid ∧ log.room alloc

include cert in
theorem send (read : Body.eval a.frame a.world term = some value) (room : fits a cfg.channelIO alloc h) :
    action files .send a (sendArgs wait cfg.channelIO alloc value) h none y n =
      (Body.react a y n (.send wait term)).run cfg := by
  rw [action,cert.invoked]
  have order := wait_eq wait cfg.channelIO a.world.libraries.fifo.rx a.world.pending.isSome
  simp only [transition,Body.react,Body.Effect.run,Body.send,Channel.send,raw,sendArgs,read,
    order,refused,bind,Option.bind,Except.bind,pure,Except.pure]
  cases blocked : (wait && cfg.channelIO && a.world.libraries.fifo.rx && a.world.pending.isSome)
  · cases ok : (a.world.libraries.fifo.rx && cfg.channelIO && !a.world.pending.isSome)
    · simp
    · obtain ⟨valid,space⟩ := room ok
      obtain ⟨next,pushed,_,sent⟩ := Journal.push valid space value
      simp [pushed,sent,Body.Active.jump]
  · rfl

end Bridge

end Vive.C.Service.Runtime
