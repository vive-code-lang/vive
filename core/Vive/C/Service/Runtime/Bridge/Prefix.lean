-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Bridge.Setup

/-!
# Mapping closure, publication and local reads into worker frames

A successful acquire sees the immutable first payload under the
publication mutex. The final reader publishes this value into the
report. Channel observations follow the current thread.
-/
namespace Vive.C.Service.Runtime

namespace Bridge
open Vive.Runtime.Service (RunOptions)
variable (cert : Certificate files true) {a : Body.Active} {cfg : RunOptions}

attribute [local simp] Method.monitor Frame.wake raw resume store apply installQueue localView
  Option.bind Except.bind Except.pure Except.toOption
attribute [local simp] installPublication

include cert in
theorem closed : action files .closed a {} h none y n = (Body.react a y n .closed).run cfg := by
  rw [action,cert.invoked]
  simp [transition,Channel.closed,Body.react,Body.Effect.run]

include cert in
theorem matches_ (v : Body.eval a.frame a.world e = some word) :
    action files .matches_ a {word} h none y n = (Body.react a y n (.last e)).run cfg := by
  rw [action,cert.invoked]
  have pair (z : Option UInt64) : (z.isSome && z.getD h.last == word) = (z == some word) := by
    cases z <;> simp
  simp [transition,Channel.matches_,pair,Body.react,Body.Effect.run,v]

include cert in
theorem close : prefix_ files .close a {tx} h = Body.Prefix.run a (.close tx) := by
  rw [prefix_,cert.invoked]
  cases tx <;> simp [transition,Channel.close,Body.Prefix.run,Body.close]

include cert in
theorem publish : action files .publish a {decimal := value} h none y n = (Body.react a y n (.publish value)).run cfg := by
  rw [action,cert.invoked]
  by_cases room : a.world.tickets < 7
  · have not_full : ¬a.world.tickets ≥ 7 := by omega
    by_cases first : a.world.tickets = 0 <;>
      simp [transition,Publication.publish,room,not_full,first,Body.react,Body.Effect.run,Body.publish,Body.Active.jump]
  · have full : a.world.tickets ≥ 7 := by omega
    simp [transition,Publication.publish,room,full,Body.react,Body.Effect.run,Body.publish]

include cert in
theorem acquire : action files .acquire a {} h none y n = (Body.react a y n .acquire).run cfg := by
  rw [action,cert.invoked]
  by_cases ready : a.world.first.isSome <;> simp [ready,transition,Publication.acquire,Body.react,Body.Effect.run]

include cert in
theorem read : prefix_ files .read a {} h = Body.Prefix.run a .readPublication := by
  rw [prefix_,cert.invoked]
  simp [transition,Publication.read,Body.Prefix.run]

end Bridge

end Vive.C.Service.Runtime
