-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Rules
import Vive.C.Service.Runtime.Channel.Transfer

/-!
# Queue invariants for an interleaving of the parsed FIFO helpers

Each successful receive consumes the next stored send. Its physical
size_t increment has room at every reached state. The derivation
works for arbitrary contention and condition-wait retries.
-/
namespace Vive.C.Service.Runtime

namespace Channel
open Mutex (Event Trace History)
variable (cert : Certificate files true)
include cert

theorem preserve : Mutex.Preserved files true .channel Queue.Valid := by
  intro e rule valid
  obtain ⟨method,run⟩ := e.rule cert rule
  unfold Event.after
  cases res : e.answer with
  | error => exact valid
  | ok v =>
    cases v with
    | waiting => exact valid
    | returned =>
      rw [res] at run
      rcases method with op | op | op <;> rw [op] at run
      · exact send_valid valid run
      · exact recv_valid valid run
      · exact close_valid valid run

theorem history (tr : Trace files true .channel lanes (.vacant q) es t) (valid : Queue.Valid q) :
    Queue.Valid t.snapshot ∧ ∀ e ∈ es, Queue.Valid e.call.input.queue :=
  (tr.serial trivial).1.through (preserve cert) valid

theorem next (tr : Trace files true .channel lanes (.vacant q) es t) (valid : Queue.Valid q)
    (event : e ∈ es) (method : e.call.method = .recv) (done : e.answer = .ok (.returned (some true) f)) :
    f.queue.received = e.call.input.queue.received + 1 ∧
      e.call.input.queue.journal.sent[e.call.input.queue.received]? = some f.local_.last := by
  have run := tr.operation cert event
  rw [method,done] at run
  exact fifo ((history cert tr valid).2 e event) run

end Channel

end Vive.C.Service.Runtime
