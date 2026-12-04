-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Notification

/-!
# Waking a blocked operation

A parked call retains its arguments and thread-local values. If
its wait condition becomes false before reacquisition, the mutex
history includes a notification on the matching condition variable.
The OS decides when a notified thread acquires the lock.
-/
namespace Vive.C.Service.Runtime.Mutex

def asleep (m : Monitor) (code : Program) (seed : Frame) (s : Memory m) := code.waiting (bind_ m s seed)

theorem waiting (run : Program.run code f = .ok .waiting) : code.waiting f := by
  unfold Program.run at run
  split at run
  · assumption
  · cases h : code.body.run f <;> simp [h,Except.map] at run

theorem as_was (cert : Certificate files mode) (parsed : Call.parsed c files mode m)
    (same : Unchanged m s t) : asleep m c.code c.input s = asleep m c.code c.input t := by
  obtain ⟨issued,lock⟩ := parsed
  have shape := Option.some.inj (issued.symm.trans (cert.program _))
  cases m with
  | channel => cases same; rfl
  | publication =>
    rcases Call.protected_ cert ⟨issued,lock⟩ with op | op <;> rw [shape,op]
    · rfl
    · exact congrArg (fun p : Option Nat => !p.isSome) same

theorem notification (cert : Certificate files mode) (parsed : Call.parsed c files mode m)
    (run : History files mode m s es t) (before : asleep m c.code c.input s)
    (after : asleep m c.code c.input t = false) : ∃ e ∈ es, Notified m e := by
  rcases run.wakes cert with steady | fired
  · rw [as_was cert parsed steady,after] at before
    cases before
  · exact fired

theorem retry (cert : Certificate files mode) (parked : Event.valid e files mode m) (blocked : e.answer = .ok .waiting)
    (peers : Trace files mode m lanes (.vacant (e.before m)) es t) (free : t.owner = none)
    (ready : asleep m e.call.code e.call.input t.physical = false) : ∃ update ∈ es, Notified m update := by
  apply notification cert parked.1 (peers.unlocked free) _ ready
  have hit := parked.2
  rw [invoke,parked.1.1,blocked] at hit
  have test := waiting (Option.some.inj hit)
  cases m <;> exact test

end Vive.C.Service.Runtime.Mutex
