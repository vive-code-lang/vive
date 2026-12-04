-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Step

/-!
# Serial histories of a runtime monitor

The chosen thread identities record individual CPU steps. Events
record wait attempts, releases and process exits. A history lists
each corresponding parsed helper invocation on its exact entry
state. Its last state equals the visible monitor snapshot.
-/
namespace Vive.C.Service.Runtime.Mutex

inductive Trace (files : Files) (mode : Bool) (mon : Monitor) :
    List Nat → Phase mon → List Event → Phase mon → Prop
  | nil : Trace files mode mon [] s [] s
  | cons (step : Step files mode mon lane s emit next) (tail : Trace files mode mon lanes next es t) :
      Trace files mode mon (lane::lanes) s (emit.toList ++ es) t

inductive History (files : Files) (mode : Bool) (mon : Monitor) : Memory mon → List Event → Memory mon → Prop
  | nil : History files mode mon s [] s
  | cons (ok : Event.valid e files mode mon) (at_ : e.before mon = s)
      (tail : History files mode mon (e.after mon) es t) : History files mode mon s (e::es) t

theorem History.step (one : Action files mode mon s emit next) (tail : History files mode mon next es t) :
    History files mode mon s (emit.toList ++ es) t := by
  cases emit
  · cases one; exact tail
  · exact .cons one.1 one.2.1 (one.2.2.symm ▸ tail)

theorem Trace.serial (tr : Trace files mode mon lanes s es t) (ok : s.coherent files mode) :
    History files mode mon s.snapshot es t.snapshot ∧ t.coherent files mode := by
  induction tr with
  | nil => exact ⟨.nil,ok⟩
  | cons step _ ih =>
    obtain ⟨ready,one⟩ := step.refines ok
    obtain ⟨rest,last⟩ := ih ready
    exact ⟨rest.step one,last⟩

theorem Trace.unlocked (tr : Trace files mode mon lanes (.vacant w) es t) (end_ : t.owner = none) :
    History files mode mon w es t.physical := by
  rw [Phase.unlocked end_]
  exact (tr.serial trivial).1

theorem History.issued (h : History files mode mon s es t) (mem : e ∈ es) : e.valid files mode mon := by
  induction h with
  | nil => contradiction
  | cons ok _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | seen
    · exact ok
    · exact ih seen

theorem Trace.operation (cert : Certificate files mode) (tr : Trace files mode mon lanes (.vacant w) es t)
    (mem : e ∈ es) : transition mode e.call.method e.call.input = e.answer := by
  have run := ((tr.serial trivial).1.issued mem).2
  rw [cert.invoked] at run
  exact Option.some.inj run

end Vive.C.Service.Runtime.Mutex
