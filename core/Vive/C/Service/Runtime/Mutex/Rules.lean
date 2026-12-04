-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.History

/-!
# Lifting a monitor invariant to every event

The parsed lock identifies the functions that can affect a monitor.
A state predicate preserved by each such invocation holds throughout
the resulting serial history, including at every input snapshot.
-/
namespace Vive.C.Service.Runtime.Mutex

def guarded (mon : Monitor) (op : Method) : Prop :=
  match mon with
  | .channel => op = .send ∨ op = .recv ∨ op = .close
  | .publication => op = .publish ∨ op = .acquire

theorem Call.protected_ (cert : Certificate files mode) (valid : Call.parsed c files mode mon) : guarded mon c.method := by
  obtain ⟨parsed,lock⟩ := valid
  have eq := Option.some.inj (parsed.symm.trans (cert.program _))
  rw [eq] at lock
  cases op : c.method <;> cases mon <;> rw [op] at lock <;> simp [guarded] <;> cases lock

theorem Event.rule (cert : Certificate files mode) (ok : Event.valid e files mode mon) :
    guarded mon e.call.method ∧ transition mode e.call.method e.call.input = e.answer :=
  ⟨Call.protected_ cert ok.1,Option.some.inj ((cert.invoked _ _).symm.trans ok.2)⟩

abbrev Preserved (files : Files) (mode : Bool) (mon : Monitor) (P : Memory mon → Prop) :=
  ∀ e : Event, e.valid files mode mon → P (e.before mon) → P (e.after mon)

theorem History.through (h : History files mode mon s es t) (holds : Preserved files mode mon P) (start : P s) :
    P t ∧ ∀ e ∈ es, P (e.before mon) := by
  induction h with
  | nil => exact ⟨start,by simp⟩
  | cons valid eq _ ih =>
    rw [←eq] at start
    obtain ⟨ending,each⟩ := ih (holds _ valid start)
    refine ⟨ending,fun e mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | member
    · exact start
    · exact each e member

end Vive.C.Service.Runtime.Mutex
