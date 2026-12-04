-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex

/-!
# Expanding an atomic history into mutex instructions

Concatenate the lock, body and unlock steps of each completed or
waiting call. The resulting execution has the same event list and
finishes with a vacant lock.
-/
namespace Vive.C.Service.Runtime.Mutex

theorem Trace.append (head : Trace files mode mon us s es t) (tail : Trace files mode mon vs t fs z) :
    Trace files mode mon (us++vs) s (es++fs) z := by
  induction head with
  | nil => exact tail
  | cons h _ ih => simpa only [List.cons_append,List.append_assoc] using Trace.cons h (ih tail)

theorem released_ok {e : Event} (ok : e.answer.isOk) : release mon e = .vacant (e.after mon) := by
  unfold release
  cases res : e.answer <;> simp_all [Except.isOk,Except.toBool]

theorem History.realizes (trace : History files mode mon s es t) (normal : ∀ e ∈ es, e.answer.isOk) :
    ∃ lanes, Trace files mode mon lanes (.vacant s) es (.vacant t) := by
  induction trace with
  | nil => exact ⟨[],.nil⟩
  | @cons e s es t ok eq _ ih =>
    obtain ⟨lanes,tail⟩ := ih (fun f mem => normal f (List.mem_cons_of_mem e mem))
    obtain ⟨n,_,first⟩ := Mutex.realizes ok
    rw [released_ok (normal e (by simp)),eq] at first
    exact ⟨_,first.append tail⟩

theorem History.after (tr : History files mode mon s (xs ++ e::ys) t) :
    e.valid files mode mon ∧ History files mode mon (e.after mon) ys t := by
  induction xs generalizing s with
  | nil => cases tr; constructor <;> assumption
  | cons _ _ ih => cases tr with | cons _ _ rest => exact ih rest

theorem History.awakened (cert : Certificate files mode) (tr : History files mode mon s (xs ++ e::ys) t)
    (wait : e.answer = .ok .waiting) (awake : asleep mon e.call.code e.call.input t = false) :
    ∃ f ∈ ys, Notified mon f := by
  obtain ⟨full,tail⟩ := tr.after
  have parked := full.2
  rw [invoke,full.1.1,wait] at parked
  apply notification cert full.1 tail _ awake
  simp only [Event.after,wait]
  cases mon <;> exact waiting (Option.some.inj parked)

end Vive.C.Service.Runtime.Mutex
