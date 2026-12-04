-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Rules
import Vive.C.Service.Runtime.Publication.State

/-!
# A publication reader retains its acquired payload

After a successful acquire, every later protected operation sees
the same first publication. The lock-free read after such a history
copies that pointer to the report.
-/
namespace Vive.C.Service.Runtime

namespace Publication
open Mutex (Event Trace History)
variable (cert : Certificate files mode)
include cert

theorem later {e : Event} (ok : e.valid files mode .publication) (valid : Valid (e.before .publication)) :
    Valid (e.after .publication) ∧ Stable (e.before .publication) (e.after .publication) := by
  obtain ⟨method,run⟩ := e.rule cert ok
  unfold Event.after
  cases res : e.answer with
  | error => exact ⟨valid,fun _ h => h⟩
  | ok out =>
    cases out with
    | waiting => exact ⟨valid,fun _ h => h⟩
    | returned =>
      rw [res] at run
      rcases method with pub | acq
      · rw [pub] at run
        exact advance valid run
      · rw [acq] at run
        obtain ⟨_,_,rfl,_⟩ := acquired run
        exact ⟨valid,fun _ h => h⟩

theorem persistent (h : History files mode .publication s es t) (valid : Valid s) :
    Valid t ∧ Stable s t := by
  induction h with
  | nil => exact ⟨valid,fun _ h => h⟩
  | cons method eq _ ih =>
    rw [←eq] at valid ⊢
    obtain ⟨next,hold⟩ := later cert method valid
    obtain ⟨end_,last⟩ := ih next
    exact ⟨end_,fun value got => last value (hold value got)⟩

theorem after_acquire (h : History files mode .publication s es t) (valid : Valid s)
    (mem : e ∈ es) (method : e.call.method = .acquire) (done : e.answer = .ok (.returned b frame)) :
    ∃ n, e.call.input.publication.first = some n ∧ t.first = some n := by
  induction h with
  | nil => contradiction
  | cons ok eq tail ih =>
    rw [←eq] at valid
    obtain ⟨next,stable⟩ := later cert ok valid
    rcases List.mem_cons.mp mem with head | more
    · subst e
      have run := (Event.rule cert ok).2
      rw [method,done] at run
      obtain ⟨n,witness,_⟩ := acquired run
      exact ⟨n,witness,(persistent cert tail next).2 n (stable n witness)⟩
    · exact ih next more

theorem read_after (tr : Trace files mode .publication lanes (.vacant s) es end_) (valid : Valid s)
    (unlocked : end_.owner = none) (mem : e ∈ es) (method : e.call.method = .acquire)
    (done : e.answer = .ok (.returned b frame)) (reader : Frame) (current : reader.publication = end_.physical) :
    ∃ n z, e.call.input.publication.first = some n ∧ invoke files mode .read reader = some (.ok (.returned none z)) ∧
      z.publication.observed = some n := by
  obtain ⟨n,got,retained⟩ := after_acquire cert (tr.unlocked unlocked) valid mem method done
  refine ⟨n,_,got,cert.invoked _ _,?_⟩
  change reader.publication.first = some n
  rw [current,retained]

end Publication

end Vive.C.Service.Runtime
