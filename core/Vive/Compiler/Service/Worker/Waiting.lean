-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Trace
import Vive.C.Service.Body.Scheduling.Solo
import Vive.C.Service.Body.Scheduling.Trajectories

/-! Recognize a persistent wait in the parsed C worker for every
    configuration still represented by a launch profile. -/
namespace Vive.Compiler.Service.Worker

open Launch
open C.Service.Body (Driver Effect)
open C.Service.Body.Scheduling

private def waiting : Task → Bool
  | .blocked .. => true
  | .joined _ l r => waiting l || waiting r
  | _ => false

private def idle (s : Domain) (e : Effect (Option Turn)) :=
  (questions e).all s.fixedAt && (e.run s.value matches some .still)

private theorem stationary (wait : (offers defs how state).all (idle s)) (seen : s.has cfg) :
    Quiet defs cfg how state := by
  intro i
  let event := look defs how state i
  have h := List.all_eq_true.mp wait event (offered.mpr ⟨i,rfl⟩)
  simp only [idle,Bool.and_eq_true] at h
  change event.run cfg = some .still
  rw [Worker.same event s (Domain.ready h.1) seen]
  obtain ⟨_,held⟩ := h
  split at held <;> first | assumption | contradiction

def sessionQuiet : QuietReader (session defs ticks g how) := fun s state =>
  if wait : waiting state.1 && (offers defs how state).all (idle s) then
    some ⟨fun cfg seen i n => by
      rw [seeded]
      exact (stationary (Bool.and_eq_true_iff.mp wait).2 seen).walk⟩
  else none

/-- A solo driver rejects joins, so it must already be parked at the root. -/
def soloQuiet : QuietReader (soloAt g defs) := fun s state =>
  if wait : (state.1 matches .blocked ..) && (offers defs true state).all (idle s) then
    some ⟨fun cfg seen i n => by
      obtain ⟨single,checked⟩ := Bool.and_eq_true_iff.mp wait
      have paused := stationary checked seen
      obtain ⟨task,w⟩ := state
      cases task <;> try contradiction
      induction n generalizing i with
      | zero => rfl
      | succ n ih =>
        have now := fired (paused i)
        simp only [Starts.select,Turn.apply] at now
        simp only [Driver.walk,soloAt,stock,driver,Task.stopped,Bool.false_eq_true,if_false]
        rw [now]
        exact ih _⟩
  else none

end Vive.Compiler.Service.Worker
