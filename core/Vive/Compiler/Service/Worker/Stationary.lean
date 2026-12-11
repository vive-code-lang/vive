-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Trace
import Vive.C.Service.Body.Scheduling.Solo
import Vive.C.Service.Body.Scheduling.Choices
import Vive.C.Service.Body.Scheduling.Frontier

/-! Check whether every turn stays in place or all selectors choose
    one effect. In the latter case the prefix reader can skip whole
    periods when an earlier state recurs. -/
namespace Vive.Compiler.Service.Worker

open Launch
open C.Service.Body (Driver Effect)
open C.Service.Body.Scheduling

local instance : DecidableEq State := C.Service.Body.sharedEq

private def unchanged (s : Domain) (state : State) (e : Effect (Option Turn)) :=
  (questions e).all s.fixedAt && decide ((e.run s.value).map (Turn.apply state) = some state)

private theorem selected (ok : (offers defs how state).all (unchanged s state)) (seen : s.has cfg) :
    (step defs (how.select i).1 (how.select i).2 state).run cfg = some state := by
  let event := look defs how state i
  have h := List.all_eq_true.mp ok event (offered.mpr ⟨i,rfl⟩)
  simp only [unchanged,Bool.and_eq_true] at h
  rw [step,Effect.run_map]
  change (event.run cfg).map _ = some state
  rw [Worker.same event s (Domain.ready h.1) seen]
  exact of_decide_eq_true h.2

private theorem sole {how : Starts} {state : State} (one : how.indices state.1 = [i]) :
    look defs how state j = look defs how state i := by
  obtain ⟨k,member,seen⟩ := selection (defs := defs) how state j
  rw [one,List.mem_singleton] at member
  exact member ▸ seen.symm

def sessionReader : TickReader (session defs ticks g how) where
  equal := inferInstance
  stationary s state _ next _ :=
    if still : decide (next = some state) && (offers defs how state).all (unchanged s state) then
      some ⟨fun cfg seen tick => by
        cases done : state.1.stopped
        · have hit := selected (i := ticks tick) (Bool.and_eq_true_iff.mp still).2 seen
          simpa only [Driver.walk,session,driver,done,Bool.false_eq_true,if_false] using hit
        · simp only [Driver.walk,session,driver,done,if_true]⟩
    else none
  independent state :=
    match one : how.indices state.1 with
    | [_] => some ⟨fun i j => by
        have eq := (sole (defs := defs) (j := ticks i) one).trans (sole (j := ticks j) one).symm
        simp only [look] at eq
        simp only [session,driver,step,eq]⟩
    | _ => none

private theorem solo_next (state : State) : (soloAt g defs).next j state = (soloAt g defs).next tick state := by
  obtain ⟨task,w⟩ := state
  cases task <;> rfl

/-- The solo driver cannot select between children. -/
def soloReader : TickReader (soloAt g defs) where
  equal := inferInstance
  stationary _ state tick next read :=
    if same : next = some state then
      some ⟨fun cfg seen j => by
        have eq := solo_next (g := g) (defs := defs) (j := j) (tick := tick) state
        simpa only [Driver.walk,eq] using (read cfg seen).trans same⟩
    else none
  independent state := some ⟨fun _ _ => solo_next state⟩

end Vive.Compiler.Service.Worker
