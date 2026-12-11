-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Trace
import Vive.C.Service.Body.Scheduling.Solo
import Vive.C.Service.Body.Scheduling.Choices
import Vive.C.Service.Body.Scheduling.Frontier

/-! A prefix can end early when every turn preserves the entire parsed
    worker state throughout the current option domain. This includes a
    stationary loop as well as a disabled protocol request. -/
namespace Vive.Compiler.Service.Worker

open Launch
open C.Service.Body (Driver Effect)
open C.Service.Body.Scheduling

local instance : DecidableEq State := fun a b => withPtrEqDecEq a b fun _ => inferInstance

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

/-- If the selected turn stayed in place, check the other selectable
    workers and creation choices before skipping the remaining turns. -/
def sessionStationary : StationaryReader (session defs ticks g how) := fun s state _ next _ =>
  if still : decide (next = some state) && (offers defs how state).all (unchanged s state) then
    some ⟨fun cfg seen tick => by
      cases done : state.1.stopped
      · have hit := selected (i := ticks tick) (Bool.and_eq_true_iff.mp still).2 seen
        simpa only [Driver.walk,session,driver,done,Bool.false_eq_true,if_false] using hit
      · simp only [Driver.walk,session,driver,done,if_true]⟩
  else none

/-- The solo driver cannot select between children. One unchanged
    transition determines every subsequent tick. -/
def soloStationary : StationaryReader (soloAt g defs) := fun _ state tick next read =>
  if same : next = some state then
    some ⟨fun cfg seen j => by
      have eq : (soloAt g defs).next j state = (soloAt g defs).next tick state := by
        obtain ⟨task,w⟩ := state
        cases task <;> rfl
      simpa only [Driver.walk,eq] using (read cfg seen).trans same⟩
  else none

end Vive.Compiler.Service.Worker
