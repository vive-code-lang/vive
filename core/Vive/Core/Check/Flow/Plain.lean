-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Writes
import Vive.Core.Typing.Delta.Plain

/-! Slot writes performed by a successful transfer in a scope without
    named origins. Dynamic checks restrict which transfers succeed. -/
namespace Vive.Core.Check.Flow.Plain

open Result
open Typing (changes applyChanges)
open Typing.Plain

structure Unbound (c : TransferScope) : Prop where
  local_ : ∀ i, (c.slot i).origins = none
  formal : ∀ i, (slotAt c.decl i).origins = none

theorem Unbound.borrow (h : Unbound c) :
    borrowState c s dst src field more = pure (.fromOrigins src more field) := by
  simp [borrowState,h.formal]

private theorem unchanged {success : Result Live} (h : Ensures (· = v) success) :
    Ensures (· = (v,s)) (do return (←success,s)) := by
  exact Edits.through h (fun _ eq => Edits.out (congrArg (·,s) eq))

private theorem both (s : Live) (i j : Nat) (v : SlotState) :
    (s.setIfInBounds i v).setIfInBounds j v = (s.setIfInBounds j v).setIfInBounds i v := by
  by_cases ne : i = j
  · rw [ne]
  exact Array.setIfInBounds_comm _ _ ne

private theorem hostChanges : changes (.host (.get d a i)) w t = [(d,w d)] := rfl

set_option maxHeartbeats 0 in
theorem simple (roots : Unbound c) (fixed : Edits.repeated op = false) (apart : Apart op) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s op,s)) (transfer c pc held s op) := by
  cases op
  case' bank a | host a | protocol a | destination a | object a => cases a
  case' openWindow w => cases w
  case' borrow _ _ path => obtain ⟨edit,_⟩ := path; cases edit
  all_goals try contradiction
  all_goals dsimp only [transfer]
  all_goals try apply unchanged
  all_goals simp only [roots.local_,roots.borrow,ensures_bind,ensures_pure,pure_bind]
  case' openSlice.h dst src start count =>
    simp only [run,creates,Typing.loanSource]
    cases ChildLoans.window? c.decl src start count
  all_goals intros
  all_goals try rfl
  all_goals try exact Array.setIfInBounds_comm _ _ apart
  all_goals try exact both _ _ _ _
  all_goals simp only [run,Typing.restoresOctets,Bool.false_eq_true,↓reduceIte,creates,Typing.loanSource,
    HostView.Operation.destination,hostChanges,Typing.changes_table,Typing.changes_fromWords,Typing.changes_scalar,Typing.changes_window]
  all_goals repeat' first | rfl | apply Edits.out | apply Edits.failed | apply Edits.with_result; intro _ _ | split | contradiction

end Vive.Core.Check.Flow.Plain
