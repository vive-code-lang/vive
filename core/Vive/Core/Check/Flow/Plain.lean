-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Writes
import Vive.Core.Typing.Delta.Plain

/-! Slot writes performed by a successful transfer in a scope without
    named origins. Dynamic checks restrict which transfers succeed. -/
namespace Vive.Core.Check.Flow.Plain

open Result
open Typing (changes applyChanges)
open Typing.Plain

abbrev Unbound (c : TransferScope) := ∀ i, (c.slot i).origins = none

theorem Unbound.borrow (h : Unbound c) :
    borrowState c s dst src field more = pure (.fromOrigins src more field) := by
  simp [borrowState,h]

theorem simple (roots : Unbound c) (fixed : Edits.repeated op = false) (apart : Apart op) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s op,s)) (transfer c pc held s op) := by
  cases op
  case' bank a | host a | protocol a | destination a | object a => cases a
  case' openWindow w => cases w
  case' fillRange _ first _ _ => cases first
  case' borrow _ _ path => obtain ⟨edit,_⟩ := path; cases edit
  all_goals try contradiction
  all_goals dsimp only [transfer]
  all_goals try apply Edits.unchanged_result
  all_goals try slotEffects
  all_goals repeat' apply Edits.after_check
  all_goals try simp only [roots,roots.borrow,ensures_bind,ensures_pure,pure_bind]
  case' openSlice.h dst src start count =>
    dsimp only [run,creates,Typing.loanSource]
    cases ChildLoans.window? c.decl src start count
  all_goals intros
  case move.h | cellTake.h => exact Array.setIfInBounds_comm _ _ apart
  case divmod.h | destination.fill.h => exact Edits.set_same_comm _ _ _ _
  all_goals try rfl
  all_goals dsimp only [run,Typing.restoresLoan,creates,Typing.loanSource,HostView.Operation.destination]
  all_goals try simp only [Bool.false_eq_true,↓reduceIte,Typing.changes_get,Typing.changes_table,
    Typing.changes_fromWords,Typing.changes_openScalar,Typing.changes_scalar,Typing.changes_window]
  all_goals repeat' first | rfl | apply Edits.out | apply Edits.failed | apply Edits.with_result; intro _ _ | split | contradiction

end Vive.Core.Check.Flow.Plain
