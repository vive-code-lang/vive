-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Request

/-! An observation inside the next recurrent scope retains the
lexical script and publication contract of that scope. -/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

private theorem choose (seen : Arrives env values (.test t fun b => if b then y else n) trace) :
    Arrives env values y trace ∨ Arrives env values n trace := by
  cases seen with
  | test val tail =>
    rename_i bit
    cases bit
    · exact .inr tail
    · exact .inl tail

private theorem guard (seen : Arrives env values (Domain.guard bounds v y n) trace) :
    Arrives env values y trace ∨ Arrives env values n trace := by
  unfold Domain.guard Domain.select at seen
  by_cases lo : bounds.lower = 0 <;> by_cases hi : bounds.upper = UInt64.ofNat (2^64-1)
  · simp only [lo,hi,if_true] at seen
    exact .inl seen
  · simp only [lo,hi,if_true,if_false] at seen
    exact choose seen
  · simp only [lo,hi,if_true,if_false] at seen
    exact choose seen
  · simp only [lo,hi,if_false] at seen
    exact (choose seen).elim choose Or.inr

private theorem settled (seen : Arrives env values (settle ports index pending mode) trace) : False := by
  induction pending generalizing index mode trace with
  | nil => cases mode <;> cases seen
  | cons _ _ ih =>
    cases seen with
    | call _ _ tail =>
      cases mode with
      | trap => exact ih tail
      | error _ => exact (guard tail).elim (fun x => ih x) (fun x => ih x)

theorem reached (seen : Arrives env values (Script.protocol ports index script) trace) :
    Evaluates env script trace (.again values) := by
  induction script generalizing trace index with
  | unsupported | phase => cases seen
  | enroll _ _ ih => exact .enroll (ih seen)
  | stop x =>
    cases x with
    | success | output | enter => cases seen
    | cleanup => exact (settled seen).elim
    | unwind => exact (Unwind.noIteration seen).elim
    | again refs => cases seen; exact .stop
  | call _ _ _ ih =>
    cases seen with
    | call target given rest => exact .call target given (ih _ rest)
  | test _ _ ih =>
    cases seen with
    | test value rest => exact .test value (ih _ rest)

/-- The direct calls of each completed round are a prefix of the
remaining history. At re-entry the certified frame holds the assigned
values of the source bindings. -/
inductive Handoffs (round : Script) : Nat → Slots → List Exchange → Slots → List Exchange → Prop where
  | nil : Handoffs round 0 slots calls slots calls
  | cons (end_ : Evaluates ⟨slots,before ++ tail⟩ round before (.again values))
      (assigned : Fits ⟨slots,before ++ tail⟩ values next)
      (later : Handoffs round k next tail last rest) :
      Handoffs round (k+1) slots (before ++ tail) last rest

private theorem handoffs (rounds : Passages (Script.protocol ports 0 script) slots calls last rest) :
    ∃ k, Handoffs script k slots calls last rest := by
  induction rounds with
  | nil => exact ⟨0,.nil⟩
  | cons end_ fit _ ih =>
    obtain ⟨k,more⟩ := ih
    exact ⟨k+1,.cons (reached end_) fit more⟩

theorem Procedure.entered (seen : Procedure.Conforms p env point)
    (partition : env.calls = before ++ calls)
    (at_ : Evaluates env p.script before (.enter site inputs resume)) :
    Allows env point (.enter inputs resume) calls := by
  cases point with
  | returned ok out => exact Responds.disposition seen partition at_
  | request name args =>
    have issued : Issues env p.script (before ++ calls) name args := partition ▸ seen
    exact issued.due at_

/-- At a while statement, the reached request or return is explained
by a finite sequence of complete rounds, then one final observation
in a round. This phase can use the standard ownership theorems for a
source request or disposition. -/
theorem Procedure.visits {ports : Ports} {round : List Placement → Script} (seen : Procedure.Conforms p env point) (partition : env.calls = before ++ calls)
    (at_ : Evaluates env p.script before
      (.enter site inputs (fun ps => Script.protocol ports 0 (round ps)))) :
    ∃ ps start count last rest, Saved env inputs.values ps start ∧
      Handoffs (round ps) count start calls last rest ∧
      (Procedure.mk ports (round ps)).Conforms ⟨last,rest⟩ point := by
  have accepted := p.entered seen partition at_
  cases accepted with
  | enter fit steps final =>
    obtain ⟨k,visits⟩ := handoffs steps
    exact ⟨_,_,k,_,_,fit,visits,Procedure.conforms _ final⟩

end Vive.Compiler.Correspondence.Marked.Body
