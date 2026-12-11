-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.Division
import ViveProofs.Compiler.Shift

/-! Definedness and outcomes of a selected checked integer plan. -/

namespace ViveProofs.Compiler
open Vive.Core Vive.Core.Native.Integer Arithmetic

theorem checked_plan_iff (op : IntOp) : (checkedPlan? op).isSome = op.fn.checked := by
  obtain ⟨fn,src,d⟩ := op
  cases fn <;> rfl

/-- The selected target plan is defined and matches both outcomes of the
    source operation, including when the result fits the storage but falls
    outside its declared interval. -/
theorem plan_correct (selected : checkedPlan? op = some plan)
    (same : op.fn ≠ .cast → op.src = op.dst.rep)
    (hd : Representable op.dst) (ha : InRange op.src a) (hb : InRange op.src b) :
    run plan a b = outcome (meaning op a b) := by
  obtain ⟨fn, src, d⟩ := op
  change Representable d at hd
  change InRange src a at ha
  change InRange src b at hb
  change fn ≠ .cast → src = d.rep at same
  cases fn <;> simp only [checkedPlan?, Option.some.injEq] at selected <;>
    first | contradiction | subst plan
  case cast | neg | add | sub | mul =>
    simp [run, rejects, compute, operand, builtin, meaning, finish_overflow hd]
  all_goals have eq := same (by intro h; cases h)
  all_goals subst src
  case div => exact quotient_correct d a b hd ha hb
  case rem => exact remainder_correct d a b ha hb
  case shiftL => exact shiftLeft_correct d a b hd ha hb
  case shiftR => exact shiftRight_correct d a b hd ha hb

end ViveProofs.Compiler
