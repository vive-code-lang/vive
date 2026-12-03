-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import ViveProofs.Arithmetic.Reachability
import ViveProofs.Compiler.Division
import ViveProofs.Compiler.Shift
import ViveProofs.Compiler.Resolution

/-!
# VC-001, VC-002, VC-003 and VC-016 · Checked integer lowering

The production compiler lowers an integer cast, negation, addition,
subtraction, multiplication, division, remainder or checked shift into
a guarded computation in a temporary. `plan_correct` proves that this
computation yields precisely the mathematical result or ordinary refusal.
This covers each refined interval fitting i8 through i64 or u8 through u64,
including casts between different source and destination representations.

`emitted_checked` identifies the plan rendered by the actual instruction
emitter, including both continuations. `reachable_checked` derives the
operand and destination conditions at a reachable typed site and
preserves alignment with the integer frame. `native_execution_iff` equates
completed reference executions before the instruction with those reached
by running its plan, for any surrounding program and provider. The
operands must hold the stated values. See `Compiler.Semantics` for
the interpretation and assumptions of native primitives.
-/

namespace ViveProofs.Compiler
open Vive.Core Vive.Core.Native Vive.Core.Native.Integer Arithmetic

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

/-- The generic instruction emitter renders this plan, with the refusal
    edge before the final write and the success edge after it. -/
def Renders (op : IntOp) (plan : CheckedPlan) : Prop :=
  ∀ (e : Emitter) (plans : List (List Nat)) (pc dst : Nat) (x y : Arg) (yes no : Nat)
      (body : Optimizer.Body) (gate : Option (GuardedAccess e.proc e.elisions.descriptors))
      (fitsBinary32 : Bool),
    Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no body gate fitsBinary32 =
      .ok (plan.render (e.arg x) (e.arg y) (e.place dst) (Vive.C.go no) ++ Vive.C.go yes)

theorem renders (selected : checkedPlan? op = some plan) : Renders op plan := by
  intro e plans pc dst x y yes no body gate fitsBinary32
  dsimp only [Instructions.emitOp]
  rw [selected]
  rfl

/-- Successful resolution of a checked instruction selects a plan. Every
    generic scalar emission of that instruction renders this plan and its
    two edges. The staged result has the mathematical meaning of the
    resolved operation for every representable pair of operands. -/
theorem emitted_checked
    (resolved : Check.resolveInteger scope fn dest args = .ok (.scalar dst (.integer op x y)))
    (checked : fn.checked) :
    ∃ plan, checkedPlan? op = some plan ∧ Renders op plan ∧
      ∀ a b, Representable op.dst → InRange op.src a → InRange op.src b →
        run plan a b = outcome (meaning op a b) := by
  obtain ⟨name, same⟩ := resolved_same resolved checked
  have valid : (checkedPlan? op).isSome := by rw [checked_plan_iff, name]; exact checked
  obtain ⟨plan, selected⟩ := Option.isSome_iff_exists.mp valid
  exact ⟨plan, selected, renders selected, fun _ _ => plan_correct selected same⟩

open Reference Reference.Machine

/-- At a typed, reachable checked integer instruction, the actual
    operands select the same successor in the native plan and reference
    machine. The successor again satisfies the integer frame invariant. -/
theorem reachable_checked (typed : Typing.WellTyped p root notes) (atSite : AtIntegerFrame p root notes f)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (checked : op.fn.checked) :
    ∃ plan a b, checkedPlan? op = some plan ∧ Renders op plan ∧ IntegerInputs f.slots op x y a b ∧
      let n := meaning op a b
      let next := successor f op.dst dst yes no n
      run plan a b = outcome n ∧ advance p policy f stack mem = .ok (.next next stack mem) ∧
        AtIntegerFrame p root notes next := by
  obtain ⟨plan, selected⟩ := Option.isSome_iff_exists.mp ((checked_plan_iff op).trans checked)
  obtain ⟨a, b, inputs, step, _, valid⟩ := reachable_integer typed atSite site
  exact ⟨plan, a, b, selected, renders selected, inputs,
    plan_correct selected (inputs.same checked) inputs.valid inputs.ha inputs.hb, step, valid⟩

/-- The checked plan can replace the Core instruction at the head of any
    computation. The result (including fault information), final memory and
    provider state agree in both directions. A refusal retains all slots,
    including a destination that is also an input. -/
theorem native_execution_iff (f : Frame)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (selected : checkedPlan? op = some plan) (same : op.fn ≠ .cast → op.src = op.dst.rep)
    (hd : Representable op.dst) (ha : InRange op.src a) (hb : InRange op.src b)
    (left : readInteger f.slots x = .ok (intWord a))
    (right : readInteger f.slots y = .ok (intWord b)) :
    Provider.Execution p policy oracle f stack mem host result final state ↔
      ∃ n, run plan a b = outcome n ∧
        Provider.Execution p policy oracle (successor f op.dst dst yes no n)
          stack mem host result final state := by
  have injective (x y : Option Int) : outcome x = outcome y ↔ x = y := by
    cases x <;> cases y <;> simp [outcome]
  rw [execution_integer_iff f site hd ha hb left right]
  simp [plan_correct selected same hd ha hb, injective]

end ViveProofs.Compiler
