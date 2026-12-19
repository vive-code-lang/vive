-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Typed
import ViveProofs.Arithmetic.Frame
import ViveProofs.Typing.Refinement

/-!
# VC-001 · Reachable integer instructions

The typing rules account for both ordinary exits and weaken slot states
at joins. For a reachable fixed integer instruction, `reachable_integer`
gives the actual machine successor and establishes the integer slot
invariant for the annotation at the selected continuation.
-/

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

/-- The instruction is reachable by the typing rules, and the concrete
    integers satisfy the incoming context there. -/
abbrev AtIntegerFrame := AtFrame IntegerFrame

theorem IntegerFrame.weaken (holds : IntegerFrame g held slots) (fit : Typing.Fits g held other) :
    IntegerFrame g other slots := by
  refine ⟨holds.1, fun i d bound ty => ?_⟩
  obtain ⟨rep, valid⟩ := holds.2 i d bound ty
  exact ⟨rep, fun live => valid (ViveProofs.Typing.holds_of_fits fit live)⟩

theorem refusal_checked (refusal : meaning op a b = none) : op.fn.checked := by
  obtain ⟨fn, src, d⟩ := op
  cases fn <;> first | rfl | contradiction

theorem refuses_integer (refusal : meaning op a b = none) :
    Typing.refuses g pc s (.scalar dst (.integer op lhs rhs)) := by
  have checked := refusal_checked refusal
  obtain ⟨f, vacancy⟩ := s
  cases vacancy <;> change (op.fn.checked && true) = true <;> rw [checked] <;> rfl

/-- From any reachable typed integer instruction the mathematical operation
    determines the machine step. Its result satisfies the declared interval,
    and the successor is reachable with matching integer slots. -/
theorem reachable_integer (typed : Typing.WellTyped p root notes) (atSite : AtIntegerFrame p root notes f)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst (.integer op lhs rhs)) yes no)) :
    ∃ a b, IntegerInputs f.slots op lhs rhs a b ∧
      let value := meaning op a b
      let next := successor f op.dst dst yes no value
      advance p policy f stack mem = .ok (.next next stack mem) ∧
        (∀ n, value = some n → op.dst.contains n) ∧ AtIntegerFrame p root notes next := by
  obtain ⟨s, aligned, operands, reads, flow⟩ :=
    AtFrame.instruction typed atSite site IntegerFrame.weaken
  obtain ⟨a, b, inputs, ran, contains, valid⟩ :=
    typed_integer (p := p) (policy := policy) (stack := stack) (mem := mem) f site operands reads aligned
  refine ⟨a, b, inputs, ran, contains, ?_⟩
  cases h : meaning op a b with
  | none =>
    rw [h] at valid
    exact flow (.refusal (refuses_integer h)) valid
  | some n =>
    rw [h] at valid
    exact flow .success valid

end ViveProofs.Arithmetic
