-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Typed
import Vive.Core.Typing.Rules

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
def AtIntegerFrame (p : Checked) (root : String) (notes : Typing.Notes) (f : Frame) : Prop :=
  Typing.Reached p root notes f.proc f.pc ∧ ∃ s, notes.point f.proc.decl.name f.pc = some s ∧
    IntegerFrame (Typing.env p f.proc.decl notes.plan) s.frame f.slots

private theorem holds_of_fits (fit : Typing.Fits g f t) (live : Typing.Holds t i true) :
    Typing.Holds f i true := by
  obtain ⟨s, found, occ⟩ := live
  have inside : i < f.size := by
    rw [fit.1, ← fit.2.1]
    exact (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨f[i], getElem?_pos f i inside, ?_⟩
  have weak := fit.get i
  simp only [getElem?_pos f i inside, found, Option.getD_some] at weak
  rcases weak with same | ⟨_, rfl, _⟩ | ⟨reader, _, _, _⟩
  · rwa [same]
  · contradiction
  · cases e : f[i] <;> simp [e, Typing.reader, Typing.occupied] at reader ⊢

private theorem IntegerFrame.weaken (holds : IntegerFrame g held slots) (fit : Typing.Fits g held other) :
    IntegerFrame g other slots := by
  refine ⟨holds.1, fun i d bound ty => ?_⟩
  obtain ⟨rep, valid⟩ := holds.2 i d bound ty
  exact ⟨rep, fun live => valid (holds_of_fits fit live)⟩

private theorem refusal_checked (refusal : meaning op a b = none) : op.fn.checked := by
  obtain ⟨fn, src, d⟩ := op
  cases fn <;> first | rfl | contradiction

private theorem refuses_integer (refusal : meaning op a b = none) :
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
  obtain ⟨path, s, found, aligned⟩ := atSite
  obtain ⟨_, _, _, t, known, _, ins, here, _, instruction, flows⟩ := Typing.reachable_typed typed path
  cases Option.some.inj (known.symm.trans found)
  cases Option.some.inj (here.symm.trans site)
  cases instruction with
  | step operands reads =>
    obtain ⟨a, b, inputs, ran, contains, valid⟩ :=
      typed_integer (p := p) (policy := policy) (stack := stack) (mem := mem) f site operands reads aligned
    refine ⟨a, b, inputs, ran, contains, ?_⟩
    let g := Typing.env p f.proc.decl notes.plan
    let instr := Op.scalar dst (.integer op lhs rhs)
    let v := meaning op a b
    let next := successor f op.dst dst yes no v
    have edge : Typing.Next g f.pc s (.step instr yes no) next.pc (Typing.advance g s instr v.isSome) := by
      unfold next
      cases h : v with
      | none => exact .refusal (refuses_integer h)
      | some _ => exact .success
    have reaches : Typing.Reached p root notes f.proc next.pc :=
      .next path site (by simpa only [found, Option.getD_some] using edge)
    obtain ⟨_, dest, point, fit, _⟩ := flows _ _ edge
    have same : next.proc = f.proc := by unfold next; cases v <;> rfl
    change AtIntegerFrame p root notes next
    unfold AtIntegerFrame
    rw [same]
    exact ⟨reaches, dest, point, valid.weaken fit⟩

end ViveProofs.Arithmetic
