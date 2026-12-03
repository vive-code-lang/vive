-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Policy
import ViveProofs.Arithmetic.Frame
import Vive.Core.Reference.Typing.Scalar
import Vive.Core.Reference.Refusal

/-!
# VC-007 · Typed floating-point transitions

The static rules at a reachable instruction determine the required
carriers and precision. The physical frame invariant supplies its
actual input bits. `reachable_floating` gives the mathematical
prediction and the ordinary reference step. Every value allowed by
the language, including an alternative quiet NaN, preserves the
typed slot invariant at the chosen successor.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference
open FrameOccupancy.Composition (Shaped)

private theorem replace_bits (shape : Shaped rs form (.fp p x)) : Shaped rs form (.fp p y) := by
  cases shape <;> constructor

/-- A chosen NaN retains the precision required by the destination. -/
theorem realizes_step (state : Typed.Realizes g held slots)
    (types : Typing.HasOperands g (.scalar dst op)) (reads : Typing.Reads g held (.scalar dst op))
    (step : ScalarStep policy slots mem dst op effect) :
    Typed.Realizes g (Typing.result g held (.scalar dst op) effect.ok) effect.slots := by
  cases step with
  | canonical ran => exact state.scalar types reads ran
  | nan _ computed =>
    rw [Typed.scalar_writes]
    exact state.write (Typing.writeState_occupied ..) (replace_bits (state.scalarValue types reads computed))

private theorem refusal_edge (step : ScalarStep policy slots mem dst op ⟨false, slots, mem⟩) :
    Typing.refuses g pc s (.scalar dst op) := by
  cases step with
  | canonical ran =>
    rcases runOp_outcome ran with ok | allowed
    · contradiction
    obtain ⟨_, vacancy⟩ := s
    cases vacancy <;> change ((Op.scalar dst op).canTakeFailure && true) = true <;> rw [allowed] <;> rfl

/-- The input frame satisfies the physical-slot interpretation of the
    declared context at this reachable program counter. -/
abbrev AtTypedFrame := AtFrame Typed.Realizes

theorem reachable_floating (typed : Typing.WellTyped p rootName notes)
    (atSite : AtTypedFrame p rootName notes f)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) (fp : floating op) :
    ∃ pred v, Inputs f.slots op pred ∧ pred.reference v ∧
      Machine.advance p policy f stack mem = .ok (.next (successor f dst yes no v) stack mem) ∧
      ∀ choice, pred.permitted choice → AtTypedFrame p rootName notes (successor f dst yes no choice) := by
  obtain ⟨s, aligned, types, reads, flow⟩ :=
    AtFrame.instruction typed atSite site Typed.Realizes.weaken
  have state := aligned.retire (.scalar dst op)
  obtain ⟨v, ran⟩ := state.scalarResult types reads
  obtain ⟨pred, input, result⟩ := (scalarResult_iff fp).mp ran
  refine ⟨pred, v, input, result, input.advance result site, ?_⟩
  intro choice value
  have step := input.accept (dst := dst) (policy := policy) (mem := mem) value
  have after := realizes_step state types reads step
  cases choice with
  | none => exact flow (.refusal (refusal_edge step)) after
  | some => exact flow .success after

end ViveProofs.Arithmetic.Floating
