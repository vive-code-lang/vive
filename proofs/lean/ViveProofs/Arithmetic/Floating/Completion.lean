-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Policy

/-!
# Completing an execution with the language's NaN choices

`Completion` closes the existing `Machine.Permitted` step relation
under ordinary execution and provider calls. Its terminal observation
includes the returned frame or fault, memory and provider state.
Every reference execution is a completion. At a floating instruction,
`completion_iff` identifies every permissible next result and the
continuation that observes the chosen bits.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

/-- A finite execution, choosing the stored NaN at its producing step. -/
inductive Completion (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Frame → List Continuation → Memory → σ → Stop → Memory → σ → Prop where
  | stop (step : Machine.Permitted p policy f stack m (.stop result mem)) :
      Completion p policy oracle f stack m host result mem host
  | next (first : Machine.Permitted p policy f stack m (.next g rest mid))
      (suffix : Completion p policy oracle g rest mid host result mem final) :
      Completion p policy oracle f stack m host result mem final
  | foreign (first : Provider.Call p oracle f stack m host (.next g rest mid) state)
      (suffix : Completion p policy oracle g rest mid state result mem final) :
      Completion p policy oracle f stack m host result mem final

theorem Completion.of_reference (ran : Provider.Execution p policy oracle f stack m host result mem final) :
    Completion p policy oracle f stack m host result mem final := by
  induction ran with
  | stop last =>
    cases last with
    | ordinary step => exact .stop (.ordinary step)
    | foreign call => cases call
  | next first _ ih =>
    cases first with
    | ordinary step => exact .next (.ordinary step) ih
    | foreign call => exact .foreign call ih

/-- An arbitrary provider cannot observe a floating-point step directly.
    Subsequent calls see the frame after the choice at this instruction. -/
theorem completion_iff (fp : floating op) (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) :
    Completion p policy oracle f stack mem host result final state ↔
    ∃ pred v, Inputs f.slots op pred ∧ pred.permitted v ∧
      Completion p policy oracle (successor f dst yes no v) stack mem host result final state := by
  constructor
  · intro ran
    cases ran with
    | stop last =>
      obtain ⟨_, _, _, _, bad⟩ := (machine_permitted_iff fp site).mp last
      contradiction
    | next first suffix =>
      obtain ⟨pred, v, i, permit, eq⟩ := (machine_permitted_iff fp site).mp first
      cases eq
      exact ⟨pred, v, i, permit, suffix⟩
    | foreign call =>
      cases call with
      | dispatch pc => cases Option.some.inj (pc.symm.trans site)
  · rintro ⟨pred, v, i, permit, suffix⟩
    exact .next ((i.permitted_iff site).mpr ⟨v, permit, rfl⟩) suffix

private theorem permitted_return (site : f.proc.code[f.pc]? = some (.ret ok)) :
    Machine.Permitted p policy f [] mem out ↔ out = .stop (.returned ok f.slots) mem := by
  have step : advance p policy f [] mem = .ok (.stop (.returned ok f.slots) mem) := by
    simp [advance, site, pure, Except.pure]
  constructor
  · intro first
    cases first with
    | ordinary ran => exact Except.ok.inj (ran.symm.trans step)
    | scalar pc => cases Option.some.inj (pc.symm.trans site)
  · rintro rfl
    exact .ordinary step

theorem completion_return (site : f.proc.code[f.pc]? = some (.ret ok)) :
    Completion p policy oracle f [] mem host result final state ↔
      result = .returned ok f.slots ∧ final = mem ∧ state = host := by
  constructor
  · intro ran
    cases ran with
    | stop last =>
      cases (permitted_return site).mp last
      exact ⟨rfl, rfl, rfl⟩
    | next start => cases (permitted_return site).mp start
    | foreign call =>
      cases call with
      | dispatch pc => cases Option.some.inj (pc.symm.trans site)
  · rintro ⟨rfl, rfl, rfl⟩
    exact .stop ((permitted_return site).mpr rfl)

end ViveProofs.Arithmetic.Floating
