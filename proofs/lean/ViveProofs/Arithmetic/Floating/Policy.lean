-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Machine
import Vive.Core.ScalarReference

/-!
# VC-007 · Choosing a NaN payload at the producing instruction

`scalarStep_iff` and `machine_permitted_iff` characterize Core's
`Reference.ScalarStep` and `Machine.Permitted` by mathematical
predictions. Each permitted result is either the reference bits or a
quiet NaN at an arithmetic instruction whose reference result is also
a quiet NaN. The step writes the chosen bits to the destination, so
any subsequent bit extraction observes the choice made at that site.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference

theorem canonical_quiet (p : Precision) : Quiet p (quietNaN p) := by
  rw [← quiet_iff, decode_canonical]
  rfl

theorem Root.allows (h : Root.bits p x raw) : x.permitted p raw := by
  cases x with
  | radical => exact h
  | known n =>
    cases n <;> try exact h
    change raw = quietNaN p at h
    rw [h]
    exact canonical_quiet p

theorem Prediction.allows (ref : Prediction.reference pred v) : pred.permitted v := by
  cases pred with
  | fixed => exact ref
  | rounded =>
    obtain ⟨x, rfl, val⟩ := ref
    exact ⟨x, rfl, Root.allows val⟩

/-- Distinct outcomes are possible only when both are quiet NaNs and
    the instruction performs arithmetic. -/
theorem Prediction.choice (valid : Prediction.valid pred) (ref : pred.reference a) (choice : pred.permitted b) :
    a = b ∨ ∃ p x y, pred.rounds ∧ a = some (.fp p x) ∧ b = some (.fp p y) ∧ Quiet p x ∧ Quiet p y := by
  cases pred with
  | fixed => exact Or.inl (ref.trans choice.symm)
  | rounded p r =>
    obtain ⟨x, rfl, canon⟩ := ref
    obtain ⟨y, rfl, chosen⟩ := choice
    have eq := Root.bits_iff (b := y) canon valid
    by_cases same : x = y
    · rw [same]; exact Or.inl rfl
    cases r with
    | radical => exact (same (eq.mpr chosen)).elim
    | known n =>
      cases n <;> try exact (same (eq.mpr chosen)).elim
      exact Or.inr ⟨p, x, y, rfl, rfl, rfl, Root.allows canon, chosen⟩

theorem Inputs.accept (input : Inputs slots op pred) (choice : pred.permitted v) :
    ScalarStep policy slots mem dst op ⟨v.isSome, write slots dst v, mem⟩ := by
  obtain ⟨ref, ran, spec⟩ := input.runs
  obtain equal | ⟨p, x, y, arith, rfl, rfl, orig, to_⟩ := Prediction.choice input.valid spec choice
  · subst v
    exact .canonical (input.effect spec)
  · have rounds := input.rounds.trans arith
    exact .nan rounds ran ((quiet_iff ..).mpr orig) ((quiet_iff ..).mpr to_)

theorem scalarStep_iff (fp : floating op) : ScalarStep policy slots mem dst op out ↔
    ∃ pred v, Inputs slots op pred ∧ pred.permitted v ∧ out = ⟨v.isSome, write slots dst v, mem⟩ := by
  constructor
  · intro valid
    cases valid with
    | canonical ran =>
      obtain ⟨pred, v, i, ref, result⟩ := (effect_iff fp).mp ran
      exact ⟨pred, v, i, Prediction.allows ref, result⟩
    | @nan p x y arithmetic computed orig to_ =>
      obtain ⟨pred, i, ref⟩ := (scalarResult_iff fp).mp computed
      have original : Quiet p x := (quiet_iff ..).mp orig
      have chosen : Quiet p y := (quiet_iff ..).mp to_
      have obs : observes op.arithmetic (some (.fp p x)) (some (.fp p y)) := by
        rw [arithmetic]
        exact ⟨_, _, _, rfl, rfl, (agrees_iff ..).mpr (.inl ⟨original.1, chosen⟩)⟩
      exact ⟨pred, _, i, (i.observes_iff ref).mp obs, rfl⟩
  · rintro ⟨pred, v, i, valid, rfl⟩
    exact i.accept valid

/-- The permitted transition writes the chosen result before entering
    the continuation. This fixes the value seen by later instructions. -/
theorem machine_permitted_iff (fp : floating op)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) :
    Machine.Permitted p policy f stack mem out ↔
    ∃ pred v, Inputs f.slots op pred ∧ pred.permitted v ∧ out = .next (successor f dst yes no v) stack mem := by
  constructor
  · intro valid
    cases valid with
    | ordinary ran =>
      obtain ⟨pred, v, i, ref, eq⟩ := (advance_iff fp site).mp ran
      exact ⟨pred, v, i, Prediction.allows ref, eq⟩
    | scalar pc step =>
      cases Option.some.inj (pc.symm.trans site)
      obtain ⟨pred, v, i, permit, rfl⟩ := (scalarStep_iff fp).mp step
      exact ⟨pred, v, i, permit, rfl⟩
  · rintro ⟨pred, v, i, permit, rfl⟩
    exact .scalar site (i.accept permit)

theorem Inputs.permitted_iff (input : Inputs f.slots op pred)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) :
    Machine.Permitted p policy f stack mem out ↔
    ∃ v, pred.permitted v ∧ out = .next (successor f dst yes no v) stack mem := by
  rw [machine_permitted_iff input.isFloating site]
  constructor
  · rintro ⟨other, v, i, allowed, result⟩
    cases input.unique i
    exact ⟨v, allowed, result⟩
  · rintro ⟨v, allowed, result⟩
    exact ⟨pred, v, input, allowed, result⟩

/-- The producing instruction may choose a payload. Export immediately
    afterwards has exactly one outcome and publishes those same bits. -/
theorem Inputs.export_choice (input : Inputs slots op pred) (inside : dst < slots.size)
    (allowed : pred.permitted (some (.fp p bits))) :
    let next := write slots dst (some (.fp p bits))
    ScalarStep policy slots mem dst op ⟨true, next, mem⟩ ∧
      (ScalarStep policy next mem out (.bits p dst) e ↔
        e = ⟨true, write next out (some (.word bits.toNat.toUInt64)), mem⟩) := by
  refine ⟨input.accept allowed, ?_⟩
  have cell : FloatAt (write slots dst (some (.fp p bits))) p dst bits := write_some slots inside _
  have i : Inputs _ (.bits p dst) _ := Instruction.bits cell
  rw [ScalarStep.bitOnly rfl, i.effect rfl]
  simp only [Except.ok.injEq, Option.isSome_some, eq_comm]

end ViveProofs.Arithmetic.Floating
