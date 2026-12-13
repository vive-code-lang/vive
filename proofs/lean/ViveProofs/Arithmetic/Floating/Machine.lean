-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Arithmetic.Floating.Instruction
import ViveProofs.Arithmetic.Reference

/-!
# VC-007 · Floating-point scalar instructions in the reference machine

An input word comes from a literal or a word slot. Each floating
operand comes from a slot with exactly the required precision.
`scalarResult_iff` characterizes the reference instruction result in
terms of these stored bits and the mathematical instruction contract.

`Inputs.advance` gives the transition to the selected successor,
including refusal on an out-of-range raw word. It applies when the
destination is also an operand. `Inputs.execution_iff` gives the
complete executions after that step under any provider.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

def WordAt (slots : Slots) : Arg → UInt64 → Prop
  | .lit n, w => n = w
  | .reg i, w => slots[i]? = some (some (.word w))

def FloatAt (slots : Slots) (p : Precision) (i : Nat) (a : Raw p) : Prop :=
  slots[i]? = some (some (.fp p a))

def IntegerAt (slots : Slots) (a : Arg) (w : UInt64) := readInteger slots a = .ok w

abbrev Inputs (slots : Slots) := Instruction (WordAt slots) (IntegerAt slots) (FloatAt slots)

private theorem live_iff (slots : Slots) (i : Nat) (v : Value) :
    liveAt slots i = .ok v ↔ slots[i]? = some (some v) := by
  unfold liveAt
  cases slots[i]? with
  | none => simp
  | some slot => cases slot <;> simp

theorem read_word_iff (slots : Slots) (a : Arg) (w : UInt64) :
    readArg slots a = .ok w ↔ WordAt slots a w := by
  cases a with
  | lit => simp [readArg, WordAt, pure, Except.pure]
  | reg i =>
    simp only [readArg, except_bind_ok_iff, live_iff, WordAt]
    constructor
    · rintro ⟨v, read, h⟩
      cases v <;> try contradiction
      cases Except.ok.inj h
      exact read
    · exact fun h => ⟨.word w, h, rfl⟩

theorem read_float_iff (slots : Slots) (p : Precision) (i : Nat) (a : Raw p) :
    readFloat slots p i = .ok a ↔ FloatAt slots p i a := by
  simp only [readFloat, except_bind_ok_iff, live_iff, FloatAt]
  constructor
  · rintro ⟨v, read, h⟩
    cases v <;> try contradiction
    case fp q bits =>
      by_cases same : q = p
      · subst q
        simp [pure, Except.pure] at h
        rwa [h] at read
      · simp [same] at h
  · exact fun h => ⟨.fp p a, h, by simp [pure, Except.pure]⟩

theorem Inputs.unique (left : Inputs slots op pred) (right : Inputs slots op other) : pred = other := by
  cases left <;> cases right <;> simp only [IntegerAt, ← read_word_iff, ← read_float_iff] at * <;> simp_all

theorem Inputs.runs (input : Inputs slots op pred) :
    ∃ v, scalarResult slots op = .ok v ∧ pred.reference v := by
  cases input <;> simp only [IntegerAt, ← read_word_iff, ← read_float_iff] at * <;>
    simp only [scalarResult, *, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  case fromBits => unfold fromBits; split <;> exact ⟨_, rfl, rfl⟩
  case bits => exact ⟨_, rfl, rfl⟩
  case neg =>
    refine ⟨_, rfl, ?_⟩
    simp only [Prediction.reference, ← unpack_negate, encode_unpack]
  case ofInt => exact ⟨_, rfl, _, rfl, pack_spec _ _ _ _ _ Nat.zero_lt_one⟩
  case convert => exact ⟨_, rfl, _, rfl, convert_spec ..⟩
  case sqrt => exact ⟨_, rfl, _, rfl, sqrt_spec ..⟩
  case binary => exact ⟨_, rfl, _, rfl, binary_spec ..⟩
  case fma => exact ⟨_, rfl, _, rfl, fma_spec ..⟩

theorem Inputs.result_iff (i : Inputs slots op pred) : scalarResult slots op = .ok v ↔ pred.reference v := by
  obtain ⟨w, ran, ref⟩ := i.runs
  rw [ran, Except.ok.injEq]
  exact ⟨fun eq => eq ▸ ref, Prediction.unique i.valid ref⟩

private theorem inputs_of_run (fp : floating op) (ran : scalarResult slots op = .ok v) :
    ∃ pred, Inputs slots op pred := by
  cases op <;> try contradiction
  all_goals
    simp only [scalarResult, except_bind_ok_iff, read_float_iff, read_word_iff] at ran
    obtain ⟨x, hx, rest⟩ := ran
  case fromBits => exact ⟨_, .fromBits hx⟩
  case bits => exact ⟨_, .bits hx⟩
  case neg => exact ⟨_, .neg hx⟩
  case ofInt => exact ⟨_, .ofInt hx⟩
  case sqrt => exact ⟨_, .sqrt hx⟩
  case convert => exact ⟨_, .convert hx⟩
  case binary =>
    obtain ⟨_, hy, _⟩ := rest
    exact ⟨_, .binary hx hy⟩
  case fma =>
    obtain ⟨_, hy, _, hz, _⟩ := rest
    exact ⟨_, .fma hx hy hz⟩

theorem scalarResult_iff (fp : floating op) :
    scalarResult slots op = .ok v ↔ ∃ pred, Inputs slots op pred ∧ pred.reference v := by
  constructor
  · intro ran
    obtain ⟨pred, i⟩ := inputs_of_run fp ran
    exact ⟨pred, i, i.result_iff.mp ran⟩
  · rintro ⟨pred, i, r⟩
    exact i.result_iff.mpr r

theorem refusal_iff (fp : floating op) : scalarResult slots op = .ok none ↔
    ∃ a w, op = .fromBits .binary32 a ∧ WordAt slots a w ∧ 2 ^ 32 ≤ w.toNat := by
  rw [scalarResult_iff fp]
  constructor
  · rintro ⟨_, i, h⟩
    exact i.refusal h
  · rintro ⟨a, w, rfl, x, bound⟩
    exact ⟨_, .fromBits x, ((fromBits_refuses ..).mpr ⟨rfl, bound⟩).symm⟩

/-- The language accepts exactly the deterministic result, with the
    choice of a quiet NaN for an invalid arithmetic result. -/
theorem permitted_iff (fp : floating op) :
    (∃ ref, scalarResult slots op = .ok ref ∧ observes op.arithmetic ref actual) ↔
    ∃ pred, Inputs slots op pred ∧ pred.permitted actual := by
  constructor
  · rintro ⟨ref, ran, obs⟩
    obtain ⟨pred, i, h⟩ := (scalarResult_iff fp).mp ran
    exact ⟨pred, i, (i.observes_iff h).mp obs⟩
  · rintro ⟨pred, i, h⟩
    obtain ⟨ref, ran, obs⟩ := i.runs
    exact ⟨ref, ran, (i.observes_iff obs).mpr h⟩

def write (slots : Slots) (dst : Nat) : Option Value → Slots
  | none => slots
  | some v => slots.set! dst (some v)

theorem write_some (slots : Slots) (inside : dst < slots.size) (v : Value) :
    (write slots dst (some v))[dst]? = some (some v) := by
  simp [write, Array.set!_eq_setIfInBounds, inside]

theorem write_other (slots : Slots) (apart : dst ≠ i) (v : Option Value) :
    (write slots dst v)[i]? = slots[i]? := by
  cases v <;> simp [write, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne apart]

theorem Inputs.effect (input : Inputs slots op pred) (ref : pred.reference v) :
    runOp policy slots mem (.scalar dst op) = .ok ⟨v.isSome, write slots dst v, mem⟩ := by
  have ran := input.result_iff.mpr ref
  cases v <;> simp [runOp, ran, write, pure, Except.pure, bind, Except.bind]

theorem effect_iff (fp : floating op) : runOp policy slots mem (.scalar dst op) = .ok out ↔
    ∃ pred v, Inputs slots op pred ∧ pred.reference v ∧ out = ⟨v.isSome, write slots dst v, mem⟩ := by
  constructor
  · intro ran
    cases h : scalarResult slots op with
    | error => simp [runOp, h, bind, Except.bind] at ran
    | ok v =>
      obtain ⟨pred, i, r⟩ := (scalarResult_iff fp).mp h
      exact ⟨pred, v, i, r, Except.ok.inj (ran.symm.trans (i.effect r))⟩
  · rintro ⟨pred, v, i, r, rfl⟩
    exact i.effect r

def successor (f : Frame) (dst yes no : Nat) (v : Option Value) : Frame :=
  { f with pc := if v.isSome then yes else no, slots := write f.slots dst v }

theorem Inputs.advance (input : Inputs f.slots op pred) (ref : pred.reference v)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) :
    advance p policy f stack mem = .ok (.next (successor f dst yes no v) stack mem) := by
  simp [Machine.advance, site, input.effect ref, successor, pure, Except.pure, bind, Except.bind]

/-- The operands, mathematical outcome and continuation together are
    necessary and sufficient for a successful machine transition. -/
theorem advance_iff (fp : floating op) (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) :
    advance p policy f stack mem = .ok out ↔
    ∃ pred v, Inputs f.slots op pred ∧ pred.reference v ∧ out = .next (successor f dst yes no v) stack mem := by
  constructor
  · intro ran
    cases h : runOp policy f.slots mem (.scalar dst op) with
    | error => simp [Machine.advance, site, h, bind, Except.bind] at ran
    | ok effect =>
      obtain ⟨pred, v, i, r, _⟩ := (effect_iff fp).mp h
      exact ⟨pred, v, i, r, Except.ok.inj (ran.symm.trans (i.advance r site))⟩
  · rintro ⟨pred, v, i, r, rfl⟩
    exact i.advance r site

theorem Inputs.execution_iff (input : Inputs f.slots op pred) (ref : pred.reference v)
    (site : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no)) :
    Provider.Execution p policy oracle f stack mem host result final state ↔
      Provider.Execution p policy oracle (successor f dst yes no v) stack mem host result final state :=
  continuation_iff (input.advance ref site)

end ViveProofs.Arithmetic.Floating
