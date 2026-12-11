-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Headers
import Vive.Surface.Elaboration.PrivateInputs
import Vive.Surface.Elaboration.Solver
import ViveProofs.Effects.Generation.Solver

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- Header validation can only change the store through its type reads. -/
theorem contract_reads {R : Problem → Problem → Prop} [Std.Refl R] [Trans R R R]
    (read : ∀ site i msg, Relates R (known site i msg)) (w : Work) (sig : Signature) :
    Relates R (w.checkContract sig) := by
  have reject (site code msg) : Relates R (atSite (α := Unit) site code msg) := by
    constructor
    intro _ _ _ bad
    cases bad
  unfold Work.checkContract Contract.readResult Contract.checkViews Contract.checkValues
    Contract.visitInputs Contract.checkView Contract.checkValueInput Contract.readInput Contract.requireValue
  repeat' first
    | with_reducible exact read ..
    | with_reducible exact reject ..
    | with_reducible exact Relates.get
    | with_reducible exact Relates.lift _
    | with_reducible exact Relates.pure _
    | flow_step Relates.bind

@[effect_steps] theorem checkContract_records (w : Work) (sig : Signature) : Records False (w.checkContract sig) :=
  contract_reads known_records w sig

@[effect_steps] theorem formals_records (w) : Records False (formals w) := by
  have inputs (env native) : Records False (w.function.params.foldlM (w.addParameter env native) (#[], {})) := by
    apply Relates.array_fold
    intro acc p
    unfold Work.addParameter
    preserves_scopes
  unfold formals
  preserves_scopes

@[effect_steps] theorem privateInputs_records (ds) : Records False (privateInputs ds) := by
  unfold privateInputs PrivateInputs.install
  preserves_scopes

@[effect_steps] theorem instanceArgument_records (r) : Records False (Calls.instanceArgument r) := by
  unfold Calls.instanceArgument
  preserves_scopes

theorem registered (work : Array Work) : Records False (registerSignatures work) := by
  unfold registerSignatures registerWork registerImport importedFormals
  simp only [Std.HashMap.forIn_eq_forIn_toList]
  preserves_scopes

theorem prepared (ok : prepare work env ext ts = .ok checker) :
    checker.problem.templates = ts := by
  unfold prepare at ok
  obtain ⟨⟨_,q⟩,run,eq⟩ := Vive.Core.Result.bind_ok ok
  cases Except.ok.inj eq
  exact ((registered work).success (ViveProofs.Parser.finish_iff.mp run)).queue.templates

private theorem checkConstraint_records (p c) : Records False (checkConstraint p c) := by
  constructor
  intro q x z h
  unfold Reads checkConstraint at h
  dsimp only at h
  repeat' first
    | (cases h <;> exact Change.fixed rfl rfl)
    | split at h

private theorem checkUses_records (uses) : Records False (checkUses uses) := by
  apply Relates.array_fold
  rintro _ ⟨_,_⟩
  exact checkConstraint_records ..

@[effect_steps] theorem solve_records : Records False solveConstraints := by
  constructor
  intro q x z ok
  unfold Reads solveConstraints at ok
  cases solved : Defaults.solve q.store q.defaults with
  | error e => rw [solved] at ok; cases ok
  | ok store =>
    rw [solved] at ok
    have check := (checkUses_records q.constraints).success ok
    have start : Change q {q with store} False := .fixed rfl rfl
    simpa using start.then check

end ViveProofs.Effects.Generation
