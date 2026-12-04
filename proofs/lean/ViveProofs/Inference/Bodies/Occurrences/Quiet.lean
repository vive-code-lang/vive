-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Flow
import ViveProofs.Inference.Persistence.Rows

/-! Solver normalization, type equations and lexical
    checks preserve the recording of expression sites
    and the list of demanded operands. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

abbrev Silent (op : Solve α) := Relates Quiet op

scoped macro "silence" : tactic => `(tactic|
  repeat' first
    | exact Quiet.fixed rfl rfl rfl rfl
    | with_reducible exact Relates.pure _
    | with_reducible exact Relates.get
    | with_reducible exact Relates.lift _
    | flow_step Relates.bind)

@[effect_steps] theorem reject (site code msg) : Silent (atSite (α := α) site code msg) := by
  constructor
  intro q x z ok
  cases ok

@[effect_steps] theorem type_cell (i) : Silent (typeOf i) := by
  constructor; intro _ _ _ h; cases h; exact Quiet.fixed rfl rfl rfl rfl

@[effect_steps] theorem allocate (ty) : Silent (fresh ty) := by
  constructor; intro _ _ _ h; cases h; exact Quiet.fixed rfl rfl rfl rfl

@[effect_steps] theorem equation (site e) : Silent (equate site e) := by
  constructor
  intro q x z h
  unfold Parser.Reads equate at h
  cases eq : q.store.solve e <;> rw [eq] at h <;> cases h
  exact Quiet.fixed rfl rfl rfl rfl

@[effect_steps] theorem eq_type (site i ty) : Silent (specify site i ty) := equation ..
@[effect_steps] theorem same_type (site i j) : Silent (unify site i j) := equation ..
@[effect_steps] theorem get_type (s i msg) : Silent (Elaboration.known s i msg) := by unfold Elaboration.known; silence
@[effect_steps] theorem path (e) : Silent (hostPath e) := by unfold hostPath; silence
@[effect_steps] theorem no_pending (s) : Silent (settled s) := by unfold settled; silence
@[effect_steps] theorem same_pending (s p) : Silent (samePending s p) := by unfold samePending; silence

end ViveProofs.Inference.Bodies.Occurrences
