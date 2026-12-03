-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.State

/-! The ordinary solver refines the model across reads, binding updates,
    variable allocation, equations, defaults and operation checks. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

attribute [infer_steps] Relates.pure Relates.get Relates.lift Preserving.error

@[infer_steps] theorem fresh_keeps (ty) : Preserving (fresh ty) := by
  constructor
  intro q x z h
  cases h
  exact ⟨⟨.fresh q.store ty, rfl, rfl, .fixed rfl⟩,rfl⟩

@[infer_steps] theorem typeOf_keeps (v) : Preserving (typeOf v) := by
  constructor
  intro q x z h
  cases h
  exact ⟨⟨.typeOf q.store v, rfl, rfl, .fixed rfl⟩,rfl⟩

@[infer_steps] theorem root_keeps (v) : Preserving (Elaboration.root v) := by
  constructor
  intro q x z h
  cases h
  exact ⟨⟨.typeOf q.store v, rfl, rfl, .fixed rfl⟩,rfl⟩

@[infer_steps] theorem equate_keeps (site e) : Preserving (equate site e) := by
  constructor
  intro q x z h
  unfold Reads equate at h
  cases step : q.store.solve e <;> rw [step] at h <;> cases h
  exact ⟨⟨.solve step, rfl, rfl, .fixed rfl⟩,rfl⟩

@[infer_steps] theorem unify_keeps (s a b) : Preserving (unify s a b) := equate_keeps ..
@[infer_steps] theorem specify_keeps (s v t) : Preserving (specify s v t) := equate_keeps ..

theorem known_reads (site i msg q t z) : Reads (Elaboration.known site i msg) q t z ↔
    (q.store.typeOf i).1 = some t ∧ {q with store := (q.store.typeOf i).2} = z := by
  let state := {q with store := (q.store.typeOf i).2}
  change (match (q.store.typeOf i).1 with
    | some ty => pure ty
    | _ => atSite site "S_INFERENCE" msg : Solve Ty) state = .ok t z ↔ _
  cases (q.store.typeOf i).1 with
  | none =>
    constructor
    · intro h
      cases h
    · intro h
      cases h.1
  | some x =>
    change EStateM.Result.ok x state = .ok t z ↔ _
    simp [state]

theorem known_value (h : Reads (known site i msg) q t z) : (q.store.typeOf i).1 = some t :=
  ((known_reads ..).mp h).1

@[infer_steps] theorem incompatible_keeps (s a b) : Preserving (incompatible (α := α) s a b) :=
  Preserving.error ..

@[infer_steps] theorem known_keeps (s v m) : Preserving (known s v m) := by
  unfold known
  retains_types

@[infer_steps] theorem require_keeps (c) : Preserving (require c) := by
  apply Relates.modify
  intro q
  exact ⟨⟨.refl _, rfl, rfl, .demanded q c⟩,rfl⟩

@[infer_steps] theorem stored_keeps (e) : Preserving (stored e) := by
  unfold stored
  retains_types

@[infer_steps] theorem settled_keeps (s) : Preserving (settled s) := by
  unfold settled
  retains_types

@[infer_steps] theorem samePending_keeps (s p) : Preserving (samePending s p) := by
  unfold samePending
  retains_types

@[infer_steps] theorem combine_keeps (s a b) : Preserving (combine s a b) := by
  unfold combine
  retains_types

@[infer_steps] theorem track_keeps (s) : Preserving (track s) := by
  unfold track
  retains_types

@[infer_steps] theorem lookup_keeps (t) : Preserving (lookup t) := by
  unfold lookup
  retains_types

@[infer_steps] theorem note_keeps (site v target) : Preserving (note site v target) := by
  unfold note
  retains_types

@[infer_steps] theorem physical_keeps (e bound code) : Preserving (physical e bound code) := by
  unfold physical
  retains_types

theorem nested_keeps {op : Solve α} (h : Preserving op) : Preserving (nested op) := by
  unfold nested
  retains_types

theorem branches_keep (site : Site) (arms : Array α) (action : α → Solve Bool)
    (h : ∀ a, Preserving (action a)) : Preserving (branches site arms action) := by
  unfold branches nested
  retains_types

private theorem reads_set (next : Problem) : Reads (set next) q (v : Unit) z ↔ next = z := by
  cases v
  exact ViveProofs.Parser.reads_set

private theorem no_atSite : ¬Reads (atSite s code msg) q (v : α) z := by intro h; cases h

@[infer_steps] theorem bind_keeps (t v i p) : Preserving (Elaboration.bind t v i p) := by
  unfold Elaboration.bind
  refine Relates.bind (track_keeps _) ?_
  intro _
  constructor
  intro q x z h
  simp [ViveProofs.Parser.reads_ite, no_atSite, reads_set, and_assoc, exists_eq_left', exists_and_left] at h
  obtain ⟨_,rfl⟩ := h
  exact ⟨Progress.fixed rfl rfl rfl rfl, rfl⟩

@[infer_steps] theorem bindObservation_keeps (t) : Preserving (bindObservation t) := by
  unfold bindObservation
  refine Relates.bind (fresh_keeps _) ?_
  intro _
  constructor
  intro q x z h
  simp [ViveProofs.Parser.reads_ite, no_atSite, reads_set, and_assoc, exists_eq_left', exists_and_left] at h
  obtain ⟨_,rfl,_⟩ := h
  exact ⟨Progress.fixed rfl rfl rfl rfl, rfl⟩

@[infer_steps] theorem awaitObservation_keeps (t) : Preserving (awaitObservation t) := by
  constructor
  intro q x z h
  simp only [awaitObservation, reads_bind, ViveProofs.Parser.reads_get, and_assoc, exists_eq_left'] at h
  cases found : q.locals[t.text]? <;> simp [found, ViveProofs.Parser.reads_ite, no_atSite, reads_set, and_assoc, exists_eq_left', exists_and_left] at h
  obtain ⟨_,_,_,rfl,_⟩ := h
  exact ⟨Progress.fixed rfl rfl rfl rfl, rfl⟩

theorem checkConstraint_keeps (p c) : Closing (checkConstraint p c) := by
  constructor
  intro q x z h
  unfold Reads checkConstraint at h
  dsimp only at h
  have read := Update.typeOf q.store c.subject.2
  repeat' first
    | (cases h <;> exact ⟨read, rfl, rfl, .fixed rfl⟩)
    | split at h

private theorem checkUses_keeps (uses) : Closing (checkUses uses) := by
  apply Relates.array_fold
  rintro _ ⟨_,_⟩
  exact checkConstraint_keeps ..

@[infer_steps] theorem solve_keeps : Closing solveConstraints := by
  constructor
  intro q x z ok
  unfold Reads solveConstraints at ok
  cases solved : Defaults.solve q.store q.defaults with
  | error => rw [solved] at ok; cases ok
  | ok store =>
    rw [solved] at ok
    have check := (checkUses_keeps q.constraints).success ok
    have start : Progress q {q with store} := ⟨.defaults solved, rfl, rfl, .fixed rfl⟩
    exact start.then check

end ViveProofs.Inference.Persistence
