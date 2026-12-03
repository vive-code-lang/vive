-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Pass

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

attribute [usage_steps] Still.pure Still.get Still.lift Checks.failed Checks.error_

@[usage_steps] theorem fresh_still (t) : Still (fresh t) keep := by
  unfold fresh
  preserve

@[usage_steps] theorem typeOf_still (v) : Still (typeOf v) keep := by
  unfold typeOf
  preserve

@[usage_steps] theorem known_still (s v m) : Still (known s v m) keep := by
  unfold known
  preserve

@[usage_steps] theorem require_still (c) : Still (require c) keep := by
  unfold require
  preserve

@[usage_steps] theorem stored_still (e) : Still (stored e) keep := by
  unfold stored
  preserve

@[usage_steps] theorem settled_still (s) : Still (settled s) keep := by
  unfold settled
  preserve

@[usage_steps] theorem samePending_still (s p) : Still (samePending s p) keep := by
  unfold samePending
  preserve

@[usage_steps] theorem track_still (s) : Still (track s) keep := by
  unfold track
  preserve

@[usage_steps] theorem lookup_still (t) : Still (lookup t) keep := by
  unfold lookup
  preserve

@[usage_steps] theorem note_still (s v target) : Still (note s v target) keep := by
  unfold note
  preserve

@[usage_steps] theorem physical_still (e bound code) : Still (physical e bound code) keep := by
  unfold physical
  preserve

@[usage_steps] theorem equate_still (s e) : Still (equate s e) keep := by
  constructor
  intro q x z h
  unfold Reads equate at h
  split at h <;> cases h
  exact .copy rfl rfl rfl

@[usage_steps] theorem specify_still (s v t) : Still (specify s v t) keep := equate_still ..

@[usage_steps] theorem unify_still (s v w) : Still (unify s v w) keep := equate_still ..

@[usage_steps] theorem bind_still (t v i p) : Still (Elaboration.bind t v i p) false := by
  unfold Elaboration.bind
  refine Checks.before (track_still _) ?_
  intro _
  constructor
  intro q x z h
  cases x
  simp [ViveProofs.Parser.reads_ite,atSite_failed,and_assoc,exists_eq_left',exists_and_left] at h
  obtain ⟨_,rfl⟩ := h
  exact .changes rfl rfl

@[usage_steps] theorem consumes (name : Token) : Checks (take name.text) (awaitObservation name) keep := by
  constructor
  intro s _ t h
  obtain ⟨l,_,_,live,here,_,rfl⟩ := await_iff.mp h
  refine ⟨⟨rfl,fun _ => rfl⟩,fun _ => .consume here ?_⟩
  intro n
  by_cases eq : name.text = n
  · subst n
    simp [owed,live,Std.HashSet.contains_erase]
  · simp [owed,Std.HashSet.contains_erase,eq]

end ViveProofs.Scheduling.Scope.Usage
