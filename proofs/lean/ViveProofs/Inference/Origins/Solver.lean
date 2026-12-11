-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Flow

/-! The type solver preserves lexical visibility and origin evidence during numeric and type operations. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Unification

attribute [lexical_origin_steps] Relates.pure Relates.get Relates.lift failure

@[lexical_origin_steps] theorem fresh_ok (ty) : Checks r bs (fresh ty) := by
  constructor
  intro q x z h
  cases h
  exact fixed rfl rfl

@[lexical_origin_steps] theorem type_ok (v) : Checks r bs (typeOf v) := by
  constructor
  intro q x z h
  cases h
  exact fixed rfl rfl

@[lexical_origin_steps] theorem root_ok (v) : Checks r bs (Elaboration.root v) := by
  constructor
  intro q x z h
  cases h
  exact fixed rfl rfl

@[lexical_origin_steps] theorem equate_ok (s e) : Checks r bs (equate s e) := by
  constructor
  intro q x z h
  unfold Reads equate at h
  cases step : q.store.solve e <;> rw [step] at h <;> cases h
  exact fixed rfl rfl

@[lexical_origin_steps] theorem unify_ok (s a b) : Checks r bs (unify s a b) := equate_ok ..
@[lexical_origin_steps] theorem specify_ok (s v t) : Checks r bs (specify s v t) := equate_ok ..
@[lexical_origin_steps] theorem incompatible_ok (s a b) : Checks r bs (incompatible (α := α) s a b) := by
  unfold incompatible
  keeps_origins

@[lexical_origin_steps] theorem known_ok (s v m) : Checks r bs (known s v m) := by
  unfold known
  keeps_origins

@[lexical_origin_steps] theorem require_ok (c) : Checks r bs (require c) := by
  unfold require
  keeps_origins

@[lexical_origin_steps] theorem stored_ok (e) : Checks r bs (stored e) := by
  unfold stored
  keeps_origins

@[lexical_origin_steps] theorem settled_ok (s) : Checks r bs (settled s) := by
  unfold settled
  keeps_origins

@[lexical_origin_steps] theorem samePending_ok (s p) : Checks r bs (samePending s p) := by
  unfold samePending
  keeps_origins

@[lexical_origin_steps] theorem combine_ok (s a b) : Checks r bs (combine s a b) := by
  unfold combine
  keeps_origins

@[lexical_origin_steps] theorem track_ok (site) : Checks r bs (track site) := by
  unfold track
  keeps_origins

@[lexical_origin_steps] theorem note_ok (s v target) : Checks r bs (note s v target) := by
  unfold note
  keeps_origins

@[lexical_origin_steps] theorem physical_ok (e bound code) : Checks r bs (physical e bound code) := by
  unfold physical
  keeps_origins

theorem branches_ok (site : Site) (arms : Array α) (action : α → Solve Bool)
    (enclosed_ : ∀ a, Checks r bs (nested (action a))) : Checks r bs (branches site arms action) := by
  unfold branches
  keeps_origins

end ViveProofs.Inference.Origins
