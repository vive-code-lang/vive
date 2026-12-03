-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Store
import ViveProofs.Inference.Persistence.Requests
import ViveProofs.Effects.Generation.Flow

/-! A successful body step can refine the store and record new sites.
    The prepared environment and the table of signature slots identify
    the same functions throughout this traversal. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads)
open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

structure Progress (q z : Problem) : Prop where
  update : Update q.store z.store
  env : z.env = q.env
  signatures : z.signatures = q.signatures
  carries : Carries q z

theorem Progress.store (h : Progress q z) : Retains q.store z.store := h.update.retains

theorem Progress.fixed (s : z.store = q.store) (e : z.env = q.env) (f : z.signatures = q.signatures)
    (req : requestState z = requestState q) : Progress q z :=
  ⟨by rw [s]; exact .refl _, e, f, .fixed req⟩

theorem Progress.refl (q : Problem) : Progress q q := .fixed rfl rfl rfl rfl
theorem Progress.then (h : Progress q z) (k : Progress z u) : Progress q u :=
  ⟨h.update.then k.update, k.env.trans h.env, k.signatures.trans h.signatures, h.carries.then k.carries⟩

theorem Progress.known (h : Progress q z) (ok : (q.store.typeOf i).1 = some t) :
    (z.store.typeOf i).1 = some t := h.store.known ok

instance : Std.Refl Progress := ⟨Progress.refl⟩
instance : Trans Progress Progress Progress := ⟨Progress.then⟩

/-- Generating equations leaves the interval requirements unchanged.
    Solving and folding can subsequently restrict the interval. -/
structure Building (q z : Problem) : Prop extends Progress q z where
  needs : z.needs = q.needs

theorem Building.then (h : Building q z) (k : Building z u) : Building q u :=
  ⟨h.toProgress.then k.toProgress,k.needs.trans h.needs⟩

instance : Std.Refl Building := ⟨fun q => ⟨Progress.refl q,rfl⟩⟩
instance : Trans Building Building Building := ⟨Building.then⟩

abbrev Preserving (a : Solve α) := Relates Building a
abbrev Closing (a : Solve α) := Relates Progress a

theorem Closing.success (h : Closing a) (ok : Reads a q x z) : Progress q z := Relates.success h ok

theorem Preserving.building (h : Preserving a) (ok : Reads a q x z) : Building q z := Relates.success h ok

theorem Preserving.success (h : Preserving a) (ok : Reads a q x z) : Progress q z := (h.building ok).toProgress

theorem Preserving.closing (h : Preserving a) : Closing a := ⟨fun ok => h.success ok⟩

theorem Preserving.error (s : Site) (code msg : String) : Preserving (atSite (α := α) s code msg) := by
  constructor
  intro _ _ _ bad
  cases bad

theorem Preserving.reject {f : α → Solve β} : Preserving (atSite site code msg >>= f) := by
  constructor
  intro _ _ _ bad
  cases bad

register_simp_attr infer_steps

scoped macro "retain_step" : tactic => `(tactic|
  first
    | with_reducible apply Preserving.reject
    | exact Building.mk (Progress.fixed rfl rfl rfl rfl) rfl
    | exact Progress.fixed rfl rfl rfl rfl
    | (intro)
    | with_reducible apply Relates.bind
    | with_reducible apply Relates.choose
    | with_reducible apply Relates.dependent
    | with_reducible apply Relates.array_fold
    | with_reducible apply Relates.array_for'
    | with_reducible apply Relates.array_for
    | with_reducible apply Relates.list_for
    | with_reducible apply Relates.modify
    | with_reducible apply Relates.discard
    | (simp only [infer_steps, *]; done)
    | (with_reducible apply Preserving.closing; simp only [infer_steps, *]; done)
    | flow_step Relates.bind)

scoped macro "retains_types" : tactic => `(tactic| repeat' retain_step)

end ViveProofs.Inference.Persistence
