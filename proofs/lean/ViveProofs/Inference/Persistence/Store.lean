-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Models

/-! Successful updates of the shared solver retain every earlier
    equation. A slot with a known type therefore keeps that exact
    type under allocation, lookup, equality and defaulting. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

def Retains (s t : Store) := ∀ σ, Model t σ → Model s σ

theorem Retains.refl (s : Store) : Retains s s := fun _ h => h
theorem Retains.then (a : Retains s t) (b : Retains t u) : Retains s u := fun σ h => a σ (b σ h)

theorem Retains.known (h : Retains s z) (read : (s.typeOf i).1 = some t) : (z.typeOf i).1 = some t :=
  (Unification.known_iff ..).mpr fun σ model => (Unification.known_iff ..).mp read σ (h σ model)

theorem Retains.fresh (s : Store) (ty : Option Ty) : Retains s (s.fresh ty).2 := by
  intro σ sat
  cases ty with
  | none => exact ((push_fits ..).mp sat).1
  | some ty =>
    unfold Store.fresh at sat
    dsimp only at sat
    split at sat
    · exact sat
    · exact ((push_fits ..).mp sat).1

theorem Retains.typeOf (s : Store) (i : Var) : Retains s (s.typeOf i).2 :=
  fun σ sat => ((s.forest.find i).preserves.models σ).mp sat

theorem Retains.solve {s t : Store} (ok : s.solve e = .ok t) : Retains s t := fun _ h => Store.solve_retains ok h

/-- Each reusable ground cell is known to have its advertised type. -/
def Interned (s : Store) := ∀ t i, s.concrete[t]? = some i → (s.typeOf i).1 = some t

theorem Interned.valid (h : Unification.Valid s) : Interned s :=
  fun _ _ hit => (Unification.known_iff ..).mpr (h.interned hit).2

structure Update (s z : Store) : Prop where
  retains : Retains s z
  interned : Interned s → Interned z

theorem Update.refl (s : Store) : Update s s := ⟨.refl _, id⟩

theorem Update.then (h : Update a b) (k : Update b c) : Update a c :=
  ⟨h.retains.then k.retains, fun init => k.interned (h.interned init)⟩

theorem Update.of_same (h : Retains s z) (same : z.concrete = s.concrete) : Update s z :=
  ⟨h, fun ok t i hit => h.known (ok t i (same ▸ hit))⟩

theorem Update.typeOf (s : Store) (i : Var) : Update s (s.typeOf i).2 :=
  of_same (Retains.typeOf s i) rfl

theorem Update.solve {s t : Store} (ok : s.solve e = .ok t) : Update s t := by
  apply of_same (Retains.solve ok)
  unfold Store.solve at ok
  split at ok <;> cases ok
  rfl

theorem Update.fresh (s : Store) (t : Option Ty) : Update s (s.fresh t).2 := by
  have old := Retains.fresh s t
  cases t with
  | none => exact of_same old rfl
  | some a =>
    cases hit : s.concrete[a]? <;> simp only [Store.fresh, hit] at old ⊢
    case some => exact .refl _
    refine ⟨old, ?_⟩
    intro prior ty i got
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at got
    split at got
    · rename_i eq
      subst ty
      cases got
      exact (Unification.known_iff ..).mpr fun σ sat => by simpa [annotates] using ((push_fits ..).mp sat).2
    · exact old.known (prior _ _ got)

theorem Interned.fresh_value (h : Interned s) (t : Ty) :
    let (v,store) := s.fresh (some t)
    (store.typeOf v).1 = some t := by
  apply (Update.fresh s (some t)).interned h t (s.fresh (some t)).1
  cases hit : s.concrete[t]? <;> simp [Store.fresh, hit]

private theorem collected (cs : List Conversion) (s : Store) (pending : List Conversion) :
    Update s (cs.foldl Defaults.collect (s, pending)).1 := by
  induction cs generalizing s pending with
  | nil => exact .refl _
  | cons c cs ih =>
    let pair := Defaults.collect (s, pending) c
    have step : Update s pair.1 := .typeOf s c.2.2.1
    exact step.then (ih pair.1 pair.2)

private theorem applied (ok : Defaults.apply s d = .ok t) : Update s t := by
  obtain ⟨path, site, i, ty⟩ := d
  unfold Defaults.apply at ok
  dsimp only at ok
  cases step : s.solve (.exact i ty) <;> rw [step] at ok <;> cases ok
  exact .solve step

private theorem applied_all (ds : List Conversion) (ok : ds.foldlM Defaults.apply s = .ok t) : Update s t := by
  induction ds generalizing s with
  | nil => cases ok; exact .refl _
  | cons d ds ih =>
    rw [List.foldlM_cons] at ok
    cases h : Defaults.apply s d <;> rw [h] at ok
    · cases ok
    · exact (applied h).then (ih ok)

theorem Update.defaults (ok : Defaults.solve s ds = .ok t) : Update s t := by
  have prior := collected ds.toList s []
  rw [Array.foldl_toList] at prior
  let pair := ds.foldl Defaults.collect (s, [])
  exact prior.then (applied_all pair.2.reverse ok)

theorem Retains.defaults (ok : Defaults.solve s ds = .ok t) : Retains s t := (Update.defaults ok).retains

end ViveProofs.Inference.Persistence
