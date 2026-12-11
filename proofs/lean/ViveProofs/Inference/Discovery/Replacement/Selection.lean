-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Replacement.Trial

/-! Keeping the grounded components of a compatible equality problem
    preserves every forced value. A forced type of any other kind
    must already be fixed by the initial forest. The proof combines
    assignments component by component. -/

namespace ViveProofs.Inference.Discovery.Replacement

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

noncomputable def mix (p : Var → Prop) (σ τ : Assignment) : Assignment := by
  classical
  exact fun i => if p i then σ i else τ i

theorem mix_true (h : p i) : mix p σ τ i = σ i := by simp [mix, h]
theorem mix_false (h : ¬p i) : mix p σ τ i = τ i := by simp [mix, h]

private theorem mix_fits (left : Fits f.nodes σ) (right : Fits f.nodes τ) :
    Fits f.nodes (mix (grounded env f xs) σ τ) := by
  constructor
  · intro i j path
    have eq : grounded env f xs i ↔ grounded env f xs j := grounded_iff (fun _ m => m.1.same path)
    unfold mix
    by_cases h : grounded env f xs j <;> simp [eq, h, left.same path, right.same path]
  · intro i t fixed value
    unfold mix
    split
    · exact left.typed fixed value
    · exact right.typed fixed value

/-- Extend an assignment satisfying the promoted edges to all trial
    equations, keeping the values of every promoted component. -/
theorem complete (part : selected env f xs σ) (full : joint f xs τ) :
    joint f xs (mix (grounded env f xs) σ τ) := by
  refine ⟨mix_fits part.1 full.1, ?_⟩
  intro edge mem
  unfold agrees
  by_cases hit : grounded env f xs edge.1
  · rw [mix_true hit, mix_true ((grounded_edge mem).mp hit)]
    exact part.2 edge mem hit
  · rw [mix_false hit, mix_false (fun h => hit ((grounded_edge mem).mpr h))]
    exact full.2 edge mem

/-- Extend an initial model to the promoted equations, preserving
    every slot outside the grounded components. -/
theorem promote (init : Fits f.nodes σ) (full : joint f xs τ) :
    selected env f xs (mix (grounded env f xs) τ σ) := by
  refine ⟨mix_fits full.1 init, ?_⟩
  intro edge mem hit
  unfold agrees
  rw [mix_true hit, mix_true ((grounded_edge mem).mp hit)]
  exact full.2 edge mem

theorem selected_iff (compatible : ∃ σ, joint f xs σ) (i : Var) (ty : Ty) :
    (∀ σ, selected env f xs σ → σ i = ty) ↔
      observedType f i = some ty ∨ (valueAnchor env ty = true ∧ forced f xs i ty) := by
  obtain ⟨τ, full⟩ := compatible
  constructor
  · intro all
    have every : forced f xs i ty := fun σ h => all σ h.selected
    by_cases kind : valueAnchor env ty = true
    · exact .inr ⟨kind, every⟩
    have no : ¬grounded env f xs i := by
      rintro ⟨t, isValue, forced⟩
      have eq := (forced τ full).symm.trans (every τ full)
      exact kind (eq ▸ isValue)
    apply Or.inl
    apply (observed_iff ..).mpr
    intro σ model
    have ec := all _ (promote model full)
    rw [mix_false no] at ec
    exact ec
  · intro h σ model
    rcases h with orig | ⟨isValue, every⟩
    · exact (observed_iff ..).mp orig σ model.1
    have eq := every _ (complete model full)
    rw [mix_true (show grounded env f xs i from ⟨ty, isValue, every⟩)] at eq
    exact eq

/-- If the original endpoints contain no copyable anchor, every
    promoted equality is vacuous. Reassign all free components
    to witness the freedom of an unanchored value. -/
def anchor (env : TypeEnv) (f : Forest) (i : Var) := (observedType f i).any (valueAnchor env)
def touches (env : TypeEnv) (f : Forest) (edge : Edge) := anchor env f edge.1 || anchor env f edge.2

noncomputable def changeFree (f : Forest) (σ : Assignment) (t u : Ty) :=
  f.resolve (fun i => if σ i = t then u else σ i)

private theorem changeFree_at (model : Fits f.nodes σ) (no : anchor env f i = false) (kind : valueAnchor env t = true)
    (u : Ty) : changeFree f σ t u i = if σ i = t then u else σ i := by
  unfold changeFree Forest.resolve
  dsimp only
  have path := (f.find i).trace.source
  rw [← model.same path]
  cases e : observedType f i with
  | none => rw [show (Unification.cell f.nodes (f.find i).index).type = none from e]; rfl
  | some v =>
    have eq := (observed_iff ..).mp e σ model
    have ne : v ≠ t := by intro same; simp [anchor, e, same, kind] at no
    rw [show (Unification.cell f.nodes (f.find i).index).type = some v from e, eq, if_neg ne]
    rfl

theorem unanchored (compatible : ∃ σ, joint f xs σ) (none : xs.any (touches env f) = false)
    (edge : Edge) (mem : edge ∈ xs) : ¬grounded env f xs edge.1 := by
  obtain ⟨σ, model⟩ := compatible
  have bounds (e) (hit : e ∈ xs) : anchor env f e.1 = false ∧ anchor env f e.2 = false := by
    have h := List.any_eq_false.mp none e hit
    simpa [touches] using h
  rintro ⟨t, kind, every⟩
  have arbitrary (u : Ty) : u = t := by
    have next : joint f xs (changeFree f σ t u) := by
      refine ⟨resolve_fits .., ?_⟩
      intro e hit
      obtain ⟨l, r⟩ := bounds e hit
      unfold agrees
      rw [changeFree_at model.1 l kind, changeFree_at model.1 r kind, model.2 e hit]
    have lock := every _ next
    rw [changeFree_at model.1 (bounds edge mem).1 kind, if_pos (every σ model)] at lock
    exact lock
  cases (arbitrary .text).trans (arbitrary .rawWord).symm

end ViveProofs.Inference.Discovery.Replacement
