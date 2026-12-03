-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Inference

/-! A store represents the assignments allowed by its exact equations.
    Extending an assignment leaves all previously allocated variables fixed.
    The proofs cover both fresh variables and reuse of an interned type. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Model (s : Store) (σ : Assignment) : Prop := Fits s.forest.nodes σ

def AgreesOn (n : Nat) (σ τ : Assignment) : Prop := ∀ i < n, τ i = σ i

theorem AgreesOn.refl (n : Nat) (σ : Assignment) : AgreesOn n σ σ := fun _ _ => rfl

theorem AgreesOn.then (h : AgreesOn n σ τ) (bound : n ≤ m) (rest : AgreesOn m τ ρ) :
    AgreesOn n σ ρ := fun i hi => (rest i (Nat.lt_of_lt_of_le hi bound)).trans (h i hi)

theorem represents_model (ok : Valid s) : Represents s (Model s) := ⟨ok, fun _ => Iff.rfl⟩

theorem fits_of_agrees (h : Fits nodes σ) (bound : Bounded nodes) (same : AgreesOn nodes.size σ τ) :
    Fits nodes τ := by
  constructor
  · intro i r p
    by_cases hi : i < nodes.size
    · exact (same i hi).trans ((h.same p).trans (same r (bound p hi)).symm)
    rw [p.unique (.root (by simp [Fixed, parent, cell, hi]))]
  · intro r ty root value
    by_cases hi : r < nodes.size
    · exact (same r hi).trans (h.typed root value)
    simp [cell, hi] at value

theorem Model.of_agrees (h : Model s σ) (valid : Valid s) (same : AgreesOn s.size σ τ) : Model s τ :=
  fits_of_agrees h valid.bounded same

/-- An explicit request yields the requested type. For an unannotated
    literal any choice is possible without changing a caller's assignment. -/
theorem fresh_extends (valid : Valid s) (model : Model s σ) (want : Option Ty) (ty : Ty)
    (compatible : ∀ t, want = some t → t = ty) :
    let (i, next) := s.fresh want
    ∃ τ, Model next τ ∧ AgreesOn s.size σ τ ∧ τ i = ty := by
  let pair := s.fresh want
  have info := (represents_model valid).fresh want
  let τ := fun i => if i = pair.1 then ty else σ i
  have same : AgreesOn s.size σ τ := by
    intro i bound
    by_cases eq : i = pair.1
    · subst i
      cases want with
      | none => exact (Nat.lt_irrefl _ bound).elim
      | some t =>
        cases found : s.concrete[t]? with
        | some old =>
          have h := (valid.interned found).2 σ model
          simpa [τ, pair, Store.fresh, found, h] using (compatible t rfl).symm
        | none =>
          have bad : s.size < s.size := by simpa only [pair, Store.fresh, found] using bound
          exact (Nat.lt_irrefl _ bad).elim
    · simp [τ, eq]
  have out : τ pair.1 = ty := by simp [τ]
  refine ⟨τ, (info.2.2.2.models τ).mpr ⟨model.of_agrees valid same, ?_⟩, same, out⟩
  exact fun t hit => out.trans (compatible t hit).symm

/-- An equation can force only a type already named by an anchor. This
    condition lets a scalar fragment exclude borrowed value diagnostics
    without assuming the caller has supplied every parameter type. -/
def AnchorsWithin (allowed : Ty → Prop) (s : Store) : Prop :=
  ∀ i ty, (s.typeOf i).1 = some ty → allowed ty

private def Stable (allowed : Ty → Prop) (m : Meaning) : Prop :=
  ∀ σ, m σ → ∀ f : Ty → Ty, (∀ t, allowed t → f t = t) → m (f ∘ σ)

private theorem AnchorsWithin.stable (ok : AnchorsWithin allowed s) (valid : Valid s) :
    Stable allowed (Model s) := by
  intro σ h f same
  constructor
  · exact fun p => congrArg f (h.same p)
  · intro r ty fixed hit
    have known := ((represents_model valid).typeOf r ty).mpr (fun _ m => m.typed fixed hit)
    exact (congrArg f (h.typed fixed hit)).trans (same ty (ok _ _ known))

private theorem Stable.anchors (stable : Stable allowed m) (repr : Represents s m) :
    AnchorsWithin allowed s := by
  intro i ty fixed
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨σ, h⟩ := repr.satisfiable
  have known := (repr.typeOf i ty).mp fixed
  let other : Ty := if ty = .text then .rawWord else .text
  have ne : other ≠ ty := by unfold other; split <;> simp_all [eq_comm]
  let f := fun t => if t = ty then other else t
  have model := stable σ h f (fun t allowed => by
    have diff : t ≠ ty := fun e => bad (e ▸ allowed)
    simp [f, diff])
  apply ne
  simpa [f, known σ h] using known _ model

theorem AnchorsWithin.of_represents (ok : AnchorsWithin allowed s) (valid : Valid s)
    (same : Represents u (Model s)) : AnchorsWithin allowed u :=
  (ok.stable valid).anchors same

theorem AnchorsWithin.fresh (ok : AnchorsWithin allowed s) (valid : Valid s)
    (good : ∀ t, want = some t → allowed t) : AnchorsWithin allowed (s.fresh want).2 := by
  refine Stable.anchors ?_ ((represents_model valid).fresh want).2.2.2
  intro σ h f fixes
  exact ⟨ok.stable valid σ h.1 f fixes, fun t hit =>
    (congrArg f (h.2 t hit)).trans (fixes _ (good t hit))⟩

theorem AnchorsWithin.equal (ok : AnchorsWithin allowed s) (valid : Valid s)
    (same : Represents u (fun σ => Model s σ ∧ σ i = σ j)) : AnchorsWithin allowed u := by
  refine Stable.anchors ?_ same
  intro σ h f fixes
  exact ⟨ok.stable valid σ h.1 f fixes, congrArg f h.2⟩

theorem AnchorsWithin.exact (ok : AnchorsWithin allowed s) (valid : Valid s) (good : allowed ty)
    (same : Represents u (fun σ => Model s σ ∧ σ i = ty)) : AnchorsWithin allowed u := by
  refine Stable.anchors ?_ same
  intro σ h f fixes
  exact ⟨ok.stable valid σ h.1 f fixes, (congrArg f h.2).trans (fixes _ good)⟩

end ViveProofs.Inference
