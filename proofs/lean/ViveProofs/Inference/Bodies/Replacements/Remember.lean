-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.State

/-! Remembering a replacement adds its equation to the
    current procedure's list. Its operands already belong
    to the allocated part of the solver forest. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot)
open Discovery (width)
open Discovery.Replacement (remember equations agrees)

theorem remembered_holds (q : Snapshot old) (x y i) (σ) :
    Holds (remember q x y) i σ ↔ Holds q i σ ∧ (current q = i → σ x = σ y) := by
  unfold Holds
  rw [remembered]
  by_cases eq : current q = i <;> simp [eq,equations,agrees,and_comm]

theorem learned {q : Snapshot old} (eq : σ x = σ y) (sat : Satisfied q σ) : Satisfied (remember q x y) σ :=
  ⟨sat.1,fun i => (remembered_holds q x y i σ).mpr ⟨sat.2 i,fun _ => eq⟩⟩

theorem same_var {q : Snapshot old} (h : Active (remember q x y) σ) : σ x = σ y :=
  ((remembered_holds q x y _ σ).mp h.2).2 rfl

theorem bounded_after {q : Snapshot old} (h : BoundedEdges q) (first : x < width q) (second : y < width q) :
    BoundedEdges (remember q x y) := by
  intro i edge mem
  rw [remembered] at mem
  split at mem
  · rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨first,second⟩
    · exact h i edge hit
  · exact h i edge mem

theorem recording {q : Snapshot old} (h : Input allowed q) (first : x < width q) (second : y < width q) :
    Progress allowed q (remember q x y) := by
  refine ⟨⟨h.bounds,h.headers,h.locals,bounded_after h.edges first second,h.heads⟩,rfl,Nat.le_refl _,rfl,fun _ m => m,fun _ m => m,?_⟩
  exact fun i τ s => ((remembered_holds q x y i τ).mp s).1

theorem edge {q : Snapshot old} (h : Start allowed q σ w) (first : x < width q) (second : y < width q) (eq : σ x = σ y) :
    Trace allowed q (remember q x y) σ w fun τ => τ x = τ y :=
  ⟨recording h.input first second,⟨σ,⟨learned eq h.satisfies,AgreesOn.refl _ _⟩,h.places⟩,fun _ m => same_var m⟩

end ViveProofs.Inference.Bodies.Replacements
