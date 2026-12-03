-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Formula
import ViveProofs.Inference.Headers.Profile
import ViveProofs.Inference.Discovery.Conditional.Installed

/-! A source family and a store assignment agree on all declared
    positions. This correspondence lifts to their closed sets of
    assignments and then to their determined types. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

/-- A type assignment can be read in both coordinate systems. -/
structure Correspond (q : Problem) (cells : Meaning) (families : Population) : Prop where
  project : ∀ σ, cells σ → ∃ ρ, families ρ ∧ Realizes q σ ρ
  realize : ∀ ρ, families ρ → ∃ σ, cells σ ∧ Realizes q σ ρ

variable {cells : Meaning} {families : Population}

theorem Correspond.forall_iff (h : Correspond q cells families) {x : Meaning} {y : Population}
    (eq : ∀ σ ρ, Realizes q σ ρ → (x σ ↔ y ρ)) :
    (∀ σ, cells σ → x σ) ↔ (∀ ρ, families ρ → y ρ) := by
  constructor
  · intro xs ρ m
    obtain ⟨σ,sat,same⟩ := h.realize ρ m
    exact (eq σ ρ same).mp (xs σ sat)
  · intro ys σ m
    obtain ⟨ρ,sat,same⟩ := h.project σ m
    exact (eq σ ρ same).mpr (ys ρ sat)

theorem Correspond.forces (h : Correspond q cells families) (ref : reference q a = some i) (ty : Ty) :
    Conditional.Forced cells i ty ↔ Forces families a ty :=
  h.forall_iff fun _ _ same => by rw [same a i ref]

theorem Correspond.exists_iff (h : Correspond q cells families) : Conditional.ExistsModel cells ↔ ∃ ρ, families ρ :=
  ⟨fun ⟨σ,m⟩ => let ⟨ρ,sat,_⟩ := h.project σ m; ⟨ρ,sat⟩,
   fun ⟨ρ,m⟩ => let ⟨σ,sat,_⟩ := h.realize ρ m; ⟨σ,sat⟩⟩

def Expresses (q : Problem) (clauses : Conditional.Clauses) (eq : Equation) :=
  ∀ cells families, Correspond q cells families → (Conditional.Holds cells clauses ↔ eq families)

def Describes (q : Problem) (ds : Array Decl) (clauses : Conditional.Rules) (eqs : Equations) :=
  ∀ d ∈ ds, Expresses q (clauses d) (eqs d)

theorem Describes.project (h : Describes q ds cs eqs) (cat : Catalog q)
    (cells : Conditional.Closed (Model q.store) ds cs p) (same : Correspond q p families) :
    Closed (schema q) ds eqs families := by
  refine ⟨?_,fun d mem => (h d mem _ _ same).mp (cells.all d mem)⟩
  intro ρ m
  obtain ⟨σ,sat,links⟩ := same.realize _ m
  exact links.respects cat.frame (cells.initial σ sat)

theorem Describes.models_iff (h : Describes q ds cs eqs) (cat : Catalog q) (ρ : Family) :
    Models (schema q) ds eqs ρ ↔ ∃ σ, Conditional.ModelSet q ds cs σ ∧ Realizes q σ ρ := by
  constructor
  · rintro ⟨p,closed_,m⟩
    let cells := fun σ => Model q.store σ ∧ ∃ f, p f ∧ Realizes q σ f
    have pair : Correspond q cells p := by
      refine ⟨fun _ t => t.2,?_⟩
      intro f sat
      obtain ⟨σ,init,links⟩ := cat.realize (closed_.annotations f sat)
      exact ⟨σ,⟨init,f,sat,links⟩,links⟩
    have cls : Conditional.Closed (Model q.store) ds cs cells :=
      ⟨fun _ t => t.1,fun d mem => (h d mem _ _ pair).mpr (closed_.bodies d mem)⟩
    obtain ⟨σ,sat,links⟩ := pair.realize _ m
    exact ⟨σ,cls.included σ sat,links⟩
  · rintro ⟨σ,m,links⟩
    let p := Conditional.ModelSet q ds cs
    let families := fun ρ => ∃ σ, p σ ∧ Realizes q σ ρ
    have pair : Correspond q p families :=
      ⟨fun σ m => ⟨_,⟨σ,m,projection q σ⟩,projection q σ⟩,fun _ m => m⟩
    exact ⟨families,h.project cat (Conditional.closed ..) pair,σ,m,links⟩

theorem Describes.correspond (h : Describes q ds cs eqs) (cat : Catalog q) :
    Correspond q (Conditional.ModelSet q ds cs) (Models (schema q) ds eqs) := by
  refine ⟨?_,fun ρ => (h.models_iff cat ρ).mp⟩
  intro σ sat
  exact ⟨_,(h.models_iff cat _).mpr ⟨σ,sat,projection q σ⟩,projection q σ⟩

end ViveProofs.Inference.Headers.Guarded
