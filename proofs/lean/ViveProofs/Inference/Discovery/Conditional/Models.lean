-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Clauses

/-! An assignment of the original signature positions can extend
    to the fresh lexical cells in every scan. A receiver fixed
    in the current forest is also fixed in every compatible
    set of assignments that extends to that forest. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Watching (typeAt type_iff)

def Embeds (n : Nat) (models : Meaning) (f : Forest) :=
  ∀ σ, models σ → ∃ τ, Fits f.nodes τ ∧ AgreesOn n σ τ

theorem Embeds.initial {f : Forest} (h : Implies p (Fits f.nodes)) : Embeds n p f :=
  fun σ val => ⟨σ,h σ val,.refl _ _⟩

theorem Embeds.forced (h : Embeds n p f) (slot : i < n) (known_ : typeAt f i = some ty) : Forced p i ty := by
  intro σ model
  obtain ⟨τ,fit,eq⟩ := h σ model
  exact (eq _ slot).symm.trans ((type_iff ..).mp known_ τ fit)

def Clause.enabled (f : Forest) (r : Clause) (σ : Assignment) :=
  match r with
  | .fact p => p σ
  | .read i p => ∀ ty, typeAt f i = some ty → p ty σ

def Enabled (f : Forest) (cs : Clauses) (σ : Assignment) := ∀ c ∈ cs, c.enabled f σ

theorem Embeds.enabled (h : Embeds n p f) (holds : Holds p cs) (scope : Scoped n cs)
    (model : p σ) (eq : AgreesOn n σ τ) : Enabled f cs τ := by
  intro c mem
  have yes := holds c mem
  have shape := scope c mem
  cases c with
  | fact b =>
    change b τ
    rw [shape σ τ eq]
    exact yes σ model
  | read i b =>
    intro ty active
    rw [shape.2 ty σ τ eq]
    exact yes ty (h.forced shape.1 active) σ model

theorem Embeds.possible {q : Snapshot old} (h : Embeds n p q.forest) (holds : Holds p cs) (scope : Scoped n cs)
    (nonempty : ExistsModel p) : Discovery.Possible q (fun σ (_ : Unit) => Enabled q.forest cs σ) := by
  obtain ⟨σ,model⟩ := nonempty
  obtain ⟨τ,fit,eq⟩ := h σ model
  exact ⟨τ,(),fit,h.enabled holds scope model eq⟩

theorem Embeds.advance {q z : Snapshot old} (h : Embeds n p q.forest) (scope : Scoped n cs) (holds : Holds p cs)
    (size : n ≤ width q) (read : Establishes q z (Enabled q.forest cs)) : Embeds n p z.forest := by
  intro σ val
  obtain ⟨τ,fit,eq⟩ := h σ val
  obtain ⟨ρ,ok,more,_⟩ := read.complete τ () fit (h.enabled holds scope val eq)
  exact ⟨ρ,ok,eq.then size more⟩

end ViveProofs.Inference.Discovery.Conditional
