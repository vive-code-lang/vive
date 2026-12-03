-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Module

/-! A private input can reach the return through any number of local
    aliases. Calling another helper at the last alias also links the
    two formal slots and the two return slots. The equalities compose
    across a chain of helpers in either direction. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

/-- Follow one name through a sequence of local declarations. -/
inductive Relay : Option Token → String → List Stmt → Prop where
  | direct : Relay none t.text [.ret s (some (.name t))]
  | call : Relay (some f) t.text [.ret s (some (.call f #[.name t]))]
  | alias (tail : Relay dest t.text xs) : Relay dest src.text (.bind t ann (.name src) :: xs)

def reaches (hs : Contracts) (dest : Option Token) (ty result : Ty) :=
  match dest with
  | none => ty = result
  | some f => hs f [ty] result

private theorem value_call (h : Value hs Γ (.call f #[.name t]) result) (hit : Γ t.text = some ty) :
    hs f [ty] result := by
  cases h with
  | @call _ inputs _ _ signature arity args =>
    have count : inputs.length = 1 := arity.symm
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp count
    have arg := args (.name t, u) (by simp)
    have eq := Option.some.inj (hit.symm.trans ((value_name).mp arg))
    rw [eq]
    exact signature

theorem Relay.reaches (path : Relay dest key xs) (body : Block lang hs result Γ xs Δ) (hit : Γ key = some ty) :
    Discovery.reaches hs dest ty result := by
  induction path generalizing Γ Δ with
  | direct =>
    cases body with | cons st _ =>
      cases st with | ret val => exact Option.some.inj (hit.symm.trans (value_name.mp val))
  | call =>
    cases body with | cons st _ =>
      cases st with | ret val => exact value_call val hit
  | alias _ ih =>
    cases body with | cons st rest =>
      cases st with | bind val annotation =>
        have eq := Option.some.inj (hit.symm.trans (value_name.mp val))
        exact ih rest (by simp [bindName, eq])

/-- The last declaration of this spelling supplies the formal slot. -/
def parameter (f : Signature) (key : String) :=
  f.params.toList.foldl (fun slot p => if p.1.text = key then some p.2.1 else slot) none

theorem parameter_read (f : Signature) (key : String) (σ : Assignment) :
    formals f σ key = (parameter f key).map σ := by
  have h (ps : List Formal) (ns : Names) (v : Option Var) (ok : ns key = v.map σ) :
      (ps.foldl (fun ns p => bindName ns p.1.text (σ p.2.1)) ns) key =
        (ps.foldl (fun slot p => if p.1.text = key then some p.2.1 else slot) v).map σ := by
    induction ps generalizing ns v with
    | nil => exact ok
    | cons a ps ih =>
      simp only [List.foldl_cons]
      apply ih
      by_cases e : a.1.text = key <;> simp [bindName, e, ok]
  exact h _ _ _ rfl

def Forward (lang : Language) (ds : Array Decl) (f : Signature) (i : Var) (dest : Option Token) :=
  ∃ d ∈ ds, ∃ body key, participant lang d = some (body, f) ∧ parameter f key = some i ∧ Relay dest key body.toList

theorem Forward.reaches (path : Forward lang ds f i dest) (model : All ds (requirement lang) σ) :
    Discovery.reaches (Contract lang σ) dest (σ i) (σ f.result) := by
  obtain ⟨d, mem, _, _, header, param, relay⟩ := path
  obtain ⟨_, body⟩ := model d mem _ _ header
  exact relay.reaches body (by rw [parameter_read, param]; rfl)

/-- Equalities between slots hold for their optional inferred types,
    also when a component has no anchor and both slots remain open. -/
theorem reported_equal (forest : Forest) (eq : ∀ σ, Fits forest.nodes σ → σ i = σ j) :
    reported forest i = reported forest j := by
  have principal (k ty) : reported forest k = some ty ↔ ∀ σ, Fits forest.nodes σ → σ k = ty := by
    simpa [reported, (forest.find k).trace.types] using Unification.known_iff forest k ty
  have same (ty) : reported forest i = some ty ↔ reported forest j = some ty := by
    rw [principal, principal]
    exact ⟨fun h σ model => (eq σ model).symm.trans (h σ model), fun h σ model => (eq σ model).trans (h σ model)⟩
  cases left : reported forest i with
  | some ty => exact ((same ty).mp left).symm
  | none =>
    cases right : reported forest j with
    | none => rfl
    | some ty => cases left.symm.trans ((same ty).mpr right)

theorem return_alias (shape : Profile q ds) (bound : Bounded q.store.forest.nodes)
    (compatible : ∃ σ, Satisfies q ds σ) (path : Forward (language (context q)) ds f i none) :
    reported (discover q ds) i = reported (discover q ds) f.result :=
  reported_equal _ fun σ model => path.reaches ((module_exact shape bound compatible).sound σ model).2

theorem call_alias (shape : Profile q ds) (bound : Bounded q.store.forest.nodes)
    (compatible : ∃ σ, Satisfies q ds σ) (path : Forward (language (context q)) ds f i (some name))
    (head : Calls.Named (language (context q)).calls name (.procedure g)) (param : g.params = #[(t, j, mode)]) :
    reported (discover q ds) i = reported (discover q ds) j ∧
    reported (discover q ds) f.result = reported (discover q ds) g.result := by
  have shared (σ) (model : Fits (discover q ds).nodes σ) : σ i = σ j ∧ σ f.result = σ g.result := by
    have link : Contract (language (context q)) σ name [σ i] (σ f.result) :=
      path.reaches ((module_exact shape bound compatible).sound σ model).2
    simpa [actualTypes, param] using link.of_procedure head
  exact ⟨reported_equal _ (fun σ m => (shared σ m).1), reported_equal _ (fun σ m => (shared σ m).2)⟩

end ViveProofs.Inference.Discovery
