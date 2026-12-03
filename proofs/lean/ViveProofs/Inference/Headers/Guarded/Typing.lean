-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Module
import ViveProofs.Inference.Headers.Guarded.Support

/-! A ground typing derivation for the guarded discovery grammar.
    Locals and calls have nominal types. Field selection requires
    the declared member, and propagation requires a Result. The
    boolean index records whether the term denotes a signature
    position that a later alias or projection may use. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

def clearContracts (s : Schema) (hs : Environment) := clear s.language (Applies s hs)

inductive Has (s : Schema) (hs : Environment) (Γ : Names) : Expr → Bool → Ty → Prop where
  | name (hit : Γ t.text = some ty) : Has s hs Γ (.name t) true ty
  | plain (h : Value (clearContracts s hs) Γ e ty) : Has s hs Γ e false ty
  | project (op : Projection) (normal : Discovery.Ordinary e) (receiver : Has s hs Γ e true ty)
      (exists_ : op.select s.env ty = some t) : Has s hs Γ (op.read e) false t
  | call {linked : Nat → Bool} (single : Unambiguous s.language t) (ordinary : Calls.Named s.language.calls t .unknown)
      (row : hs t.text = some g) (count : args.size = g.params.length)
      (children : ∀ i (ok : i < args.size), Has s hs Γ args[i] (linked i) (g.params[i]'(count ▸ ok)).2) :
      Has s hs Γ (.call t args) true g.result
  | erase (h : Has s hs Γ e true ty) : Has s hs Γ e false ty

inductive Typed (s : Schema) (hs : Environment) (result : Ty) : Names → List Stmt → Prop where
  | nil : Typed s hs result Γ []
  | plain (h : Block s.language (clearContracts s hs) result Γ xs Δ) : Typed s hs result Γ xs
  | ret (val : Has s hs Γ e pos result) (tail : Typed s hs result Γ xs) :
      Typed s hs result Γ (.ret site (some e) :: xs)
  | alias (val : Has s hs Γ e true ty) (tail : Typed s hs result (bindName Γ t.text ty) xs) :
      Typed s hs result Γ (.bind t none e :: xs)
  | capture (val : Has s hs Γ e true ty) (tail : Typed s hs result (bindName Γ t.text ty) xs) :
      Typed s hs result Γ (.capture t e :: xs)

def WellTyped (s : Schema) (ds : Array Decl) (ρ : Family) :=
  Respects s.plans ρ ∧
  let rows := assignment s.plans ρ
  ∀ d ∈ ds, ∀ body g, code d = some body → rows d.name.text = some g → Typed s rows g.result (lexical g) body.toList

theorem of_ordinary (h : Headers.Recognized s ds) : ∃ ρ, WellTyped s ds ρ := by
  obtain ⟨ρ,m,each⟩ := h
  refine ⟨ρ,m,fun d mem b sig src row => ?_⟩
  obtain ⟨_,stmt⟩ := each d mem b sig src row
  exact .plain stmt

theorem lookup_bind (ns : Lexicon) (k : String) (a : Address) (ρ : Family) :
    lookup (bind ns k a) ρ = bindName (lookup ns ρ) k (ρ a) := by
  funext x
  by_cases eq : k = x <;> simp [lookup,bind,bindName,eq]

theorem lookup_locals (k : String) (p : Plan) (ρ : Family) : lookup (locals k p) ρ = lexical (ground ρ k p) := by
  have go (xs : List (Parameter × Nat)) (ns : Lexicon) :
      lookup (xs.foldl (fun m x => bind m x.1.1.text (k,x.2)) ns) ρ =
        xs.foldl (fun m x => bindName m x.1.1.text (ρ (k,x.2))) (lookup ns ρ) := by
    induction xs generalizing ns with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,lookup_bind]
  simp only [lexical,ground,List.foldl_map,locals,go]
  rfl

end ViveProofs.Inference.Headers.Guarded
