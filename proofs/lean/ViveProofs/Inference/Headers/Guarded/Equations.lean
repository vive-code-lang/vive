-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Position

/-! A scalar expression contributes its nominal source equation.
    An alias identifies two positions. A projection constrains
    its destination when the receiver has a determined type. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

def calls (s : Schema) (ρ : Family) := Applies s (assignment s.plans ρ)

def scalar (s : Schema) (ns : Lexicon) (e : Expr) (expected : Option Address) := all fun ρ =>
  ∃ t, Value (calls s ρ) (lookup ns ρ) e t ∧ Matches expected ρ t

def suffix (s : Schema) (ns : Lexicon) (out : Address) (xs : List Stmt) := all fun ρ =>
  ∃ last, Block s.language (calls s ρ) (ρ out) (lookup ns ρ) xs last

theorem realize_calls (m : Realizes q σ ρ) : Contract (preparedLanguage q) σ = calls (schema q) ρ := by
  rw [contract_eq,m.values]
  rfl

theorem realize_clear (m : Realizes q σ ρ) (h : Tagged q) :
    clear (schema q).language (calls (schema q) ρ) = clear (preparedLanguage q) (Contract (preparedLanguage q) σ) := by
  rw [←realize_calls m,contract_eq]
  exact (clear_eq h σ).trans (by rw [contract_eq])

theorem Expresses.empty : Expresses q [] Guarded.empty := by simp [Expresses,Equation.holds,Conditional.Holds]

theorem Expresses.both (h : Expresses q cs φ) (k : Expresses q ds ψ) : Expresses q (cs ++ ds) (Guarded.both φ ψ) := by
  intro _ _ m
  rw [Conditional.holds_append,h _ _ m,k _ _ m]
  rfl

theorem Expresses.operands (ps : List Conditional.Pair) (each : ∀ i < ps.length, Expresses q (cs i) (φ i)) :
    Expresses q (Conditional.clauses ps cs) (Guarded.operands ps.length φ) := by
  intro _ _ m
  rw [Conditional.holds_clauses]
  exact ⟨fun xs i b => (each i b _ _ m).mp (xs i b),fun ys i b => (each i b _ _ m).mpr (ys i b)⟩

theorem Expresses.all {x : Meaning} {y : Family → Prop} (eq : ∀ σ ρ, Realizes q σ ρ → (x σ ↔ y ρ)) :
    Expresses q [.fact x] (Guarded.all y) := by
  intro _ _ m
  simpa [Conditional.Holds,Conditional.Clause.holds,Conditional.Implies,Equation.holds] using m.forall_iff eq

theorem Expresses.connects (ref : reference q a = some i) (context : Location q v x) :
    Expresses q [Conditional.connects i v] (Guarded.connects a x) := by
  have eq (σ ρ) (m : Realizes q σ ρ) : Discovery.Matches v σ (σ i) ↔ Matches x ρ (ρ a) := by
    rw [context.matches m,m _ _ ref]
  exact Expresses.all eq

theorem Expresses.component (op : Projection) (source : reference q x = some i) (dest : reference q y = some j) :
    Expresses q [Conditional.component (op.select q.env) i j] (Guarded.component (schema q) op x y) := by
  intro p f m
  have also (t) : (∀ σ, p σ → FromAnchor (op.select q.env t) (σ j)) ↔
      (∀ ρ, f ρ → FromAnchor (op.select q.env t) (ρ y)) := m.forall_iff (by intro σ ρ eq; rw [eq _ _ dest])
  simp [Conditional.Holds,Conditional.Clause.holds,Conditional.Implies,Conditional.component,
    Equation.holds,schema,m.forces source,also]

theorem Expresses.scalar (scope : Scope q vs ns) (context : Location q i a) :
    Expresses q [Conditional.ordinary (preparedLanguage q) vs e i] (Guarded.scalar (schema q) ns e a) := by
  apply Expresses.all
  intro σ ρ m
  rw [realize_calls m,scope.lookup m,context.matches m]

theorem Expresses.suffix (scope : Scope q vs ns) (ref : reference q out = some v) :
    Expresses q [Conditional.block (preparedLanguage q) v vs xs] (Guarded.suffix (schema q) ns out xs) := by
  apply Expresses.all
  intro σ ρ m
  rw [realize_calls m,scope.lookup m,m _ _ ref]
  exact ⟨fun ⟨last,b⟩ => ⟨last,block_env b rfl⟩,fun ⟨last,b⟩ => ⟨last,block_env b rfl⟩⟩

/-- A witness for the ordinary expression grammar needs only its
    own annotations and context-independent call heads. -/
def Plain (s : Schema) (ns : Lexicon) (e : Expr) := ∃ ρ, Respects s.plans ρ ∧
  ∃ t, Value (clear s.language (calls s ρ)) (lookup ns ρ) e t

def PlainBody (s : Schema) (ns : Lexicon) (out : Address) (xs : List Stmt) := ∃ ρ, Respects s.plans ρ ∧
  ∃ last, Block s.language (clear s.language (calls s ρ)) (ρ out) (lookup ns ρ) xs last

theorem Plain.static (h : Plain (schema q) ns e) (cat : Catalog q) (tag : Tagged q) (scope : Scope q vs ns) :
    Static (preparedLanguage q) vs.keys e := by
  obtain ⟨ρ,init,t,v⟩ := h
  obtain ⟨σ,_,m⟩ := cat.realize init
  rw [realize_clear m tag] at v
  exact (term_support v).2 _ (scope.within ρ)

theorem PlainBody.script (h : PlainBody (schema q) ns out xs) (cat : Catalog q) (tag : Tagged q) (scope : Scope q vs ns) :
    ∃ last, Script (preparedLanguage q) vs.keys xs last := by
  obtain ⟨ρ,init,last,b⟩ := h
  obtain ⟨σ,_,m⟩ := cat.realize init
  rw [realize_clear m tag] at b
  have support := block_support (block_env (k := preparedLanguage q) b rfl)
  obtain ⟨keys,known_,_⟩ := support.2 _ (scope.within ρ)
  exact ⟨keys,known_⟩

end ViveProofs.Inference.Headers.Guarded
