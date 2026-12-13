-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Layer

/-! Exact expression syntax at every operator floor. -/
namespace ViveProofs.Parser
open Vive.Surface

/-- Least closure of the primary, postfix and infix productions. -/
inductive Phrase : Nat → Cursor → Expr → Cursor → Prop
  | node (child : ExprRule) (sub : ∀ m s e t, child m s e t → Phrase m s e t)
      (layer : Logical.Layer child m s e t) : Phrase m s e t

theorem Phrase.intro (h : Logical.Layer Phrase m s e t) : Phrase m s e t :=
  .node _ (fun _ _ _ _ x => x) h

theorem Phrase.framed (m) : Framed (Phrase m) := by
  intro s x t h
  induction h with
  | @node m s x t child sub layer ih =>
    have same : Substitution child child s t :=
      fun k _ _ _ v => .known (ih k _ _ _ v) v
    exact (Logical.layer_lifts same _ layer).span

theorem Phrase.layer (h : Phrase m s e t) : Logical.Layer Phrase m s e t := by
  cases h with
  | node child sub layer =>
    have f : Substitution child Phrase s t :=
      fun k _ _ _ v => .known (Phrase.framed k (sub _ _ _ _ v)) (sub _ _ _ _ v)
    exact (Logical.layer_lifts f _ layer).get

theorem readExpr_framed (m) : Framed (ReadExpr m) := fun h => forward.expression _ _ _ _ h

/-- Every nested expression starts after at least one prefix token.
    Induct on the length of the consumed token slice. -/
theorem phrase_iff (source : Ranked s.tokens) : ReadExpr m s e t ↔ Phrase m s e t := by
  have children (k) :
      Lifts (ReadExpr k) (Phrase k) (advance s) t ∧ Lifts (Phrase k) (ReadExpr k) (advance s) t := by
    have ih (u v : Cursor) (y) (before : Span (advance s) u) (middle : Span u v) (after : Span v t) :
        ReadExpr k u y v ↔ Phrase k u y v :=
      phrase_iff (before.tokens.symm ▸ source)
    constructor
    · intro u x v read
      have inside := readExpr_framed k read
      exact ⟨inside, fun a b => (ih u v x a inside b).mp read⟩
    · intro u x v tree
      have inside := Phrase.framed k tree
      exact ⟨inside, fun a b => (ih u v x a inside b).mpr tree⟩
  rw [Logical.layer_iff source]
  constructor
  · intro layer
    have f : Substitution ReadExpr Phrase s t := fun k => (children k).1
    exact .intro (Logical.layer_lifts f _ layer).get
  · intro tree
    have f : Substitution Phrase ReadExpr s t := fun k => (children k).2
    exact (Logical.layer_lifts f _ tree.layer).get
termination_by t.pos - s.pos
decreasing_by
  have a := before.forward
  have b := middle.forward
  have c := after.forward
  simp only [advance] at a
  omega

theorem Logical.lexed_value_iff (input : lexMixed path text line = .ok s.tokens) :
    Pass.finish (expression m) s = .ok (e,t) ↔ Phrase m s e t := by
  rw [finish_iff]
  exact phrase_iff (lexMixed_ranked input)

end ViveProofs.Parser
