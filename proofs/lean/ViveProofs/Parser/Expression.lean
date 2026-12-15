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

private theorem phrase_complete (tree : Phrase m s e t) : ReadExpr m s e t := by
  induction tree with
  | @node m s e t child sub layer ih =>
    have kids : Substitution child ReadExpr s t := fun k _ _ _ v =>
      let read := ih k _ _ _ v
      .known (forward.expression _ _ _ _ read) read
    exact Logical.layer_iff.mpr (Logical.layer_lifts kids m layer).get

/-- Each nested read consumes a shorter slice because it starts after
    the enclosing expression's first token. -/
private theorem phrase_sound (read : ReadExpr m s e t) : Logical.Layer Phrase m s e t := by
  have kids : Substitution ReadExpr Phrase s t := by
    intro k u x v nested
    have inside := forward.expression _ _ _ _ nested
    refine ⟨inside,?_⟩
    intro before after
    exact .intro (phrase_sound nested)
  exact (Logical.layer_lifts kids m (Logical.layer_iff.mp read)).get
termination_by t.pos - s.pos
decreasing_by
  have a := before.forward
  have b := inside.forward
  have c := after.forward
  simp only [advance] at a
  omega

theorem phrase_iff : ReadExpr m s e t ↔ Phrase m s e t :=
  ⟨fun read => .intro (phrase_sound read), phrase_complete⟩

theorem Phrase.layer (tree : Phrase m s e t) : Logical.Layer Phrase m s e t :=
  phrase_sound (phrase_complete tree)

theorem Phrase.framed (m) : Framed (Phrase m) := fun tree =>
  forward.expression _ _ _ _ (phrase_complete tree)

theorem Logical.value_iff :
    Pass.finish (expression m) s = .ok (e,t) ↔ Phrase m s e t := by
  rw [finish_iff]
  exact phrase_iff

namespace Infix
open Expr (foldInfix)
variable {α : Type} (read : Expr → α) (combine : Token → Expr → Expr → α → α → α)
variable (law : ∀ op x y, read (.binary op x y) =
  foldInfix (m := Id) (fun _ => true) op x y (fun a _ => read a) combine)
include law
private theorem walked (op : Token) (x y : Expr) (arg : Expr)
    (smaller : sizeOf arg < sizeOf (Expr.binary op x y)) (rest : Expr.Infix (sizeOf (Expr.binary op x y))) :
    foldInfix.walk (m := Id) (fun _ => true) op x y (fun a _ => read a) combine arg smaller rest =
      foldInfix.finish (m := Id) op x y (fun a _ => read a) combine (read arg) rest := by
  cases arg <;> try rfl
  case binary prev a b =>
    rw [foldInfix.walk]
    simp only [↓reduceIte]
    rw [walked op x y a, law]
    simp only [foldInfix,↓reduceIte]
    rw [walked prev a b a]
    rfl
termination_by sizeOf arg

/-- An infix fold has the same result as applying each binary node to its two operands. -/
theorem expression (op : Token) (x y : Expr) :
    read (.binary op x y) = combine op x y (read x) (read y) := by
  rw [law]
  simp only [foldInfix,↓reduceIte]
  rw [walked read combine law]
  rfl
end Infix

end ViveProofs.Parser
