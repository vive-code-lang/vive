-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Initial

/-! Exact ordinary expression syntax, parameterized by the block
    grammar used for a spawned task. The recursive grammar determines
    the value, nested operators, source sites and remaining cursor. -/

namespace ViveProofs.Parser
open Vive.Surface

/-- The lexer supplies both the operator table and the FLOAT spellings. -/
structure Ordinary (s : Cursor) : Prop where
  mode : s.logicalFrame = false
  ranked : Ranked s.tokens
  decimals : Decimals s.tokens

theorem Ordinary.next (h : Ordinary s) (span : Span s t) : Ordinary t :=
  ⟨span.logical.trans h.mode, span.tokens.symm ▸ h.ranked, span.tokens.symm ▸ h.decimals⟩

theorem Ordinary.ofLex (input : lex path source line = .ok s.tokens) (plain : s.logicalFrame = false) :
    Ordinary s := ⟨plain,lex_ranked input,lex_decimals input⟩

theorem Ordinary.ofMixed (input : lexMixed path source line = .ok s.tokens) (plain : s.logicalFrame = false) :
    Ordinary s := ⟨plain,lexMixed_ranked input,lexMixed_decimals input⟩

def Layer (child : ExprRule) (body : BlockRule) (m : Nat) (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  ∃ p, Infix.Grouping Infix.level (LexicalTerm child body) s p e t ∧ m ≤ p ∧ Infix.level t < m

/-- Least closure under the expression productions. A node is built
    from any family of previously derived children. In particular, a
    derivation need only supply the children used by its own syntax. -/
inductive Expression (body : BlockRule) : Nat → Cursor → Expr → Cursor → Prop
  | node (child : ExprRule) (sub : ∀ m s e t, child m s e t → Expression body m s e t)
      (layer : Layer child body m s e t) : Expression body m s e t

theorem Expression.intro (h : Layer (Expression body) body m s e t) : Expression body m s e t :=
  .node _ (fun _ _ _ _ x => x) h

theorem Lifts.grouping {p q : ReadRule Expr} (f : Lifts p q lo hi) (tree : Infix.Grouping rank p s n e t) :
    Within lo hi s t (Infix.Grouping rank q s n e t) := by
  induction tree with
  | term h => exact (f h).map .term
  | binary _ _ op l r strict left right =>
    exact (left.after .advance).seq right fun a b => .binary a b op l r strict

theorem Substitution.layer (f : Substitution child other body body' lo hi) (m) :
    Lifts (Layer child body m) (Layer other body' m) lo hi := by
  rintro s x t ⟨p,tree,low,stop⟩
  exact (Lifts.grouping f.lexicalTerm tree).map fun node => ⟨p,node,low,stop⟩

theorem Expression.framed {body : BlockRule} (b : Framed body) (m) : Framed (Expression body m) := by
  intro s x t h
  induction h with
  | @node m s x t child sub layer ih =>
    have f (k) : Framed (child k) := fun v => ih _ _ _ _ v
    have same : Substitution child child body body s t :=
      ⟨Lifts.id (p := child 1) (f 1), Lifts.id (p := child 12) (f 12), Lifts.id (p := body) b⟩
    exact (same.layer _ layer).span

theorem Expression.layer {body : BlockRule} (b : Framed body) (h : Expression body m s e t) :
    Layer (Expression body) body m s e t := by
  cases h with
  | node child sub layer =>
    have f (k) : Lifts (child k) (Expression body k) (advance s) t := fun v =>
      .known (Expression.framed b k (sub _ _ _ _ v)) (sub _ _ _ _ v)
    have here : Substitution child (Expression body) body body s t :=
      ⟨f 1, f 12, Lifts.id (p := body) b⟩
    exact (here.layer _ layer).get

/-- Reinterpret spawned bodies locally throughout a recursive value. -/
theorem Lifts.expression {body other : BlockRule} (f : Lifts body other lo hi) (m) :
    Lifts (Expression body m) (Expression other m) lo hi := by
  intro s x t h
  induction h with
  | @node m s x t child sub layer ih =>
    have c (k) : Lifts (child k) (Expression other k) (advance lo) hi := fun h =>
      ⟨(ih _ _ _ _ h).span, fun a b => (ih _ _ _ _ h).useAt (Span.advance.trans a) b⟩
    have change_ : Substitution child (Expression other) body other lo hi :=
      ⟨c 1, c 12, f.later⟩
    exact (change_.layer _ layer).map Expression.intro

theorem readExpr_framed (m) : Framed (ReadExpr m) := fun h => forward.expression _ _ _ _ h

theorem readBlock_framed : Framed (Reads block) := fun h => forward.block _ _ _ h

private theorem layer_iff (h : Ordinary s) (low : 0 < m) (high : m ≤ 12) :
    ReadExpr m s e t ↔ Layer ReadExpr (Reads block) m s e t := by
  rw [ReadExpr, Infix.ranked_iff h.ranked h.mode low high]
  constructor
  · rintro ⟨p,tree,low,stop⟩
    have f : Lifts Infix.Operand (LexicalTerm ReadExpr (Reads block)) s t := fun op =>
      ⟨op.span, fun before _ => ⟨(h.next before).decimals.at, (operand_iff (h.next before).mode).mp op⟩⟩
    exact ⟨p,(f.grouping tree).get,low,stop⟩
  · rintro ⟨p,tree,low,stop⟩
    have id : Substitution ReadExpr ReadExpr (Reads block) (Reads block) s t :=
      ⟨Lifts.id (p := ReadExpr 1) (readExpr_framed 1), Lifts.id (p := ReadExpr 12) (readExpr_framed 12),
        Lifts.id (p := Reads block) readBlock_framed⟩
    have f : Lifts (LexicalTerm ReadExpr (Reads block)) Infix.Operand s t := fun op =>
      ⟨(id.lexicalTerm op).span, fun before _ => (operand_iff (h.next before).mode).mpr op.2⟩
    exact ⟨p,(f.grouping tree).get,low,stop⟩

/-- The located AST and cursor witnesses coincide. Every recursive
    occurrence inside a term starts after at least one prefix token. -/
theorem expression_iff (h : Ordinary s) (low : 0 < m) (high : m ≤ 12) :
    ReadExpr m s e t ↔ Expression (Reads block) m s e t := by
  let grammar := Expression (Reads block)
  have children (k) (pos : 0 < k) (bound : k ≤ 12) :
      Lifts (ReadExpr k) (grammar k) (advance s) t ∧ Lifts (grammar k) (ReadExpr k) (advance s) t := by
    have ih (u v : Cursor) (y) (before : Span (advance s) u) (middle : Span u v) (after : Span v t) :
        ReadExpr k u y v ↔ grammar k u y v :=
      expression_iff (h.next (Span.advance.trans before)) pos bound
    constructor
    · intro u x v read
      have inside := readExpr_framed k read
      exact ⟨inside, fun a b => (ih u v x a inside b).mp read⟩
    · intro u x v tree
      have inside := Expression.framed readBlock_framed k tree
      exact ⟨inside, fun a b => (ih u v x a inside b).mpr tree⟩
  have parens := children 1 (by decide) (by decide)
  have unary := children 12 (by decide) (by decide)
  have b : Lifts (Reads block) (Reads block) (advance s) t := Lifts.id (p := Reads block) readBlock_framed
  rw [layer_iff h low high]
  constructor
  · intro layer
    have f : Substitution ReadExpr grammar (Reads block) (Reads block) s t := ⟨parens.1, unary.1, b⟩
    exact .intro (f.layer _ layer).get
  · intro tree
    have f : Substitution grammar ReadExpr (Reads block) (Reads block) s t := ⟨parens.2, unary.2, b⟩
    exact (f.layer _ (tree.layer readBlock_framed)).get
termination_by t.pos - s.pos
decreasing_by
  have a := before.forward
  have b := middle.forward
  have c := after.forward
  simp only [advance] at a
  omega

/-- Reading an expression at any offset in a token stream produced by
    the ordinary lexer gives precisely a derivation of the grammar. -/
theorem lexed_expression_iff (input : lex path source line = .ok s.tokens) (plain : s.logicalFrame = false) :
    Pass.finish (expression 1) s = .ok (e,t) ↔ Expression (Reads block) 1 s e t := by
  rw [finish_iff]
  exact expression_iff (Ordinary.ofLex input plain) (by decide) (by decide)

end ViveProofs.Parser
