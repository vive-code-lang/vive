-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.SuffixSyntax

/-! Project the recursive, located AST grammar onto the expression
    production of the maintained EBNF. The projection preserves each
    token in order, including unary, infix and postfix operators. -/

namespace ViveProofs.Parser.ValueShapes
open Grammar (Rule Rules Supplies Grants)
open Grammar.Rule (ref literal)

private theorem lit (kw : keyword s = word) (nonempty : word ≠ "") :
    Syntax g (literal word) s (advance s) := .literal (keyword_text kw nonempty)

private theorem unary (read : Children g child) (plain : PlainNames s)
    (kw : keyword s = word) (text : word ≠ "") (include_ : Grants g "prefix-op" (literal word))
    (value : child 12 (advance s) e t) : Span s t ∧ Prefixed g s t := by
  obtain ⟨span,_,term⟩ := read.flat 12 plain.advance value
  exact ⟨Span.advance.trans span,.unary ((lit kw text).grant include_) (term rfl)⟩

private theorem boolean (forms : Supplies g expressionShapes)
    (kw : keyword s = word) (text : word ≠ "") (include_ : Grants g "atom" (literal word)) :
    Span s (advance s) ∧ Prefixed g s (advance s) :=
  ⟨.advance,.atom forms ((lit kw text).grant include_)⟩

theorem initial_syntax (read : Children g child) (blocks : Produces g (ref "block") body)
    (forms : Supplies g expressionShapes) (plain : PlainNames s)
    (decimal : (token s).isDecimal → DecimalSpelling (token s))
    (h : Initial child body (keyword s) s e t) : Span s t ∧ Prefixed g s t := by
  unfold Initial at h
  split at h
  all_goals try contradiction
  all_goals try solve
    | rename_i kw
      obtain ⟨x,val,_⟩ := h
      exact unary read plain kw (by decide) (forms _ _ (by simp [expressionShapes])) val
  · rename_i kw
    obtain ⟨_,_,cond,then_,_,_,yes,else_,_,no,_⟩ := h
    obtain ⟨a,test⟩ := read.term forms plain.advance cond
    have first := (Span.advance.trans a).trans .advance
    obtain ⟨b,left⟩ := read.term forms (plain.span first) yes
    have second := (first.trans b).trans .advance
    obtain ⟨c,right⟩ := read.term forms (plain.span second) no
    have pair := (Syntax.literal then_).seq (left.seq ((Syntax.literal else_).seq right))
    have form := (lit kw (by decide)).seq (test.seq pair)
    exact ⟨second.trans c,.start (form.grant (forms _ choice (by simp [expressionShapes])))⟩
  · rename_i kw
    obtain ⟨span,tree⟩ := matchValue_syntax forms (read.term forms) plain (keyword_text kw (by decide)) h
    exact ⟨span,.atom forms (tree.grant (forms _ _ (by simp [expressionShapes])))⟩
  · rename_i kw
    obtain ⟨name,_,b,_⟩ := h
    obtain ⟨span,tree⟩ := blocks plain.advance.advance b
    have form := (lit kw (by decide)).seq ((Syntax.ident (plain.advance _ name)).seq tree)
    exact ⟨(Span.advance.trans .advance).trans span,.atom forms (form.grant (forms _ spawn (by simp [expressionShapes])))⟩
  all_goals try solve
    | rename_i kw
      obtain ⟨_,rfl⟩ := h
      exact boolean forms kw (by decide) (forms _ _ (by simp [expressionShapes]))
  · rename_i kw
    obtain ⟨_,v,close,rfl⟩ := h
    obtain ⟨span,tree⟩ := read.term forms plain.advance v
    have exprList := tree.grant (forms "expression-list" (ref "expression") (by simp [expressionShapes]))
    have form := (lit kw (by decide)).seq (exprList.seq (Syntax.literal close))
    exact ⟨(Span.advance.trans span).trans .advance,.start (form.grant (forms _ parens (by simp [expressionShapes])))⟩
  split at h
  · rename_i mark
    obtain ⟨_,rfl⟩ := h
    have fl : Syntax g (Rule.token "FLOAT") s (advance s) :=
      .lexical ((Grammar.Lexical.float_iff _).mpr (decimal mark))
    exact ⟨.advance,.atom forms (fl.grant (forms _ _ (by simp [expressionShapes])))⟩
  split at h
  · obtain ⟨n,v,_,rfl⟩ := h
    have int : Syntax g (Rule.token "INT") s (advance s) :=
      .lexical (Grammar.Lexical.integer_iff _ |>.mpr ⟨n,v⟩)
    exact ⟨.advance,.atom forms (int.grant (forms _ _ (by simp [expressionShapes])))⟩
  · exact reference_syntax read forms plain h

theorem term_syntax (read : Children g child) (blocks : Produces g (ref "block") body)
    (forms : Supplies g expressionShapes) : Yields (LexicalTerm child body) (Prefixed g) := by
  rintro s x t plain ⟨decimal,_,_,start,ops⟩
  obtain ⟨a,head⟩ := initial_syntax read blocks forms plain decimal start
  obtain ⟨b,tail⟩ := suffix_syntax read forms _ (plain.span a) ops
  exact ⟨a.trans b,head.postfix tail⟩

private theorem level_lt (h : 0 < Infix.level s) : Infix.level s < 12 := by
  have small : ∀ p ∈ precedences, p.2 < 12 := by decide +kernel
  exact small _ (priority_mem h)

theorem grouping_syntax (term : Yields p (Prefixed g)) (forms : Supplies g expressionShapes)
    (plain : PlainNames s) (tree : Infix.Grouping Infix.level p s k e t) :
    Span s t ∧ Sequence g s t ∧ (12 ≤ k → Prefixed g s t) := by
  induction tree with
  | term h =>
    obtain ⟨span,form⟩ := term plain h
    exact ⟨span,.term form,fun _ => form⟩
  | binary l r op _ _ _ ihLeft ihRight =>
    obtain ⟨a,left,_⟩ := ihLeft plain
    obtain ⟨b,right,_⟩ := ihRight (plain.span a).advance
    exact ⟨(a.trans .advance).trans b,left.compose (binary_op forms op) right forms,
      fun high => False.elim ((Nat.not_le_of_gt (level_lt op)) high)⟩

theorem layer_syntax (read : Children g child) (blocks : Produces g (ref "block") body)
    (forms : Supplies g expressionShapes) (m) : Yields (Layer child body m) (Flat g m) := by
  rintro s e t plain ⟨_,tree,low,_⟩
  obtain ⟨span,chain,form⟩ := grouping_syntax (term_syntax read blocks forms) forms plain tree
  exact ⟨span,chain,fun eq => form (eq ▸ low)⟩

theorem expression_flat (blocks : Produces g (ref "block") body) (forms : Supplies g expressionShapes) :
    Children g (Expression body) := by
  constructor
  intro m s e t plain h
  induction h with
  | node child sub layer ih =>
    have kids : Children g child := ⟨fun k _ _ _ p v => ih k _ _ _ v p⟩
    exact layer_syntax kids blocks forms _ plain layer

end ViveProofs.Parser.ValueShapes

namespace ViveProofs.Parser

/-- A recursive expression tree contributes its entire token segment
    to the named production. Spawned blocks use the supplied judgment. -/
theorem Expression.syntax (tree : Expression body m s e t) (blocks : Produces g (.ref "block") body)
    (forms : Grammar.Supplies g expressionShapes) (plain : PlainNames s) : Syntax g (.ref "expression") s t :=
  ((ValueShapes.expression_flat blocks forms).flat m plain tree).2.1.syntax forms

end ViveProofs.Parser
