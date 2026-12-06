-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.PatternSyntax

/-! Calls and successive postfix operations yield the postfix production.
    A window endpoint pair uses the range operator of the expression
    grammar between two independently grouped expressions. -/

namespace ViveProofs.Parser.ValueShapes
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal optional many)
open Vive.Surface (Expr)
local infixr:60 " ⋅ " => Rule.seq

structure Children (g : Rules) (child : ExprRule) : Prop where
  flat : ∀ k, Yields (child k) (Flat g k)

theorem Children.term (read : Children g child) (forms : Supplies g expressionShapes) :
    Produces g (ref "expression") (child 1) := by
  intro s x t plain h
  obtain ⟨span,tree,_⟩ := read.flat 1 plain h
  exact ⟨span,tree.syntax forms⟩

theorem Children.argument (read : Children g child) (forms : Supplies g expressionShapes) :
    Produces g (ref "call-argument") (child 1) := by
  intro s x t plain h
  obtain ⟨span,tree⟩ := read.term forms plain h
  exact ⟨span,tree.grant (forms _ _ (by simp [expressionShapes]))⟩

private theorem arguments (read : Children g child) (forms : Supplies g expressionShapes)
    (plain : PlainNames s) (rest : Steps (Argument child) xs s ys t) :
    Span s t ∧ ∃ u, Syntax g (ref "call-argument") s u ∧ Syntax g (many nextArg) u t := by
  induction rest with
  | done step =>
    cases step with
    | last value _ =>
      obtain ⟨span,tree⟩ := read.argument forms plain value
      exact ⟨span,_,tree,.none⟩
  | more step tail ih =>
    cases step with
    | more value comma =>
      obtain ⟨span,tree⟩ := read.argument forms plain value
      obtain ⟨after,_,first,last⟩ := ih (plain.span span).advance
      exact ⟨(span.trans .advance).trans after,_,tree,((Syntax.literal comma).seq first).more last⟩

private theorem values (read : Children g child) (forms : Supplies g expressionShapes) :
    Produces g (optional (ref "call-arguments") ⋅ literal ")") (Arguments child) := by
  intro s xs t plain h
  cases h with
  | empty close => exact ⟨.advance,Syntax.absent.seq (Syntax.literal close)⟩
  | nonempty _ items close =>
    obtain ⟨span,_,first,rest⟩ := arguments read forms plain items
    have tree : Syntax g (ref "call-arguments") _ _ :=
      (first.seq rest).grant (forms _ args (by simp [expressionShapes]))
    exact ⟨span.trans .advance,tree.present.seq (Syntax.literal close)⟩

private theorem named (forms : Supplies g expressionShapes) (plain : PlainNames s)
    (root : Named s (token s).text) (tail : Fields (advance s) xs t) : Prefixed g s t := by
  have path : Path s _ t := ⟨root,_,tail,rfl⟩
  exact .start ((path.grammar (types forms) plain).grant (forms _ _ (by simp [expressionShapes])))

theorem reference_syntax (read : Children g child) (forms : Supplies g expressionShapes) :
    Yields (Reference child) (Prefixed g) := by
  intro s x t plain h
  cases h with
  | fields root tail _ => exact ⟨Span.advance.trans tail.span,named forms plain root tail⟩
  | @call xs u _ _ root tail start args =>
    have path := named forms plain root tail
    have pre := ((Span.advance.trans tail.span).trans .advance).trans
      (recording_span (Vive.Surface.callName (token s) xs.toArray) (advance u))
    obtain ⟨post,body⟩ := values read forms (plain.span pre) args
    have args : Syntax g (optional (ref "call-arguments") ⋅ literal ")") (advance u) t :=
      body.focus rfl rfl rfl rfl
    exact ⟨pre.trans post,path.postfix (Series.single ((Syntax.literal start).seq args).left)⟩

private theorem indexing (start : (token s).text = "[") (e : Syntax g (ref "expression") (advance s) u)
    (stop : (token u).text = "]") : Series g suffix s (advance u) :=
  Series.single ((Syntax.literal start).seq (e.seq (Syntax.literal stop))).left.right.right

theorem selectors_syntax (read : Children g child) (forms : Supplies g expressionShapes)
    (plain : PlainNames s) (h : Steps (Selector false child) x s y t) : Span s t ∧ Series g suffix s t := by
  induction h with
  | done stop => cases stop; exact ⟨.refl,Series.empty⟩
  | more step tail ih =>
    cases step with
    | whole _ dots | counted _ dots => simp [whole,leadingDots] at dots
    | window start _ from_ dots to_ close =>
      obtain ⟨a,left,_⟩ := read.flat 1 plain.advance from_
      obtain ⟨b,right,_⟩ := read.flat 1 (plain.advance.span a).advance to_
      have op : Syntax g (ref "binary-op") _ _ := (Syntax.literal dots).grant (forms _ _ (by simp [expressionShapes]))
      have span := (((Span.advance.trans a).trans .advance).trans b).trans .advance
      obtain ⟨rest,ops⟩ := ih (plain.span span)
      exact ⟨span.trans rest,(indexing start ((left.compose op right forms).syntax forms) close).append ops⟩
    | field dot name pick =>
      cases pick <;> try contradiction
      obtain ⟨span,ops⟩ := ih plain.advance.advance
      have head : Syntax g suffix _ _ := ((Syntax.literal dot).seq (Syntax.ident (plain.advance _ name))).left.right
      exact ⟨(Span.advance.trans .advance).trans span, (Series.single head).append ops⟩
    | index start _ value close =>
      obtain ⟨a,first⟩ := read.term forms plain.advance value
      obtain ⟨b,ops⟩ := ih (plain.advance.span a).advance
      exact ⟨((Span.advance.trans a).trans .advance).trans b,(indexing start first close).append ops⟩

theorem questions_syntax (h : Steps Question x s y t) : Span s t ∧ Series g suffix s t := by
  induction h with
  | done stop => cases stop; exact ⟨.refl,Series.empty⟩
  | more step tail ih =>
    cases step with
    | add question =>
      have op : Syntax g suffix _ _ := (Syntax.literal question).right.right.right
      exact ⟨Span.advance.trans ih.1,(Series.single op).append ih.2⟩

theorem suffix_syntax (read : Children g child) (forms : Supplies g expressionShapes) (base) :
    Yields (Suffix false child base) (Series g suffix) := by
  rintro s x t plain ⟨_,_,pick,mark⟩
  obtain ⟨a,choose⟩ := selectors_syntax read forms plain pick
  obtain ⟨b,propagate⟩ := questions_syntax (g := g) mark
  exact ⟨a.trans b,choose.append propagate⟩

end ViveProofs.Parser.ValueShapes
