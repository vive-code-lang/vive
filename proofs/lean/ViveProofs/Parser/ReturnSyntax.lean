-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.StatementShapes

/-! The EBNF distinguishes a returned match from a match statement.
    Both use the pattern production and a nonempty sequence of arms. -/
namespace ViveProofs.Parser.StatementShapes
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal)
open Commands
local infixr:60 " ⋅ " => Rule.seq

theorem saved (tree : Syntax g r s t) (site tok) : Syntax g r s (remember site tok t) := by
  unfold remember
  split
  · exact tree.focus rfl rfl rfl rfl
  · exact tree

private theorem patterned {body : ArmBody α} (forms : Supplies g statementShapes)
    (read : ∀ tag names arrow, Produces g r (body tag names arrow)) : Produces g (armHead ⋅ r) (Arm body) := by
  rintro s x t plain ⟨name,names,u,payload,arrow,body⟩
  have span := (Span.advance.trans payload.span).trans .advance
  obtain ⟨b,rhs⟩ := read _ _ _ (plain.span span) body
  have path := (Syntax.ident (plain _ name)).grant (forms "path" ident (by simp [statementShapes]))
  have shape := path.seq (ValueShapes.payload_syntax (values forms) plain.advance payload)
  have pat := shape.grant (forms "pattern" pattern (by simp [statementShapes]))
  exact ⟨span.trans b,(pat.seq (Syntax.literal arrow)).seq rhs⟩

private theorem branches (c : Children g p) (forms : Supplies g statementShapes) :
    Produces g (ValueShapes.arms "arm") (Arms (BranchBody p)) := by
  have body (tag names arrow) : Produces g (.alt block (ref "return")) (BranchBody p tag names arrow) := by
    rintro s x t plain (⟨_,_,v,_⟩ | ⟨kw,_,v,_⟩)
    · obtain ⟨span,tree⟩ := c.body plain v
      exact ⟨span,tree.left⟩
    · obtain ⟨span,tree⟩ := c.cmd plain v
      simp [Tagged,production,kw] at tree
      exact ⟨span,tree.right⟩
  apply ValueShapes.arms_syntax
  intro s x t plain h
  obtain ⟨span,tree⟩ := patterned forms body plain h
  exact ⟨span,tree.grant (forms _ arm (by simp [statementShapes]))⟩

private theorem returns (c : Children g p) (forms : Supplies g statementShapes) :
    Produces g (ValueShapes.arms "returned-arm") (Arms (ReturnedBody p)) := by
  have body (tag names arrow) : Produces g rhs (ReturnedBody p tag names arrow) := by
    rintro s x t plain ⟨_,_,v,semi,_,rfl⟩
    obtain ⟨span,tree⟩ := c.terminated plain v semi
    exact ⟨span.trans (remembered _ _ _),saved tree _ _⟩
  apply ValueShapes.arms_syntax
  intro s x t plain h
  obtain ⟨span,tree⟩ := patterned forms body plain h
  exact ⟨span,tree.grant (forms _ returnedArm (by simp [statementShapes]))⟩

theorem match_syntax (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "match") (h : Matched p (BranchBody p) s x t) :
    Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨_,_,_,subject,body,_⟩ := h
  obtain ⟨a,v⟩ := c.expr plain.advance subject
  obtain ⟨b,arms⟩ := branches c forms (plain.advance.span a) body
  have form := (Syntax.literal kw).seq (v.seq arms)
  exact ⟨(Span.advance.trans a).trans b,ordinary forms (k := "match") (by simp [kinds])
    (form.grant (forms _ matched (by simp [statementShapes])))⟩

private theorem matched_result (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "match") (node : Matched p (ReturnedBody p) s cmd u) (end_ : (token u).text = ";") :
    Span s (advance u) ∧ Syntax g (ref "matched-result") s (advance u) := by
  obtain ⟨_,_,_,subject,body,_⟩ := node
  obtain ⟨a,v⟩ := c.expr plain.advance subject
  obtain ⟨b,arms⟩ := returns c forms (plain.advance.span a) body
  have form := (Syntax.literal kw).seq (v.seq (arms.seq (Syntax.literal end_)))
  exact ⟨((Span.advance.trans a).trans b).trans .advance,
    form.grant (forms _ matchedResult (by simp [statementShapes]))⟩

theorem return_syntax (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "return") (h : Return p s x t) : Span s t ∧ Syntax g (ref "return") s t := by
  have start := Syntax.literal (g := g) kw
  cases h with
  | bare end_ =>
    have form : Syntax g ret s _ := start.seq (Syntax.absent.seq (Syntax.literal end_))
    exact ⟨Span.advance.trans .advance, form.grant (forms _ ret (by simp [statementShapes]))⟩
  | result _ result =>
    cases result with
    | value _ expr end_ =>
      obtain ⟨span,tree⟩ := c.expr plain.advance expr
      have form := start.seq (tree.present.seq (Syntax.literal end_))
      exact ⟨(Span.advance.trans span).trans .advance,form.grant (forms _ ret (by simp [statementShapes]))⟩
    | matched kw node end_ =>
      obtain ⟨span,tree⟩ := matched_result c forms plain.advance kw node end_
      have form := (start.seq tree).grant (forms "returned-match" returned (by simp [statementShapes]))
      exact ⟨Span.advance.trans span,form.grant (forms _ _ (by simp [statementShapes]))⟩

theorem concise_syntax (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "=>") (result : Returned p (token s) (advance s) x t) :
    Syntax g (ref "expression-body") s t := by
  apply Syntax.grant _ (forms "expression-body" expressionBody (by simp [statementShapes]))
  apply Syntax.seq (Syntax.literal kw)
  cases result with
  | value _ expr end_ => exact (c.terminated plain.advance expr end_).2.left
  | matched match_ node end_ => exact (matched_result c forms plain.advance match_ node end_).2.right

end ViveProofs.Parser.StatementShapes
