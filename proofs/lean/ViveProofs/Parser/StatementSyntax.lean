-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.ReturnSyntax
import ViveProofs.Parser.UpdateSyntax

/-! Every successful ordinary statement, expression or braced block
    consumes a segment derived by its named EBNF production. This
    includes expression blocks nested inside other expressions. -/

namespace ViveProofs.Parser.StatementShapes
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal)
open Commands

private theorem alternative (c : Children g p) (forms : Supplies g statementShapes) :
    Produces g otherwise (Alternative p) := by
  intro s xs t plain h
  cases h with
  | none _ => exact ⟨.refl,.absent⟩
  | next kw cond read =>
    obtain ⟨a,tree⟩ := c.cmd plain.advance read
    simp [Tagged,production,cond] at tree
    exact ⟨Span.advance.trans a,((Syntax.literal kw).seq tree.right).present⟩
  | branch kw _ read =>
    obtain ⟨a,tree⟩ := c.branch forms plain.advance read
    exact ⟨Span.advance.trans a,((Syntax.literal kw).seq tree.left).present⟩

private theorem branch (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "if") (h : Conditional p s x t) : Span s t ∧ Syntax g (ref "conditional") s t := by
  obtain ⟨_,_,cond,_,_,first,_,second,_⟩ := h
  obtain ⟨a,test⟩ := c.expr plain.advance cond
  obtain ⟨b,yes⟩ := c.branch forms (plain.advance.span a) first
  obtain ⟨d,no⟩ := alternative c forms ((plain.advance.span a).span b) second
  have form := (Syntax.literal kw).seq (test.seq (yes.seq no))
  exact ⟨((Span.advance.trans a).trans b).trans d,form.grant (forms _ conditional (by simp [statementShapes]))⟩

private theorem while_ (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "while") (h : While p s x t) : Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨_,_,cond,_,body,_⟩ := h
  obtain ⟨a,test⟩ := c.expr plain.advance cond
  obtain ⟨b,cmd⟩ := c.body (plain.advance.span a) body
  have form := (Syntax.literal kw).seq (test.seq cmd)
  exact ⟨(Span.advance.trans a).trans b,ordinary forms (k := "loop") (by simp [kinds])
    (form.grant (forms _ loop (by simp [statementShapes])))⟩

private theorem counted (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "for") (h : Count p s x t) : Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨id,in_,dots,_,_,bound,_,body,_⟩ := h
  let first := advance (advance (advance s))
  have zero : Syntax g (.optional (literal "0")) first (afterZero first) := by
    unfold afterZero
    split
    · exact (Syntax.literal (by assumption)).present
    · exact .absent
  have before : Span s (advance (afterZero first)) :=
    (((Span.advance.trans .advance).trans .advance).trans (afterZero_span _)).trans .advance
  obtain ⟨a,num⟩ := c.expr (plain.span before) bound
  obtain ⟨b,cmd⟩ := c.body (plain.span (before.trans a)) body
  have range := zero.seq ((Syntax.literal dots).seq (num.seq cmd))
  have form := (Syntax.literal kw).seq ((Syntax.ident (plain.advance _ id)).seq ((Syntax.literal in_).seq range))
  exact ⟨(before.trans a).trans b,ordinary forms (k := "count-iteration") (by simp [kinds])
    (form.grant (forms _ count (by simp [statementShapes])))⟩

private theorem captured (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "view") (h : Capture p s x t) : Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨id,op,_,_,val,end_,_,rfl⟩ := h
  obtain ⟨a,v⟩ := c.terminated plain.advance.advance.advance val end_
  have form := (Syntax.literal kw).seq ((Syntax.ident (plain.advance _ id)).seq ((Syntax.literal op).seq v))
  exact ⟨((Span.advance.trans .advance).trans .advance).trans a,ordinary forms (k := "host-capture") (by simp [kinds])
    (form.grant (forms _ capture (by simp [statementShapes])))⟩

private theorem scoped_ (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "scope") (h : TaskScope p s x t) : Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨id,_,body,_⟩ := h
  obtain ⟨a,cmd⟩ := c.body plain.advance.advance body
  have form := (Syntax.literal kw).seq ((Syntax.ident (plain.advance _ id)).seq cmd)
  exact ⟨(Span.advance.trans .advance).trans a,ordinary forms (k := "scope") (by simp [kinds])
    (form.grant (forms _ scope (by simp [statementShapes])))⟩

private theorem using_ (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "using") (h : Acquiring p s x t) : Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨mode,id,op,_,_,val,end_,_,_,rfl⟩ := h
  have policy : Syntax g (.alt (literal "keep") (literal "replace")) (advance s) (advance (advance s)) :=
    mode.elim (fun k => (Syntax.literal k).left) (fun r => (Syntax.literal r).right)
  obtain ⟨a,v⟩ := c.terminated plain.advance.advance.advance.advance val end_
  have head := (Syntax.ident (plain.advance.advance _ id)).seq ((Syntax.literal op).seq v)
  have form := (Syntax.literal kw).seq (policy.seq head)
  exact ⟨(((Span.advance.trans .advance).trans .advance).trans .advance).trans a,
    ordinary forms (k := "failure-binding") (by simp [kinds]) (form.grant (forms _ failure (by simp [statementShapes])))⟩

private theorem command (c : Children g p) (forms : Supplies g statementShapes) : Yields (Command p) (Tagged g) := by
  intro s x t plain read
  unfold Command at read
  split at read
  all_goals rename_i kw
  all_goals simp [Tagged,production,kw]
  · exact return_syntax c forms plain kw read
  · exact branch c forms plain kw read
  · exact while_ c forms plain kw read
  · exact counted c forms plain kw read
  all_goals try solve
    | obtain ⟨end_,_,rfl⟩ := read
      exact ⟨Span.advance.trans .advance,
        ((Syntax.literal kw).seq (Syntax.literal end_)).grant (forms _ _ (by simp [statementShapes,semi]))⟩
  · exact captured c forms plain kw read
  · exact scoped_ c forms plain kw read
  · exact using_ c forms plain kw read
  · exact match_syntax c forms plain kw read
  · exact unpack_syntax c forms plain kw read
  have ret : (token s).text ≠ "return" := by assumption
  have cond : (token s).text ≠ "if" := by assumption
  simp only [ret,cond,↓reduceIte]
  exact update_syntax c forms plain read

theorem statement_form (forms : Supplies g statementShapes) : Yields Statement (Tagged g) := by
  intro s x t plain h
  induction h with
  | node child _ form ih =>
    have cmds : Yields child (Tagged g) := fun plain h => ih _ _ _ h plain
    obtain ⟨u,read,rfl⟩ := form
    obtain ⟨a,tree⟩ := command (Children.of_commands forms cmds) forms plain read
    exact ⟨a.trans (remembered _ _ _), saved tree _ _⟩

theorem block_tree (forms : Supplies g statementShapes) : Produces g block Block :=
  block_form (child := Statement) forms (statement_form forms)

end ViveProofs.Parser.StatementShapes

namespace ViveProofs.Parser
open Grammar (Supplies)
open Vive.Surface

theorem statement_syntax (read : Reads statement s x t) (forms : Supplies g statementShapes)
    (ordinary : Ordinary s) (plain : PlainNames s) : Syntax g (.ref "statement") s t :=
  (StatementShapes.statement_form forms plain ((statement_iff ordinary).mp read)).2.ordinary forms

theorem block_syntax (read : Reads block s xs t) (forms : Supplies g statementShapes)
    (ordinary : Ordinary s) (plain : PlainNames s) : Syntax g (.ref "block") s t :=
  (StatementShapes.block_tree forms plain ((block_iff ordinary).mp read)).2

theorem expression_syntax (read : ReadExpr m s x t) (forms : Supplies g statementShapes)
    (ordinary : Ordinary s) (plain : PlainNames s) (low : 0 < m) (high : m ≤ 12) :
    Syntax g (.ref "expression") s t :=
  Expression.syntax ((value_iff ordinary low high).mp read)
    (StatementShapes.block_tree forms) (StatementShapes.values forms) plain

end ViveProofs.Parser
