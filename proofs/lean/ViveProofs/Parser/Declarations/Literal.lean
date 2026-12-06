-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Functions
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Syntax

/-! The only expressions a forwarding binding may retain are an
unsigned numeral, a Boolean, or parentheses around such a literal.
The location on the returned value belongs to the inner literal. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor Expr block)
open Vive.Surface.Parser (scalarExpr)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal)
open Grammar.Lexical (Integer)
local infixr:60 " ⋅ " => Rule.seq

structure Boundary (s : Cursor) : Prop where
  field : (token s).text ≠ "."
  index : (token s).text ≠ "["
  question : (token s).text ≠ "?"
  infix_ : Infix.rank s = 0

inductive Literal : Cursor → Expr → Cursor → Prop
  | number (raw : keyword s ∉ headWords) (digit : (token s).text.front.isDigit)
      (value : Integer (token s).text n) (whole : ¬(token s).isDecimal) (stop : Boundary (advance s)) :
      Literal s (.literal (token s) n) (advance s)
  | boolean (bool : keyword s = "true" ∨ keyword s = "false") (stop : Boundary (advance s)) :
      Literal s (.boolean (token s).toSite ((token s).text == "true")) (advance s)
  | wrapped (op : keyword s = "(") (inner : Literal (advance s) e u)
      (cl : (token u).text = ")") (stop : Boundary (advance u)) : Literal s e (advance u)

private theorem fields_not_scalar (xs : List Token) (h : scalarExpr e = false) :
    scalarExpr (xs.foldl Expr.field e) = false := by
  induction xs generalizing e with
  | nil => exact h
  | cons x xs ih => exact ih rfl

private theorem reference_not_scalar (h : Reference child s e t) : scalarExpr e = false := by
  cases h with
  | call => rfl
  | fields =>
    apply fields_not_scalar
    unfold Cursor.placeExpr
    split
    · rfl
    · rw [← List.foldl_map]
      exact fields_not_scalar _ rfl

private theorem question_stop (h : Steps Question a s e t) (lit : scalarExpr e) :
    a = e ∧ s = t ∧ (token s).text ≠ "?" := by
  induction h with
  | done stop => cases stop; exact ⟨rfl,rfl,by assumption⟩
  | more first _ ih =>
    obtain ⟨rfl,_⟩ := ih lit
    cases first
    cases lit

private theorem selector_stop (h : Steps (Selector false child) a s e t) (lit : scalarExpr e) :
    a = e ∧ s = t ∧ (token s).text ≠ "." ∧ (token s).text ≠ "[" := by
  induction h with
  | done stop =>
    cases stop with
    | stop end_ => exact ⟨rfl,rfl,end_⟩
  | more first _ ih =>
    obtain ⟨rfl,_⟩ := ih lit
    cases first <;> try cases lit
    next _ _ pick => cases pick <;> cases lit

private theorem atom_iff (value : s.logicalFrame = false) (lit : scalarExpr e) :
    ReadExpr 1 s e t ↔ Initial ReadExpr (Reads block) (keyword s) s e t ∧ Boundary t := by
  rw [show ReadExpr 1 s e t ↔ _ from Infix.expression_iff value (by decide) (by decide)]
  constructor
  · rintro ⟨p,tree,_,level⟩
    cases tree with
    | binary => cases lit
    | term h =>
      obtain ⟨a,u,head,mid,v,selectors,questions⟩ := (operand_iff value).mp h
      obtain ⟨rfl,rfl,op⟩ := question_stop questions lit
      obtain ⟨rfl,rfl,f,i⟩ := selector_stop selectors lit
      exact ⟨head,f,i,op,by omega⟩
  · rintro ⟨head,stop⟩
    have term := (operand_iff value).mpr ⟨_,_,head,_,_,.done (.stop ⟨stop.field,stop.index⟩),.done (.stop stop.question)⟩
    exact ⟨12,.term term,by decide,by simp [stop.infix_]⟩

private theorem initial_literal (value : s.logicalFrame = false) (h : ReadExpr 1 s e t)
    (lit : scalarExpr e) : Literal s e t := by
  obtain ⟨head,stop⟩ := (atom_iff value lit).mp h
  unfold Initial at head
  split at head
  all_goals try contradiction
  next => obtain ⟨_,_,rfl⟩ := head; cases lit
  next => obtain ⟨_,_,rfl⟩ := head; cases lit
  next => obtain ⟨_,_,_,_,_,rfl⟩ := head; cases lit
  next => obtain ⟨_,_,rfl⟩ := head; cases lit
  next => obtain ⟨_,_,_,rfl⟩ := head; cases lit
  next kw => obtain ⟨rfl,rfl⟩ := head; exact .boolean (.inl kw) stop
  next kw => obtain ⟨rfl,rfl⟩ := head; exact .boolean (.inr kw) stop
  next op =>
    obtain ⟨u,body,cl,eq⟩ := head
    have progress : u.pos < t.pos := by simp [eq,advance]
    have child := initial_literal (s := advance s) value body lit
    subst t
    exact .wrapped op child cl stop
  next =>
    split at head
    next decimal => obtain ⟨rfl,_⟩ := head; cases lit
    next whole =>
      split at head
      next digit =>
        obtain ⟨n,num,rfl,rfl⟩ := head
        exact .number (by simp_all [headWords]) digit num whole stop
      next => rw [reference_not_scalar head] at lit; cases lit
termination_by t.pos
decreasing_by assumption

theorem Literal.scalar (h : Literal s e t) : scalarExpr e := by
  induction h <;> first | rfl | assumption

theorem Literal.read (h : Literal s e t) (value : s.logicalFrame = false) : ReadExpr 1 s e t := by
  induction h with
  | number raw digit num whole stop =>
    apply (atom_iff value rfl).mpr
    refine ⟨?_,stop⟩
    simp_all [headWords,Initial]
  | boolean b stop =>
    apply (atom_iff value rfl).mpr
    rcases b with pos | neg <;> simp_all [Initial]
  | wrapped op inner close stop ih =>
    apply (atom_iff value inner.scalar).mpr
    simp [Initial,op]
    exact ⟨⟨_,ih value,close,rfl⟩,stop⟩

/-- Includes the actual operator and selector stopping conditions. -/
theorem literal_iff (value : s.logicalFrame = false) : ReadExpr 1 s e t ∧ scalarExpr e ↔ Literal s e t :=
  ⟨fun ⟨read,lit⟩ => initial_literal value read lit,fun h => ⟨h.read value,h.scalar⟩⟩

private def lit := "forwarding-literal"
private def group := literal "(" ⋅ ref lit ⋅ literal ")"
def literalShapes : Rules := [(lit,Rule.token "INT"),(lit,literal "true"),(lit,literal "false"),(lit,group)]

theorem Literal.syntax (h : Literal s e t) (ok : Supplies g literalShapes) :
    Syntax g (ref "forwarding-literal") s t := by
  induction h with
  | number _ _ num =>
    exact (Syntax.lexical (k := "INT") ((Grammar.Lexical.integer_iff _).mpr ⟨_,num⟩)).grant
      (ok lit _ (by simp [literalShapes]))
  | boolean b =>
    rcases b with pos | neg
    · exact (Syntax.literal (keyword_text pos (by decide))).grant (ok lit _ (by simp [literalShapes]))
    · exact (Syntax.literal (keyword_text neg (by decide))).grant (ok lit _ (by simp [literalShapes]))
  | wrapped op _ cl _ ih =>
    exact ((Syntax.literal (keyword_text op (by decide))).seq (ih.seq (Syntax.literal cl))).grant
      (ok lit group (by simp [literalShapes]))

end ViveProofs.Parser.Declarations
