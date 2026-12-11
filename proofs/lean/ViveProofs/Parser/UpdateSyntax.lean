-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.StatementShapes

/-! Assignment and binding forms of a statement. The place includes
    its authored field or index and a typed binding includes the exact
    annotation segment. -/
namespace ViveProofs.Parser.StatementShapes
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal optional many)
open Commands
local infixr:60 " ⋅ " => Rule.seq

private theorem write (forms : Supplies g statementShapes)
    (place : Syntax g (ref "place") s u) (op : (token u).text = "=") (body : Syntax g rhs (advance u) t) :
    Syntax g (ref "statement") s t :=
  ordinary forms (k := "assignment") (by simp [kinds])
    ((place.seq ((Syntax.literal op).seq body)).grant (forms _ assign (by simp [statementShapes])))

private theorem compound_write (forms : Supplies g statementShapes)
    (root : Syntax g ident s (advance s)) (field : Syntax g (optional ValueShapes.field) (advance s) u)
    (numeric : 5 ≤ priority (token u).text) (eq : (token (advance u)).text = "=")
    (body : Syntax g rhs (advance (advance u)) t) : Syntax g (ref "statement") s t := by
  have op : Syntax g (ref "numeric-op") u (advance u) :=
    (Syntax.literal rfl).grant (ValueShapes.numeric_grant (values forms) numeric)
  exact ordinary forms (k := "assignment") (by simp [kinds])
    ((root.seq (field.seq (op.seq ((Syntax.literal eq).seq body)))).grant (forms _ compound (by simp [statementShapes])))

private theorem replacement_syntax (c : Children g p) (forms : Supplies g statementShapes)
    (plain : PlainNames s) (root : Syntax g ident s (advance s))
    (field : Syntax g (optional ValueShapes.field) (advance s) u) (place : Syntax g (ref "place") s u)
    (before : Span s u) (value : Replacement p prior u x t) (semi : (token t).text = ";") :
    Span s (advance t) ∧ Syntax g (ref "statement") s (advance t) := by
  cases value with
  | value op val =>
    have start := before.trans op.span
    obtain ⟨b,body⟩ := c.terminated (plain.span start) val semi
    refine ⟨start.trans b, ?_⟩
    cases op with
    | plain eq => exact write forms place eq body
    | compound numeric eq => exact compound_write forms root field numeric eq body
  | unit step =>
    have op : Syntax g (ref "unit-op") u (advance (advance u)) := by
      rcases step.1 with h | h <;>
        exact ((Syntax.literal h).seq (Syntax.literal (step.2.1.trans h))).grant
          (forms _ _ (by simp [statementShapes]))
    refine ⟨((before.trans .advance).trans .advance).trans .advance, ?_⟩
    exact ordinary forms (k := "assignment") (by simp [kinds])
      ((root.seq (field.seq (op.seq (Syntax.literal semi)))).grant (forms _ unitUpdate (by simp [statementShapes])))

private theorem bound (forms : Supplies g statementShapes)
    (name : Syntax g ident s (advance s)) (ann : Syntax g (optional (literal ":" ⋅ ref "type")) (advance s) u)
    (op : (token u).text = ":=") (body : Syntax g rhs (advance u) t) : Syntax g (ref "statement") s t :=
  ordinary forms (k := "binding") (by simp [kinds])
    ((name.seq (ann.seq ((Syntax.literal op).seq body))).grant (forms _ bind (by simp [statementShapes])))

theorem update_syntax (c : Children g p) (forms : Supplies g statementShapes) :
    Produces g (ref "statement") (NamedUpdate p) := by
  rintro s x t plain ⟨_,_,root,update⟩
  have name : Syntax g ident s (advance s) := .ident (plain _ root)
  cases update with
  | store bracket ix close op val semi =>
    obtain ⟨a,index⟩ := c.expr plain.advance.advance ix
    have place : Syntax g (ref "place") s _ :=
      (name.seq ((Syntax.literal bracket).seq (index.seq (Syntax.literal close)))).grant
        (forms _ (ident ⋅ ValueShapes.index) (by simp [statementShapes]))
    have before := ((((Span.advance.trans .advance).trans a).trans .advance).trans .advance)
    obtain ⟨b,body⟩ := c.terminated (plain.span before) val semi
    exact ⟨before.trans b,write forms place op body⟩
  | field dot key val semi =>
    have label : Syntax g ident _ _ := .ident (plain.advance.advance _ key)
    have field := (Syntax.literal dot).seq label
    have place : Syntax g (ref "place") s _ :=
      (name.seq field).grant (forms _ (ident ⋅ ValueShapes.field) (by simp [statementShapes]))
    exact replacement_syntax c forms plain name field.present place
      ((Span.advance.trans .advance).trans .advance) val semi
  | assign val semi =>
    have place := name.grant (forms "place" ident (by simp [statementShapes]))
    exact replacement_syntax c forms plain name .absent place .advance val semi
  | bind op val semi =>
    obtain ⟨b,body⟩ := c.terminated plain.advance.advance val semi
    exact ⟨(Span.advance.trans .advance).trans b,bound forms name .absent op body⟩
  | annotated colon ty op val semi =>
    have ann := ty.grammar (ValueShapes.types (values forms)) plain.advance.advance
    have before := ((Span.advance.trans .advance).trans ty.span.1).trans .advance
    obtain ⟨b,body⟩ := c.terminated (plain.span before) val semi
    exact ⟨before.trans b,bound forms name ((Syntax.literal colon).seq ann).present op body⟩
  | outcome payload op expr kw after =>
    have names := ValueShapes.payload_syntax (values forms) plain.advance payload
    have before := (Span.advance.trans payload.span).trans .advance
    obtain ⟨b,v⟩ := c.expr (plain.span before) expr
    have second := (before.trans b).trans .advance
    obtain ⟨d,body⟩ := c.branch forms (plain.span second) after
    have tree := (name.seq names).seq ((Syntax.literal op).seq (v.seq ((Syntax.literal kw).seq body)))
    exact ⟨second.trans d,ordinary forms (k := "outcome-binding") (by simp [kinds])
      (tree.grant (forms _ outcome (by simp [statementShapes])))⟩

private def NamesTail (g : Rules) (s t : Vive.Surface.Cursor) :=
  s = t ∨ ∃ u v, Syntax g (ref "pattern-binding") s u ∧ Syntax g (many ValueShapes.nextName) u v ∧
    Syntax g (optional (literal ",")) v t

private theorem tail (forms : Supplies g statementShapes) (plain : PlainNames s)
    (h : Steps FieldName xs s ys t) : NamesTail g s t := by
  induction h with
  | done stop =>
    cases stop with
    | done _ => exact .inl rfl
    | last _ name _ => exact .inr ⟨_,_,ValueShapes.binding (values forms) plain name,.none,.absent⟩
  | more step _ ih =>
    cases step with
    | more _ name comma =>
      have head := ValueShapes.binding (values forms) plain name
      rcases ih plain.advance.advance with rfl | ⟨u,v,first,rest,end_⟩
      · exact .inr ⟨_,_,head,.none,(Syntax.literal comma).present⟩
      · exact .inr ⟨_,v,head,((Syntax.literal comma).seq first).more rest,end_⟩

private theorem fields (forms : Supplies g statementShapes) (plain : PlainNames s)
    (h : FieldNames s xs t) : Syntax g names s t := by
  obtain ⟨name,comma,others⟩ := h
  have rest : Syntax g (optional moreNames) (advance (advance s)) t := by
    rcases tail forms plain.advance.advance others with rfl | ⟨_,_,first,rest,trailing⟩
    · exact .absent
    · exact (first.seq (rest.seq trailing)).present
  exact (ValueShapes.binding (values forms) plain name).seq ((Syntax.literal comma).seq rest)

theorem unpack_syntax (c : Children g p) (forms : Supplies g statementShapes) (plain : PlainNames s)
    (kw : (token s).text = "(") (read : Unpack p s cmd t) : Span s t ∧ Syntax g (ref "statement") s t := by
  obtain ⟨_,_,names,close,op,_,_,val,semi,_,rfl⟩ := read
  have head := fields forms plain.advance names
  have before := ((Span.advance.trans names.span).trans .advance).trans .advance
  obtain ⟨b,body⟩ := c.terminated (plain.span before) val semi
  have form := (Syntax.literal kw).seq (head.seq ((Syntax.literal close).seq ((Syntax.literal op).seq body)))
  exact ⟨before.trans b,ordinary forms (k := "record-binding") (by simp [kinds])
    (form.grant (forms _ unpack (by simp [statementShapes])))⟩

end ViveProofs.Parser.StatementShapes
