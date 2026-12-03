-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.ValueShapes

/-! Braced sequences and pattern headers in the maintained grammar.
    From nonempty match arms the proof extracts the first pattern,
    all subsequent patterns, and the final closing brace. -/

namespace ViveProofs.Parser
open Vive.Surface (Cursor)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal many optional)
local infixr:60 " ⋅ " => Rule.seq

/-- A judgment over the consumed segment of each read. Plain names are
    stable within that segment because a read preserves the scope. -/
def Yields (p : ReadRule α) (shape : Cursor → Cursor → Prop) :=
  ∀ {s x t}, PlainNames s → p s x t → Span s t ∧ shape s t

def Produces (g : Rules) (r : Rule) (p : ReadRule α) := Yields p (Syntax g r)

namespace ValueShapes

theorem binding (forms : Supplies g expressionShapes) (plain : PlainNames s)
    (name : Named s (token s).text) : Syntax g (ref "pattern-binding") s (advance s) :=
  (Syntax.ident (plain _ name)).grant (forms _ _ (by simp [expressionShapes]))

theorem names_syntax (forms : Supplies g expressionShapes) (plain : PlainNames s)
    (names : Steps Binder xs s ys t) : Syntax g (many nextName) s t := by
  induction names with
  | done stop =>
    cases stop
    exact .none
  | more head _ ih =>
    cases head with
    | more comma value =>
      exact ((Syntax.literal comma).seq (binding forms plain.advance value)).more (ih plain.advance.advance)

theorem payload_syntax (forms : Supplies g expressionShapes) (plain : PlainNames s)
    (payload : Payloads s xs t) : Syntax g (optional binders) s t := by
  cases payload with
  | absent _ => exact .absent
  | names start _ first tail stop =>
    exact ((Syntax.literal start).seq ((binding forms plain.advance first).seq
      ((names_syntax forms plain.advance.advance tail).seq (Syntax.literal stop)))).present

theorem items_syntax {p : ReadRule α} (item : Produces g r p) (plain : PlainNames s)
    (items : Steps (Item p) xs s ys t) :
    Span s t ∧ ∃ u, Syntax g (many r) s u ∧ Syntax g (literal "}") u t := by
  induction items with
  | done stop =>
    cases stop with
    | done brace => exact ⟨.advance, _, .none, .literal brace⟩
  | more head _ ih =>
    cases head with
    | add _ read =>
      obtain ⟨a,first⟩ := item plain read
      obtain ⟨b,u,rest,close⟩ := ih (plain.span a)
      exact ⟨a.trans b, u, first.more rest, close⟩

theorem braces_syntax {p : ReadRule α} (item : Produces g r p) :
    Produces g (literal "{" ⋅ many r ⋅ literal "}") (Braces p) := by
  rintro s xs t plain ⟨open_,tail⟩
  obtain ⟨span,_,rest,close⟩ := items_syntax item plain.advance tail
  exact ⟨Span.advance.trans span, (Syntax.literal open_).seq (rest.seq close)⟩

theorem arms_syntax {body : ArmBody α} (item : Produces g (ref kind) (Arm body)) :
    Produces g (arms kind) (Arms body) := by
  rintro s xs t plain ⟨⟨open_,tail⟩,ne⟩
  cases tail with
  | done stop => cases stop; contradiction
  | more head tail =>
    cases head with
    | add _ first =>
      obtain ⟨a,arm⟩ := item plain.advance first
      obtain ⟨b,_,rest,close⟩ := items_syntax item (plain.advance.span a) tail
      exact ⟨(Span.advance.trans a).trans b, (Syntax.literal open_).seq (arm.seq (rest.seq close))⟩

theorem arm_syntax {body : ArmBody α} (forms : Supplies g expressionShapes)
    (read : ∀ tag names arrow, Produces g r (body tag names arrow)) :
    Produces g (header ⋅ literal "=>" ⋅ r) (Arm body) := by
  rintro s x t plain ⟨name,names,u,payload,arrow,body⟩
  have h := (Span.advance.trans payload.span).trans .advance
  obtain ⟨k,value⟩ := read _ _ _ (plain.span h) body
  have first : Syntax g header s u :=
    (Syntax.ident (plain _ name)).seq (payload_syntax forms plain.advance payload)
  exact ⟨h.trans k, first.seq ((Syntax.literal arrow).seq value)⟩

theorem valueArms_syntax {child : ExprRule} (forms : Supplies g expressionShapes)
    (read : Produces g (ref "expression") (child 1)) :
    Produces g (arms "match-value-arm") (Arms (ValueBody child)) := by
  have body (tag names arrow) : Produces g (ref "expression" ⋅ literal ";") (ValueBody child tag names arrow) := by
    rintro s x t plain ⟨_,_,h,semi,_,rfl⟩
    obtain ⟨span,tree⟩ := read plain h
    exact ⟨span.trans .advance, tree.seq (Syntax.literal semi)⟩
  apply arms_syntax
  intro s x t plain h
  obtain ⟨span,tree⟩ := arm_syntax forms body plain h
  exact ⟨span,tree.grant (forms _ arm (by simp [expressionShapes]))⟩

theorem matchValue_syntax {child : ExprRule} (forms : Supplies g expressionShapes)
    (read : Produces g (ref "expression") (child 1)) (plain : PlainNames s)
    (kw : (token s).text = "match") (h : MatchValue child s e t) :
    Span s t ∧ Syntax g (ref "match-value") s t := by
  obtain ⟨_,_,_,subj,body,_⟩ := h
  obtain ⟨a,subject⟩ := read plain.advance subj
  obtain ⟨b,arms⟩ := valueArms_syntax forms read (plain.advance.span a) body
  exact ⟨(Span.advance.trans a).trans b,
    ((Syntax.literal kw).seq (subject.seq arms)).grant (forms _ matched (by simp [expressionShapes]))⟩

end ValueShapes
end ViveProofs.Parser
