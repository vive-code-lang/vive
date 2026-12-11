-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Statement
import ViveProofs.Parser.ExpressionSyntax

/-! EBNF requirements for ordinary braced blocks. Returned matches
    and chained alternatives refer to narrower named productions at
    their recursive statement positions. -/

namespace ViveProofs.Parser
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal many optional alt)
open Vive.Surface (Cursor)
local infixr:60 " ⋅ " => Rule.seq

namespace StatementShapes

abbrev ident := Rule.token "IDENT"
abbrev value := ref "expression"
abbrev block := ref "block"
abbrev branchBody := ref "branch-body"
abbrev semi := literal ";"
def braced := literal "{" ⋅ many (ref "statement") ⋅ literal "}"
def rhs := value ⋅ semi
def init := literal ":=" ⋅ rhs
def assign := ref "place" ⋅ literal "=" ⋅ rhs
def unitUpdate := ident ⋅ optional ValueShapes.field ⋅ ref "unit-op" ⋅ semi
def compound := ident ⋅ optional ValueShapes.field ⋅ ref "numeric-op" ⋅ literal "=" ⋅ rhs
def bind := ident ⋅ optional (literal ":" ⋅ ref "type") ⋅ init
def pattern := ref "path" ⋅ optional ValueShapes.binders
def outcome := ValueShapes.header ⋅ literal ":=" ⋅ value ⋅ literal "else" ⋅ branchBody
def moreNames := ref "pattern-binding" ⋅ many ValueShapes.nextName ⋅ optional (literal ",")
def names := ref "pattern-binding" ⋅ literal "," ⋅ optional moreNames
def unpack := literal "(" ⋅ names ⋅ literal ")" ⋅ init
def capture := literal "view" ⋅ ident ⋅ init
def failure := literal "using" ⋅ alt (literal "keep") (literal "replace") ⋅ ident ⋅ init
def ret := literal "return" ⋅ optional value ⋅ semi
def matchedResult := literal "match" ⋅ value ⋅ ValueShapes.arms "returned-arm" ⋅ semi
def returned := literal "return" ⋅ ref "matched-result"
def expressionBody := literal "=>" ⋅ alt rhs (ref "matched-result")
def armHead := ref "pattern" ⋅ literal "=>"
def arm := armHead ⋅ branchBody
def returnedArm := armHead ⋅ rhs
def matched := literal "match" ⋅ value ⋅ ValueShapes.arms "arm"
def otherwise := optional (literal "else" ⋅ alt branchBody (ref "conditional"))
def conditional := literal "if" ⋅ value ⋅ branchBody ⋅ otherwise
def loop := literal "while" ⋅ value ⋅ block
def count := literal "for" ⋅ ident ⋅ literal "in" ⋅ optional (literal "0") ⋅ literal ".." ⋅ value ⋅ block
def scope := literal "scope" ⋅ ident ⋅ block
def kinds := ["assignment","binding","outcome-binding","record-binding","host-capture","failure-binding",
  "return","match","conditional","loop","count-iteration","scope"]

end StatementShapes

open StatementShapes in
def statementShapes : Rules := expressionShapes ++ kinds.map (fun k => ("statement",ref k)) ++ [
  ("block",braced), ("place",ident), ("place",ident ⋅ ValueShapes.field), ("place",ident ⋅ ValueShapes.index),
  ("branch-body",block), ("branch-body",ref "return"),
  ("unit-op",literal "+" ⋅ literal "+"), ("unit-op",literal "-" ⋅ literal "-"),
  ("assignment",unitUpdate), ("assignment",assign), ("assignment",compound),
  ("binding",StatementShapes.bind), ("outcome-binding",outcome), ("record-binding",unpack),
  ("host-capture",capture), ("failure-binding",failure), ("return",ret), ("return",ref "returned-match"),
  ("returned-match",returned), ("matched-result",matchedResult), ("expression-body",expressionBody),
  ("match",matched), ("path",ident), ("pattern",pattern), ("arm",arm),
  ("returned-arm",returnedArm), ("conditional",conditional), ("loop",loop), ("count-iteration",count),
  ("scope",scope), ("statement",literal "break" ⋅ semi), ("statement",literal "continue" ⋅ semi)]

namespace StatementShapes

theorem values (forms : Supplies g statementShapes) : Supplies g expressionShapes :=
  fun n r mem => forms n r (by simp [statementShapes,mem])

theorem ordinary (forms : Supplies g statementShapes) (kind : k ∈ kinds) (h : Syntax g (ref k) s t) :
    Syntax g (ref "statement") s t := by
  have mem : ("statement",ref k) ∈ kinds.map (fun k => ("statement",ref k)) := List.mem_map.mpr ⟨k,kind,rfl⟩
  exact h.grant (forms _ _ (by simp [statementShapes,mem]))

def production (s : Cursor) : Rule :=
  if (token s).text = "return" then ref "return" else
  if (token s).text = "if" then ref "conditional" else ref "statement"

def Tagged (g : Rules) (s t : Cursor) := Syntax g (production s) s t

theorem Tagged.ordinary (h : Tagged g s t) (forms : Supplies g statementShapes) :
    Syntax g (ref "statement") s t := by
  unfold Tagged production at h
  split at h
  · exact StatementShapes.ordinary forms (by simp [kinds]) h
  split at h
  · exact StatementShapes.ordinary forms (by simp [kinds]) h
  · exact h

structure Children (g : Rules) (p : Commands.Parts) : Prop where
  expr : Produces g value p.value
  body : Produces g block p.body
  cmd : Yields p.stmt (Tagged g)

theorem Children.branch (c : Children g p) (forms : Supplies g statementShapes) :
    Produces g branchBody p.branch := by
  rintro s _ t plain (⟨_,body⟩ | ⟨kw,_,stmt,_⟩)
  · obtain ⟨span,tree⟩ := c.body plain body
    exact ⟨span,tree.grant (forms _ block (by simp [statementShapes]))⟩
  · obtain ⟨span,tree⟩ := c.cmd plain stmt
    simp [Tagged,production,kw] at tree
    exact ⟨span,tree.grant (forms _ (ref "return") (by simp [statementShapes]))⟩

theorem block_form (forms : Supplies g statementShapes) (commands : Yields child (Tagged g)) :
    Produces g block (Braces child) := by
  intro s xs t plain h
  have stmt : Produces g (ref "statement") child := fun plain v =>
    ⟨(commands plain v).1,(commands plain v).2.ordinary forms⟩
  obtain ⟨span,form⟩ := ValueShapes.braces_syntax stmt plain h
  exact ⟨span,form.grant (forms _ braced (by simp [statementShapes]))⟩

theorem Children.of_commands (forms : Supplies g statementShapes) (commands : Yields child (Tagged g)) :
    Children g (parts child) :=
  let body : Produces g block (Braces child) := block_form (child := child) forms commands
  ⟨(ValueShapes.expression_flat body (values forms)).term (values forms), body, commands⟩

/-- Derived statement values that end in a semicolon. -/
theorem Children.terminated (c : Children g p) (plain : PlainNames s) (v : p.value s x t)
    (end_ : (token t).text = ";") : Span s (advance t) ∧ Syntax g rhs s (advance t) := by
  obtain ⟨span,expr⟩ := c.expr plain v
  exact ⟨span.trans .advance,expr.seq (Syntax.literal end_)⟩

end StatementShapes
end ViveProofs.Parser
