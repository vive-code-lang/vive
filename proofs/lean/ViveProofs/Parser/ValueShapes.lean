-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Expression
import ViveProofs.Parser.TypeSyntax

/-! Shapes required of the maintained EBNF for value expressions.
    Prefixes, postfixes and binary operators occur in flat sequences in
    the EBNF. Their grouping in the AST is specified by `Expression`. -/

namespace ViveProofs.Parser
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref many optional alt)
open Vive.Surface (Cursor)
local infixr:60 " ⋅ " => Rule.seq

namespace ValueShapes

def binary := ref "binary-op" ⋅ ref "prefix"
def expr := ref "prefix" ⋅ many binary
def pref := many (ref "prefix-op") ⋅ ref "postfix"
def call := literal "(" ⋅ optional (ref "call-arguments") ⋅ literal ")"
def field := literal "." ⋅ Rule.token "IDENT"
def index := literal "[" ⋅ ref "expression" ⋅ literal "]"
def suffix := alt call (alt field (alt index (literal "?")))
def post := ref "primary" ⋅ many suffix
def parens := literal "(" ⋅ ref "expression-list" ⋅ literal ")"
def choice := literal "if" ⋅ ref "expression" ⋅ literal "then" ⋅ ref "expression" ⋅ literal "else" ⋅ ref "expression"
def spawn := literal "spawn" ⋅ Rule.token "IDENT" ⋅ ref "block"
def nextArg := literal "," ⋅ ref "call-argument"
def args := ref "call-argument" ⋅ many nextArg
def nextName := literal "," ⋅ ref "pattern-binding"
def binders := literal "(" ⋅ ref "pattern-binding" ⋅ many nextName ⋅ literal ")"
def header := Rule.token "IDENT" ⋅ optional binders
def arm := header ⋅ literal "=>" ⋅ ref "expression" ⋅ literal ";"
def arms (kind : String) := literal "{" ⋅ ref kind ⋅ many (ref kind) ⋅ literal "}"
def matched := literal "match" ⋅ ref "expression" ⋅ arms "match-value-arm"

def operatorKind (power : Nat) := if 5 ≤ power then "numeric-op" else "infix-op"
def operators : Rules := ("infix-op",ref "numeric-op") ::
  precedences.map fun row => (operatorKind row.2, literal row.1)

end ValueShapes

open ValueShapes in
def expressionShapes : Rules := typeShapes ++ operators ++ [
  ("binary-op",ref "infix-op"), ("binary-op",literal ".."), ("prefix-op",literal "!"), ("prefix-op",literal "-"),
  ("prefix-op",literal "~"), ("prefix-op",literal "await"),
  ("expression",expr), ("prefix",pref), ("postfix",post), ("primary",ref "atom"), ("primary",ref "path"),
  ("primary",choice), ("primary",parens), ("expression-list",ref "expression"), ("atom",Rule.token "INT"), ("atom",Rule.token "FLOAT"), ("atom",literal "true"),
  ("atom",literal "false"), ("atom",spawn), ("atom",ref "match-value"), ("call-argument",ref "expression"),
  ("call-arguments",args), ("pattern-binding",Rule.token "IDENT"), ("match-value-arm",arm), ("match-value",matched)]

namespace ValueShapes

theorem types (forms : Supplies g expressionShapes) : Supplies g typeShapes := by
  intro n r mem
  exact forms n r (by simp [expressionShapes,mem])

theorem operatorForms (forms : Supplies g expressionShapes) : Supplies g operators :=
  fun n r mem => forms n r (by simp [expressionShapes,mem])

theorem operator_grant (forms : Supplies g operators) (op : 0 < priority word) :
    Grammar.Grants g (operatorKind (priority word)) (literal word) :=
  forms _ _ (.tail _ (List.mem_map.mpr ⟨_,priority_mem op,rfl⟩))

theorem numeric_grant (forms : Supplies g expressionShapes) (op : 5 ≤ priority word) :
    Grammar.Grants g "numeric-op" (literal word) := by
  unfold Grammar.Grants
  intro α v xs d
  have h := operator_grant (operatorForms forms) (word := word) (by omega) v d
  simpa [operatorKind,op] using h

theorem infix_grant (forms : Supplies g operators) (op : 0 < priority word) :
    Grammar.Grants g "infix-op" (literal word) := by
  intro α v xs h
  have item := operator_grant forms op v h
  by_cases high : 5 ≤ priority word
  · apply forms "infix-op" (ref "numeric-op") (.head _) v
    simpa [operatorKind,high] using item
  · simpa [operatorKind,high] using item

theorem binary_grant (forms : Supplies g expressionShapes) (op : 0 < priority word) :
    Grammar.Grants g "binary-op" (literal word) := by
  intro α v xs h
  exact forms "binary-op" (ref "infix-op") (by simp [expressionShapes]) v (infix_grant (operatorForms forms) op v h)

theorem binary_op (forms : Supplies g expressionShapes) (op : 0 < Infix.level s) :
    Syntax g (ref "binary-op") s (advance s) :=
  (Syntax.literal rfl).grant (binary_grant forms op)

/-- A sequence in front of an arbitrary continuation of the same form. -/
def Series (g : Rules) (r : Rule) (s t : Cursor) :=
  ∀ u, Syntax g (many r) t u → Syntax g (many r) s u

theorem Series.empty : Series g r s s := fun _ rest => rest
theorem Series.single (h : Syntax g r s t) : Series g r s t := fun _ rest => h.more rest
theorem Series.append (left : Series g r s t) (right : Series g r t u) : Series g r s u :=
  fun _ rest => left _ (right _ rest)
theorem Series.finish (h : Series g r s t) : Syntax g (many r) s t := h _ .none

def Prefixed (g : Rules) (s t : Cursor) := ∃ u v, Syntax g (many (ref "prefix-op")) s u ∧
  Syntax g (ref "primary") u v ∧ Series g suffix v t

theorem Prefixed.start (h : Syntax g (ref "primary") s t) : Prefixed g s t := ⟨_,_,.none,h,Series.empty⟩

theorem Prefixed.atom (forms : Supplies g expressionShapes) (h : Syntax g (ref "atom") s t) :
    Prefixed g s t := start (h.grant (forms _ _ (by simp [expressionShapes])))

theorem Prefixed.unary (op : Syntax g (ref "prefix-op") s u) (h : Prefixed g u t) : Prefixed g s t := by
  obtain ⟨p,q,ops,base,tail⟩ := h
  exact ⟨p,q,op.more ops,base,tail⟩

theorem Prefixed.postfix (h : Prefixed g s t) (ops : Series g suffix t u) : Prefixed g s u := by
  obtain ⟨p,q,prefixes,base,tail⟩ := h
  exact ⟨p,q,prefixes,base,tail.append ops⟩

theorem Prefixed.syntax (h : Prefixed g s t) (forms : Supplies g expressionShapes) :
    Syntax g (ref "prefix") s t := by
  obtain ⟨u,v,ops,base,tail⟩ := h
  have postfix_ : Syntax g (ref "postfix") u t := (base.seq tail.finish).grant (forms _ post (by simp [expressionShapes]))
  exact (ops.seq postfix_).grant (forms _ pref (by simp [expressionShapes]))

def Sequence (g : Rules) (s t : Cursor) := ∃ u, Prefixed g s u ∧ Series g binary u t

theorem Sequence.term (h : Prefixed g s t) : Sequence g s t := ⟨_,h,Series.empty⟩

theorem Sequence.syntax (h : Sequence g s t) (forms : Supplies g expressionShapes) :
    Syntax g (ref "expression") s t := by
  obtain ⟨u,head,tail⟩ := h
  exact ((head.syntax forms).seq tail.finish).grant (forms _ expr (by simp [expressionShapes]))

theorem Sequence.compose (left : Sequence g s u) (op : Syntax g (ref "binary-op") u v)
    (right : Sequence g v t) (forms : Supplies g expressionShapes) : Sequence g s t := by
  obtain ⟨_,l,ls⟩ := left
  obtain ⟨_,r,rs⟩ := right
  exact ⟨_,l,ls.append ((Series.single (op.seq (r.syntax forms))).append rs)⟩

/-- A full expression at floor 12 consists of a single prefixed term. -/
def Flat (g : Rules) (m : Nat) (s t : Cursor) := Sequence g s t ∧ (m = 12 → Prefixed g s t)

end ValueShapes
end ViveProofs.Parser
