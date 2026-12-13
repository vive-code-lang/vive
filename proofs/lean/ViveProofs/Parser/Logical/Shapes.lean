-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.AngleSyntax
import ViveProofs.Parser.ValueShapes

/-! The logical-value and logical-bound productions use the same
    prefix syntax. Only operators above the comparison levels occur
    in an unparenthesized bound. Generic arguments come immediately
    before the ordinary argument list in a call suffix. -/
namespace ViveProofs.Parser.Logical
open Grammar (Rules Rule)
open Grammar.Rule (literal ref many optional alt)
open Grammar.Angles (Grants Supplies)
open Vive.Surface (Cursor)
local infixr:60 " ⋅ " => Rule.seq

namespace Shapes
abbrev value := ref "logical-value"
abbrev head := ref "frame-primary"
abbrev pref := ref "frame-prefix"
abbrev core := Rule.token "CORE-NAME"
abbrev bytes := Rule.token "BYTE-STRING"
abbrev arg := ref "frame-value-argument"
abbrev args := ref "frame-value-arguments"
abbrev spec := ref "frame-type-arguments"
abbrev bound := ref "logical-bound"
abbrev setItem := ref "logical-set-member"
def binary := alt (ref "infix-op") (literal "{" ⋅ core ⋅ literal "}") ⋅ pref
def numeric := ref "numeric-op" ⋅ pref
def interval := bound ⋅ alt (literal "..") (literal "..=") ⋅ bound
def member := literal "in" ⋅ alt (ref "logical-membership-set") interval
def tail := alt binary member
def expr := pref ⋅ many tail
def high := pref ⋅ many numeric
def call := optional spec ⋅ literal "(" ⋅ optional args ⋅ literal ")"
def field := literal "." ⋅ core
def window := alt (optional value ⋅ literal ".." ⋅ optional value)
  (alt (value ⋅ literal "," ⋅ value) (optional value ⋅ literal "..=" ⋅ value))
def position := optional (literal "@") ⋅ value
def selection := alt (ref "frame-window") (ref "frame-index")
def index := literal "[" ⋅ selection ⋅ literal "]"
def suffix := alt call (alt field (alt index (literal "?")))
def pre := many (ref "prefix-op") ⋅ head ⋅ many suffix
def choose := literal "if" ⋅ value ⋅ literal "then" ⋅ value ⋅ literal "else" ⋅ value
def zero := literal ".." ⋅ literal "0"
def contextual := literal "." ⋅ literal "(" ⋅ optional args ⋅ literal ")"
def element := value ⋅ optional (literal ",")
def bracket := literal "[" ⋅ many element ⋅ literal "]"
def group := literal "(" ⋅ ref "logical-values" ⋅ literal ")"
def magnitude := alt (Rule.token "INT") (Rule.token "FLOAT")
def signedLiteral := optional (literal "-") ⋅ magnitude
def labeled := optional (ref "place-path" ⋅ literal ":") ⋅ value
def placePath := core ⋅ many field
def remaining := literal ".." ⋅ optional (alt (ref "field-literal") (ref "place-path"))
def nextArg := literal "," ⋅ arg
def arguments := arg ⋅ many nextArg
def nextItem := literal "," ⋅ setItem
def list := setItem ⋅ many nextItem
def set := literal "[" ⋅ optional list ⋅ literal "]"
end Shapes

open Shapes in
def shapes : Rules := ValueShapes.operators ++ [
  ("prefix-op",literal "!"), ("prefix-op",literal "-"), ("prefix-op",literal "~"), ("prefix-op",literal "await"),
  ("atom",Rule.token "INT"), ("atom",Rule.token "FLOAT"), ("atom",literal "true"), ("atom",literal "false"),
  ("prefix-op",literal "move"), ("prefix-op",literal "edit"), ("prefix-op",literal "&"),
  ("logical-value",expr), ("logical-bound",high), ("frame-prefix",pre), ("frame-window",window), ("frame-index",position),
  ("frame-primary",ref "atom"),
  ("frame-primary",core), ("frame-primary",bytes), ("frame-primary",choose), ("frame-primary",group), ("frame-primary",zero),
  ("frame-primary",contextual), ("frame-primary",bracket),
  ("logical-values",value), ("code-number",Rule.token "INT"), ("logical-set-member",ref "code-number"),
  ("logical-set-member",literal "-" ⋅ Rule.token "INT"),
  ("logical-set-member",Rule.token "IDENT"), ("logical-membership-set",bytes), ("logical-membership-set",set),
  ("field-literal",signedLiteral), ("field-literal",literal "true"), ("field-literal",literal "false"),
  ("place-path",placePath), ("argument-range",remaining), ("frame-value-argument",ref "argument-range"),
  ("frame-value-argument",labeled), ("frame-value-arguments",arguments)]

namespace Shapes
theorem common (forms : Supplies g shapes) : Supplies g ValueShapes.operators :=
  ⟨fun n r h => forms.source n r (by simp [shapes,h]),fun n r h => forms.marked n r (by simp [shapes,h])⟩

theorem infix_op (forms : Supplies g shapes) (h : 0 < priority word) : Grants g "infix-op" (literal word) :=
  ⟨ValueShapes.infix_grant (common forms).source h,ValueShapes.infix_grant (common forms).marked h⟩

theorem numeric_op (forms : Supplies g shapes) (h : 5 ≤ priority word) : Grants g "numeric-op" (literal word) := by
  have op : 0 < priority word := by omega
  have granted : Grants g (ValueShapes.operatorKind (priority word)) (literal word) :=
    ⟨ValueShapes.operator_grant (common forms).source op,ValueShapes.operator_grant (common forms).marked op⟩
  simpa [ValueShapes.operatorKind,h] using granted

/-- A sequence that can be placed in front of a continuation. -/
def Series (g : Rules) (r : Rule) (s t : Cursor) :=
  ∀ u, AngleSyntax g (many r) t u → AngleSyntax g (many r) s u

theorem Series.empty : Series g r s s := fun _ rest => rest
theorem Series.single (h : AngleSyntax g r s t) : Series g r s t := fun _ rest => h.more rest
theorem Series.append (left : Series g r s t) (right : Series g r t u) : Series g r s u :=
  fun _ rest => left _ (right _ rest)
theorem Series.finish (h : Series g r s t) : AngleSyntax g (many r) s t := h _ .none

def Prefix (g : Rules) (s t : Cursor) := ∃ u v, AngleSyntax g (many (ref "prefix-op")) s u ∧
  AngleSyntax g head u v ∧ Series g suffix v t

theorem Prefix.start (h : AngleSyntax g head s t) : Prefix g s t := ⟨_,_,.none,h,Series.empty⟩

theorem Prefix.atom (forms : Supplies g shapes) (h : AngleSyntax g (ref "atom") s t) : Prefix g s t :=
  start (h.grant (forms.get _ _ (by simp [shapes])))

theorem Prefix.unary (op : AngleSyntax g (ref "prefix-op") s u) (h : Prefix g u t) : Prefix g s t := by
  obtain ⟨p,q,ops,base,tail⟩ := h
  exact ⟨p,q,op.more ops,base,tail⟩

theorem Prefix.append (h : Prefix g s t) (ops : Series g suffix t u) : Prefix g s u := by
  obtain ⟨p,q,ops_,base,tail⟩ := h
  exact ⟨p,q,ops_,base,tail.append ops⟩

theorem Prefix.syntax (h : Prefix g s t) (forms : Supplies g shapes) : AngleSyntax g pref s t := by
  obtain ⟨u,v,ops,base,tail⟩ := h
  exact (ops.seq (base.seq tail.finish)).grant (forms.get _ pre (by simp [shapes]))

structure Rest (g : Rules) (m : Nat) (s t : Cursor) : Prop where
  full : Series g tail s t
  number : 5 ≤ m → Series g numeric s t
  end_ : 12 ≤ m → s = t

theorem Rest.empty : Rest g m s s := ⟨Series.empty,fun _ => Series.empty,fun _ => rfl⟩

theorem Rest.lower (rest : Rest g m s t) (h : n ≤ m) : Rest g n s t :=
  ⟨rest.full,fun a => rest.number (Nat.le_trans a h),fun a => rest.end_ (Nat.le_trans a h)⟩

theorem Rest.append (left : Rest g m s t) (right : Rest g m t u) : Rest g m s u :=
  ⟨left.full.append right.full,fun a => (left.number a).append (right.number a),
    fun a => (left.end_ a).trans (right.end_ a)⟩

def Chain (g : Rules) (m : Nat) (s t : Cursor) := ∃ u, Prefix g s u ∧ Rest g m u t

theorem Chain.single (h : Prefix g s t) : Chain g m s t := ⟨_,h,.empty⟩

theorem Chain.syntax (h : Chain g m s t) (forms : Supplies g shapes) : AngleSyntax g value s t := by
  obtain ⟨u,head,tail⟩ := h
  exact ((head.syntax forms).seq tail.full.finish).grant (forms.get _ expr (by simp [shapes]))

theorem Chain.bound (h : Chain g 5 s t) (forms : Supplies g shapes) : AngleSyntax g Shapes.bound s t := by
  obtain ⟨u,head,tail⟩ := h
  exact ((head.syntax forms).seq (tail.number (by decide)).finish).grant (forms.get _ high (by simp [shapes]))

theorem Chain.only (h : Chain g 12 s t) : Prefix g s t := by
  obtain ⟨u,head,tail⟩ := h
  simpa [tail.end_ (by decide)] using head

theorem Rest.low (h : AngleSyntax g tail s t) (order : m < 5) : Rest g m s t :=
  ⟨Series.single h,fun high => by omega,fun high => by omega⟩

theorem Rest.operator (h : Chain g (power+1) (advance s) t) (forms : Supplies g shapes)
    (op : priority (token s).text = power) (enabled : 0 < m) (rank : m ≤ power) : Rest g m s t := by
  obtain ⟨u,base,tail⟩ := h
  have first : Rest g m s u := by
    have head := base.syntax forms
    have plain : AngleSyntax g (ref "infix-op") s (advance s) :=
      (AngleSyntax.literal rfl).grant (infix_op forms (by omega))
    refine ⟨Series.single (plain.left.seq head).left,?_,?_⟩
    · intro bound
      have num : AngleSyntax g (ref "numeric-op") s (advance s) :=
        (AngleSyntax.literal rfl).grant (numeric_op forms (by omega))
      exact Series.single (num.seq head)
    · have safe : ∀ p ∈ precedences, p.2 < 12 := by decide +kernel
      have small : priority (token s).text < 12 := safe _ (priority_mem (by omega))
      omega
  exact first.append (tail.lower (by omega))

end Shapes
end ViveProofs.Parser.Logical
