-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Arrays

/-! A lexical rewrite may replace a call head or a local type
    annotation. Binding names, operators, selectors, match patterns
    and control flow are copied verbatim. Related arrays have equal
    length and related syntax in every position. -/

namespace ViveProofs.Surface.Rewrite

open Vive.Surface

structure Policy where
  call : Token → Token → Prop
  annotation : Token → Token → Prop
  selector : Expr → Token → TokenRole := fun _ t => t.role

def Optional (rel : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some x, some y => rel x y
  | _, _ => False

abbrev ValueRow := Token × Array Token × Token × Expr
abbrev CaseRow := Token × Array Token × Array Stmt

mutual
  inductive Expression (p : Policy) : Expr → Expr → Prop where
    | literal : Expression p (.literal s n) (.literal s n)
    | boolean : Expression p (.boolean s b) (.boolean s b)
    | name : Expression p (.name n) (.name n)
    | unary (arg : Expression p x y) : Expression p (.unary t x) (.unary t y)
    | binary (lhs : Expression p a x) (rhs : Expression p b y) :
        Expression p (.binary t a b) (.binary t x y)
    | call (head : p.call t u) (size : xs.size = ys.size) (args : Each (Expression p) xs ys) :
        Expression p (.call t xs) (.call u ys)
    | field (root : Expression p x y) :
        Expression p (.field x t) (.field y {t with role := p.selector x t})
    | index (root : Expression p x y) (index : Expression p i j) :
        Expression p (.index x t i) (.index y t j)
    | window (root : Expression p x y) (lo : Expression p a c) (hi : Expression p b d) :
        Expression p (.window x s a b) (.window y s c d)
    | propagate (arg : Expression p x y) : Expression p (.propagate t x) (.propagate t y)
    | matchValue (arg : Expression p x y) (size : xs.size = ys.size) (arms : Each (ValueArm p) xs ys) :
        Expression p (.matchValue t x xs) (.matchValue t y ys)
    | spawn (size : xs.size = ys.size) (body : Each (Statement p) xs ys) :
        Expression p (.spawn t xs) (.spawn t ys)
    | awaitTask (arg : Expression p x y) : Expression p (.awaitTask t x) (.awaitTask t y)

  inductive Statement (p : Policy) : Stmt → Stmt → Prop where
    | bind (ann : Optional p.annotation a b) (val : Expression p x y) :
        Statement p (.bind n a x) (.bind n b y)
    | assign (val : Expression p x y) : Statement p (.assign n x) (.assign n y)
    | store (index : Expression p i j) (val : Expression p x y) :
        Statement p (.store n i x) (.store n j y)
    | ret (val : Expression p x y) : Statement p (.ret s (some x)) (.ret s (some y))
    | bare : Statement p (.ret s none) (.ret s none)
    | branch (cond : Expression p x y) (left : ls.size = ls'.size) (pos : Each (Statement p) ls ls')
        (right : rs.size = rs'.size) (neg : Each (Statement p) rs rs') :
        Statement p (.branch x ls rs) (.branch y ls' rs')
    | loop (cond : Expression p x y) (size : xs.size = ys.size) (body : Each (Statement p) xs ys) :
        Statement p (.loop x xs) (.loop y ys)
    | count (bound : Expression p x y) (size : xs.size = ys.size) (body : Each (Statement p) xs ys) :
        Statement p (.count n x xs) (.count n y ys)
    | transfer : Statement p (.transfer n) (.transfer n)
    | matchValue (input : Expression p x y) (size : xs.size = ys.size) (arms : Each (CaseArm p) xs ys) :
        Statement p (.matchValue t x xs) (.matchValue t y ys)
    | patternBind (val : Expression p x y) (size : xs.size = ys.size) (fail : Each (Statement p) xs ys) :
        Statement p (.patternBind t ns x xs) (.patternBind t ns y ys)
    | unpack (val : Expression p x y) : Statement p (.unpack n ns x) (.unpack n ns y)
    | assignField (val : Expression p x y) : Statement p (.assignField n f x) (.assignField n f y)
    | capture (val : Expression p x y) : Statement p (.capture n x) (.capture n y)
    | taskScope (size : xs.size = ys.size) (body : Each (Statement p) xs ys) :
        Statement p (.taskScope n xs) (.taskScope n ys)
    | usingOwner (val : Expression p x y) : Statement p (.usingOwner t n x) (.usingOwner t n y)

  inductive CaseArm (p : Policy) : CaseRow → CaseRow → Prop where
    | mk (size : xs.size = ys.size) (body : Each (Statement p) xs ys) :
        CaseArm p (t, ns, xs) (t, ns, ys)

  inductive ValueArm (p : Policy) : ValueRow → ValueRow → Prop where
    | mk (val : Expression p x y) : ValueArm p (t, ns, arrow, x) (t, ns, arrow, y)
end

def Block (p : Policy) := Paired (Statement p)

def Sites (p : Policy) := ∀ t u, p.call t u → t.toSite = u.toSite

theorem Expression.site (h : Expression p x y) (sites : Sites p) : x.site = y.site := by
  cases h <;> first | rfl | exact sites _ _ (by assumption)

theorem Statement.site (h : Statement p x y) (sites : Sites p) : x.site = y.site := by
  cases h <;> first | rfl | exact Expression.site (by assumption) sites

end ViveProofs.Surface.Rewrite
