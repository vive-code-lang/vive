-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Ambient.Index
import ViveProofs.Parser.Ambient.Symbols

/-! Formula elaboration maps a Surface expression to exactly one IEEE expression.
    Each primitive has a fixed arity. Its numeric operands recurse through
    Formula and its input operands name positions in the calling convention. -/
namespace ViveProofs.Parser.Ambient
open Vive.Surface (Expr Token Site)
open Vive.IEEE (Precision Expression ofDecimal)
open Vive.Source.Ambient (ambientExpr builtin choose binary?)

inductive Formula (p : Precision) : Expr → Expression → Prop
  | decimal (lit : t.isDecimal = true) :
      Formula p (.name t) (.bits (ofDecimal p t.text).toNat.toUInt64)
  | whole (lit : t.isBase10 = true) :
      Formula p (.literal t n) (.bits (ofDecimal p t.text).toNat.toUInt64)
  | input (lit : t.isDecimal = false) (pos : t.text = "x" ++ toString k) :
      Formula p (.name t) (.input k)
  | convert (head : spelling (.convert kind) = some t.text) (pos : n.text = "x" ++ toString k) :
      Formula p (.call t ⟨[.name n]⟩) (.convertInput kind k)
  | exponent (head : spelling (.exponent fn) = some t.text) (val : Formula p s x) (pos : n.text = "x" ++ toString k) :
      Formula p (.call t ⟨[s,.name n]⟩) (.mathExponent fn x k)
  | integer (head : spelling (.integer fn) = some t.text) (val : Formula p s x) :
      Formula p (.call t ⟨[s]⟩) (.mathInteger fn x)
  | math1 (head : spelling (.unary fn) = some t.text) (val : Formula p s x) :
      Formula p (.call t ⟨[s]⟩) (.math1 fn x)
  | math2 (head : spelling (.binary fn) = some t.text) (left : Formula p a x) (right : Formula p b y) :
      Formula p (.call t ⟨[a,b]⟩) (.math2 fn x y)
  | select (head : spelling .select = some t.text)
      (test : Formula p c pred) (yes : Formula p a x) (no : Formula p b y) :
      Formula p (.call t ⟨[c,a,b]⟩) (choose pred x y)
  | bits (head : spelling .bits = some t.text) (fits : n < 2 ^ width p) :
      Formula p (.call t ⟨[.literal loc n]⟩) (.bits n.toUInt64)
  | not (head : t.text = "!") (val : Formula p s x) : Formula p (.unary t s) (.logicalNot x)
  | neg (head : t.text = "-") (val : Formula p s x) : Formula p (.unary t s) (.neg x)
  | binary (head : Operator t.text op) (left : Formula p a x) (right : Formula p b y) :
      Formula p (.binary t a b) (op x y)

attribute [local simp] CoreSyntax.Header.bind_iff result_map result_pure result_throw

theorem Formula.read (h : Formula p s x) : ambientExpr p s = .ok x := by
  induction h <;> (try simp only [spelling_iff,reduceCtorEq,not_false_eq_true,true_and,←operator_iff] at *) <;>
    unfold ambientExpr <;> simp [*]

theorem formula (h : ambientExpr p s = .ok x) : Formula p s x := by
  fun_induction Vive.Source.Ambient.ambientExpr p s generalizing x <;> unfold ambientExpr at h <;> simp [*] at h
  case case1 named => subst x; exact .decimal named
  case case2 named =>
    obtain ⟨_,pos,rfl⟩ := h
    exact .input (Bool.eq_false_iff.mpr named) pos
  case case3 hd =>
    obtain ⟨_,pos,rfl⟩ := h
    exact .convert (recognized hd (by simp)) pos
  case case4 hd ih =>
    obtain ⟨_,v,_,pos,rfl⟩ := h
    exact .exponent (recognized hd (by simp)) (ih v) pos
  case case5 hd ih =>
    obtain ⟨_,v,rfl⟩ := h
    exact .integer (recognized hd (by simp)) (ih v)
  case case6 hd ih =>
    obtain ⟨_,v,rfl⟩ := h
    exact .math1 (recognized hd (by simp)) (ih v)
  case case7 hd ih1 ih2 =>
    obtain ⟨_,a,_,b,rfl⟩ := h
    exact .math2 (recognized hd (by simp)) (ih1 a) (ih2 b)
  case case8 hd i j k =>
    obtain ⟨_,c,_,a,_,b,rfl⟩ := h
    exact .select (recognized hd (by simp)) (i c) (j a) (k b)
  case case9 hd =>
    obtain ⟨fits,rfl⟩ := h
    exact .bits (recognized hd (by simp)) fits
  case case11 hd ih =>
    obtain ⟨_,v,rfl⟩ := h
    exact .not (eq_of_beq hd) (ih v)
  case case12 t arg hit ih =>
    by_cases hd : t.text = "-" <;> simp [hd] at h
    obtain ⟨_,v,rfl⟩ := h
    exact .neg hd (ih v)
  case case13 hd ih1 ih2 =>
    obtain ⟨_,a,_,b,rfl⟩ := h
    exact .binary (operator_iff.mp hd) (ih1 a) (ih2 b)
  case case15 lit => subst x; exact .whole lit

theorem formula_iff : ambientExpr p s = .ok x ↔ Formula p s x := ⟨formula, Formula.read⟩

theorem Formula.unique (h : Formula p s x) (other : Formula p s y) : x = y :=
  Except.ok.inj (h.read.symm.trans other.read)

end ViveProofs.Parser.Ambient
