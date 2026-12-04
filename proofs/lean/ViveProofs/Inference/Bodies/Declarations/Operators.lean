-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Syntax
import ViveProofs.Inference.Discovery.Operators

/-! The equality part of each ordinary operator rule is exactly
    the one used in private signature discovery. The body
    stage additionally records its operand restrictions. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

theorem unary (op : Token) (e : Expr) :
    (∃ ds, unaryRule op e path t r ds) ↔ t = r ∧ (op.text = "!" → r = boolTy) := by
  by_cases h : op.text = "!" <;> simp [unaryRule,h,eq_comm]
  exact ⟨fun ⟨a,b⟩ => ⟨b,b ▸ a⟩,fun ⟨b,a⟩ => ⟨b.symm ▸ a,b⟩⟩

theorem operator (h : NumericOperator op) :
    Discovery.kind op = if orders op then .comparison else .uniform := by
  simp [NumericOperator] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst op <;> rfl

theorem binary {op : Token} (h : NumericOperator op.text) :
    (∃ ds, binaryRule op path (t,u) r ds) ↔ (Discovery.kind op.text).agrees t u r := by
  rw [operator h]
  cases e : orders op.text <;> simp [binaryRule,e,Discovery.BinaryKind.agrees]
  exact ⟨fun ⟨a,b⟩ => ⟨b.symm,a.symm.trans b.symm⟩,fun ⟨a,b⟩ => ⟨a.trans b.symm,a.symm⟩⟩

theorem typed_unary {op : Token} (ok : op.text = "!" ∨ op.text = "-") :
    (∃ ds, Bodies.Typed p w (.unary op a) t ds) ↔ (∃ ds, Bodies.Typed p w a t ds) ∧ (op.text = "!" → t = boolTy) := by
  constructor
  · rintro ⟨_,term⟩
    cases term with
    | unary _ arg rule =>
      obtain ⟨rfl,b⟩ := (unary op a).mp ⟨_,rule⟩
      exact ⟨⟨_,arg⟩,b⟩
  · rintro ⟨⟨_,arg⟩,b⟩
    obtain ⟨_,rule⟩ := (unary op a (path := p)).mpr ⟨rfl,b⟩
    exact ⟨_,.unary ok arg rule⟩

theorem typed_binary {op : Token} (ok : NumericOperator op.text) :
    (∃ ds, Bodies.Typed p w (.binary op a b) t ds) ↔ ∃ x y,
      (∃ ds, Bodies.Typed p w a x ds) ∧ (∃ ds, Bodies.Typed p w b y ds) ∧ (Discovery.kind op.text).agrees x y t := by
  constructor
  · rintro ⟨_,term⟩
    cases term with
    | predicate bad _ _ _ => exact (Predicates.only bad ok).elim
    | binary _ a b rule => exact ⟨_,_,⟨_,a⟩,⟨_,b⟩,(binary ok).mp ⟨_,rule⟩⟩
  · rintro ⟨_,_,⟨_,x⟩,⟨_,y⟩,h⟩
    obtain ⟨_,rule⟩ := (binary (path := p) ok).mpr h
    exact ⟨_,.binary ok x y rule⟩

theorem predicate {op : Token} (ok : Predicates.Operator op.text) :
    (∃ ds, Predicates.rule op path (t,u) r ds) ↔ (Discovery.kind op.text).agrees t u r := by
  simp [Predicates.Operator,Predicates.logical,Predicates.equality] at ok
  rcases ok with (ok|ok)|(ok|ok) <;>
    simp [Predicates.rule,Predicates.logical,Predicates.logicRule,Predicates.equalRule,Discovery.kind,ok,Discovery.BinaryKind.agrees]

theorem typed_predicate {op : Token} (ok : Predicates.Operator op.text) :
    (∃ ds, Bodies.Typed p w (.binary op a b) t ds) ↔ ∃ x y,
      (∃ ds, Bodies.Typed p w a x ds) ∧ (∃ ds, Bodies.Typed p w b y ds) ∧ (Discovery.kind op.text).agrees x y t := by
  constructor
  · rintro ⟨_,term⟩
    cases term with
    | binary bad _ _ _ => exact (Predicates.only ok bad).elim
    | predicate _ a b rule => exact ⟨_,_,⟨_,a⟩,⟨_,b⟩,(predicate ok).mp ⟨_,rule⟩⟩
  · rintro ⟨_,_,⟨_,x⟩,⟨_,y⟩,h⟩
    obtain ⟨_,rule⟩ := (predicate (path := p) ok).mpr h
    exact ⟨_,.predicate ok x y rule⟩

end ViveProofs.Inference.Bodies.Declarations
