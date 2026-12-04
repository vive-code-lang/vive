-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Rules
import ViveProofs.Inference.Bodies.Declarations.Operators

/-! The unselected lexical rules impose precisely the
    unary and binary equations of private discovery. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

theorem typed_unary {op : Token} (ok : op.text = "!" ∨ op.text = "-") :
    (∃ ks ds, Value dest p w (.unary op a) t ks ds) ↔ (∃ ks ds, Value dest p w a t ks ds) ∧ (op.text = "!" → t = boolTy) := by
  constructor
  · rintro ⟨_,_,term⟩
    cases term with
    | unary _ arg rule =>
      obtain ⟨rfl,b⟩ := (Declarations.unary op a).mp ⟨_,rule⟩
      exact ⟨⟨_,_,arg⟩,b⟩
  · rintro ⟨⟨_,_,arg⟩,b⟩
    obtain ⟨_,rule⟩ := (Declarations.unary op a (path := p)).mpr ⟨rfl,b⟩
    exact ⟨_,_,.unary ok arg rule⟩

theorem typed_binary {op : Token} (ok : NumericOperator op.text) :
    (∃ ks ds, Value dest p w (.binary op a b) t ks ds) ↔ ∃ x y,
      (∃ ks ds, Value dest p w a x ks ds) ∧ (∃ ks ds, Value dest p w b y ks ds) ∧ (Discovery.kind op.text).agrees x y t := by
  constructor
  · rintro ⟨_,_,term⟩
    cases term with
    | predicate bad _ _ _ => exact (Predicates.only bad ok).elim
    | binary _ a b rule => exact ⟨_,_,⟨_,_,a⟩,⟨_,_,b⟩,(Declarations.binary ok).mp ⟨_,rule⟩⟩
  · rintro ⟨_,_,⟨_,_,x⟩,⟨_,_,y⟩,h⟩
    obtain ⟨_,rule⟩ := (Declarations.binary (path := p) ok).mpr h
    exact ⟨_,_,.binary ok x y rule⟩

theorem typed_predicate {op : Token} (ok : Predicates.Operator op.text) :
    (∃ ks ds, Value dest p w (.binary op a b) t ks ds) ↔ ∃ x y,
      (∃ ks ds, Value dest p w a x ks ds) ∧ (∃ ks ds, Value dest p w b y ks ds) ∧ (Discovery.kind op.text).agrees x y t := by
  constructor
  · rintro ⟨_,_,term⟩
    cases term with
    | binary bad _ _ _ => exact (Predicates.only ok bad).elim
    | predicate _ a b rule => exact ⟨_,_,⟨_,_,a⟩,⟨_,_,b⟩,(Declarations.predicate ok).mp ⟨_,rule⟩⟩
  · rintro ⟨_,_,⟨_,_,x⟩,⟨_,_,y⟩,h⟩
    obtain ⟨_,rule⟩ := (Declarations.predicate (path := p) ok).mpr h
    exact ⟨_,_,.predicate ok x y rule⟩

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
