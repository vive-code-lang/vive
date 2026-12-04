-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Context

/-! The lexical judgment decomposes by the operator or the
    named procedure. Its two lists retain source order. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem literal : Value target p w (.literal site n) t hs ds ↔ ds = [] ∧ hs = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .literal

theorem boolean : Value target p w (.boolean site value) t hs ds ↔ t = boolTy ∧ ds = [] ∧ hs = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact .boolean

theorem name : Value target p w (.name token) t hs ds ↔ Rule.local token.text w.locals t ds ∧ hs = [] := by
  constructor
  · intro h; cases h; exact ⟨⟨by assumption,rfl⟩,rfl⟩
  · rintro ⟨⟨hit,rfl⟩,rfl⟩; exact .local hit

def single (a : Spec) (f : One) : Spec := fun path => follow (a path) (fun g => f path g.2)

def pair (a b : Spec) (f : Two) : Spec :=
  fun p w out ds => ∃ x y hs ks ps qs rs, a p w (x,hs) ps ∧ b p w (y,ks) qs ∧
    f p (x,y) out.1 rs ∧ out.2 = hs ++ ks ∧ ds = ps ++ qs ++ rs

theorem unary_eq (op : t.text = "!" ∨ t.text = "-") :
    spec target (.unary t a) = single (spec target a) (unaryRule t a) := by
  funext path w ⟨u,hs⟩ ds
  apply propext
  change Value target path w (.unary t a) u hs ds ↔ _
  constructor
  · intro h; cases h with
    | unary _ arg rule => exact ⟨_,_,_,arg,rule,rfl⟩
  · rintro ⟨_,_,_,arg,rule,rfl⟩
    exact .unary op arg rule

theorem binary_eq (op : NumericOperator t.text) :
    spec target (.binary t a b) = pair (spec target a) (spec target b) (binaryRule t) := by
  funext path w ⟨u,hs⟩ ds
  apply propext
  change Value target path w (.binary t a b) u hs ds ↔ _
  constructor
  · intro h
    cases h with
    | binary _ left right rule => exact ⟨_,_,_,_,_,_,_,left,right,rule,rfl,rfl⟩
    | predicate bad _ _ _ => exact (Predicates.only bad op).elim
  · rintro ⟨_,_,_,_,_,_,_,left,right,rule,rfl,rfl⟩
    exact .binary op left right rule

theorem predicate_eq (op : Predicates.Operator t.text) :
    spec target (.binary t a b) = pair (spec target a) (spec target b) (Predicates.rule t) := by
  funext path w ⟨u,hs⟩ ds
  apply propext
  change Value target path w (.binary t a b) u hs ds ↔ _
  constructor
  · intro h
    cases h with
    | predicate _ left right rule => exact ⟨_,_,_,_,_,_,_,left,right,rule,rfl,rfl⟩
    | binary bad _ _ _ => exact (Predicates.only op bad).elim
  · rintro ⟨_,_,_,_,_,_,_,left,right,rule,rfl,rfl⟩
    exact .predicate op left right rule

theorem procedure (ordinary : target fn = none) (hit : w.procedures fn.text = some f) :
    Value target path w (.call fn args) t hs ds ↔ t = f.result ∧ Arguments target path w args.toList f.inputs hs ds := by
  constructor
  · intro h; cases h with
    | call _ seen args =>
      cases Option.some.inj (hit.symm.trans seen)
      exact ⟨rfl,args⟩
    | convert bad _ => cases ordinary.symm.trans bad
  · rintro ⟨rfl,args⟩; exact .call ordinary hit args

theorem Arguments.length (h : Arguments t p w args types hs ds) : args.length = types.length :=
  match h with
  | .nil => rfl
  | .cons _ more => congrArg Nat.succ more.length

theorem nil : Arguments t p w [] [] hs ds ↔ ds = [] ∧ hs = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .nil

theorem cons : Arguments dest p w (x::xs) (t::ts) hs ds ↔
    ∃ h k a b, Value dest p w x t h a ∧ Arguments dest p w xs ts k b ∧ hs = h ++ k ∧ ds = a ++ b := by
  constructor
  · intro m; cases m; exact ⟨_,_,_,_,by assumption,by assumption,rfl,rfl⟩
  · rintro ⟨_,_,_,_,first,rest,rfl,rfl⟩; exact .cons first rest

theorem Value.admits (h : Value dest path w e t hs ds) (req : Option Ty) : admits e req w.locals := by
  cases req <;> cases h <;> simp [Bodies.admits, *]

end ViveProofs.Inference.Bodies.Conversions
