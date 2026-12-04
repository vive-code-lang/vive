-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.World
import ViveProofs.Inference.Predicates.Rules

/-! An expression and its ordered arguments use lexical names and a
    shared ground procedure table. Equalities are implicit in the
    judgment; operand restrictions retain their originating sites. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

inductive Term (allowed : Token → Prop) : Expr → Prop
  | literal : Term allowed (.literal site n)
  | boolean : Term allowed (.boolean site value)
  | name : Term allowed (.name name)
  | unary (operator : op.text = "!" ∨ op.text = "-") (inner : Term allowed a) : Term allowed (.unary op a)
  | binary (operator : NumericOperator op.text) (left : Term allowed a) (right : Term allowed b) :
      Term allowed (.binary op a b)
  | predicate (operator : Predicates.Operator op.text) (left : Term allowed a) (right : Term allowed b) :
      Term allowed (.binary op a b)
  | call (ordinary : allowed fn) (inputs : ∀ a ∈ args, Term allowed a) : Term allowed (.call fn args)

mutual
  inductive Typed (path : String) (w : World) : Expr → Ty → List Demand → Prop
    | literal : Typed path w (.literal s n) ty []
    | boolean : Typed path w (.boolean s b) boolTy []
    | local (read : w.locals n.text = some ty) : Typed path w (.name n) ty []
    | unary (eligible : op.text = "!" ∨ op.text = "-") (arg : Typed path w a t xs)
        (rule : unaryRule op a path t u ys) : Typed path w (.unary op a) u (xs ++ ys)
    | binary (eligible : NumericOperator op.text) (left : Typed path w a x xs) (right : Typed path w b y ys)
        (rule : binaryRule op path (x,y) t zs) : Typed path w (.binary op a b) t (xs ++ ys ++ zs)
    | predicate (eligible : Predicates.Operator op.text) (left : Typed path w a x xs) (right : Typed path w b y ys)
        (rule : Predicates.rule op path (x,y) t zs) : Typed path w (.binary op a b) t (xs ++ ys ++ zs)
    | procedure (find : w.procedures fn.text = some ⟨types,ret⟩) (actuals : Args path w args.toList types ds) :
        Typed path w (.call fn args) ret ds

  inductive Args (path : String) (w : World) : List Expr → List Ty → List Demand → Prop
    | nil : Args path w [] [] []
    | cons (arg : Typed path w a ty xs) (rest : Args path w args types ys) :
        Args path w (a :: args) (ty :: types) (xs ++ ys)
end

theorem Args.length (h : Args p w args types ds) : args.length = types.length :=
  match h with
  | .nil => rfl
  | .cons _ more => congrArg Nat.succ more.length

def typing (e : Expr) : Ground World := fun p w => Typed p w e

theorem literal : Typed p w (.literal site n) t ds ↔ ds = [] := by
  constructor <;> intro h <;> cases h <;> constructor

theorem boolean : Typed p w (.boolean site value) t ds ↔ t = boolTy ∧ ds = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .boolean

theorem name_iff : Typed p w (.name token) t ds ↔ Rule.local token.text w.locals t ds := by
  constructor
  · intro h; cases h; exact ⟨by assumption,rfl⟩
  · rintro ⟨read,rfl⟩; exact .local read

theorem unary_iff (op : t.text = "!" ∨ t.text = "-") :
    typing (.unary t a) = (typing a).unary (unaryRule t a) := by
  funext path w u ds
  apply propext
  constructor
  · intro h; cases h
    exact ⟨_,_,_,by assumption,by assumption,rfl⟩
  · rintro ⟨_,_,_,arg,rule,rfl⟩
    exact .unary op arg rule

theorem binary_iff (op : NumericOperator t.text) :
    typing (.binary t a b) = (typing a).binary (typing b) (binaryRule t) := by
  funext path w u ds
  apply propext
  constructor
  · intro h
    cases h with
    | binary _ left right rule => exact ⟨_,_,_,_,_,left,right,rule,rfl⟩
    | predicate bad _ _ _ => exact (Predicates.only bad op).elim
  · rintro ⟨_,_,_,_,_,left,right,rule,rfl⟩
    exact .binary op left right rule

theorem predicate_iff (op : Predicates.Operator t.text) :
    typing (.binary t a b) = (typing a).binary (typing b) (Predicates.rule t) := by
  funext path w u ds
  apply propext
  constructor
  · intro h
    cases h with
    | predicate _ left right rule => exact ⟨_,_,_,_,_,left,right,rule,rfl⟩
    | binary bad _ _ _ => exact (Predicates.only op bad).elim
  · rintro ⟨_,_,_,_,_,left,right,rule,rfl⟩
    exact .predicate op left right rule

theorem procedure_iff (target : w.procedures fn.text = some f) :
    Typed path w (.call fn args) t ds ↔ t = f.result ∧ Args path w args.toList f.inputs ds := by
  constructor
  · intro h; cases h with
    | procedure seen args =>
      cases Option.some.inj (target.symm.trans seen)
      exact ⟨rfl,args⟩
  · rintro ⟨rfl,args⟩; exact .procedure target args

theorem nil : Args p w [] [] ds ↔ ds = [] := by
  constructor <;> intro h <;> cases h <;> constructor

theorem cons : Args p w (x::xs) (t::ts) ds ↔
    ∃ a b, Typed p w x t a ∧ Args p w xs ts b ∧ ds = a ++ b := by
  constructor
  · intro h; cases h; exact ⟨_,_,by assumption,by assumption,rfl⟩
  · rintro ⟨_,_,first,rest,rfl⟩; exact .cons first rest

end ViveProofs.Inference.Bodies
