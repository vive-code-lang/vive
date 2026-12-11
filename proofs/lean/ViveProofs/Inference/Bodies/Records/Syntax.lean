-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Syntax

/-! A record constructor checks its arguments in
    field declaration order. A projection takes the
    member of its receiver's nominal type. Other calls
    use the types in the incoming procedure table. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

def fieldType (env : TypeEnv) (ty : Ty) (name : String) :=
  ((env.fields ty).find? (·.1 == name)).map Prod.snd

def fields (env : TypeEnv) (ty : Ty) := (env.fields ty).toList.map Prod.snd

def constructor? (env : TypeEnv) (n : String) :=
  let ty := env.asType n
  if env.isRecord ty then some ty else none

def resolve (env : TypeEnv) (w : World) (n : String) : Option Bodies.Contract :=
  match constructor? env n with
  | some ty => some ⟨fields env ty,ty⟩
  | none => w.procedures n

/-- An expression that determines its type from the input
    and the declaration tables. -/
inductive Grounded : Expr → Prop
  | boolean : Grounded (.boolean s b)
  | name : Grounded (.name n)
  | call : Grounded (.call n args)
  | field (inner : Grounded e) : Grounded (.field e n)

inductive Term (allowed : Token → Prop) : Expr → Prop
  | literal : Term allowed (.literal site n)
  | boolean : Term allowed (.boolean site value)
  | name : Term allowed (.name name)
  | unary (operator : UnaryOperator op) (inner : Term allowed a) : Term allowed (.unary op a)
  | binary (operator : NumericOperator op.text) (left : Term allowed a) (right : Term allowed b) :
      Term allowed (.binary op a b)
  | predicate (operator : Predicates.Operator op.text) (left : Term allowed a) (right : Term allowed b) :
      Term allowed (.binary op a b)
  | field {root : Expr} (stable : Grounded root) (input : Term allowed root)
      (ordinary : endpointHead? root member = none) : Term allowed (.field root member)
  | call (ordinary : allowed fn) (inputs : ∀ a ∈ args, Term allowed a) : Term allowed (.call fn args)

mutual
  inductive Typed (env : TypeEnv) (path : String) (w : World) : Expr → Ty → List Demand → Prop
    | literal : Typed env path w (.literal s n) ty []
    | boolean : Typed env path w (.boolean s b) boolTy []
    | local (read : w.locals n.text = some ty) : Typed env path w (.name n) ty []
    | unary (eligible : UnaryOperator op) (arg : Typed env path w a t xs)
        (rule : unaryRule op a path t u ys) : Typed env path w (.unary op a) u (xs ++ ys)
    | binary (eligible : NumericOperator op.text) (left : Typed env path w a x xs) (right : Typed env path w b y ys)
        (rule : binaryRule op path (x,y) t zs) : Typed env path w (.binary op a b) t (xs ++ ys ++ zs)
    | predicate (eligible : Predicates.Operator op.text) (left : Typed env path w a x xs) (right : Typed env path w b y ys)
        (rule : Predicates.rule op path (x,y) t zs) : Typed env path w (.binary op a b) t (xs ++ ys ++ zs)
    | field (receiver : Typed env path w x t ds) (lookup : fieldType env t n.text = some u) : Typed env path w (.field x n) u ds
    | procedure (find : resolve env w fn.text = some ⟨types,ret⟩) (actuals : Args env path w args.toList types ds) :
        Typed env path w (.call fn args) ret ds

  inductive Args (env : TypeEnv) (path : String) (w : World) : List Expr → List Ty → List Demand → Prop
    | nil : Args env path w [] [] []
    | cons (arg : Typed env path w a ty xs) (rest : Args env path w args types ys) :
        Args env path w (a :: args) (ty :: types) (xs ++ ys)
end

theorem Args.length (h : Args env p w args types ds) : args.length = types.length :=
  match h with
  | .nil => rfl
  | .cons _ more => congrArg Nat.succ more.length

def typing (env : TypeEnv) (e : Expr) : Ground World := fun p w => Typed env p w e

theorem literal : Typed env p w (.literal site n) t ds ↔ ds = [] := by
  constructor <;> intro h <;> cases h <;> constructor

theorem boolean : Typed env p w (.boolean site value) t ds ↔ t = boolTy ∧ ds = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .boolean

theorem name_iff : Typed env p w (.name token) t ds ↔ Rule.local token.text w.locals t ds := by
  constructor
  · intro h; cases h; exact ⟨by assumption,rfl⟩
  · rintro ⟨read,rfl⟩; exact .local read

theorem unary_iff (op : UnaryOperator t) :
    typing env (.unary t a) = (typing env a).unary (unaryRule t a) := by
  funext path w u ds
  apply propext
  constructor
  · intro h; cases h
    exact ⟨_,_,_,by assumption,by assumption,rfl⟩
  · rintro ⟨_,_,_,arg,rule,rfl⟩
    exact .unary op arg rule

theorem binary_iff (op : NumericOperator t.text) :
    typing env (.binary t a b) = (typing env a).binary (typing env b) (binaryRule t) := by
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
    typing env (.binary t a b) = (typing env a).binary (typing env b) (Predicates.rule t) := by
  funext path w u ds
  apply propext
  constructor
  · intro h
    cases h with
    | predicate _ left right rule => exact ⟨_,_,_,_,_,left,right,rule,rfl⟩
    | binary bad _ _ _ => exact (Predicates.only op bad).elim
  · rintro ⟨_,_,_,_,_,left,right,rule,rfl⟩
    exact .predicate op left right rule

theorem procedure_iff (target : resolve env w fn.text = some f) :
    Typed env path w (.call fn args) t ds ↔ t = f.result ∧ Args env path w args.toList f.inputs ds := by
  constructor
  · intro h; cases h with
    | procedure seen args =>
      cases Option.some.inj (target.symm.trans seen)
      exact ⟨rfl,args⟩
  · rintro ⟨rfl,args⟩; exact .procedure target args

theorem nil : Args env p w [] [] ds ↔ ds = [] := by
  constructor <;> intro h <;> cases h <;> constructor

theorem cons : Args env p w (x::xs) (t::ts) ds ↔
    ∃ a b, Typed env p w x t a ∧ Args env p w xs ts b ∧ ds = a ++ b := by
  constructor
  · intro h; cases h; exact ⟨_,_,by assumption,by assumption,rfl⟩
  · rintro ⟨_,_,first,rest,rfl⟩; exact .cons first rest

theorem Grounded.unique (h : Grounded e) (p : Typed env path w e ty ds) (q : Typed env path w e u us) : ty = u := by
  induction h generalizing ty u ds us with
  | boolean => cases p; cases q; rfl
  | name => cases p; cases q; simp_all
  | call => cases p; cases q; simp_all
  | field _ ih =>
    cases p with
    | field a found =>
      cases q with
      | field b choice =>
        rw [ih a b] at found
        exact Option.some.inj (found.symm.trans choice)

end ViveProofs.Inference.Bodies.Records
