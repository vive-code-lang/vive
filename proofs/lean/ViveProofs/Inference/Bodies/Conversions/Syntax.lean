-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Language

/-! The ground lexical typing records a conversion's
    operand and target in left-to-right source order.
    A conversion asks for a numeric operand and
    produces the declared target type. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def numericUse (path : String) (e : Expr) (t : Ty) : Demand := ⟨path,e.site,.numeric,t⟩

mutual
  inductive Value (target : Targets) (path : String) (w : World) : Expr → Ty → Hints → List Demand → Prop
    | literal : Value target path w (.literal s n) t [] []
    | boolean : Value target path w (.boolean s b) boolTy [] []
    | local (hit : w.locals n.text = some t) : Value target path w (.name n) t [] []
    | unary (eligible : op.text = "!" ∨ op.text = "-") (inner : Value target path w a x h ds)
        (use : unaryRule op a path x t req) : Value target path w (.unary op a) t h (ds ++ req)
    | binary (eligible : NumericOperator op.text) (a_ : Value target path w a x h ds) (b_ : Value target path w b y k xs)
        (use : binaryRule op path (x,y) t req) : Value target path w (.binary op a b) t (h ++ k) (ds ++ xs ++ req)
    | predicate (eligible : Predicates.Operator op.text) (a_ : Value target path w a x h ds) (b_ : Value target path w b y k xs)
        (use : Predicates.rule op path (x,y) t req) : Value target path w (.binary op a b) t (h ++ k) (ds ++ xs ++ req)
    | call (ordinary : target n = none) (proc : w.procedures n.text = some ⟨args,t⟩) (uses : Arguments target path w xs.toList args hs ds) :
      Value target path w (.call n xs) t hs ds
    | convert (dest : target n = some ty) (read : Value target path w a t hs ds) :
      Value target path w (.call n #[a]) ty (hs ++ [(t,ty)]) (ds ++ [numericUse path a t])

  inductive Arguments (target : Targets) (path : String) (w : World) : List Expr → List Ty → Hints → List Demand → Prop
    | nil : Arguments target path w [] [] [] []
    | cons (arg : Value target path w x t hs ds) (more : Arguments target path w args ts ks us) :
      Arguments target path w (x::args) (t::ts) (hs ++ ks) (ds ++ us)
end

def spec (target : Targets) (e : Expr) : Spec := fun path w out => Value target path w e out.1 out.2

def number (e : Expr) (t : Ty) (path : String) : Policy Ty Ty :=
  fun src out uses => out = (t,[(src,t)]) ∧ uses = [numericUse path e src]

def conversion (inner : Spec) (e : Expr) (ty : Ty) : Spec :=
  fun path w out ds => ∃ x hs xs, inner path w (x,hs) xs ∧ out = (ty,hs ++ [(x,ty)]) ∧ ds = xs ++ [numericUse path e x]

theorem convert_eq (h : target n = some t) : spec target (.call n #[e]) = conversion (spec target e) e t := by
  funext path w ⟨v,hs⟩ ds
  apply propext
  constructor
  · intro read
    change Value target path w (.call n #[e]) v hs ds at read
    cases read with
    | call bad _ _ => cases h.symm.trans bad
    | convert d sub => cases Option.some.inj (h.symm.trans d); exact ⟨_,_,_,sub,rfl,rfl⟩
  · rintro ⟨_,_,_,read,eq,rfl⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact .convert h read

theorem sole {target : Targets} (c : target n = some t) (h : Value target p w (.call n args) u hs ds) : args.size = 1 := by
  cases h with
  | call bad _ _ => cases c.symm.trans bad
  | convert => rfl

end ViveProofs.Inference.Bodies.Conversions
