-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Operand

/-! Selection consults the contextual hint at a call site.
    The numeric-domain case has exactly one argument. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def convertUsing (n : Token) (args : Array Expr) (dest : Ty)
    (value place : (a : Expr) → a ∈ args → Solve Var) : Solve Var := do
  if h : args.size = 1 then
    let a := args[0]
    have _mem : a ∈ args := Array.getElem_mem ..
    let v ← if a matches .field .. | .index .. then place a _mem else value a _mem
    converted n a dest v
  else atSite n.toSite "S_ARITY" "domain conversion expects one argument"

def convertAt (n : Token) (args : Array Expr) (dest : Ty) :=
  convertUsing n args dest (fun a _ => expression a none) (fun a _ => place a)

theorem selection (start : Ready q) (head : Calls.Named (scope q) t (.conversion dest)) (hint : Option Var) :
    ∃ z, Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ z = {q with store := z.store} ∧
      expressionCore (.call t args) hint q = convertAt t args dest z := by
  rw [expressionCore]
  unfold Calls.generate
  have choose (ty?) (ok : ∀ u, ty? = some u → Ordinary q.env u) :
      (Calls.Scope.select ⟨q.env,q.binder?,q.templates,q.signatures⟩ ty? t).val = .conversion dest := selected head ok
  cases hint with
  | none =>
    refine ⟨q,Change.quiet start rfl rfl rfl,fun _ h => h,rfl,?_⟩
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,pure,EStateM.pure]
    rw [choose none (by simp)]
    rfl
  | some i =>
    obtain ⟨ty,z,eq,step,model,ordinary⟩ := typeOf_stable start i
    refine ⟨z,step,model,by cases eq; rfl,?_⟩
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
    simp only [eq,choose ty ordinary]
    rfl

theorem singleton (h : args.size = 1) : ∃ x : Expr, args = #[x] := by
  refine ⟨args[0],?_⟩
  apply Array.ext h
  intro i hi _
  have : i = 0 := by omega
  cases this
  rfl

theorem applied (ok : ValueOnly a) : convertAt n #[a] dest = (expression a none >>= converted n a dest) := by
  cases a <;> first | contradiction | rfl

theorem applied_correct (inner : Free heads (expression a none) spec_)
    (ctx : Input heads q) (dest : Ordinary q.env ty) :
    Describes variableRead q (world q) (conversion spec_ a ty q.path) ((expression a none >>= converted n a ty) q) := by
  let after : Policy (World × Ty) Ty := fun g => number a ty q.path g.2
  have h := (inner q ctx).bind (next := converted n a ty) (after := after) (right := variableRead)
    ctx.captures (fun x z _ _ read => by
      have k := convert_operand (op := n) (a := a) (v := x) read.move.ready read.bound (read.move.env.symm ▸ dest)
      rw [read.move.path] at k
      exact k.congr fun _ _ _ => Iff.rfl)
  apply h.congr
  intro σ ⟨v,hs⟩ ds
  constructor
  · rintro ⟨x,items,k,ps,qs,sub,⟨eq,rfl⟩,hh,hd⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨x,items,ps,sub,Prod.ext rfl hh,hd⟩
  · rintro ⟨x,items,ps,sub,eq,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨x,items,_,ps,_,sub,⟨rfl,rfl⟩,rfl,rfl⟩

theorem converts (ctx : Input heads q) (available : heads.allowed n) (hit : heads.target n = some ty)
    (values : ∀ a ∈ args, ValueOnly a ∧ Free heads (expression a none) (spec heads.target a)) :
    Describes variableRead q (world q) (spec heads.target (.call n args) q.path)
      (expressionCore (.call n args) expected q) := by
  obtain ⟨use,ok⟩ := ctx.convert _ _ available hit
  obtain ⟨z,step,preserve,_,run⟩ := selection (args := args) ctx.ready use expected
  rw [run]
  by_cases eq : args.size = 1
  · obtain ⟨a,rfl⟩ := singleton eq
    obtain ⟨direct,inner⟩ := values a (by simp)
    rw [applied direct,convert_eq hit]
    have done := applied_correct (n := n) inner (ctx.after (erased step)) (step.same.env.symm ▸ ok)
    rw [same_world step.same,step.same.path] at done
    exact done.enter step preserve
  rw [convertAt,convertUsing,dif_neg eq]
  exact fun _ _ _ _ r => eq (sole hit r)

end ViveProofs.Inference.Bodies.Conversions
