-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! A replacement checks the existing destination contract
    and the type of the incoming value. In the ordinary
    profile with no records these two reads retain the
    solver models and permit a scalar destination. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Assign

def commit (n : Token) (e : Expr) (i : Var) : Solve Bool := do
  stored e
  require (.assignable n.toSite i)
  return false

def resolved (n : Token) (e : Expr) (dst : Local) (open_ : Bool) (rhs : Var) : Solve Bool := do
  if open_ then
    if let some ty ← typeOf rhs then
      if (←get).env.isOutcome ty then atSite n.toSite "S_TYPE" "cannot assign a Result to a scalar binding"
      if dst.parameter && (←get).env.isRecord ty then
        atSite n.toSite "S_INFERENCE" "replacement cannot establish the entry contract of a private record parameter"
  commit n e dst.var

def value (n : Token) (e : Expr) (l : Local) (open_ : Bool) :=
  expression e (some l.var) >>= fun v => resolved n e l open_ v

def source (n : Token) (e : Expr) (l : Local) : Solve Bool := do
  let prior ← typeOf l.var
  if prior.any (· matches .view _ | .host _ | .hostSlice _) then
    atSite n.toSite "S_VIEW" "incoming and captured views cannot be reassigned"
  value n e l prior.isNone

def replace (n : Token) (e : Expr) (l : Local) : Solve Bool := do
  if l.countIndex then atSite n.toSite "S_CONTROL" "count iteration indices cannot be assigned"
  source n e l

theorem assign_eq (n : Token) (e : Expr) (lead : Bool) :
    action (.assign n e) lead = (lookup n >>= fun l => replace n e l) := by
  simp only [action,Elaboration.statement,replace,source,value,resolved,commit]
  rfl

theorem start (r : Ready q) (n : Token) (e : Expr) (l : Local) :
    ∃ z b, source n e l q = value n e l b z ∧ z = {q with store := z.store} ∧ Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) := by
  obtain ⟨ty,z,read,delta,keep,allowed⟩ := typeOf_stable r l.var
  refine ⟨z,ty.isNone,?_,by cases read; rfl,delta,keep⟩
  unfold source
  simp only [Bind.bind,EStateM.bind,read]
  cases ty with
  | none => rfl
  | some ty => obtain ⟨n,rfl⟩ := (allowed ty rfl).1; rfl

theorem finish (r : Ready q) (no : NoRecords q.env) (n : Token) (e : Expr) (l : Local) (open_ : Bool) (rhs : Var) :
    ∃ z, resolved n e l open_ rhs q = commit n e l.var z ∧ z = {q with store := z.store} ∧ Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) := by
  cases open_ with
  | false => exact ⟨q,rfl,rfl,Change.quiet r rfl rfl rfl,fun _ m => m⟩
  | true =>
    obtain ⟨ty,z,read,delta,keep,allowed⟩ := typeOf_stable r rhs
    refine ⟨z,?_,by cases read; rfl,delta,keep⟩
    unfold resolved
    simp only [Bind.bind,EStateM.bind,read,↓reduceIte]
    cases ty with
    | none => rfl
    | some ty =>
      have valid := (allowed ty rfl).2
      have rec_ := no ty
      simp [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,pure,EStateM.pure,delta.same.env,valid,rec_]

theorem destination (ctx : Ready q) (ok : lookup n q = .ok l z) : q.locals[n.text]? = some l := by
  obtain ⟨_,t,change,_⟩ := track_stable ctx n.toSite
  simp only [lookup,Bind.bind,EStateM.bind,t,get,getThe,MonadStateOf.get,EStateM.get,change.same.locals] at ok
  cases hit : q.locals[n.text]? <;> rw [hit] at ok
  · cases ok
  rename_i loc
  cases obs : loc.observation <;> simp only [obs,Bool.false_eq_true,↓reduceIte] at ok <;> cases ok
  rfl

end Assign

end ViveProofs.Inference.Bodies.Blocks
