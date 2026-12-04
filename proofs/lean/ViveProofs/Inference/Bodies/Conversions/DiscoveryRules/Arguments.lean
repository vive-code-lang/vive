-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Dispatch
import ViveProofs.Inference.Bodies.Conversions.Rules
import ViveProofs.Inference.Bodies.Declarations.Arguments

/-! Erasing the two traces gives the positional
    product of the ground argument types. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

def Accepted (dest : Targets) (p : String) (w : World) (e : Expr) (t : Ty) := ∃ hs ds, Value dest p w e t hs ds

theorem arguments (args : List Expr) (ts : List Ty) :
    (∃ hs ds, Arguments dest p w args ts hs ds) ↔ args.length = ts.length ∧ Discovery.Each (Accepted dest p w) args ts := by
  induction args generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [Conversions.nil,Discovery.Each]
    | cons _ _ => exact iff_of_false (fun ⟨_,_,h⟩ => by cases h) (by simp)
  | cons x xs ih =>
    cases ts with
    | nil => exact iff_of_false (fun ⟨_,_,h⟩ => by cases h) (by simp)
    | cons t ts =>
      have push : Discovery.Each (Accepted dest p w) (x::xs) (t::ts) ↔ Accepted dest p w x t ∧ Discovery.Each (Accepted dest p w) xs ts :=
        by simp [Discovery.Each]
      rw [push]
      simp only [List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨_,_,h⟩
        obtain ⟨_,_,_,_,head,tail,_⟩ := Conversions.cons.mp h
        have total := (ih ts).mp ⟨_,_,tail⟩
        exact ⟨total.1,⟨_,_,head⟩,total.2⟩
      · rintro ⟨length,⟨_,_,value⟩,rest⟩
        obtain ⟨_,_,tail⟩ := (ih ts).mpr ⟨length,rest⟩
        exact ⟨_,_,.cons value tail⟩


def contract_ (plan : Heads) (w : World) (n : Token) (ts : List Ty) (out : Ty) :=
  (plan.target n = none ∧ w.procedures n.text = some ⟨ts,out⟩) ∨
  (plan.target n = some out ∧ ∃ x, ts = [x])

def Resolves (plan : Heads) (heads_ : Discovery.Contracts) (w : World) :=
  ∀ n, plan.allowed n → ∀ ts r, heads_ n ts r ↔ contract_ plan w n ts r

theorem called {plan : Heads} :
    Accepted plan.target p w (.call fn args) ty ↔
    ∃ ts, contract_ plan w fn ts ty ∧ (∃ hs ds, Arguments plan.target p w args.toList ts hs ds) := by
  constructor
  · rintro ⟨_,_,v⟩
    cases v with
    | call h sel vals => exact ⟨_,.inl ⟨h,sel⟩,_,_,vals⟩
    | convert h val => exact ⟨_,.inr ⟨h,_,rfl⟩,_,_,.cons val .nil⟩
  · rintro ⟨ts,head,_,_,values⟩
    rcases head with ⟨none_,selected⟩|⟨hit,x,rfl⟩
    · exact ⟨_,_,.call none_ selected values⟩
    obtain ⟨a,rfl⟩ := singleton (args := args) (by simpa using values.length)
    obtain ⟨_,_,_,_,src,_⟩ := Conversions.cons.mp values
    exact ⟨_,_,.convert hit src⟩

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
