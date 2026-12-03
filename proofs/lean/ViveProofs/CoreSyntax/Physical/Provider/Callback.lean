-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Effect
import ViveProofs.CoreSyntax.Types.Optional
import ViveProofs.CoreSyntax.Types.NameArgs
import ViveProofs.CoreSyntax.Types.Resolve
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! An optional callback applies a method name to types resolved
    under the enclosing declaration's type parameters. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (TypeScope Proc Ty problemAt)
open Vive.Frontend.Provider (callback)
open Types (NameArgs Denotes Each)
open Header (bind_iff)

def Callback (scope : TypeScope) (ps : List String) (text : String) (out : String × List Ty) :=
  ∃ args, NameArgs text out.1 args ∧ Each (Denotes scope ps) args out.2

theorem callback_iff (scope : TypeScope) : callback scope.resolve ps spec = .ok out ↔ Callback scope ps spec out := by
  rcases out with ⟨n,ts⟩
  simp only [callback,Callback,bind_iff,Prod.exists,Types.nameArgs_iff,Types.resolves_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,xs,name,_,args,rfl,rfl⟩; exact ⟨xs,name,args⟩
  · rintro ⟨xs,name,args⟩; exact ⟨n,xs,name,ts,args,rfl,rfl⟩

def Annotation (p : Proc) (pair : Bool × String) := Contract p pair.1 pair.2

theorem callback_option (scope : TypeScope) (cb : Option String) :
    (cb.mapM fun spec => problemAt loc (callback scope.resolve ps spec)) = .ok out ↔ Option.Rel (Callback scope ps) cb out :=
  Types.option_iff _ _ (fun _ _ => Linked.problem_iff.trans (callback_iff scope))

theorem effect_option (eff : Option (Bool × String)) :
    (eff.mapM fun (wait,spec) => problemAt loc (Vive.Frontend.Provider.read p wait spec)) = .ok out ↔
      Option.Rel (Annotation p) eff out := by
  apply Types.option_iff
  rintro ⟨wait,spec⟩ result
  exact Linked.problem_iff.trans effect_iff

end ViveProofs.CoreSyntax.Physical.Provider
