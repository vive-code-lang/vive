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

def Callback (scope : TypeScope) (p : Proc) (spec : String × List String) (out : String × List Ty) :=
  spec.2 = (p.args.take spec.2.length).map (·.name) ∧
  ∃ args, NameArgs spec.1 out.1 args ∧ Each (Denotes scope p.params) args out.2

theorem callback_iff (scope : TypeScope) : callback scope.resolve p spec = .ok out ↔ Callback scope p spec out := by
  rcases out with ⟨n,ts⟩
  simp only [callback,Callback,bind_iff,Prod.exists,Types.nameArgs_iff,beq_iff_eq]
  by_cases ok : spec.2 = (p.args.take spec.2.length).map (·.name)
  · simp only [if_pos ok,pure_bind]
    simp only [bind_iff,Types.resolves_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,xs,name,_,args,rfl,rfl⟩; exact ⟨ok,xs,name,args⟩
    · rintro ⟨_,xs,name,args⟩; exact ⟨n,xs,name,ts,args,rfl,rfl⟩
  · simp [ok,-List.map_take,bind,Except.bind]

def Annotation (p : Proc) (pair : Bool × String) := Contract p pair.1 pair.2

theorem callback_option (scope : TypeScope) (cb : Option (String × List String)) :
    (cb.mapM fun spec => problemAt loc (callback scope.resolve p spec)) = .ok out ↔ Option.Rel (Callback scope p) cb out :=
  Types.option_iff _ _ (fun _ _ => Linked.problem_iff.trans (callback_iff scope))

theorem effect_option (eff : Option (Bool × String)) :
    (eff.mapM fun (wait,spec) => problemAt loc (Vive.Frontend.Provider.read p wait spec)) = .ok out ↔
      Option.Rel (Annotation p) eff out := by
  apply Types.option_iff
  rintro ⟨wait,spec⟩ result
  exact Linked.problem_iff.trans effect_iff

end ViveProofs.CoreSyntax.Physical.Provider
