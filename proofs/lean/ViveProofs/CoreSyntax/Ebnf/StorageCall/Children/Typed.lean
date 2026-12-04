-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Request
import Vive.Frontend.Body

/-! The first frontend stage preserves the authored child call.
    It resolves each explicit generic actual in caller order, and
    stores those types on the same line for worker selection. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line ProcedureScope Record nameArg)
open Vive.Core.ExclusiveSlices (Child Names EditTargets children editOwner lowerLine)
namespace Children
open Vive.Frontend.Body (resolveCall appendInstruction)
open Vive.Frontend.Header (Resolve)
open Vive.Core.Result (bind_ok)
open Types (NameArgs Each)

def Typed (resolve : Resolve) (params : List String) (target : String) (tys : List Vive.Core.Ty) :=
  ∃ name args, NameArgs target name args ∧ Each (fun w t => resolve params w = .ok t) args tys

theorem resolve_iff : resolveCall resolve params ln target = .ok out ↔
    ∃ tys, Typed resolve params target tys ∧ out = {ln with resolvedCall := some tys} := by
  unfold resolveCall
  constructor
  · intro h
    obtain ⟨⟨name,args⟩,read,rest⟩ := bind_ok h
    obtain ⟨tys,all,eq⟩ := bind_ok rest
    cases eq
    exact ⟨tys,⟨name,args,Types.nameArgs_iff.mp read,(Types.each_iff _).mp all⟩,rfl⟩
  · rintro ⟨tys,⟨name,args,ok,all⟩,rfl⟩
    simp [Types.nameArgs_iff.mpr ok,(Types.each_iff _).mpr all,bind,Except.bind,pure,Except.pure]

private theorem append (w : (ln : Line).words = (r : Request).words) :
    appendInstruction resolve d ln = (do
      let row ← resolveCall resolve d.params ln r.target
      return {d with body := d.body.push row}) := by
  cases r with | mk target parent access rest =>
    cases access <;> simp [appendInstruction,w,Request.words,Access.op]

theorem append_iff (words : (ln : Line).words = (r : Request).words) :
    appendInstruction resolve d ln = .ok out ↔
    ∃ tys, Typed resolve d.params r.target tys ∧ out = {d with body:=d.body.push {ln with resolvedCall:=some tys}} := by
  rw [append words]
  constructor
  · intro h
    obtain ⟨row,hit,eq⟩ := bind_ok h
    obtain ⟨tys,n,rfl⟩ := resolve_iff.mp hit
    cases eq
    exact ⟨tys,n,rfl⟩
  · rintro ⟨tys,h,rfl⟩
    have chosen := (resolve_iff (ln:=ln)).mpr ⟨tys,h,rfl⟩
    simp [chosen,bind,Except.bind,pure,Except.pure]

end Children

end ViveProofs.CoreSyntax.Ebnf.StorageCall
