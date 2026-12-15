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

/-- A handler records both generic arguments and the cut written before its continuation. -/
def Installed (resolve : Resolve) (d : Proc) (ln : Line) (target : String) (args : List String) (out : Proc) :=
  ∃ cut tys, Vive.Std.Primitives.grantCut? d.imports ((ln.content.before args).filter (Vive.Source.hasMarker · '@')) = .ok cut ∧
    Typed resolve d.params target tys ∧ out = {d with body := d.body.push {ln with resolvedCall := some tys,grantCut := cut}}

theorem storage_iff (handler : op ∈ ["edit.call","split.call","ranges.call","window.call"])
    (words : (ln : Line).words = op :: target :: args) :
    appendInstruction resolve d ln = .ok out ↔ Installed resolve d ln target args out := by
  have append : appendInstruction resolve d ln = (do
      let cut ← Vive.Std.Primitives.grantCut? d.imports ((ln.content.before args).filter (Vive.Source.hasMarker · '@'))
      let row ← resolveCall resolve d.params {ln with grantCut := cut} target
      return {d with body := d.body.push row}) := by
    unfold appendInstruction
    rw [words]
    simp at handler
    rcases handler with rfl | rfl | rfl | rfl <;> rfl
  rw [append]
  constructor
  · intro h
    obtain ⟨cut,grants,h⟩ := bind_ok h
    obtain ⟨_,read,h⟩ := bind_ok h
    obtain ⟨tys,known,rfl⟩ := resolve_iff.mp read
    cases h
    exact ⟨cut,tys,grants,known,rfl⟩
  · rintro ⟨cut,tys,grants,h,rfl⟩
    have chosen := (resolve_iff (ln:={ln with grantCut := cut})).mpr ⟨tys,h,rfl⟩
    simp [grants,chosen,bind,Except.bind,pure,Except.pure]

theorem append_iff (words : (ln : Line).words = (r : Request).words) :
    appendInstruction resolve d ln = .ok out ↔ Installed resolve d ln r.target (r.parent :: r.access.bounds ++ r.rest) out :=
  storage_iff (op := r.access.op) (by cases r.access <;> simp [Access.op]) words

end Children

end ViveProofs.CoreSyntax.Ebnf.StorageCall
