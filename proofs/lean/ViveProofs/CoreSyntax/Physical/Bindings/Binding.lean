-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bindings.Arguments
import ViveProofs.CoreSyntax.Types.NameArgs
import ViveProofs.CoreSyntax.Types.Resolve
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! A method binding resolves its concrete arguments under the
    type parameters declared by the target implementation. -/
namespace ViveProofs.CoreSyntax.Physical.Bindings
open Vive.Core (MethodBinding TypeScope)
open Vive.Frontend (BindingHeader readBinding)
open Types (NameArgs Each Denotes)
open Header (bind_iff)

def Binding (scope : TypeScope) (path : String) (line : BindingHeader) (out : MethodBinding) :=
  ∃ source impl args concrete, line.toLine.words = ["bind",source,impl] ∧ NameArgs source out.method args ∧
    Arguments args concrete out.openArity ∧ Types.Declaration impl ⟨out.target,out.params,[],false⟩ ∧
    Each (Denotes scope out.params) concrete out.types ∧ out.origin = path ∧ out.location = line.location ∧
    out.methodIssuer? = line.methodIssuer? ∧ out.targetIssuer? = line.targetIssuer?

theorem binding (scope : TypeScope) (h : readBinding scope.resolve path line = .ok out) : Binding scope path line out := by
  unfold readBinding at h
  rw [Linked.problem_iff] at h
  split at h
  · rename_i spec impl tag
    simp only [bind_iff,Prod.exists,Types.nameArgs_iff,arguments_iff,Types.declaredName_iff,Types.resolves_iff,pure,Except.pure,
      Except.ok.injEq] at h
    obtain ⟨n,args,start,concrete,arity,holes,target,params,decl,types,denotes,rfl⟩ := h
    exact ⟨spec,impl,args,concrete,tag,start,holes,decl,denotes,rfl,rfl,rfl,rfl⟩
  · cases h

theorem Binding.read (h : Binding scope path line out) : readBinding scope.resolve path line = .ok out := by
  obtain ⟨source,target,args,concrete,words,name,holes,impl,kinds,origin,loc,method,worker⟩ := h
  simp [readBinding,Linked.problem_iff,words,Types.nameArgs_iff.mpr name,arguments_iff.mpr holes,
    Types.declaredName_iff.mpr impl,(Types.resolves_iff _).mpr kinds,←origin,←loc,←method,←worker,bind,Except.bind,pure,Except.pure]

theorem binding_iff (scope : TypeScope) : readBinding scope.resolve path line = .ok out ↔ Binding scope path line out :=
  ⟨binding scope,Binding.read⟩

theorem Binding.receiver (h : Binding scope path line out) (open_ : 0 < out.openArity) :
    ∃ source impl first ty, line.toLine.words = ["bind",source,impl] ∧ first ≠ "_" ∧
      NameArgs source out.method (first :: List.replicate out.openArity "_") ∧
      Denotes scope out.params first ty ∧ out.types = [ty] := by
  obtain ⟨spec,impl,args,concrete,tag,name,sel,_,kinds,_⟩ := h
  obtain ⟨first,key,rfl,rfl⟩ := sel.opened open_
  generalize eq : out.types = ts at kinds
  cases kinds with
  | cons val tail =>
    cases tail
    exact ⟨spec,impl,first,_,tag,key,name,val,rfl⟩

end ViveProofs.CoreSyntax.Physical.Bindings
