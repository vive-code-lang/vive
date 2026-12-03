-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bindings.Arguments
import ViveProofs.CoreSyntax.Types.NameArgs
import ViveProofs.CoreSyntax.Types.Resolve
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! A method binding resolves its concrete arguments under the
    type parameters declared by the target implementation. -/
namespace ViveProofs.CoreSyntax.Physical.Bindings
open Vive.Core (MethodBinding TypeScope Line)
open Vive.Frontend (readBinding)
open Types (NameArgs Each Denotes)
open Header (bind_iff)

def Binding (scope : TypeScope) (path : String) (line : Line) (out : MethodBinding) :=
  ∃ source impl args concrete, line.words = ["bind",source,impl] ∧ NameArgs source out.method args ∧
    Arguments args concrete out.openArity ∧ Types.Declaration impl ⟨out.target,out.params,[],[],false⟩ ∧
    Each (Denotes scope out.params) concrete out.types ∧ out.origin = path ∧ out.location = line.location

private theorem resolve (scope : TypeScope) (params concrete : List String) :
    concrete.mapM (scope.resolve params) = .ok types ↔ Each (Denotes scope params) concrete types := by
  rw [Types.each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => (Types.resolve_iff scope).mp e,
    fun h => h.imp fun _ _ _ e => (Types.resolve_iff scope).mpr e⟩

theorem binding (scope : TypeScope) (h : readBinding scope.resolve path line = .ok out) : Binding scope path line out := by
  unfold readBinding at h
  rw [Linked.problem_iff] at h
  split at h
  · rename_i spec impl tag
    simp only [bind_iff,Prod.exists,Types.nameArgs_iff,arguments_iff,Types.declaredName_iff,resolve,pure,Except.pure,
      Except.ok.injEq] at h
    obtain ⟨n,args,start,concrete,arity,holes,target,params,decl,types,denotes,rfl⟩ := h
    exact ⟨spec,impl,args,concrete,tag,start,holes,decl,denotes,rfl,rfl⟩
  · cases h

theorem Binding.read (h : Binding scope path line out) : readBinding scope.resolve path line = .ok out := by
  obtain ⟨source,target,args,concrete,words,name,holes,impl,kinds,origin,loc⟩ := h
  simp [readBinding,Linked.problem_iff,words,Types.nameArgs_iff.mpr name,arguments_iff.mpr holes,
    Types.declaredName_iff.mpr impl,(resolve ..).mpr kinds,←origin,←loc,bind,Except.bind,pure,Except.pure]

theorem binding_iff (scope : TypeScope) : readBinding scope.resolve path line = .ok out ↔ Binding scope path line out :=
  ⟨binding scope,Binding.read⟩

theorem Binding.receiver (h : Binding scope path line out) (open_ : 0 < out.openArity) :
    ∃ source impl first ty, line.words = ["bind",source,impl] ∧ first ≠ "_" ∧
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
