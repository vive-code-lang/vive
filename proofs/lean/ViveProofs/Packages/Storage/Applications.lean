-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.EraseDups
import Vive.Compiler.Package.ABI
import Vive.Compiler.ProviderContract
import ViveProofs.Packages.Storage

namespace ViveProofs.Packages.Storage
open Vive.Core Vive.Compiler

private def parameter (t : Ty) := t matches .var _

private theorem subst_fixed (bs : List (String × Ty)) (t : Ty) :
    t.anyTerm parameter = false → t.subst bs = t := by
  induction t using Ty.rec (motive_2 := fun ts => Ty.anyTerms parameter ts = false → ts.map (·.subst bs) = ts)
  all_goals simp_all [Ty.subst, Ty.anyTerm, Ty.anyTerms, parameter, Ty.inner?]

/-- Substitution can change only a type retained in the argument frame or in storageTypes?. -/
private theorem represented (d : Proc) (args : List Ty) (hit : t ∈ d.slots.map (·.ty)) :
    t.subst (d.params.zip args) = t ∨
    ∃ locals, Package.storageTypes? d = some locals ∧
      t.subst (d.params.zip args) ∈ (ProviderContract.applied d args).args.map (·.ty) ++
        locals.map (·.subst (d.params.zip args)) := by
  by_cases empty : d.params = [] ∨ args = []
  · left
    rcases empty with h | h <;> simp [h,Ty.subst_empty]
  obtain ⟨params,arguments⟩ := not_or.mp empty
  by_cases typed : t.anyTerm parameter = true
  · right
    let types := (d.slots.map (·.ty)).filter (Ty.anyTerm parameter)
    let given := d.args.map (·.ty)
    have found : t ∈ types := List.mem_filter.mpr ⟨hit,typed⟩
    have nonempty : types ≠ [] := List.ne_nil_of_mem found
    refine ⟨types.eraseDups.filter (!given.contains ·),?_,?_⟩
    · change (do
        guard !d.params.isEmpty
        guard !types.isEmpty
        return types.eraseDups.filter (!given.contains ·)) = _
      simp [guard,params,nonempty]
    · rw [List.mem_append]
      by_cases known : t ∈ given
      · left
        have used := List.mem_map_of_mem (f := fun t : Ty => t.subst (d.params.zip args)) known
        simpa [ProviderContract.applied,params,arguments,given,List.map_map,Function.comp_def] using used
      · right
        apply List.mem_map.mpr
        exact ⟨t,by simp [known,Vive.mem_eraseDups,found],rfl⟩
  · exact .inl (subst_fixed _ _ (Bool.eq_false_iff.mpr typed))

/-- Every hook an applied frame needs belongs either to the original
    frame or to its applied argument types and the sparse local shapes. -/
theorem applied_provider (d : Proc) (args : List Ty)
    (owned : Owns rs (d.slots.map fun s => s.ty.subst (d.params.zip args)) r a) :
    Owns rs (d.slots.map (·.ty)) r a ∨
      ∃ locals, Package.storageTypes? d = some locals ∧
        Owns rs ((ProviderContract.applied d args).args.map (·.ty) ++
          locals.map (·.subst (d.params.zip args))) r a := by
  obtain ⟨record,provider,t,path,site⟩ := owned
  have covered : Stored rs (d.slots.map (·.ty)) t ∨
      ∃ locals, Package.storageTypes? d = some locals ∧
        Stored rs ((ProviderContract.applied d args).args.map (·.ty) ++
          locals.map (·.subst (d.params.zip args))) t := by
    clear site
    induction path with
    | root member =>
      obtain ⟨s,slot,rfl⟩ := List.mem_map.mp member
      have hit : s.ty ∈ d.slots.map (·.ty) := List.mem_map.mpr ⟨s,slot,rfl⟩
      rcases represented d args hit with fixed | ⟨locals,kept,typed⟩
      · rw [fixed]
        exact .inl (.root hit)
      · exact .inr ⟨locals,kept,.root typed⟩
    | step before edge member ih =>
      rcases ih with old | ⟨locals,kept,new⟩
      · exact .inl (.step old edge member)
      · exact .inr ⟨locals,kept,.step new edge member⟩
  rcases covered with old | ⟨locals,kept,new⟩
  · exact .inl ⟨record,provider,t,old,site⟩
  · exact .inr ⟨locals,kept,record,provider,t,new,site⟩

end ViveProofs.Packages.Storage
