-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Parameters

/-! Each layout argument either leaves the choices alone or
    appends one dimension in member order. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (ByteLayout LayoutSet)
open Vive.Core.LayoutFamily (add)
open Header (identifier_iff bind_iff)

theorem step_iff : add sets prev word = .ok next ↔ Step sets prev word next := by
  constructor
  · intro h
    unfold add at h
    split at h
    · rename_i w eq
      exact .inl ⟨((Text.splitOn_one _ ':').mp eq).2,(Except.ok.inj h).symm⟩
    · rename_i param domain eq
      obtain ⟨_,id,more⟩ := bind_iff.mp h
      have name := identifier_iff.mp id
      rw [name.2] at more
      by_cases seen : param ∈ prev.bound
      · simp [seen,bind,Except.bind] at more
      · by_cases fixed : (ByteLayout.parse param).isOk
        · simp [seen,fixed,pure,Except.pure,bind,Except.bind] at more
        · cases found : sets.find? (fun s => s.name == domain) with
          | none => simp [seen,fixed,found,pure,Except.pure,bind,Except.bind] at more
          | some s =>
            simp [seen,fixed,found,pure,Except.pure,bind,Except.bind] at more
            have first := (first_iff sets).mp found
            obtain ⟨written,_,plain⟩ := colon_iff.mp eq
            have e := first.1
            subst domain
            exact .inr ⟨(param,s),⟨written,plain,name.1,seen,variable_iff.mp (Bool.eq_false_iff.mpr fixed),first⟩,more.symm⟩
    · cases h
  · rintro (⟨plain,rfl⟩ | ⟨⟨p,s⟩,arg,rfl⟩)
    · simp [add,plain.spelling,pure,Except.pure]
    · have split_ := arg.parts
      obtain ⟨_,_,n,unused,nonfixed,sel⟩ := arg
      have id := identifier_iff.mpr ⟨n,rfl⟩
      simp [add,split_,id,unused,variable_iff.mpr nonfixed,(first_iff sets).mpr sel,bindParam,
        append,pure,Except.pure,bind,Except.bind]

end ViveProofs.CoreSyntax.Physical.Maps
