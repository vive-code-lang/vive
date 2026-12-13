-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Place

/-! The loans target a selected field, the contents of a
    cell, or a complete named place. Their result slot is
    local or carries a declared origin. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (resolveReferenceOp)
open Header (bind_iff)

theorem borrow_iff : resolveReferenceOp p s ("borrow.place"::dst::src::keys) = .ok op ↔
    Borrow p.records s dst src keys op := by
  constructor
  · intro ok
    obtain ⟨i,name,h⟩ := bind_iff.mp ok
    simp only [show ("borrow.place" == "read.place") = false by decide, beq_self_eq_true,
      Bool.false_eq_true,↓reduceIte,pure_bind] at h
    obtain ⟨⟨path,t⟩,route,more⟩ := bind_iff.mp h
    refine ⟨i,path,t,name,Fields.route_iff.mp route,?_⟩
    split <;> rename_i whole <;> simp only [whole,↓reduceIte] at more
    · obtain ⟨j,place,ok⟩ := bind_iff.mp more
      split at ok
      · rename_i fit
        obtain ⟨k,loan,eq⟩ := bind_iff.mp ok
        obtain ⟨⟨dst,_⟩,local_⟩ := loan_iff.mp loan
        cases Except.ok.inj (place.symm.trans dst)
        exact ⟨j,place,local_,fit,Except.ok.inj eq⟩
      · cases ok
    · obtain ⟨j,loan,eq⟩ := bind_iff.mp more
      exact ⟨j,ref_iff.mp loan,Except.ok.inj eq⟩
  · rintro ⟨i,path,t,name,route,result⟩
    refine bind_iff.mpr ⟨i,name,?_⟩
    split at result <;> rename_i whole
    · obtain ⟨j,place,local_,fit,rfl⟩ := result
      have loan := loan_iff.mpr (show Loan s dst (s.slot j).ty j from ⟨⟨place,rfl⟩,local_⟩)
      simp [Fields.route_iff.mpr route,whole,show s.index dst = .ok j from place,fit,loan,bind,Except.bind,pure,Except.pure]
    · obtain ⟨j,loan,rfl⟩ := result
      simp [Fields.route_iff.mpr route,whole,ref_iff.mpr loan,bind,Except.bind,pure,Except.pure]

theorem field_iff : resolveReferenceOp p s ["ref.field",dst,src,key] = .ok op ↔
    Field p.records s dst src key op := by
  constructor
  · intro ok
    obtain ⟨i,name,more⟩ := bind_iff.mp ok
    obtain ⟨base,ty,more⟩ := bind_iff.mp more
    obtain ⟨⟨n,t⟩,member,more⟩ := bind_iff.mp more
    obtain ⟨j,dst,eq⟩ := bind_iff.mp more
    exact ⟨i,base,n,t,⟨name,referent_iff.mp ty⟩,Fields.member_iff.mp member,j,ref_iff.mp dst,Except.ok.inj eq⟩
  · rintro ⟨i,base,n,t,⟨name,ty⟩,member,j,dst,rfl⟩
    exact bind_iff.mpr ⟨i,name,bind_iff.mpr ⟨base,referent_iff.mpr ty,bind_iff.mpr ⟨(n,t),
      Fields.member_iff.mpr member,bind_iff.mpr ⟨j,ref_iff.mpr dst,rfl⟩⟩⟩⟩

theorem cell_iff (s : Check.OperandScope) (index : Arg) :
    (do
      let i ← s.index src
      let .cell t := (s.slot i).ty.referent | throw "cell.borrow requires an initialized cell"
      return Op.borrowCell (← s.ref dst t) i index) = .ok op ↔ Cell s dst src index op := by
  constructor
  · intro ok
    obtain ⟨i,name,more⟩ := bind_iff.mp ok
    split at more <;> try contradiction
    rename_i ty parent
    obtain ⟨j,loan,eq⟩ := bind_iff.mp more
    exact ⟨i,ty,name,parent,j,ref_iff.mp loan,Except.ok.inj eq⟩
  · rintro ⟨i,ty,name,parent,j,loan,rfl⟩
    refine bind_iff.mpr ⟨i,name,?_⟩
    rw [parent]; exact bind_iff.mpr ⟨j,ref_iff.mpr loan,rfl⟩

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
