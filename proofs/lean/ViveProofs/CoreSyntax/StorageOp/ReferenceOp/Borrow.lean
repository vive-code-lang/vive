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
  refine bind_iff.trans ?_
  simp only [show ("borrow.place" == "read.place") = false by decide,
    beq_self_eq_true,Bool.false_eq_true,↓reduceIte,pure_bind,Borrow,SystemOp.Place,
    bind_iff,Prod.exists,Fields.route_iff,exists_and_left]
  refine exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun path => exists_congr fun ty => and_congr_right fun _ =>
      exists_congr fun j => and_congr_right fun place => ?_
  split
  · simp [bind_iff,loan_iff,Loan,SystemOp.Typed,SystemOp.Place,place,pure,Except.pure,and_assoc,exists_eq_left']
  · let full := (s.projection src keys).2.isEmpty &&
      ((s.slot i).ty.isView || (s.slot i).ty.isLoanDescriptor || ((s.slot j).ty matches .slice _))
    change (if full then _ else _) = Except.ok op ↔ Local s j ∧ (if full then _ else _)
    split
    · split <;> rename_i fit
      · simp [fit,bind_iff,loan_iff,Loan,SystemOp.Typed,SystemOp.Place,place,pure,Except.pure,and_assoc,exists_eq_left']
      · simp [fit,throw,bind,Except.bind]
    · simp [bind_iff,ref_iff,Ref,Loan,SystemOp.Typed,SystemOp.Place,place,pure,Except.pure,and_assoc,exists_eq_left']
      exact and_left_comm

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
