-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Arrays.Views
import Vive.Core.Check.Resolve
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! Indexed access uses the object shape of the view element.
    A write requires a mutable view and a matching item slot. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveOrdinaryOp)
open SystemOp (typed_iff word_iff)
open Header (bind_iff)

private theorem viewing (ty : Ty) : ty.isTypedView ↔ ∃ w t, ty = Ty.view w t := by cases ty <;> simp [Ty.isTypedView]

theorem length_iff : resolveOrdinaryOp p s ["view.len",a,b] = .ok op ↔ Length s a b op := by
  constructor
  · intro h
    obtain ⟨j,source,more⟩ := bind_iff.mp h
    change (do
      unless (s.slot j).ty.isTypedView do throw "expected a typed view"
      return (Op.len (← s.typed a .word) j)) = .ok op at more
    simp only [pure_bind,refused_bind,require,viewing] at more
    obtain ⟨⟨w,t,ty⟩,more⟩ := more
    obtain ⟨i,dst,eq⟩ := bind_iff.mp more
    exact ⟨i,j,_,_,⟨source,ty⟩,typed_iff.mp dst,Except.ok.inj eq⟩
  · rintro ⟨i,j,w,t,⟨src,ty⟩,dst,rfl⟩
    refine bind_iff.mpr ⟨j,src,?_⟩
    simp [ty,typed_iff.mpr dst,bind,Except.bind,pure,Except.pure]

theorem read_iff : resolveOrdinaryOp p s ["view.read",a,b,n] = .ok op ↔ Read p.records s a b n op := by
  constructor
  · intro h
    obtain ⟨j,parent,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    rename_i w t ty
    obtain ⟨i,out,more⟩ := bind_iff.mp more
    obtain ⟨x,index,more⟩ := bind_iff.mp more
    obtain ⟨obj,decl,eq⟩ := bind_iff.mp more
    exact ⟨i,j,w,t,x,obj,⟨parent,ty⟩,typed_iff.mp out,word_iff.mp index,ObjectShape.ofType_describes decl,
      Except.ok.inj eq⟩
  · rintro ⟨i,j,w,t,x,obj,⟨parent,ty⟩,out,index,decl,rfl⟩
    refine bind_iff.mpr ⟨j,parent,?_⟩
    rw [ty]
    exact bind_iff.mpr ⟨i,typed_iff.mpr out,bind_iff.mpr ⟨x,word_iff.mpr index,
      bind_iff.mpr ⟨obj,Reference.ObjectCodec.generated decl,rfl⟩⟩⟩

theorem write_iff : resolveOrdinaryOp p s ["view.write",a,n,b] = .ok op ↔ Write p.records s a n b op := by
  constructor
  · intro h
    obtain ⟨i,dst,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    rename_i t ty
    obtain ⟨x,index,more⟩ := bind_iff.mp more
    obtain ⟨j,value,more⟩ := bind_iff.mp more
    obtain ⟨obj,decl,eq⟩ := bind_iff.mp more
    exact ⟨i,j,t,x,obj,⟨dst,ty⟩,typed_iff.mp value,word_iff.mp index,ObjectShape.ofType_describes decl,
      Except.ok.inj eq⟩
  · rintro ⟨i,j,t,x,obj,⟨dst,ty⟩,value,index,decl,rfl⟩
    refine bind_iff.mpr ⟨i,dst,?_⟩
    rw [ty]
    exact bind_iff.mpr ⟨x,word_iff.mpr index,bind_iff.mpr ⟨j,typed_iff.mpr value,
      bind_iff.mpr ⟨obj,Reference.ObjectCodec.generated decl,rfl⟩⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Arrays
