-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Ticket

/-! An arena preparation stores its requested size in a word
    operand and requires a destination arena at the selected slot. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core
open Check (resolveSparseOp)
open Header (bind_iff)
open SystemOp (word_iff)

theorem prepare_iff : resolveSparseOp rs s ["slots.prepare",a,n] = .ok op ↔
    Args.two (fun i size => Operation.destination (.prepare i size)) (Owned s Ty.destinations a) (SystemOp.Word s n) op := by
  constructor
  · intro h
    obtain ⟨i,idx,rest⟩ := bind_iff.mp h
    split at rest <;> try contradiction
    rename_i t ty
    simp only [↓reduceIte,pure_bind] at rest
    obtain ⟨size,read,e⟩ := bind_iff.mp rest
    exact ⟨i,size,⟨t,idx,ty⟩,word_iff.mp read,Except.ok.inj e⟩
  · rintro ⟨i,size,⟨t,idx,ty⟩,read,rfl⟩
    refine bind_iff.mpr ⟨_,idx,?_⟩
    simp [ty,word_iff.mpr read,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Sparse
