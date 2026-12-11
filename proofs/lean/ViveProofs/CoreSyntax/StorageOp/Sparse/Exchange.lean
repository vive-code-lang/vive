-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Resident
import Vive.Core.IR.FieldLookup.Proof

/-! Resolve the resident field to an indexed exchange. A valid
    owner pair, field selection and word index determine the
    emitted instruction in both directions. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core
open Check (resolveSparseOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

private theorem open_iff (s : Check.OperandScope) (r : Record) :
    (r.canOpenAt s.decl.layoutSite && !r.isHostOwned && r.cases.isEmpty) ↔ Open s r := by
  simp [Open,and_assoc]

theorem exchange_iff : resolveSparseOp rs s ["slots.exchange_field",a,n,field,b] = .ok op ↔
    Exchange rs s a n field b op := by
  constructor
  · intro ok
    obtain ⟨i,owner,more⟩ := bind_iff.mp ok
    obtain ⟨t,type_,more⟩ := bind_iff.mp more
    split at more <;> try contradiction
    rename_i name args
    split at more <;> try contradiction
    rename_i r chosen
    by_cases yes : r.canOpenAt s.decl.layoutSite && !r.isHostOwned && r.cases.isEmpty
    case neg => simp only [if_neg yes] at more; cases more
    simp only [if_pos yes,pure_bind] at more
    split at more <;> try contradiction
    rename_i k t hit
    rw [Record.fieldType?_zipIdx] at hit
    obtain ⟨⟨f,_⟩,selected,eq⟩ := Option.map_eq_some'.mp hit
    cases eq
    obtain ⟨j,value,more⟩ := bind_iff.mp more
    split at more <;> try contradiction
    rename_i distinct
    try simp only [pure_bind] at more
    obtain ⟨w,index,h⟩ := bind_iff.mp more
    cases h
    exact ⟨i,k,j,w,⟨name,args,r,f,⟨owner,elem_iff.mp type_⟩, (record_iff _).mp chosen,
      (open_iff ..).mp yes,(first_iff ..).mp selected,typed_iff.mp value,by simpa using distinct⟩,word_iff.mp index,rfl⟩
  · rintro ⟨i,k,j,w,⟨name,args,r,f,⟨own,ty⟩,hit,usable,field_,member,distinct⟩,pos,rfl⟩
    refine bind_iff.mpr ⟨i,own,bind_iff.mpr ⟨Ty.named name args,elem_iff.mpr ty,?_⟩⟩
    simp [Record.fieldType?_zipIdx,(record_iff _).mpr hit,(open_iff ..).mpr usable,(first_iff ..).mpr field_,typed_iff.mpr member,
      distinct,word_iff.mpr pos,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Sparse
