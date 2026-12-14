-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Data
import ViveProofs.CoreSyntax.StorageOp.Data.Variant
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! Match the exact tag, specialization, loan mode and distinct
    payload slots of a checked variant transfer. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Vive.Identifier (distinct_iff)
open Check (resolveVariant)
open Header (bind_iff)

private theorem opens (origin : String) (mode : Bool) (r : Record) :
    (r.canOpenFrom (some origin) || (mode && r.openCases)) ↔ Open origin r ∨ mode ∧ r.openCases := by
  simp [open_iff]

theorem variant_iff : resolveVariant p s mode name arm ws = .ok op ↔ Variant p.records s mode name arm ws op := by
  simp only [resolveVariant,Vive.Analysis.Indexed.mapPairsM_unindexed]
  constructor
  · intro ok
    obtain ⟨i,slot,h⟩ := bind_iff.mp ok
    split at h <;> try contradiction
    rename_i key args ty
    obtain ⟨r,decl,h⟩ := bind_iff.mp h
    simp only [pure_bind,refused_bind,require,opens] at h
    obtain ⟨allowed,h⟩ := h
    split at h <;> try contradiction
    rename_i tag found
    simp only [require,beq_iff_eq] at h
    obtain ⟨count,h⟩ := h
    obtain ⟨ids,assigned,h⟩ := bind_iff.mp h
    obtain ⟨_,distinct,eq⟩ := bind_iff.mp h
    let loan := borrowed mode (s.slot i).ty
    have receiver : Receiver mode (s.slot i).ty key args loan := receiver_iff.mp ⟨ty,rfl⟩
    refine ⟨i,tag,loan,_,ids,slot,⟨key,args,r,receiver,lookup.mp decl,allowed,(index_iff ..).mp found,rfl⟩,
      (Assignment.combined _ (payload loan) s).mp ⟨count,assigned⟩,distinct_iff.mp distinct,Except.ok.inj eq⟩
  · rintro ⟨i,tag,loan,_,ids,slot,⟨key,args,r,rec_,find,allowed,index,rfl⟩,assign,distinct,rfl⟩
    obtain ⟨ty,mode_⟩ := receiver_iff.mpr rec_
    subst loan
    obtain ⟨count,read⟩ := (Assignment.combined _ _ s).mpr assign
    refine bind_iff.mpr ⟨i,slot,?_⟩
    dsimp only
    split
    next n as shape =>
      obtain ⟨rfl,rfl⟩ := Ty.named.inj (shape.symm.trans ty)
      refine bind_iff.mpr ⟨r,lookup.mpr find,?_⟩
      simp only [pure_bind,refused_bind,require,opens,
        (index_iff ..).mpr index,beq_iff_eq]
      refine ⟨allowed,count,bind_iff.mpr ⟨ids,?_,bind_iff.mpr ⟨(),distinct_iff.mpr distinct,?_⟩⟩⟩
      · exact read
      · rfl
    next no => exact (no _ _ ty).elim

end ViveProofs.CoreSyntax.StorageOp.Data
