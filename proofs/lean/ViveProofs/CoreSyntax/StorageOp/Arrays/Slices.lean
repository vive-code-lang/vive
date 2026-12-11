-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Arrays
import ViveProofs.CoreSyntax.StorageOp.Arrays.Sequence
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! Opening a slice preserves the element of its source.
    Reading a slice of byte views rebinds a local descriptor.
    Other reads borrow the selected cell. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveArrayOp)
open SystemOp (typed_iff word_iff)
open Header (bind_iff)

theorem range_iff (t : Ty) : t.sliceElement? = some elem ↔ Range t elem := by
  cases t <;> simp [Ty.sliceElement?,Range,Ty.referent]
  rename_i inner
  cases inner <;> simp

theorem slice_equal_iff : resolveArrayOp p s ["slice.equal",dst,a,b] = .ok op ↔ SliceEqual s dst a b op := by
  constructor
  · intro h
    obtain ⟨j,src,more⟩ := bind_iff.mp h
    simp only [pure_bind,refused_bind,require] at more
    obtain ⟨i,out,tail⟩ := bind_iff.mp more.2
    obtain ⟨k,other,eq⟩ := bind_iff.mp tail
    exact ⟨j,src,more.1,i,k,typed_iff.mp out,typed_iff.mp other,Except.ok.inj eq⟩
  · rintro ⟨j,src,permit,i,k,out,other,rfl⟩
    refine bind_iff.mpr ⟨j,src,?_⟩
    simp only [permit,if_true,pure_bind]
    exact bind_iff.mpr ⟨i,typed_iff.mpr out,bind_iff.mpr ⟨k,typed_iff.mpr other,rfl⟩⟩

theorem slice_open_iff : resolveArrayOp p s ["slice.open",a,b,start,n] = .ok op ↔ SliceOpen s a b start n op := by
  constructor
  · intro h
    obtain ⟨j,src,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    rename_i t found
    have permit := (range_iff _).mp found
    obtain ⟨i,dst,more⟩ := bind_iff.mp more
    obtain ⟨x,first,more⟩ := bind_iff.mp more
    obtain ⟨y,count,eq⟩ := bind_iff.mp more
    exact ⟨j,t,src,permit,i,x,y,loan_iff.mp dst,word_iff.mp first,word_iff.mp count,Except.ok.inj eq⟩
  · rintro ⟨j,t,src,permit,i,x,y,dst,first,count,rfl⟩
    refine bind_iff.mpr ⟨j,src,?_⟩
    rw [(range_iff _).mpr permit]
    exact bind_iff.mpr ⟨i,loan_iff.mpr dst,bind_iff.mpr ⟨x,word_iff.mpr first,bind_iff.mpr ⟨y,word_iff.mpr count,rfl⟩⟩⟩

theorem slice_get_iff : resolveArrayOp p s ["slice.get",a,b,n] = .ok op ↔ SliceGet s a b n op := by
  constructor
  · intro h
    obtain ⟨j,base,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    rename_i t ty
    by_cases bytes : t = Ty.bytes
    · simp only [beq_iff_eq,if_pos bytes] at more
      obtain ⟨i,dst,more⟩ := bind_iff.mp more
      simp only [pure_bind,refused_bind,forbid,Nat.not_lt] at more
      obtain ⟨x,pos,eq⟩ := bind_iff.mp more.2
      refine ⟨j,t,i,x,⟨base,ty⟩,word_iff.mp pos,?_⟩
      rw [Item,if_pos bytes]
      exact ⟨typed_iff.mp dst,more.1,Except.ok.inj eq⟩
    · simp only [beq_iff_eq,if_neg bytes,pure_bind] at more
      obtain ⟨i,dst,more⟩ := bind_iff.mp more
      obtain ⟨x,pos,eq⟩ := bind_iff.mp more
      refine ⟨j,t,i,x,⟨base,ty⟩,word_iff.mp pos,?_⟩
      rw [Item,if_neg bytes]
      exact ⟨ref_iff.mp dst,Except.ok.inj eq⟩
  · rintro ⟨j,t,i,x,⟨base,ty⟩,pos,val⟩
    refine bind_iff.mpr ⟨j,base,?_⟩
    rw [ty]; dsimp only
    unfold Item at val
    split at val
    · rename_i bytes
      obtain ⟨dst,local_,rfl⟩ := val
      simp [bytes,typed_iff.mpr dst,word_iff.mpr pos,Nat.not_lt.mpr local_,bind,Except.bind,pure,Except.pure]
    · rename_i bytes
      obtain ⟨dst,rfl⟩ := val
      simp [bytes,ref_iff.mpr dst,word_iff.mpr pos,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Arrays
