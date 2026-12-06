-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Deferred

/-! Exact success of the production buffer resolver. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer
open Vive.Core.Check (resolveBufferOp malformedInstruction)
open SystemOp (typed_iff word_iff)
open Header (bind_iff)
open Args (one two three four)

private theorem from_cell_iff : resolveBufferOp s ["buffer.from_cell",dst,src] = .ok op ↔
    Transfer s Vive.Core.Ty.cell dst src (fun i j => .cellStorage i j false) op := by
  constructor
  · intro h
    obtain ⟨j,name,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    rename_i t shape
    obtain ⟨i,buf,eq⟩ := bind_iff.mp more
    exact ⟨i,j,⟨t,typed_iff.mp buf,name,shape⟩,Except.ok.inj eq⟩
  · rintro ⟨i,j,⟨t,buf,name,shape⟩,rfl⟩
    refine bind_iff.mpr ⟨j,name,?_⟩
    rw [shape]; exact bind_iff.mpr ⟨i,typed_iff.mpr buf,rfl⟩

theorem resolve_iff : resolveBufferOp s ws = .ok op ↔ Meaning s ws op := by
  rcases ws with _ | ⟨key,t⟩
  · change (Except.error (_ : String) = .ok op) ↔ False; simp
  conv in (resolveBufferOp _ _) => delta resolveBufferOp; zeta; unfold_head
  conv => rhs; delta Meaning; zeta; unfold_head
  dsimp only
  repeat' (apply Cases.tag <;> intro c <;> try subst key)
  all_goals repeat' (apply Cases.args <;> try (intro hd rest))
  all_goals try { change (Except.error (_ : String) = .ok op) ↔ False; simp }
  all_goals try exact from_cell_iff
  all_goals try simp only [one,two,three,four,Visible,Input,←accessible,transfer_iff (kind:=id)]
  all_goals simp only [↓slice_iff,bind_iff,elem_iff,slot_iff,typed_iff,word_iff,ref_iff]
  all_goals simp only [pure,Except.pure,Except.ok.injEq,one,two,three,four,Transfer,Visible,exists_and_right,exists_and_left,Prod.exists]
  all_goals try rfl
  constructor
  · rintro ⟨i,⟨_,place,_⟩,x,w,t,ty,j,val,e⟩
    exact ⟨i,x,j,⟨t,⟨place,ty⟩,val⟩,w,e⟩
  · rintro ⟨i,x,j,⟨t,buf,value⟩,w,e⟩
    exact ⟨i,⟨t,buf⟩,x,w,t,buf.2,j,value,e⟩

end ViveProofs.CoreSyntax.StorageOp.Buffer
