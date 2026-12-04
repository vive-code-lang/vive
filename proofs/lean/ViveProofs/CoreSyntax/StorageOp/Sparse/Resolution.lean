-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Sparse.Prepare
import ViveProofs.CoreSyntax.StorageOp.Sparse.Exchange

/-! Exact success of the production sparse-slot resolver. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core.Check (resolveSparseOp malformedInstruction)
open SystemOp (typed_iff word_iff)
open Header (bind_iff)
open Args (one two three four)

private theorem item_ : Item s f a index b op ↔ ∃ i, s.index a = .ok i ∧ ∃ w, SystemOp.Word s index w ∧
    ∃ t, (s.slot i).ty = .slots t ∧ ∃ j, SystemOp.Typed s b t j ∧ f i w j = op :=
  ⟨fun ⟨i,w,j,⟨t,⟨name,ty⟩,slot⟩,arg,e⟩ => ⟨i,name,w,arg,t,ty,j,slot,e⟩,
   fun ⟨i,name,w,arg,t,ty,j,slot,e⟩ => ⟨i,w,j,⟨t,⟨name,ty⟩,slot⟩,arg,e⟩⟩

private theorem agrees : (∃ x, Vive.Core.Check.expectTy slot ty = .ok x) ↔ slot.ty = ty :=
  ⟨fun ⟨_,eq⟩ => SystemOp.expected.mp eq,fun h => ⟨(),SystemOp.expected.mpr h⟩⟩

theorem resolve_iff : resolveSparseOp rs s ws = .ok op ↔ Meaning rs s ws op := by
  rcases ws with _ | ⟨key,t⟩
  · change (Except.error (_ : String) = .ok op) ↔ False; simp
  delta resolveSparseOp Meaning
  delta resolveSparseOp.match_8 Meaning.match_1
  dsimp only
  repeat' (apply Cases.tag <;> intro c <;> try subst key)
  all_goals repeat' (apply Cases.args <;> try (intro hd rest))
  all_goals try { change (Except.error (_ : String) = .ok op) ↔ False; simp }
  all_goals first | exact prepare_iff (rs := rs) | exact exchange_iff | skip
  all_goals try simp only [one,two,three,four,Visible,Input,←accessible]
  all_goals simp only [↓slot_iff,bind_iff,elem_iff,typed_iff,word_iff,ref_iff]
  all_goals simp only [pure,Except.pure,Except.ok.injEq,one,two,three,four,item_,Visible,exists_and_right,exists_and_left,Prod.exists,destination_iff,agrees]
  all_goals try rfl
  · constructor
    · rintro ⟨i,⟨_,pos,_⟩,t,ty,j,slot,e⟩; exact ⟨i,j,⟨t,⟨pos,ty⟩,slot⟩,e⟩
    · rintro ⟨i,j,⟨t,p,slot⟩,e⟩; exact ⟨i,⟨t,p⟩,t,p.2,j,slot,e⟩
  · constructor
    · rintro ⟨i,⟨t,src⟩,j,⟨_,dst,_⟩,ty,rest⟩
      exact ⟨i,j,⟨t,src,dst,ty.trans src.2⟩,rest⟩
    · rintro ⟨i,j,⟨t,src,dst⟩,rest⟩
      exact ⟨i,⟨t,src⟩,j,⟨t,dst⟩,dst.2.trans src.2.symm,rest⟩

end ViveProofs.CoreSyntax.StorageOp.Sparse
