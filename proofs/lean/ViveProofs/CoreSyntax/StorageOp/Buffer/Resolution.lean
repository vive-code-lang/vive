-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases

/-! Exact success of the production buffer resolver. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer
open Vive.Core.Check (resolveBufferOp malformedInstruction)
open SystemOp (typed_iff word_iff)
open Header (bind_iff)
open Args (one two three four)

private theorem item_ (s : Vive.Core.Check.OperandScope) :
    Transfer s id a b f op ↔ ∃ i, s.index a = .ok i ∧ ∃ t, (s.slot i).ty = .buf t ∧
      ∃ j, SystemOp.Typed s b t j ∧ f i j = op :=
  ⟨fun ⟨i,j,⟨t,⟨idx,v⟩,q⟩,e⟩ => ⟨i,idx,t,v,j,q,e⟩,fun ⟨i,idx,t,v,j,q,e⟩ => ⟨i,j,⟨t,⟨idx,v⟩,q⟩,e⟩⟩

theorem resolve_iff : resolveBufferOp s ws = .ok op ↔ Meaning s ws op := by
  rcases ws with _ | ⟨key,t⟩
  · change (Except.error (_ : String) = .ok op) ↔ False; simp
  delta resolveBufferOp Meaning
  delta resolveBufferOp.match_4 Meaning.match_1
  dsimp only
  repeat' (apply Cases.tag <;> intro c <;> try subst key)
  all_goals repeat' (apply Cases.args <;> try (intro hd rest))
  all_goals try { change (Except.error (_ : String) = .ok op) ↔ False; simp }
  all_goals try simp only [one,two,three,four,Visible,Input,←accessible,item_]
  all_goals simp only [↓slice_iff,bind_iff,elem_iff,slot_iff,typed_iff,word_iff,ref_iff]
  all_goals simp only [pure,Except.pure,Except.ok.injEq,one,two,three,four,Transfer,Visible,exists_and_right,exists_and_left,Prod.exists]
  all_goals try rfl
  constructor
  · rintro ⟨i,⟨_,place,_⟩,x,w,t,ty,j,val,e⟩
    exact ⟨i,x,j,⟨t,⟨place,ty⟩,val⟩,w,e⟩
  · rintro ⟨i,x,j,⟨t,buf,value⟩,w,e⟩
    exact ⟨i,⟨t,buf⟩,x,w,t,buf.2,j,value,e⟩

end ViveProofs.CoreSyntax.StorageOp.Buffer
