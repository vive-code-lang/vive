-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Scalar
import ViveProofs.CoreSyntax.StorageOp.Floating.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases

/-! Floating resolution preserves all operand positions, both
    precisions in a conversion, and the single fused operation. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core
open Check (resolveScalar)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

theorem lookup (h : Meaning s key dst args op) :
    ∃ fn i, FloatFn.ofName? key = some fn ∧ s.index dst = .ok i := by
  unfold Meaning at h
  split at h
  · subst key
    obtain ⟨_,_,_,i,_,_,hit,_⟩ := h
    exact ⟨.bits,i,rfl,hit.1⟩
  obtain ⟨i,_,hit,e⟩ := h
  revert e
  operand_cases Expression on key as h
  all_goals exact ⟨_,i,rfl,hit.1⟩

theorem resolve_iff (tag : FloatFn.ofName? key = some fn) (index : s.index dst = .ok i) :
    resolveScalar s fn i key args = .ok op ↔ Meaning s key dst args op := by
  have target (ty j) : SystemOp.Typed s dst ty j ↔ i = j ∧ (s.slot j).ty = ty := by
    simp [SystemOp.Typed,SystemOp.Place,index]
  unfold Meaning
  split
  · subst key
    cases tag
    rcases args with _ | ⟨b, _ | ⟨_,_⟩⟩
    all_goals try { change Except.error (_ : String) = .ok op ↔ _; simp [Bits] }
    have word (u : Unit) : Check.expectTy (s.slot i) .word = .ok u ↔ (s.slot i).ty = .word := SystemOp.expected
    simp [word,resolveScalar,Bits,bind_iff,Prod.exists,float_iff,target,SystemOp.expected,pure,Except.pure,
      exists_and_left,exists_and_right,and_assoc]
  · rename_i ne
    have no : fn ≠ .bits := by
      unfold FloatFn.ofName? at tag
      split at tag <;> cases tag <;> first | contradiction | decide
    simp only [target,and_assoc,exists_and_left,exists_eq_left']
    unfold resolveScalar
    rw [if_neg (mt beq_iff_eq.mp no),pure_bind]
    split
    · rename_i p ty
      simp only [ty,Ty.fp.injEq,exists_eq_left']
      unfold FloatFn.ofName? at tag
      split at tag <;> cases tag <;> try contradiction
      all_goals conv => lhs; lhs; dsimp only; unfold_head
      all_goals conv => rhs; expose_reader
      all_goals simp +decide only [dif_pos,dif_neg]
      all_goals repeat' (apply Cases.args <;> try (intro hd rest))
      all_goals try { change (Except.error (_ : String) = .ok op) ↔ False; simp }
      all_goals simp only [Args.one,Args.two,Args.three,Convert,bind_iff,Prod.exists,typed_iff,word_iff,integer_iff,float_iff,
        pure,Except.pure,Except.ok.injEq,exists_and_right,exists_and_left,exists_eq_left']
    · simp_all

end ViveProofs.CoreSyntax.StorageOp.Floating
