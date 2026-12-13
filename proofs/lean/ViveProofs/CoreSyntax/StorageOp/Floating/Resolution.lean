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

private theorem bits_iff : resolveScalar s "fp.bits" a args = .ok op ↔ Bits s a args op := by
  rcases args with _ | ⟨b, _ | ⟨_,_⟩⟩
  all_goals try { change Except.error (_ : String) = .ok op ↔ _; simp [Bits] }
  delta resolveScalar
  rw [if_pos (by rfl)]
  simp [Bits,bind_iff,Prod.exists,typed_iff,float_iff,pure,Except.pure,
    exists_and_left,exists_and_right]

theorem resolve_iff : resolveScalar s key dst args = .ok op ↔ Meaning s key dst args op := by
  unfold Meaning
  split
  · subst key
    exact bits_iff
  · rename_i ne
    delta resolveScalar
    rw [if_neg (mt beq_iff_eq.mp ne),pure_bind,bind_iff,Prod.exists]
    refine exists_congr (fun i => exists_congr (fun p => and_congr float_iff ?_))
    conv => lhs; lhs; dsimp only; unfold_head
    conv => rhs; expose_reader
    dsimp only
    repeat' (apply Cases.tag <;> intro c <;> try subst key)
    all_goals repeat' (apply Cases.args <;> try (intro hd rest))
    all_goals try { change (Except.error (_ : String) = .ok op) ↔ False; simp }
    all_goals simp only [Args.one,Args.two,Args.three,Convert,bind_iff,Prod.exists,typed_iff,word_iff,integer_iff,float_iff,
      pure,Except.pure,Except.ok.injEq,exists_and_right,exists_and_left,exists_eq_left']

end ViveProofs.CoreSyntax.StorageOp.Floating
