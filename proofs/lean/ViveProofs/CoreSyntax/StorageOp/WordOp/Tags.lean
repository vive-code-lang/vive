-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Deferred
import ViveProofs.CoreSyntax.StorageOp.WordOp.Meaning

/-! Word computations identify their arithmetic or comparison opcode. -/
namespace ViveProofs.CoreSyntax.StorageOp

theorem WordOp.Computation.tagged (h : WordOp.Computation s ws op) :
    ∃ k args, ws = k::args ∧ k ∈ wordTags := by
  cases h with
  | binary code _ _ _ =>
    refine ⟨_,_,rfl,?_⟩
    cases code with
    | common b => cases b <;> decide
    | high => decide
  | compare code _ _ => refine ⟨_,_,rfl,?_⟩; cases code <;> decide
  | nonzero _ _ _ _ => exact ⟨_,_,rfl,by decide⟩
  | select code _ _ _ _ _ => refine ⟨_,_,rfl,?_⟩; cases code <;> decide

end ViveProofs.CoreSyntax.StorageOp
