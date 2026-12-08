-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Deferred
import ViveProofs.CoreSyntax.StorageOp.WordOp.Meaning

/-! Word and storage instructions carry an opcode from the
    delegated group. -/
namespace ViveProofs.CoreSyntax.StorageOp

theorem WordOp.Computation.tagged (h : WordOp.Computation s ws op) :
    ∃ k args, ws = k::args ∧ Deferred k := by
  cases h with
  | binary code _ _ _ =>
    refine ⟨_,_,rfl,?_⟩
    cases code with
    | common b => cases b <;> decide
    | high => decide
  | compare code _ _ => refine ⟨_,_,rfl,?_⟩; cases code <;> decide
  | nonzero _ _ _ _ => exact ⟨_,_,rfl,by decide⟩
  | select code _ _ _ _ _ => refine ⟨_,_,rfl,?_⟩; cases code <;> decide

theorem WordOp.tagged (h : WordOp.Meaning rs s ws op) : ∃ k args, ws = k::args ∧ Deferred k := by
  rcases h with word | storage
  · exact word.tagged
  · obtain ⟨k,args,rfl,known⟩ := Storage.tagged storage
    exact ⟨k,args,rfl,.inl known⟩

end ViveProofs.CoreSyntax.StorageOp
