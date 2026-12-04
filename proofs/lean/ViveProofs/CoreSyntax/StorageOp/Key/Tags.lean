-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning
import ViveProofs.CoreSyntax.StorageOp.WordOp.Tags

/-! Every successful key, word or container instruction can
    reach the matching delegated reader by its opcode. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key

private theorem word (h : WordOp.Meaning rs s (key::args) op) : Deferred key := by
  obtain ⟨_,_,eq,t⟩ := WordOp.tagged h
  cases eq; exact t

theorem tagged (h : Meaning rs s ws op) : ∃ k args, ws = k::args ∧ Deferred k := by
  rcases ws with _ | ⟨k,args⟩
  · exact WordOp.tagged h
  refine ⟨k,args,rfl,?_⟩
  revert h
  delta Meaning
  delta Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst k)
  all_goals intro h
  all_goals first | decide | exact word h

end ViveProofs.CoreSyntax.StorageOp.Key
