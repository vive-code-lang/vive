-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Deferred

/-! A structural operation uses a key opcode. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key

theorem tagged (h : Meaning rs s ws op) : ∃ k args, ws = k::args ∧ k ∈ keyTags := by
  rcases ws with _ | ⟨k,args⟩
  · cases h
  refine ⟨k,args,rfl,?_⟩
  revert h
  delta Meaning
  delta Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst k)
  all_goals intro h
  all_goals first | decide | exact False.elim h

end ViveProofs.CoreSyntax.StorageOp.Key
