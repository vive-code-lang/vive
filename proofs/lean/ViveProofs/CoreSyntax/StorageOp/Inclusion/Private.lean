-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Tokens
import ViveProofs.CoreSyntax.StorageOp.Resolver.Generated

/-! Elaboration introduces operations whose first word contains
    a gap that always terminates the corresponding source token. -/
namespace ViveProofs.CoreSyntax.StorageOp.Inclusion
open Authored

theorem privateOp (tag : Generated.Tag k) : ¬ Authored.Token k := by
  simp only [Generated.Tag,List.mem_cons,List.not_mem_nil,or_false] at tag
  rcases tag with rfl | rfl | rfl | rfl | rfl | rfl
  · exact spaced "lend" (by unfold Bare; decide) ⟨_,rfl⟩
  · exact spaced "return" (by unfold Bare; decide) ⟨_,rfl⟩
  · exact spaced "end" (by unfold Bare; decide) ⟨_,rfl⟩
  · exact spaced "lend" (by unfold Bare; decide) ⟨_,rfl⟩
  · exact spaced "return" (by unfold Bare; decide) ⟨_,rfl⟩
  · exact spaced "parallel" (by unfold Bare; decide) ⟨_,rfl⟩

theorem excludes (w : Words ws) (op : Generated.Meaning rs s ws x) : False := by
  obtain ⟨_,_,rfl,tag⟩ := Generated.tagged op
  exact privateOp tag (w _ (.head _))

end ViveProofs.CoreSyntax.StorageOp.Inclusion
