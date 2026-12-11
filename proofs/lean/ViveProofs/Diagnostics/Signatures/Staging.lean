-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StagedResults.Origin
import ViveProofs.Diagnostics.Signatures.Origin

/-! Staged successful results are published by moves before the original return. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

theorem staged (ok : StagedResults.expand d = .ok out) : Retains d out := by
  cases StagedResults.origin ok with
  | unchanged => exact Retains.refl _
  | staged =>
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    intro row mem
    obtain ⟨original,hit,block⟩ := List.mem_flatMap.mp (Array.mem_toArray.mp mem)
    have source := Array.mem_toList.mp (List.mem_of_mem_drop hit)
    unfold StagedResults.publish at block
    split at block
    · rcases List.mem_append.mp block with copied|last
      · obtain ⟨s,_,rfl⟩ := List.mem_map.mp copied
        exact .new (Position.row (line := original) source) (by simp [Ordinary,StagedResults.move,Line.words,Vive.Source.Instruction.words])
      · exact (List.mem_singleton.mp last).symm ▸ .same source
    · exact (List.mem_singleton.mp block).symm ▸ .same source

end ViveProofs.Diagnostics.Signatures
