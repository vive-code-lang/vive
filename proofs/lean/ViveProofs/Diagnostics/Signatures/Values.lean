-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs.Origin
import ViveProofs.Diagnostics.Signatures.Staging

/-! Call-by-value introductions append private slots and prepend copies to the body. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open SourceRows (All)

private theorem copies (copied : ValueInputs.copyInputs d names = .ok out) : Retains d out := by
  obtain ⟨_,_,_,rfl⟩ := ValueInputs.copy_origin copied
  refine ⟨⟨rfl,rfl,rfl⟩,All.append.mpr ⟨?_,(Retains.refl d).positions⟩⟩
  intro row mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (Array.mem_toArray.mp mem)
  exact .new (.inl rfl) (by simp [Ordinary,ValueInputs.entryCopy,Line.words,Vive.Source.Instruction.words])

theorem values (copied : ValueInputs.expand d = .ok out) : Retains d out := by
  obtain ⟨_,stage,more⟩ := ValueInputs.expansion copied
  have first := staged stage
  rcases more with ⟨_,rfl⟩|⟨_,copy⟩
  · exact first
  · exact first.trans (copies copy)

theorem newInputs (copied : ValueInputs.addGenerated d names = .ok out) : Retains d out := by
  have new := copies copied
  refine Retains.trans ?_ new
  exact .same ⟨rfl,rfl,rfl⟩ rfl

end ViveProofs.Diagnostics.Signatures
