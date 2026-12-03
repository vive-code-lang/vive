-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Staging

/-! Call-by-value introductions append private slots and prepend copies to the body. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open SourceRows (All loop)

private theorem copies (copied : ValueInputs.copyInputs d names = .ok out) : Retains d out := by
  obtain ⟨⟨copies,initial⟩,run,done⟩ := Result.bind_ok copied
  have generated := loop (fun v => All (Positioned d) v.2) run All.empty (by
    rintro name _ ⟨slots,body⟩ prior
    unfold Result.Ensures
    intro out step
    dsimp only at step
    repeat' first
      | split at step
      | obtain ⟨_,_,step⟩ := Result.bind_ok step
      | contradiction
    cases Except.ok.inj step
    exact All.push.mpr ⟨prior,.new (.inl rfl) (by simp [Ordinary,Line.words,Vive.Source.Instruction.words])⟩)
  cases Except.ok.inj done
  exact ⟨⟨rfl,rfl,rfl⟩,All.append.mpr ⟨generated,(Retains.refl d).positions⟩⟩

theorem values (copied : ValueInputs.expand d = .ok out) : Retains d out := by
  obtain ⟨first,read,rest⟩ := Result.bind_ok copied
  apply (staged read).trans
  simp only [pure_bind] at rest
  repeat' first
    | exact copies rest
    | cases Except.ok.inj rest; exact Retains.refl _
    | split at rest
    | contradiction

theorem newInputs (copied : ValueInputs.addGenerated d names = .ok out) : Retains d out := by
  have new := copies copied
  refine Retains.trans ?_ new
  exact .same ⟨rfl,rfl,rfl⟩ rfl

end ViveProofs.Diagnostics.Signatures
