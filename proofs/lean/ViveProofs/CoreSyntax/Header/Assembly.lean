-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Dispatch

/-! A physical assembly procedure has a direct frame signature
    after its name. The indexed signature retains group references. -/
namespace ViveProofs.CoreSyntax.Header
open Vive.Source (Declaration Procedure Signature)

def Assembly (ws : List String) (p : Procedure) :=
  ∃ args, ws = "asm" :: "proc" :: p.name :: args ∧ Frame args p.frame ∧ p.cold = false

theorem assembly_iff : Declaration.parseAssembly d = .ok p ↔ Assembly d.words p := by
  constructor
  · intro h
    unfold Declaration.parseAssembly at h
    split at h
    · rename_i n args words
      unfold Declaration.readSignature at h
      cases e : Signature.parse args <;> simp [e,Except.mapError,bind,Except.bind,pure,Except.pure] at h
      cases h
      exact ⟨args,words,signature_iff.mp e,rfl⟩
    · contradiction
  · rcases p with ⟨name,sig,cold⟩
    rintro ⟨args,words,frame,rfl⟩
    simp [Declaration.parseAssembly,Declaration.readSignature,words,frame.read,Except.mapError,bind,Except.bind,pure,Except.pure]

theorem Assembly.ordinary (a : Assembly ws p) : Ordinary ws p := by
  obtain ⟨args,eq,frame,cold⟩ := a
  refine ⟨false,args,.inr (.inr ?_),frame⟩
  simpa [modifiers,cold] using eq

theorem assembly_declared (read : Declaration.parseAssembly d = .ok p) : Declared d.header.words p :=
  ⟨_,declaration_visible d,.inl (assembly_iff.mp read).ordinary⟩

end ViveProofs.CoreSyntax.Header
