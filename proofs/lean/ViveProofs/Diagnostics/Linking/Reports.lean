-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Linking.Move

/-! VC-018. All observable fault reports before and after a validated procedure move. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine Vive.Compiler.Correspondence
open Link (Frames Saves Valid Certificate)
variable {p q : Checked} {rename : Link.Renaming} {names : List String}


variable (cert : Move.Certificate p q rename root)

def Reports (a b : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (initial : Memory) (start : σ) (out : Memory) (final : σ) (left right : String) :=
  ∃ f ks g ls m,
    Fault cert.selected.meaning a policy oracle args initial start f ks m out final ∧
    Fault cert.reselected.meaning b policy oracle args initial start g ls m out final ∧
    Route cert f ks g ls ∧ left = (siteAt f.proc f.pc).message ∧ right = (siteAt g.proc g.pc).message

/-- Each fault at either source interpretation has a corresponding
    fault at the other. The relation includes both complete messages,
    the typed worker rename, the caller chain and the matching PCs in
    the two intermediate graphs. -/
theorem reports (left : cert.selected.meaning.findProc? root = some a)
    (right : cert.reselected.meaning.findProc? (rename root) = some b) :
    (∀ msg, Provider.Execution cert.selected.meaning policy oracle (frame a args) [] initial start (.fault msg) out final ↔
      ∃ other, Reports cert a b policy oracle args initial start out final msg other) ∧
    (∀ msg, Provider.Execution cert.reselected.meaning policy oracle (frame b args) [] initial start (.fault msg) out final ↔
      ∃ other, Reports cert a b policy oracle args initial start out final other msg) := by
  constructor <;> intro msg <;> rw [fault_iff] <;> constructor
  · rintro ⟨f,ks,m,src,rfl⟩
    obtain ⟨g,ls,dst,route⟩ := movedForward cert left right src
    exact ⟨_,f,ks,g,ls,m,src,dst,route,rfl,rfl⟩
  · rintro ⟨_,f,ks,_,_,m,src,_,_,same,_⟩
    exact ⟨f,ks,m,src,same⟩
  · rintro ⟨g,ls,m,dst,rfl⟩
    obtain ⟨f,ks,src,route⟩ := movedBack cert left right dst
    exact ⟨_,f,ks,g,ls,m,src,dst,route,rfl,rfl⟩
  · rintro ⟨_,_,_,g,ls,m,_,dst,_,_,same⟩
    exact ⟨g,ls,m,dst,same⟩

end ViveProofs.Diagnostics.Linking
