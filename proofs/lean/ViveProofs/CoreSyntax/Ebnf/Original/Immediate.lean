-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Immediate.Site
import ViveProofs.CoreSyntax.Physical.Nominal.Header
import ViveProofs.CoreSyntax.Ebnf.Methods

/-! Single-line forms are disjoint from declarations which
    retain a physical body through an end marker. -/
namespace ViveProofs.CoreSyntax.Ebnf.Original
open File.Immediate (Block External)
open Physical.Nominal (Start Modifiers Kind)
open Vive.Source (Declaration)

theorem plain (h : d.header.words.head? = some tag) (ok : tag = "bind" ∨ tag = "bytefields") : ¬Block d := by
  obtain ⟨tail,words⟩ := List.head?_eq_some_iff.mp h
  rcases ok with rfl | rfl <;> simp [Block,Declaration.words,words]

theorem nominal (h : Start d.header.words) : ¬Block d := by
  obtain ⟨m,k,_,_,words⟩ := h
  unfold Block Declaration.words
  rw [words]
  cases m <;> cases k <;> simp [Modifiers.text,Modifiers.words,Kind.word]

theorem method (h : MethodPrefix d.header.words) : External d := by
  obtain ⟨hidden,_,words⟩ := h
  refine ⟨"method",by simp,?_⟩
  cases hidden <;> simp [Declaration.words,words,ProcedureLine.visibility]

end ViveProofs.CoreSyntax.Ebnf.Original
