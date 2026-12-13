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

theorem plain_words (pos : File.Immediate.Here text file d r)
    (h : d.header.words.head? = some tag) (ok : tag = "bind" ∨ tag = "bytefields") :
    d.header.words = File.written r := by
  obtain ⟨tail,words⟩ := List.head?_eq_some_iff.mp h
  have valid : d.header.words.take 2 ≠ ["private","private"] := by
    rcases ok with rfl | rfl <;> simp [words]
  rw [←pos.spelled valid]
  rcases ok with rfl | rfl <;> simp [words,Vive.Source.sourceHeader,Vive.Source.usesPublicMarker]

theorem nominal_words (pos : File.Immediate.Here text file d r) (h : Start d.header.words) :
    d.header.words = File.written r := by
  obtain ⟨m,k,_,_,words⟩ := h
  have valid : d.header.words.take 2 ≠ ["private","private"] := by
    cases m <;> cases k <;> simp [words,Modifiers.text,Modifiers.words,Kind.word]
  rw [←pos.spelled valid]
  cases m <;> cases k <;>
    simp [words,Modifiers.text,Modifiers.words,Kind.word,Vive.Source.sourceHeader,Vive.Source.usesPublicMarker]

end ViveProofs.CoreSyntax.Ebnf.Original
