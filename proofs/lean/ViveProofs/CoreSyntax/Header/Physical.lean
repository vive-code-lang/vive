-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Procedure
import ViveProofs.CoreSyntax.Spans

/-! Read one ordinary header from its lexical source intervals. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

def Visible (source words : List String) : Prop :=
  source = words ∨ source = "private" :: words ∨ source = "policy" :: words

theorem declaration_visible (d : Declaration) : Visible d.header.words d.words := by
  unfold Visible Declaration.words
  split <;> simp_all

private theorem Head.strip (h : Head words name sig) (marks : Visible d.header.words words) :
    Declaration.words d = words := by
  rcases h with rfl | rfl | rfl <;> rcases marks with h | h | h <;>
    simp [Declaration.words, h]

/-- The declaration prefix in a source line and the following header. -/
def Physical (source : List String) (p : Procedure) : Prop :=
  ∃ words, Visible source words ∧ Ordinary words p

theorem physical_iff (normal : d.words.head? ≠ some "foreign") :
    Declaration.parseProcedure d = .ok p ↔ Physical d.header.words p := by
  rw [ordinary_iff normal]
  constructor
  · exact fun h => ⟨_, declaration_visible _, h⟩
  · rintro ⟨words, marks, h⟩
    have eq : d.words = words := by
      obtain ⟨_,_,head,_⟩ := h
      exact head.strip marks
    rwa [eq]

/-- If the declaration contains the tokens of this physical line, its
    ordinary signature has exactly the grammar of those source spans.
    File indices, alias expansion and type resolution are subsequent steps. -/
theorem parse_line_iff (normal : d.words.head? ≠ some "foreign") (at_ : LineBoundary s start stop)
    (input : d.header.words = lineTokens ⟨s,⟨start⟩,⟨stop⟩⟩) :
    Declaration.parseProcedure d = .ok p ↔
      ∃ ts, Tokens s stop start ts ∧ Physical (ts.map (Token.text s)) p := by
  have read := lineTokens_iff ⟨s,⟨start⟩,⟨stop⟩⟩ at_.ordered at_.valid (words := d.header.words)
  obtain ⟨ts,lexed,spelled⟩ := read.mp input.symm
  rw [physical_iff normal, ← spelled]
  constructor
  · exact fun h => ⟨ts,lexed,h⟩
  · rintro ⟨us,other,h⟩
    rwa [lexed.unique at_.valid other]

end ViveProofs.CoreSyntax.Header
