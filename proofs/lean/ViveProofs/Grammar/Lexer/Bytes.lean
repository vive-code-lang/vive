-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Programs
import ViveProofs.Text.UTF8

/-! Reading regular source files starts with UTF-8 decoding. The decoder
    and profile lexer below are the pure operations at that boundary.
    An encoding error occurs before source coordinates are assigned. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text.UTF8 (Encodes)

private theorem profile_result (profile : Profile) :
    (profile.lex path text).map Array.toList = result ↔ Scan (mixed profile) path (.atPosition 1 1) text.toList result := by
  cases profile
  · exact lex_iff
  · exact lexMixed_iff
  · exact lexMixed_iff

/-- All returned tokens and lexical diagnostics are determined by
    the canonical scalar encoding of the input file's bytes. -/
theorem bytes_iff (profile : Profile) :
    (String.fromUTF8? data).map (fun text => (profile.lex path text).map Array.toList) = some result ↔
      ∃ cs, Encodes data.data.toList cs ∧ Scan (mixed profile) path (.atPosition 1 1) cs result := by
  change ((fun text => (profile.lex path text).map Array.toList) <$> String.fromUTF8? data) = some result ↔ _
  rw [Option.map_eq_some]
  simp only [Text.UTF8.read_iff, profile_result]
  exact ⟨fun ⟨t,h,k⟩ => ⟨t.toList,h,k⟩, fun ⟨cs,h,k⟩ => ⟨String.mk cs,h,k⟩⟩

/-- UTF-8 decoding followed by EBNF recognition is a scalar syntax
    judgment on the exact bytes, including the source-selected profile. -/
theorem sentence_bytes_iff :
    (∃ text, String.fromUTF8? data = some text ∧ Grammar.Sentence g rule path text) ↔
      ∃ cs, Encodes data.data.toList cs ∧ Syntax g rule path (String.mk cs) := by
  simp only [Text.UTF8.read_iff, sentence_iff]
  exact ⟨fun ⟨t,h,k⟩ => ⟨t.toList,h,k⟩, fun ⟨cs,h,k⟩ => ⟨String.mk cs,h,k⟩⟩

end ViveProofs.Grammar.Lexer
