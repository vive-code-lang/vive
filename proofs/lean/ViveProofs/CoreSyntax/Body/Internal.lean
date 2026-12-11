-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Extension

/-! A raw source token cannot spell a lowering-generated target. The
    first space in each internal name occurs after an unquoted prefix
    that contains no angle bracket, so the scanner stops at the space. -/
namespace ViveProofs.CoreSyntax.Body
open Unicode

theorem Internal.unwritten (h : Internal chars) (w : Word {} source chars rem) : False := by
  cases h with
  | tail => exact Word.stops "tail".toList (by decide) w
  | parallel => exact Word.stops "parallel".toList (by decide) w
  | arm => exact Word.stops "case".toList (by decide) w
  | refusal => exact Word.stops "return".toList (by decide) w

theorem sentence_unwritten (h : Sentence source words) : ∀ token ∈ words, ¬Internal token.toList := by
  induction h with
  | eof | comment => simp
  | gap _ _ ih => exact ih
  | left _ ih | right _ ih =>
    rw [List.forall_mem_cons]
    refine ⟨?_,ih⟩
    intro bad
    have mem := bad.space
    contradiction
  | word word _ ih =>
    exact List.forall_mem_cons.mpr ⟨fun bad => bad.unwritten word,ih⟩

theorem tokens_unwritten (tok : token ∈ Vive.Source.tokens s) : ¬Internal token.toList :=
  sentence_unwritten ((Unicode.tokens_iff s).mp rfl) token tok

theorem line_unwritten (cursor : Text.Suffix text first src)
    (tok : token ∈ Vive.Source.lineTokens ⟨text,⟨first⟩,⟨Vive.Source.lineEnd text first⟩⟩) :
    ¬Internal token.toList := by
  obtain ⟨_,_,_,sentence⟩ := (lineWords_iff cursor).mp rfl
  exact sentence_unwritten sentence token tok

end ViveProofs.CoreSyntax.Body
