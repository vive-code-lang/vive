-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Extension

/-! A raw source token cannot spell a lowering-generated target. The
    first space in each internal name occurs after an unquoted prefix
    that contains no angle bracket, so the scanner stops at the space. -/
namespace ViveProofs.CoreSyntax.Body
open Unicode

private theorem stops (pre : List Char) (plain : ∀ c ∈ pre, advance {} c = {})
    (w : Word {} source (pre ++ ' ' :: rest) tail) : False := by
  induction pre generalizing source with
  | nil =>
    cases w with | char data _ => exact data (by decide)
  | cons c cs ih =>
    cases w with
    | char _ tail =>
      rw [plain c (.head _)] at tail
      exact ih (List.forall_mem_cons.mp plain).2 tail

theorem Internal.unwritten (h : Internal chars) (w : Word {} source chars rem) : False := by
  cases h with
  | tail => exact stops "tail".toList (by decide) w
  | parallel => exact stops "parallel".toList (by decide) w
  | arm => exact stops "case".toList (by decide) w
  | refusal => exact stops "return".toList (by decide) w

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
