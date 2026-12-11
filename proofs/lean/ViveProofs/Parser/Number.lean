-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Decoding
import ViveProofs.Parser.Cursor

/-! The numeric token reader agrees with the byte and character grammars.
    It uses the token already selected by its caller. -/
namespace ViveProofs
open Vive.Surface

theorem Parser.integer_read : Parser.Reads (number tok) s n t ↔ Grammar.Lexical.Integer tok.text n ∧ s = t := by
  rw [← Grammar.Lexical.Integer.value_iff]
  unfold number
  cases h : number.value? tok.text <;> simp [h]

theorem Grammar.Lexical.number_iff (t : Token) (cursor after : Cursor) (n : Nat) :
    (number t).finish cursor = .ok (n, after) ↔ Grammar.Lexical.Integer t.text n ∧ cursor = after :=
  Parser.finish_iff.trans Parser.integer_read

theorem Grammar.Lexer.numeral_reader (t : Token) (cursor : Cursor) :
    Grammar.Lexer.Numeral t.text.toList ↔ ∃ n, (number t).finish cursor = .ok (n, cursor) := by
  simp only [Grammar.Lexical.number_iff, and_true, Grammar.Lexer.numeral_iff]

end ViveProofs
