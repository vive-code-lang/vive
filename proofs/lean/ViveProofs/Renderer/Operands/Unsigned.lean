-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Composites

/-! C literals with an unsigned suffix use the first representable
    unsigned type. UINT32_C supplies the fixed width from the header. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token CType)
open Vive.C.Scalar.Parser (head Scope)
variable {scope : Scope}

private theorem suffix_lexed (n : Nat) (capital : Bool) :
    Lexer.Lexed (toString n ++ if capital then "U" else "u") [.unsignedInt n] := by
  cases capital
  · exact Lexer.Piece.segment (.numeral (Wire.Numeral.rendered n) (.unsignedSmall (tail := []) Lexer.stops_nil))
  · exact Lexer.Piece.segment (.numeral (Wire.Numeral.rendered n) (.unsignedCapital (tail := []) Lexer.stops_nil))

theorem Simple.suffixed (n : Nat) (capital : Bool) :
    Simple (toString n ++ if capital then "U" else "u") (.literal (if n < 2^32 then .u32 else .u64) n) scope := by
  refine ⟨_,suffix_lexed n capital,by simp,by simp [NoCast],?_⟩
  intro k rest room edge
  cases k with
  | zero => contradiction
  | succ k => exact fields_end edge.2

theorem Simple.unsigned (n : Nat) (ok : n < 2^32) : Simple (toString n ++ "u") (.literal .u32 n) scope := by
  simpa [ok] using Simple.suffixed (scope := scope) n false

theorem Simple.constant32 (n : Nat) : Simple ("UINT32_C(" ++ toString n ++ ")") (.literal .u32 n) scope := by
  have start : Lexer.Lexed "UINT32_C" [.name "UINT32_C"] := Lexer.tokenize_iff.mp rfl
  have lex := start.terminated (Lexer.number n).group (c := '(') (by decide) rfl
  refine ⟨[.name "UINT32_C",.symbol "(",.number n,.symbol ")"],?_,by simp,?_,?_⟩
  · simpa [String.append_assoc] using lex
  · intro id_ h
    cases Token.name.inj (Option.some.inj h)
    rfl
  intro k rest room edge
  cases k with
  | zero => contradiction
  | succ k => exact (constant32_head _ _ _).trans (fields_end edge.2)

end ViveProofs.Renderer.Operands
