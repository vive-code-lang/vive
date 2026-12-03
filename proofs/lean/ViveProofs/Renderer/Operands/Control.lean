-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Names
import Vive.C.Scalar.Parser

/-! Control transfers in the resolved text of a native statement. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

def labels (pc : Nat) : Tokens := [.name "goto",.name (Vive.C.label pc),.symbol ";"]

theorem semicolon (h : Lexer.Lexed s ts) : Lexer.Lexed (s ++ ";") (ts ++ [.symbol ";"]) :=
  h.append (Lexer.tokenize_iff.mp rfl) (Lexer.separated _ (c := ';') (by decide))

theorem control (pc : Nat) : Lexer.Lexed ("goto " ++ Vive.C.label pc ++ ";") (labels pc) := by
  have key : Lexer.Lexed "goto" [.name "goto"] := Lexer.tokenize_iff.mp rfl
  exact semicolon (key.spaced (Lexer.name (label pc).name))

theorem target (pc : Nat) (rest : Tokens) :
    Vive.C.Scalar.Parser.jump (labels pc ++ rest) = some (Vive.C.label pc,rest) := by
  simp [Vive.C.Scalar.Parser.jump,labels,guard,(label pc).ok]

end ViveProofs.Renderer.Operands
