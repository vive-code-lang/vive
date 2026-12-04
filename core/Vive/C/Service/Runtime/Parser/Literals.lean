-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Parser.Source

/-!
# Literal tokens used by the runtime option and report parsers

Separate quoted text from code before invoking the scalar lexer.
Preserve the decoded string inside its quotation marks so that it
stays distinct from a punctuation token. Character constants
encode printable ASCII bytes.
-/
namespace Vive.C.Service.Runtime

namespace Parser
open Scalar (Tokens)

private def plain (part : List Char) := Scalar.Lexer.tokenize (String.mk part.reverse)

private def scan (quoted : Bool) (part : List Char) : List Char → Option Tokens
  | [] => if quoted then none else plain part
  | '"'::rest => do
    if quoted then
      return .symbol ("\"" ++ String.mk part.reverse ++ "\"") :: (← scan false [] rest)
    else
      return (← plain part) ++ (← scan true [] rest)
  | '\\'::c::rest => do
    guard (quoted && (c == '\\' || c == '"'))
    scan true (c::part) rest
  | '\''::c::'\''::rest => do
    guard (!quoted && c.toNat ≥ 32 && c.toNat < 127 && c != '\\' && c != '\'')
    return (← plain part) ++ [.number c.toNat] ++ (← scan false [] rest)
  | ch::rest => scan quoted (ch::part) rest

def literals (s : String) := scan false [] s.toList

def literal : Tokens → Option (String × Tokens)
  | .symbol v::ts => do
    guard (v.length ≥ 2 && v.startsWith "\"" && v.endsWith "\"")
    return ((v.drop 1).dropRight 1,ts)
  | _ => none

end Parser

end Vive.C.Service.Runtime
